#include <algorithm>
#include <array>
#include <bit>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <span>
#include <stdexcept>
#include <string>
#include <string_view>
#include <tuple>
#include <vector>

#include <primesieve.hpp>

using UInt = std::uint64_t;
using Wide = __uint128_t;
constexpr UInt scale = UInt{1} << 44;

struct Enclosure {
    Wide lower{};
    Wide upper{};
};

Wide ceilDiv(Wide value, Wide divisor) {
    return value / divisor + (value % divisor != 0);
}

Enclosure multiply(Enclosure x, Enclosure y) {
    return {x.lower * y.lower / scale, ceilDiv(x.upper * y.upper, scale)};
}

Enclosure logRatio(UInt numerator, UInt denominator) {
    // Here t = numerator / denominator is in [0, 1/3]. The omitted
    // part of 2 (t + t^3/3 + ...) after term 24 is below 2^-44.
    const Wide scaled = Wide{numerator} * scale;
    const Enclosure t{scaled / denominator, ceilDiv(scaled, denominator)};
    const Enclosure square = multiply(t, t);
    Enclosure power = t;
    Enclosure sum{};
    for (UInt j = 0; j < 24; ++j) {
        const UInt odd = 2 * j + 1;
        sum.lower += 2 * power.lower / odd;
        sum.upper += ceilDiv(2 * power.upper, odd);
        power = multiply(power, square);
    }
    return {sum.lower, sum.upper + 1};
}

Enclosure logBounds(UInt n) {
    static const auto logTwo = logRatio(1, 3);
    if (n == 0) throw std::invalid_argument("log endpoint must be positive");
    const UInt exponent = std::bit_width(n) - 1;
    const UInt base = UInt{1} << exponent;
    const Enclosure ratio = logRatio(n - base, n + base);
    return {exponent * logTwo.lower + ratio.lower, exponent * logTwo.upper + ratio.upper};
}

UInt floorSqrt(UInt n) {
    UInt lo = 0;
    UInt hi = UInt{1} << 32;
    while (hi - lo > 1) {
        const UInt mid = lo + (hi - lo) / 2;
        if (Wide{mid} * mid <= n) lo = mid;
        else hi = mid;
    }
    return lo;
}

struct PrimePower {
    UInt value;
    UInt residue;
    Enclosure weight;
};

std::vector<PrimePower> properPowers(UInt upper, UInt q) {
    std::vector<PrimePower> powers;
    primesieve::iterator primes(2, floorSqrt(upper));
    for (UInt p = primes.next_prime(); p <= upper / p; p = primes.next_prime()) {
        if (std::gcd(p, q) != 1) continue;
        const Enclosure weight = logBounds(p);
        for (UInt power = p * p;; power *= p) {
            powers.push_back({power, power % q, weight});
            if (power > upper / p) break;
        }
    }
    std::sort(powers.begin(), powers.end(), [](const auto& x, const auto& y) {
        return x.value < y.value;
    });
    return powers;
}

class PrefixBounds {
public:
    PrefixBounds(UInt q, UInt upper)
        : q(q), upper(upper), primes(2, upper), nextPrime(primes.next_prime()),
          powers(properPowers(upper, q)), sums(q), counts(q), offsets(q) {}

    const std::vector<Enclosure>& through(UInt endpoint) {
        if (endpoint < processed || endpoint > upper) throw std::logic_error("unordered endpoint");
        while (processed < endpoint) {
            const UInt first = processed + 1;
            const UInt last = std::min(endpoint, first + first / 2048);
            consumePrimes(first, last);
            processed = last;
        }
        while (powerIndex < powers.size() && powers[powerIndex].value <= endpoint) {
            const auto& power = powers[powerIndex++];
            sums[power.residue].lower += power.weight.lower;
            sums[power.residue].upper += power.weight.upper;
        }
        return sums;
    }

private:
    void consumePrimes(UInt first, UInt last) {
        std::fill(counts.begin(), counts.end(), 0);
        std::fill(offsets.begin(), offsets.end(), 0);
        while (nextPrime <= last) {
            const UInt residue = nextPrime % q;
            ++counts[residue];
            offsets[residue] += nextPrime - first;
            nextPrime = primes.next_prime();
        }
        const Enclosure anchor = logBounds(first);
        const Wide width = last - first;
        const Wide error = ceilDiv(width * width * scale, Wide{2} * first * first);
        for (UInt residue = 0; residue < q; ++residue) {
            const Wide count = counts[residue];
            const Wide correction = Wide{offsets[residue]} * scale;
            // For u=(p-first)/first, log(1+u) lies in [u-u^2/2, u].
            const Wide linearLow = count * anchor.lower + correction / first;
            const Wide loss = count * error;
            sums[residue].lower += linearLow >= loss ? linearLow - loss : 0;
            sums[residue].upper += count * anchor.upper + ceilDiv(correction, first);
        }
    }

    UInt q;
    UInt upper;
    primesieve::iterator primes;
    UInt nextPrime;
    std::vector<PrimePower> powers;
    std::size_t powerIndex{};
    UInt processed{};
    std::vector<Enclosure> sums;
    std::vector<UInt> counts;
    std::vector<UInt> offsets;
};

UInt readInteger(std::string_view input) {
    UInt value{};
    auto result = std::from_chars(input.data(), input.data() + input.size(), value);
    if (result.ec != std::errc{} || result.ptr != input.data() + input.size()) {
        throw std::invalid_argument("expected a nonnegative integer");
    }
    return value;
}

std::string decimal(Wide value) {
    if (value == 0) return "0";
    std::string result;
    while (value != 0) {
        result.push_back(static_cast<char>('0' + value % 10));
        value /= 10;
    }
    std::reverse(result.begin(), result.end());
    return result;
}

template<UInt q>
struct CoreModulus {
    std::array<Enclosure, q> sums{};
    std::array<Enclosure, q> previous{};
    Wide minimum = ~Wide{0};

    void accumulate(std::span<const UInt> offsets, UInt first, Enclosure anchor, Wide error) {
        std::array<UInt, q> count{};
        std::array<UInt, q> sumOffsets{};
        for (UInt offset : offsets) {
            const UInt a = (first + offset) % q;
            ++count[a];
            sumOffsets[a] += offset;
        }
        for (UInt a = 0; a < q; ++a) {
            const Wide correction = Wide{sumOffsets[a]} * scale;
            const Wide linearLow = count[a] * anchor.lower + correction / first;
            const Wide loss = count[a] * error;
            sums[a].lower += linearLow >= loss ? linearLow - loss : 0;
            sums[a].upper += count[a] * anchor.upper + ceilDiv(correction, first);
        }
    }

    void addPower(UInt value, Enclosure weight) {
        sums[value % q].lower += weight.lower;
        sums[value % q].upper += weight.upper;
    }

    static constexpr auto units = [] {
        std::array<bool, q> result{};
        for (UInt a = 0; a < q; ++a) result[a] = std::gcd(a, q) == 1;
        return result;
    }();

    void finishCell(UInt l, UInt r, UInt root) {
        constexpr Wide phi = std::count(units.begin(), units.end(), true);
        const Wide radius = Wide{root} * scale * phi;
        const Wide highSide = Wide{l} * scale + radius;
        for (UInt a = 0; a < q; ++a) {
            if (!units[a]) continue;
            const Wide lowSide = previous[a].lower * phi + radius;
            const Wide upper = sums[a].upper * phi;
            if (lowSide < Wide{r} * scale || highSide < upper) {
                throw std::runtime_error("cell failed for q=" + std::to_string(q) +
                    " a=" + std::to_string(a) + " l=" + std::to_string(l) +
                    " r=" + std::to_string(r));
            }
            minimum = std::min({minimum, lowSide - Wide{r} * scale, highSide - upper});
        }
        previous = sums;
    }

    void report() const {
        constexpr Wide phi = std::count(units.begin(), units.end(), true);
        std::cout << "q=" << q << " reserve_floor=" << decimal(minimum / (phi * scale)) << '\n';
    }
};

template<std::size_t... indices>
int coreGrid(UInt first, UInt last, UInt step, std::index_sequence<indices...>) {
    std::tuple<CoreModulus<24>, CoreModulus<(54 + 2 * indices)>...> certs;
    primesieve::iterator primes(2, last);
    UInt next = primes.next_prime();
    const auto powers = properPowers(last, 1);
    std::size_t powerIndex = 0;
    UInt processed = 0;
    std::vector<UInt> offsets;

    const auto through = [&](UInt target) {
        while (processed < target) {
            const UInt l = processed + 1;
            const UInt r = std::min(target, l + l / 2048);
            offsets.clear();
            while (next <= r) {
                offsets.push_back(next - l);
                next = primes.next_prime();
            }
            const Enclosure anchor = logBounds(l);
            const Wide width = r - l;
            const Wide error = ceilDiv(width * width * scale, Wide{2} * l * l);
            std::apply([&](auto&... modulus) {
                (modulus.accumulate(offsets, l, anchor, error), ...);
            }, certs);
            processed = r;
        }
        while (powerIndex < powers.size() && powers[powerIndex].value <= target) {
            const auto& p = powers[powerIndex++];
            std::apply([&](auto&... modulus) {
                (modulus.addPower(p.value, p.weight), ...);
            }, certs);
        }
    };

    through(first);
    std::apply([](auto&... modulus) { ((modulus.previous = modulus.sums), ...); }, certs);
    UInt cells = 0;
    for (UInt l = first;;) {
        const UInt r = l + std::min(step, last - l);
        through(r);
        const UInt root = floorSqrt(l);
        std::apply([&](auto&... modulus) { (modulus.finishCell(l, r, root), ...); }, certs);
        if (++cells % 100000 == 0) std::cout << "cells=" << cells << " through=" << r << std::endl;
        if (r == last) break;
        l = r;
    }
    std::cout << "moduli=27 cells=" << cells << " through=" << last << '\n';
    std::apply([](const auto&... modulus) { (modulus.report(), ...); }, certs);
    return 0;
}

int main(int argc, char** argv) try {
    if (argc != 5 && argc != 6) {
        throw std::invalid_argument("usage: progression_grid MODULUS FIRST LAST STEP [SQRT_MULTIPLIER]");
    }
    const UInt first = readInteger(argv[2]);
    const UInt last = readInteger(argv[3]);
    const UInt step = readInteger(argv[4]);
    if (first < 1 || first > last || last > 1'000'000'000'000 || step == 0) {
        throw std::invalid_argument("arguments outside supported range");
    }
    if (std::string_view(argv[1]) == "core") {
        if (argc != 5) throw std::invalid_argument("core uses a fixed sqrt multiplier of one");
        return coreGrid(first, last, step, std::make_index_sequence<26>{});
    }
    const UInt q = readInteger(argv[1]);
    const UInt multiplier = argc == 6 ? readInteger(argv[5]) : 4;
    if (q < 2 || q > 105 || multiplier == 0 || multiplier > 4)
        throw std::invalid_argument("arguments outside supported range");

    std::vector<UInt> reduced;
    for (UInt a = 0; a < q; ++a) if (std::gcd(a, q) == 1) reduced.push_back(a);
    const Wide phi = reduced.size();
    PrefixBounds prefix(q, last);
    UInt l = first;
    auto left = prefix.through(l);
    UInt cells = 0;
    Wide smallestReserve = ~Wide{0};
    while (true) {
        const UInt r = l + std::min(step, last - l);
        const auto& right = prefix.through(r);
        const Wide radius = Wide{multiplier} * floorSqrt(l) * scale * phi;
        for (UInt a : reduced) {
            const Wide lowSide = left[a].lower * phi + radius;
            const Wide highSide = Wide{l} * scale + radius;
            if (lowSide < Wide{r} * scale || highSide < right[a].upper * phi) {
                std::cerr << "cell failed: q=" << q << " a=" << a << " l=" << l << " r=" << r << '\n';
                return 2;
            }
            smallestReserve = std::min({smallestReserve, lowSide - Wide{r} * scale,
                                       highSide - right[a].upper * phi});
        }
        ++cells;
        if (cells % 100000 == 0) std::cout << "cells=" << cells << " through=" << r << std::endl;
        if (r == last) break;
        l = r;
        left = right;
    }
    std::cout << "q=" << q << " cells=" << cells << " through=" << last
              << " reserve_floor=" << decimal(smallestReserve / (phi * scale)) << '\n';
    for (UInt a : reduced) {
        const auto& end = prefix.through(last)[a];
        std::cout << "a=" << a << " lower=" << decimal(end.lower)
                  << " upper=" << decimal(end.upper) << " scale=" << scale << '\n';
    }
} catch (const std::exception& problem) {
    std::cerr << problem.what() << '\n';
    return 1;
}
