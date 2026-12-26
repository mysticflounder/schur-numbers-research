# For each A, generate every admissible D subset of P.
use strict;
use warnings;

while (<>) {
    my ($a,$b,$c,$d,@p) = split;
    my @A = ($a,$b,$c,$d);
    my $central = grep { $_ == 182 || $_ == 364 } @A;
    for my $mask (1 .. (1 << @p) - 1) {
        my @D = @p[grep { $mask & (1 << $_) } 0 .. $#p];
        next if @D < 2;
        next unless $central || grep { $_ == 182 } @D;
        print "@A @D\n";
    }
}
