import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
import Mathlib
namespace Q7.Orbit123444
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert123444
namespace Q7.Orbit123444
open Cert123444
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s2449879 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3293509) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10994736874783114616866) (lf 136355146301546) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 125908377182403) (lf 8855486620552901755048)) (node (node (lf 5570207763) (lf 1187973) (lf 5570207763) (lf 5570207763)) (lf 132503030849705) (lf 14027432133) (lf 132507192090799)) (node (node (lf 120407194837147) (lf 2080785) (lf 120407194837147) (lf 120407194837147)) (lf 136902151184553) (lf 5839167561) (lf 2072701)) (node (node (lf 11476983971) (lf 125357211287616) (lf 11476983971) (lf 11476983971)) (lf 11732417495893935505438) (lf 9371950412022486253726) (lf 3293453))) (node (node (node (lf 1122437) (lf 3375461) (lf 1122437) (lf 1122437)) (lf 3288703019) (lf 98530627489893313900199942) (lf 129758144315562)) (node (node (lf 86321931657363) (lf 15435874309) (lf 86321931657363) (lf 86321931657363)) (lf 417811) (lf 14966989007) (lf 1974385)) (node (node (lf 1286299) (lf 17046896664) (lf 1286299) (lf 1286299)) (lf 104466222637226) (lf 6510157849) (lf 17114718399)) (node (node (lf 125905692565667) (lf 138551887888456) (lf 125905692565667) (lf 125905692565667)) (lf 11806208975238779568176) (lf 7181492323) (lf 3277083))) (node (node (node (lf 79791760605864921497911300) (lf 3309935) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8707709976289488486564) (lf 114912455614601) (lf 139104396091627)) (node (node (lf 5838675991) (lf 12483354682) (lf 5838675991) (lf 5838675991)) (lf 1396149973103820838) (lf 132505178595533) (lf 132506789224625)) (node (node (lf 10671579287) (lf 102266661453876) (lf 10671579287) (lf 10671579287)) (lf 68723839311917) (lf 15101239501) (lf 141304224686273)) (node (node (lf 6912598055) (lf 128657222615126) (lf 6912598055) (lf 6912598055)) (lf 106115288670369) (lf 129757741613220) (lf 3309867))) (node (node (node (lf 1433735) (lf 3449251) (lf 1433735) (lf 1433735)) (lf 12819226791) (lf 129207314784459) (lf 9298240007368016167084)) (node (node (lf 84122774184073) (lf 2080775) (lf 84122774184073) (lf 84122774184073)) (lf 35737953542169) (lf 5839151123) (lf 2040039)) (node (node (lf 123705863954585) (lf 116560715481146) (lf 123705863954585) (lf 123705863954585)) (lf 139101174472885) (lf 140202833862875) (lf 3260675)) (node (node (lf 101716705222821) (lf 131956428636256) (lf 101716705222821) (lf 101716705222821)) (lf 13624713411) (lf 132506789404873) (lf 3506487)))) (node (node (node (node (lf 1204359) (lf 3162443) (lf 1204359) (lf 1204359)) (node (lf 102815948431523) (lf 138554572243056) (lf 102815948431523) (lf 102815948431523)) (lf 125908377247941) (lf 67627415085163)) (node (node (lf 10134659219) (lf 12483338298) (lf 10134659219) (lf 10134659219)) (lf 132504104607917) (lf 15906480325) (lf 140203907735759)) (node (node (lf 120409073901723) (lf 105563317338136) (lf 120409073901723) (lf 120409073901723)) (lf 1116998273120764072) (lf 8120967255) (lf 208915598884924)) (node (node (lf 29139809902627) (lf 136352327729216) (lf 29139809902627) (lf 29139809902627)) (lf 140200686117039) (lf 15101321377) (lf 3244303))) (node (node (node (lf 1105927) (lf 3539301) (lf 1105927) (lf 1105927)) (lf 4094009381) (lf 118211393167559) (lf 68727060930667)) (node (node (lf 117110136283283) (lf 16643981317) (lf 117110136283283) (lf 117110136283283)) (lf 33538930286629) (lf 16040714443) (lf 1657386792527724592)) (node (node (lf 1286293) (lf 109962437656616) (lf 1286293) (lf 1286293)) (lf 104466155389082) (lf 14967070875) (lf 141304359002353)) (node (node (lf 125906229469349) (lf 123159530176596) (lf 125906229469349) (lf 125906229469349)) (lf 106115691421881) (lf 1876069) (lf 3178789))) (node (node (node (lf 7379454313395251101828) (lf 3441009) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7449485359) (lf 128107132035209) (lf 130307900350669)) (node (node (lf 87421443301523) (lf 14362402902) (lf 87421443301523) (lf 87421443301523)) (lf 1515577) (lf 123709085556937) (lf 8892402629997261095088)) (node (node (lf 14966579351) (lf 117659824472116) (lf 14966579351) (lf 14966579351)) (lf 95509714830349899919622172) (lf 16980385949) (lf 141303956119745)) (node (node (lf 783718705347707014) (lf 17047404630) (lf 783718705347707014) (lf 783718705347707014)) (lf 9445602264933595545760) (lf 1612349146651181094) (lf 3260721))) (node (node (node (lf 1695919) (lf 3219847) (lf 1695919) (lf 1695919)) (lf 1450033) (lf 981897982156300482) (lf 9298240007367613317292)) (node (node (lf 101715094462601) (lf 12080783412) (lf 101715094462601) (lf 101715094462601)) (lf 66524279119897) (lf 1531270608053633044) (lf 1892567)) (node (node (lf 123708011454621) (lf 125356808634426) (lf 123708011454621) (lf 123708011454621)) (lf 139100905971869) (lf 123710025162911) (lf 3449251)) (node (node (lf 128105521225897) (lf 126459138850916) (lf 128105521225897) (lf 128105521225897)) (lf 55530236715075) (lf 136905372803301) (lf 3522875)))) (node (node (node (node (lf 1597587) (lf 3178833) (lf 1597587) (lf 1597587)) (node (lf 129204361715875) (lf 17047715964) (lf 129204361715875) (lf 129204361715875)) (lf 8412670172895966150788) (lf 109412288176132714901618730)) (node (node (lf 1220629) (lf 14228168788) (lf 1220629) (lf 1220629)) (lf 8855301943827497320592) (lf 5436465223) (lf 131407411994799)) (node (node (lf 1286173) (lf 14630977560) (lf 1286173) (lf 1286173)) (lf 1531963) (lf 8120885273) (lf 16980484285)) (node (node (lf 55528894308389) (lf 117661166649416) (lf 55528894308389) (lf 55528894308389)) (lf 864796144299262110) (lf 15101206689) (lf 3178773))) (node (node (node (lf 581639) (lf 3457383) (lf 581639) (lf 581639)) (lf 12684992683) (lf 8486430125394151096454) (lf 68727060930661)) (node (node (lf 117110136348821) (lf 2080773) (lf 117110136348821) (lf 117110136348821)) (lf 11363446580124630417428) (lf 8781650092566125297862) (lf 141303419363561)) (node (node (lf 2214846487) (lf 123156577386536) (lf 2214846487) (lf 2214846487)) (lf 35738222026781) (lf 15101288653) (lf 141304358969537)) (node (node (lf 8412526037914533249156) (lf 131955623329876) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115691389089) (lf 1603340847750348836) (lf 3326245))) (node (node (node (lf 1417373) (lf 3391859) (lf 1417373) (lf 1417373)) (lf 7449600047) (lf 1044945627757707400) (lf 139104396091621)) (node (node (lf 711652314142883974) (lf 15301927012) (lf 711652314142883974) (lf 711652314142883974)) (lf 8120639541) (lf 8265082710607389065360) (lf 1007715)) (node (node (lf 53328528793629) (lf 126455917625396) (lf 53328528793629) (lf 53328528793629)) (lf 139101174472891) (lf 1008926177527169180) (lf 9482770506747171569856)) (node (node (lf 1384489) (lf 15705260138) (lf 1384489) (lf 1384489)) (lf 1597507) (lf 16040927463) (lf 3424565))) (node (node (node (lf 401425) (lf 3441021) (lf 401425) (lf 401425)) (lf 62126769446953) (lf 7315497035) (lf 62129856897103)) (node (node (lf 720660063086346376) (lf 14362484822) (lf 720660063086346376) (lf 720660063086346376)) (lf 66524279021593) (lf 5839052823) (lf 17249018089)) (node (node (lf 8265006124671624773776) (lf 136351925076026) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9298023808193998979228) (lf 140202699612375) (lf 3383707)) (node (node (lf 8560081976655523119240) (lf 138553766936676) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55531042054213) (lf 136904835899561) (lf 3375425)))) (node (node (node (node (lf 73733) (lf 3473751) (lf 73733) (lf 73733)) (lf 1053937981860438178) (lf 56630151028807) (lf 131407411765419)) (node (node (lf 29139004497941) (lf 1785989) (lf 29139004497941) (lf 29139004497941)) (lf 3557187619) (lf 7449731143) (lf 9372026984762366017710)) (node (node (lf 10478020867438799962132) (lf 128653061865496) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 94905178124558541550665754) (lf 8120868937) (lf 17249067199)) (node (node (lf 95119098552483) (lf 126457259802696) (lf 95119098552483) (lf 95119098552483)) (lf 1144019871287591070) (lf 6913040483) (lf 3490073))) (node (node (node (lf 1630343) (lf 3391851) (lf 1630343) (lf 1630343)) (lf 15906250925) (lf 1646665) (lf 68727060930605)) (node (node (lf 7822230220957885309060) (lf 10201653272) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 101167217803412) (lf 62128917192781) (lf 141303419347121)) (node (node (lf 10805829787) (lf 131952670539816) (lf 10805829787) (lf 10805829787)) (lf 68723570860077) (lf 16980336853) (lf 141304224751857)) (node (node (lf 56628003282983) (lf 14631485526) (lf 56628003282983) (lf 56628003282983)) (lf 106115557171377) (lf 130307497435301) (lf 3522857))) (node (node (node (lf 9961593105864873607174) (lf 3252619) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040468655) (lf 1486246156383649867) (lf 139104396091565)) (node (node (lf 1253401) (lf 16643981319) (lf 1253401) (lf 1253401)) (lf 3825541145) (lf 5839167571) (lf 811059)) (node (node (lf 53330676293657) (lf 138550545711156) (lf 53330676293657) (lf 53330676293657)) (lf 139100906021037) (lf 1135030265628426396) (lf 3187075)) (node (node (lf 10920724715757726105608) (lf 2080986) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 6644342851) (lf 136904835916005) (lf 3359031))) (node (node (node (lf 1450129) (lf 3383707) (lf 1450129) (lf 1450129)) (lf 97318524526761) (lf 14027432139) (lf 13503521126143666798638)) (node (node (lf 828750302635262088) (lf 15436226662) (lf 828750302635262088) (lf 828750302635262088)) (lf 101716973658265) (lf 14967038103) (lf 140754200363192)) (node (node (lf 2886000675) (lf 116561118134336) (lf 2886000675) (lf 2886000675)) (lf 4362592303) (lf 140202699579599) (lf 3178765)) (node (node (lf 1400875) (lf 136354877866086) (lf 1400875) (lf 1400875)) (lf 117111478853827) (lf 132506789159081) (lf 3457347))))) (node (node (node (node (node (lf 1204357) (lf 3342661) (lf 1204357) (lf 1204357)) (node (lf 96218878664867) (lf 138554169589866) (lf 96218878664867) (lf 96218878664867)) (lf 117111747322053) (lf 9150634525732254580904)) (node (node (lf 1812127763) (lf 10201636888) (lf 1812127763) (lf 1812127763)) (lf 132504104607919) (lf 1712333) (lf 140203907735783)) (node (node (lf 120407060603027) (lf 2080913) (lf 120407060603027) (lf 120407060603027)) (lf 136902151184537) (lf 8120885333) (lf 68727732019261)) (node (node (lf 93469629776035) (lf 126456722931776) (lf 93469629776035) (lf 93469629776035)) (lf 106115691405487) (lf 1843297) (lf 3326221))) (node (node (node (lf 1220741) (lf 3391845) (lf 1220741) (lf 1220741)) (lf 3020251173) (lf 113812943986883) (lf 130857655943338)) (node (node (lf 99516071190675) (lf 15436128358) (lf 99516071190675) (lf 99516071190675)) (lf 3959840803) (lf 16040730831) (lf 1657386792662171728)) (node (node (lf 10805813397) (lf 98967321215016) (lf 10805813397) (lf 10805813397)) (lf 104466222637210) (lf 8120967193) (lf 17114587327)) (node (node (lf 125906229436579) (lf 17047289928) (lf 125906229436579) (lf 125906229436579)) (lf 11806208975238779568160) (lf 6913024067) (lf 3490077))) (node (node (node (lf 110512261243017) (lf 3342703) (lf 110512261243017) (lf 110512261243017)) (lf 3288719403) (lf 128107132035269) (lf 132507057873101)) (node (node (lf 5838659603) (lf 12886007872) (lf 5838659603) (lf 5838659603)) (lf 1396149973103820822) (lf 123709085573321) (lf 141303419117745)) (node (node (lf 12819095707) (lf 105565196386356) (lf 12819095707) (lf 12819095707)) (lf 68723839311901) (lf 16980386005) (lf 141304224555201)) (node (node (lf 96218610196643) (lf 131955757547606) (lf 96218610196643) (lf 96218610196643)) (lf 141300197630113) (lf 1062977070777794724) (lf 3178801))) (node (node (node (lf 1695879) (lf 3473785) (lf 1695879) (lf 1695879)) (lf 16040452263) (lf 120410416439491) (lf 8855504637150434525356)) (node (node (lf 101715094462613) (lf 2080903) (lf 101715094462613) (lf 101715094462613)) (lf 66524816023605) (lf 1744981) (lf 2040023)) (node (node (lf 123708011454623) (lf 117660227125306) (lf 123708011454623) (lf 123708011454623)) (lf 139101174472877) (lf 123710025195679) (lf 3326211)) (node (node (lf 128104984289445) (lf 136354475212896) (lf 128104984289445) (lf 128104984289445)) (lf 13624729795) (lf 132506789404841) (lf 3522871)))) (node (node (node (node (lf 1335431) (lf 3244363) (lf 1335431) (lf 1335431)) (node (lf 129204227498147) (lf 17047617648) (lf 129204227498147) (lf 129204227498147)) (lf 7822338331541218279556) (lf 109412288176133265261609034)) (node (node (lf 10403094675) (lf 12885991488) (lf 10403094675) (lf 10403094675)) (lf 132504104607913) (lf 1941709) (lf 140203907735727)) (node (node (lf 120409073868947) (lf 109961363914776) (lf 120409073868947) (lf 120409073868947)) (lf 1116998273120764056) (lf 6510272537) (lf 1711436586065690684)) (node (node (lf 55528357404707) (lf 138551351017536) (lf 55528357404707) (lf 55528357404707)) (lf 140200686117023) (lf 123710025113761) (lf 3260687))) (node (node (node (lf 73735) (lf 3359079) (lf 73735) (lf 73735)) (lf 7315234853) (lf 127007486189767) (lf 62129722712109)) (node (node (lf 99516339658901) (lf 16644087928) (lf 99516339658901) (lf 99516339658901)) (lf 31339638464533) (lf 14966972615) (lf 132507192107241)) (node (node (lf 1548445) (lf 116559507521576) (lf 1548445) (lf 1548445)) (lf 1548349) (lf 14698504347) (lf 141304359002337)) (node (node (lf 125906229502117) (lf 125358553464916) (lf 125906229502117) (lf 125906229502117)) (lf 106115691421857) (lf 1603340847750594628) (lf 3195173))) (node (node (node (lf 9887797121271134814212) (lf 3457393) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 4228243499) (lf 1044949476249747652) (lf 130307900350637)) (node (node (lf 118207768879251) (lf 1785863) (lf 118207768879251) (lf 118207768879251)) (lf 4362543157) (lf 132505178579145) (lf 9445818464107209818288)) (node (node (lf 14966841503) (lf 14631206964) (lf 14966841503) (lf 14966841503)) (lf 106115557187765) (lf 16980287693) (lf 141303419248833)) (node (node (lf 1035920284480454790) (lf 15034171488) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 9445602264933595480224) (lf 1612345298024710182) (lf 3309873))) (node (node (node (lf 927837191354318982) (lf 3375485) (lf 927837191354318982) (lf 927837191354318982)) (lf 62126769446959) (lf 1053955576194228418) (lf 1957999)) (node (node (lf 88520954912905) (lf 12482723857) (lf 88520954912905) (lf 88520954912905)) (lf 35737953443865) (lf 14295802005) (lf 139654621610198)) (node (node (lf 123708011454617) (lf 126456320278586) (lf 123708011454617) (lf 123708011454617)) (lf 9298023808194401697964) (lf 140202833862863) (lf 3482023)) (node (node (lf 128104984289417) (lf 128658162139236) (lf 128104984289417) (lf 128104984289417)) (lf 55530505150531) (lf 132506789388489) (lf 3178813)))) (node (node (node (node (lf 1597603) (lf 3211601) (lf 1597603) (lf 1597603)) (lf 129205167055019) (lf 8412670172896167501956) (lf 131407546245323)) (node (node (lf 29138736029715) (lf 14362001413) (lf 29138736029715) (lf 29138736029715)) (lf 8855301943827497287824) (lf 7449747535) (lf 140203773485263)) (node (node (lf 1946378261) (lf 123155503644696) (lf 1946378261) (lf 1946378261)) (lf 33539064487979) (lf 6510256201) (lf 140754468831420)) (node (node (lf 55528894341157) (lf 14631370824) (lf 55528894341157) (lf 55528894341157)) (lf 1144019871287689390) (lf 17248821409) (lf 3277077))) (node (node (node (lf 1122439) (lf 3506535) (lf 1122439) (lf 1122439)) (lf 15906218155) (lf 8486466154191170060422) (lf 62129722662989)) (node (node (lf 6641530511650192507012) (lf 2080901) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11363464594523139899412) (lf 1712209) (lf 132507192074449)) (node (node (lf 4228128799) (lf 125355600674856) (lf 4228128799) (lf 4228128799)) (lf 68723839311931) (lf 16980386011) (lf 141304358904033)) (node (node (lf 8412526040113556504708) (lf 136353669906516) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 141300197744825) (lf 130307766132933) (lf 3375401))) (node (node (node (lf 1679517) (lf 3424627) (lf 1679517) (lf 1679517)) (lf 11879702699) (lf 1044949476249747592) (lf 132507057823949)) (node (node (lf 963853893275631750) (lf 15436144742) (lf 963853893275631750) (lf 963853893275631750)) (lf 4362543145) (lf 8855378520966094717072) (lf 1007699)) (node (node (lf 53330676293663) (lf 128654940913716) (lf 53330676293663) (lf 53330676293663)) (lf 103916399665325) (lf 1135030266031145116) (lf 9482770504547611443392)) (node (node (lf 26940786663461) (lf 16107913328) (lf 26940786663461) (lf 26940786663461)) (lf 4765294659) (lf 16040911015) (lf 3473717))) (node (node (node (lf 663569) (lf 3473789) (lf 663569) (lf 663569)) (lf 91880723694654925561987088) (lf 5436448837) (lf 62129856897071)) (node (node (lf 828750302635278484) (lf 1785873) (lf 828750302635278484) (lf 828750302635278484)) (lf 106115288703145) (lf 47834326425623) (lf 17249018041)) (node (node (lf 2617548835) (lf 138550948364346) (lf 2617548835) (lf 2617548835)) (lf 1564735) (lf 122610245099679) (lf 3178761)) (node (node (lf 8560118005452542083208) (lf 17047519332) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55531042086981) (lf 128108474212521) (lf 3408193)))) (node (node (node (node (lf 172037) (lf 3490135) (lf 172037) (lf 172037)) (lf 1053944579064430763) (lf 56630687899719) (lf 130857723322570)) (node (node (lf 46732801155093) (lf 15033475168) (lf 46732801155093) (lf 46732801155093)) (lf 3557187603) (lf 7449862223) (lf 8855513644349823500462)) (node (node (lf 10805813403) (lf 131951596797976) (lf 10805813403) (lf 10805813403)) (lf 94905178115550791936065562) (lf 5704851481) (lf 141304358887615)) (node (node (lf 99517145063587) (lf 128656283091016) (lf 99517145063587) (lf 99517145063587)) (lf 1144019321196232862) (lf 7181475939) (lf 3162395))) (node (node (node (lf 1122313) (lf 3441003) (lf 1122313) (lf 1122313)) (lf 12684992677) (lf 5436416071) (lf 68726792429645)) (node (node (lf 1237015) (lf 11275395112) (lf 1237015) (lf 1237015)) (lf 103366241058964) (lf 62128917192777) (lf 132507057660081)) (node (node (lf 10805829783) (lf 136350717116456) (lf 10805829783) (lf 10805829783)) (lf 68723570860061) (lf 14698586269) (lf 141304224751841)) (node (node (lf 6912548903) (lf 123159664394326) (lf 6912548903) (lf 6912548903)) (lf 141300197728441) (lf 129757943210180) (lf 3162411))) (node (node (node (lf 1302673) (lf 3375481) (lf 1302673) (lf 1302673)) (lf 11745452199) (lf 113813212455107) (lf 139104127590605)) (node (node (lf 18143619768341) (lf 16644104312) (lf 18143619768341) (lf 18143619768341)) (lf 8120639529) (lf 5704933443) (lf 679987)) (node (node (lf 87046200935750735069642768) (lf 17047126068) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139100906021021) (lf 1826911) (lf 3195139)) (node (node (lf 10920724719606218145800) (lf 125359358771296) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 5570617411) (lf 128108608659657) (lf 3408183))) (node (node (node (lf 1712273) (lf 1105925) (lf 1712273) (lf 1712273)) (lf 106114751783085) (lf 13758980293) (lf 132507192090855)) (node (node (lf 17044376608787) (lf 16643981329) (lf 17044376608787) (lf 17044376608787)) (lf 136901614280873) (lf 14430036119) (lf 8389615723)) (node (node (lf 87650737709102135901454371) (lf 117660629778496) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4362592287) (lf 8265145767599913156766) (lf 3195149)) (node (node (lf 58827831894059) (lf 138553901154406) (lf 58827831894059) (lf 58827831894059)) (lf 125907571876035) (lf 136904835670185) (lf 3490115))))) (node (node (node (node (node (lf 1335429) (lf 3211591) (lf 1335429) (lf 1335429)) (node (lf 102816082665643) (lf 17047568490) (lf 102816082665643) (lf 102816082665643)) (lf 125907840344261) (lf 9150666052579047833768)) (node (node (lf 5570224147) (lf 11275378728) (lf 5570224147) (lf 5570224147)) (lf 106114751766697) (lf 15906513101) (lf 132507192058063)) (node (node (lf 120409073885339) (lf 92369177608216) (lf 120409073885339) (lf 120409073885339)) (lf 136901614182553) (lf 5839167513) (lf 208915598884972)) (node (node (lf 1351717) (lf 128655746220096) (lf 1351717) (lf 1351717)) (lf 106115691405471) (lf 15101321425) (lf 3162383))) (node (node (node (lf 1351813) (lf 3424613) (lf 1351813) (lf 1351813)) (lf 3288703013) (lf 118210990497987) (lf 1941613)) (node (node (lf 117108257235091) (lf 15704563818) (lf 117108257235091) (lf 117108257235091)) (lf 3959840787) (lf 13893198023) (lf 1657386792662171696)) (node (node (lf 1319069) (lf 102265856147496) (lf 1319069) (lf 1319069)) (lf 855787295844155546) (lf 8120770585) (lf 140203773386943)) (node (node (lf 99517413531813) (lf 117661971955796) (lf 99517413531813) (lf 99517413531813)) (lf 11806208975238511067168) (lf 6913024035) (lf 3277089))) (node (node (node (lf 6198790635083801870468) (lf 3375473) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288719399) (lf 114912455598217) (lf 132507057873069)) (node (node (lf 5838725143) (lf 13422878792) (lf 5838725143) (lf 5838725143)) (lf 1396146674166186006) (lf 132505178595529) (lf 9445818464107210014928)) (node (node (lf 14966579355) (lf 109963242962996) (lf 14966579355) (lf 14966579355)) (lf 68723570810925) (lf 15101239453) (lf 141303956250849)) (node (node (lf 127004935774371) (lf 136353804124246) (lf 127004935774371) (lf 127004935774371)) (lf 7121298999747529801888) (lf 1892455) (lf 3211569))) (node (node (node (lf 1433759) (lf 3539321) (lf 1433759) (lf 1433759)) (lf 16040583343) (lf 129207314800843) (lf 9298240007368015970476)) (node (node (lf 88520954929289) (lf 10201735192) (lf 88520954929289) (lf 88520954929289)) (lf 31339638497305) (lf 5704933445) (lf 2089191)) (node (node (lf 106113677893785) (lf 14631256122) (lf 106113677893785) (lf 106113677893785)) (lf 139101174472861) (lf 123710025162959) (lf 3350935)) (node (node (lf 128105521160357) (lf 138553498501216) (lf 128105521160357) (lf 128105521160357)) (lf 111063963566275) (lf 136904835915977) (lf 3359035)))) (node (node (node (node (lf 1597575) (lf 3293515) (lf 1597575) (lf 1597575)) (node (lf 129205167038635) (lf 138555109113976) (lf 129205167038635) (lf 129205167038635)) (lf 8412634141899923931268) (lf 109412288176133265261609002)) (node (node (lf 10403111059) (lf 13422862408) (lf 10403111059) (lf 10403111059)) (lf 7084346957107568115856) (lf 1695823) (lf 140203773485287)) (node (node (lf 837756402579759250) (lf 116558433779736) (lf 837756402579759250) (lf 837756402579759250)) (lf 1116994424494424216) (lf 8120885321) (lf 208915598770236)) (node (node (lf 55528894275619) (lf 17047224384) (lf 55528894275619) (lf 55528894275619)) (lf 140200551866543) (lf 141302345490593) (lf 3293455))) (node (node (node (lf 188423) (lf 3408231) (lf 188423) (lf 188423)) (lf 11879686315) (lf 127008023060679) (lf 68726792478821)) (node (node (lf 117108525703317) (lf 16912449541) (lf 117108525703317) (lf 117108525703317)) (lf 11363464596172608782372) (lf 16040714439) (lf 141303419363565)) (node (node (lf 1302559) (lf 117659019165736) (lf 1302559) (lf 1302559)) (lf 35738222026805) (lf 122060489179290) (lf 141304359002305)) (node (node (lf 6641602578041397330052) (lf 126458065109076) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 141300197744829) (lf 1603340847750594596) (lf 3227941))) (node (node (node (lf 1286289) (lf 3482023) (lf 1286289) (lf 1286289)) (lf 4228243495) (lf 936859236700815496) (lf 139104127639757)) (node (node (lf 118208171548823) (lf 1785991) (lf 118208171548823) (lf 118208171548823)) (lf 3825639465) (lf 132506252353741) (lf 9445818464106941382832)) (node (node (lf 8191210140627843104918) (lf 123157382692916) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557187757) (lf 16980287645) (lf 9482770506747171700960)) (node (node (lf 1035923583082487942) (lf 15302606948) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 9445602264933327044768) (lf 1612349146650951718) (lf 3375413))) (node (node (node (lf 139273) (lf 3391869) (lf 139273) (lf 139273)) (lf 62125695672361) (lf 1053962173398221003) (lf 62129856929895)) (node (node (lf 101715631349909) (lf 13422960712) (lf 101715631349909) (lf 101715631349909)) (lf 66524816023593) (lf 14295793812) (lf 2039929)) (node (node (lf 7084274890716363292816) (lf 128655343566906) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9298023808194401697948) (lf 140202833862815) (lf 3514795)) (node (node (lf 6789194545579406164104) (lf 131956697071716) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55531042021443) (lf 132506789388457) (lf 3277119)))) (node (node (node (node (lf 873787397950718084) (lf 3244369) (lf 873787397950718084) (lf 873787397950718084)) (lf 129205167022243) (lf 1630279) (lf 131407546245291)) (node (node (lf 46731190509587) (lf 14362386518) (lf 46731190509587) (lf 46731190509587)) (lf 434227) (lf 6375989323) (lf 140203773485231)) (node (node (lf 2214830101) (lf 125354526933016) (lf 2214830101) (lf 2214830101)) (lf 94902964506261946789871642) (lf 8120967253) (lf 17249067247)) (node (node (lf 88253503491431971867082756) (lf 123158724870216) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1144019871287689374) (lf 141302345375905) (lf 3227927))) (node (node (node (lf 1237127) (lf 3539303) (lf 1237127) (lf 1237127)) (lf 11879686309) (lf 8486466157489772093574) (lf 62129722662957)) (node (node (lf 7822122132367603810436) (lf 1105937) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 103366442524836) (lf 62127843434573) (lf 132507192074417)) (node (node (lf 2080595991) (lf 126455112319016) (lf 2080595991) (lf 2080595991)) (lf 33539064504349) (lf 15101288605) (lf 141304358904001)) (node (node (lf 1368103) (lf 138552693194836) (lf 1368103) (lf 1368103)) (lf 141300197744817) (lf 130307766132901) (lf 3408169))) (node (node (node (lf 1679533) (lf 3473779) (lf 1679533) (lf 1679533)) (lf 11879702695) (lf 1044949476249731208) (lf 132507057823917)) (node (node (lf 963857191877664902) (lf 15704580202) (lf 963857191877664902) (lf 963857191877664902)) (lf 4362543129) (lf 8855446076609906966672) (lf 1007667)) (node (node (lf 35736342732825) (lf 131953475846196) (lf 35736342732825) (lf 35736342732825)) (lf 103916399665309) (lf 1135030266031079580) (lf 9482761497348356702400)) (node (node (lf 31338833174565) (lf 16644784248) (lf 31338833174565) (lf 31338833174565)) (lf 5033730115) (lf 15503777959) (lf 3506485))) (node (node (node (lf 1187977) (lf 3506557) (lf 1187977) (lf 1187977)) (lf 91882494582086001678942224) (lf 7315529805) (lf 61030076833871)) (node (node (lf 828746454143238280) (lf 1786001) (lf 828746454143238280) (lf 828746454143238280)) (lf 106115288703129) (lf 12617996332616565440534) (lf 16712016057)) (node (node (lf 2885984291) (lf 17047175226) (lf 2885984291) (lf 2885984291)) (lf 4362592315) (lf 140202699612367) (lf 3211529)) (node (node (lf 8560118009301034123400) (lf 128658296356966) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 97926090784102505085681668) (lf 136905372803273) (lf 3522881)))) (node (node (node (node (lf 303109) (lf 3318163) (lf 303109) (lf 303109)) (lf 1053944579064422562) (lf 56630687883331) (lf 130857723322538)) (node (node (lf 46732801187861) (lf 15301640197) (lf 46732801187861) (lf 46732801187861)) (lf 483379) (lf 14027448523) (lf 9372026984762097385646)) (node (node (lf 10537361557) (lf 136349643374616) (lf 10537361557) (lf 10537361557)) (lf 105016045559963) (lf 8120868889) (lf 141304358756543)) (node (node (lf 125905424130211) (lf 131954818023496) (lf 125905424130211) (lf 125905424130211)) (lf 1581121) (lf 6778806339) (lf 3195163))) (node (node (node (lf 40134926082057) (lf 3457387) (lf 40134926082057) (lf 40134926082057)) (lf 15906218149) (lf 128106595147973) (lf 68726792429613)) (node (node (lf 1677910035) (lf 12080701492) (lf 1677910035) (lf 1677910035)) (lf 846777897163456660) (lf 101553310987325458780586000) (lf 141303419314385)) (node (node (lf 12819112095) (lf 138549740404776) (lf 12819112095) (lf 12819112095)) (lf 35738221977645) (lf 16980336845) (lf 141304224751809)) (node (node (lf 56628003266595) (lf 125358687682646) (lf 56628003266595) (lf 56628003266595)) (lf 106115557105825) (lf 129757943210148) (lf 3244331))) (node (node (node (lf 1695889) (lf 3408249) (lf 1695889) (lf 1695889)) (lf 12819226795) (lf 120410416455883) (lf 139104127590573)) (node (node (lf 84626873552489231146975240) (lf 16912449543) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 8120639513) (lf 5704933395) (lf 1666398938913718322)) (node (node (lf 123705863954589) (lf 105565599039546) (lf 123705863954589) (lf 123705863954589)) (lf 106115557138605) (lf 123710025195735) (lf 3219847)) (node (node (lf 97318121824421) (lf 126458870415456) (lf 97318121824421) (lf 97318121824421)) (lf 97322144410151951708749891) (lf 128108608659625) (lf 3424567))) (node (node (node (lf 1543675923) (lf 1089543) (lf 1543675923) (lf 1543675923)) (lf 132503030849709) (lf 1679563) (lf 140203907735787)) (node (node (lf 32437673631771) (lf 16644186232) (lf 32437673631771) (lf 32437673631771)) (lf 136901614280857) (lf 122060220711062) (lf 8389615675)) (node (node (lf 11208532131) (lf 14631305280) (lf 11208532131) (lf 11208532131)) (lf 4228341807) (lf 9371954918371161129118) (lf 3244301)) (node (node (lf 58827831861283) (lf 17047535718) (lf 58827831861283) (lf 58827831861283)) (lf 117111747289283) (lf 9150666052579048063176) (lf 3178821))))) (node (node (node (node (node (lf 1597573) (lf 3227975) (lf 1597573) (lf 1597573)) (node (lf 129204361732267) (lf 136355548954736) (lf 129204361732267) (lf 129204361732267)) (lf 125908377215173) (lf 1925227)) (node (node (lf 5570256915) (lf 12080685108) (lf 5570256915) (lf 5570256915)) (lf 132503030833321) (lf 1679557) (lf 132507192058031)) (node (node (lf 120407194820755) (lf 102264782405656) (lf 120407194820755) (lf 120407194820755)) (lf 864792845361676440) (lf 6510272585) (lf 1711436586065690684)) (node (node (lf 24741763391523) (lf 131954281152576) (lf 24741763391523) (lf 24741763391523)) (lf 140200686117051) (lf 17248821471) (lf 3211535))) (node (node (node (lf 1613957) (lf 3457381) (lf 1613957) (lf 1613957)) (lf 4094042157) (lf 127007083520195) (lf 62129722712165)) (node (node (lf 99516339626131) (lf 16107217008) (lf 99516339626131) (lf 99516339626131)) (lf 1482805) (lf 14966972619) (lf 1657386792661942320)) (node (node (lf 12684861589) (lf 105564391079976) (lf 12684861589) (lf 12684861589)) (lf 103366643761306) (lf 14967070923) (lf 1153061708313116862)) (node (node (lf 125905692598437) (lf 14631469140) (lf 125905692598437) (lf 125905692598437)) (lf 11806208974138999439392) (lf 7181459523) (lf 3359011))) (node (node (node (lf 7379382255801213173892) (lf 3408241) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4228259887) (lf 128106595131529) (lf 139104127639781)) (node (node (lf 84023517438318590189256710) (lf 14228185172) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1396149973103722518) (lf 132506252353743) (lf 9445818464107210014896)) (node (node (lf 12819095703) (lf 116560312827956) (lf 12819095703) (lf 12819095703)) (lf 68723570810909) (lf 16980385997) (lf 141303956250817)) (node (node (lf 127005338443943) (lf 138552827412566) (lf 127005338443943) (lf 127005338443943)) (lf 9445602264933595545776) (lf 1612349146651181126) (lf 3244337))) (node (node (node (lf 1695903) (lf 3187075) (lf 1695903) (lf 1695903)) (lf 8781505959783715651750) (lf 129207314768067) (lf 9298226494919463764140)) (node (node (lf 101715631349911) (lf 11275477032) (lf 101715631349911) (lf 101715631349911)) (lf 66524279119913) (lf 46734814781461) (lf 2089175)) (node (node (lf 123705863938201) (lf 123157785346106) (lf 123705863938201) (lf 123705863938201)) (lf 139100905971885) (lf 140202833862871) (lf 3416479)) (node (node (lf 101716705222793) (lf 17047486560) (lf 101716705222793) (lf 101716705222793)) (lf 1613893) (lf 128108608430249) (lf 3391803)))) (node (node (node (node (lf 1335443) (lf 3342667) (lf 1335443) (lf 1335443)) (node (lf 102816082649251) (lf 17047683192) (lf 102816082649251) (lf 102816082649251)) (lf 8412670170696942895236) (lf 109412288167125515646877738)) (node (node (lf 84672462880915) (lf 14227767301) (lf 84672462880915) (lf 84672462880915)) (lf 8855234388183685070992) (lf 5436465227) (lf 131407411994831)) (node (node (lf 981871590655615122) (lf 117657945423896) (lf 981871590655615122) (lf 981871590655615122)) (lf 1116998273120665752) (lf 5839069209) (lf 17249050861)) (node (node (lf 55528357437477) (lf 116561655005256) (lf 55528357437477) (lf 55528357437477)) (lf 140200551866527) (lf 17248821457) (lf 3326223))) (node (node (node (lf 319495) (lf 3424615) (lf 319495) (lf 319495)) (lf 11611234469) (lf 118211393151171) (lf 59930565189709)) (node (node (lf 117110136316053) (lf 16912523388) (lf 117110136316053) (lf 117110136316053)) (lf 11363464596172608782356) (lf 16040845519) (lf 132507192107185)) (node (node (lf 2214846491) (lf 14631108648) (lf 2214846491) (lf 2214846491)) (lf 35738222026797) (lf 15101288661) (lf 141304358969569)) (node (node (lf 8412490009117514285188) (lf 128657088397396) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691389105) (lf 1603336999258325028) (lf 3309861))) (node (node (node (lf 1679505) (lf 3359091) (lf 1679505) (lf 1679505)) (lf 7449468967) (lf 8560226109437932765320) (lf 139104127639725)) (node (node (lf 118208171532435) (lf 15033491552) (lf 118208171532435) (lf 118208171532435)) (lf 3825639449) (lf 132506252353737) (lf 9445818463007429755056)) (node (node (lf 1318945) (lf 125356405981236) (lf 1318945) (lf 1318945)) (lf 106115557187741) (lf 1135030266031145164) (lf 9482770506747171700928)) (node (node (lf 1035923583015338118) (lf 15436824678) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 9445602263833815416992) (lf 13208364209366475784230) (lf 3391797))) (node (node (node (lf 270353) (lf 3416479) (lf 270353) (lf 270353)) (lf 62126769446957) (lf 5167996997) (lf 62129856929871)) (node (node (lf 101715631349897) (lf 14228267092) (lf 101715631349897) (lf 101715631349897)) (lf 66524816023577) (lf 1761367) (lf 25233924152)) (node (node (lf 8264866511433774596240) (lf 131953878499386) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 9298023808194401632412) (lf 122610245099727) (lf 3547567)) (node (node (lf 8560118009301034123428) (lf 136354743648356) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 55530505183301) (lf 136904835899593) (lf 3350935)))) (node (node (node (node (lf 1089541) (lf 3424597) (lf 1089541) (lf 1089541)) (lf 837765199746654370) (lf 56629748359235) (lf 130307900137643)) (node (node (lf 46732801122323) (lf 1785861) (lf 46732801122323) (lf 46732801122323)) (lf 3959857203) (lf 7449731147) (lf 9372026984762366017742)) (node (node (lf 4093878293) (lf 126454038577176) (lf 4093878293) (lf 4093878293)) (lf 94905178124558541550665770) (lf 6510256153) (lf 17249067231)) (node (node (lf 88255274378863047984037892) (lf 125357748158536) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9371810785588751483038) (lf 1153045214564843680) (lf 3277079))) (node (node (node (lf 1368199) (lf 3359083) (lf 1368199) (lf 1368199)) (lf 12685025453) (lf 8486466157489704943750) (lf 68727060930637)) (node (node (lf 7822230220957683957892) (lf 1187975) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103366442524820) (lf 62128917192783) (lf 141303419347177)) (node (node (lf 4228112407) (lf 128654135607336) (lf 4228112407) (lf 4228112407)) (lf 68723570860085) (lf 14698586317) (lf 141304358772929)) (node (node (lf 56627600613411) (lf 17047388244) (lf 56627600613411) (lf 56627600613411)) (lf 141300197744801) (lf 128108474179749) (lf 3457321))) (node (node (node (lf 918828892453732484) (lf 3539315) (lf 918828892453732484) (lf 918828892453732484)) (lf 12819243183) (lf 1486230763086635074) (lf 139104396091597)) (node (node (lf 963857191810515078) (lf 16107233392) (lf 963857191810515078) (lf 963857191810515078)) (lf 8120705081) (lf 8855446076609772716176) (lf 811091)) (node (node (lf 53330676293661) (lf 136351522422836) (lf 53330676293661) (lf 53330676293661)) (lf 139100906021045) (lf 1135026967093543068) (lf 3162371)) (node (node (lf 10920724719606218145828) (lf 16913219708) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 5570601027) (lf 132506789404901) (lf 3522869))) (node (node (node (lf 1319057) (lf 3539325) (lf 1319057) (lf 1319057)) (lf 91882494649641645491191824) (lf 7315497029) (lf 61030076833839)) (node (node (lf 828750302635278472) (lf 15033573472) (lf 828750302635278472) (lf 828750302635278472)) (lf 136902151184565) (lf 14967038151) (lf 141303956185273)) (node (node (lf 3422855203) (lf 109964048269376) (lf 3422855203) (lf 3422855203)) (lf 35738356244511) (lf 140202699612319) (lf 3227913)) (node (node (lf 8560118009301034107016) (lf 131956831289446) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 112713432342723) (lf 136905372803241) (lf 3547567)))) (node (node (node (node (lf 565253) (lf 3514795) (lf 565253) (lf 565253)) (lf 1417261) (lf 56630687948871) (lf 1071986469458493610)) (node (node (lf 83418980732527781374738436) (lf 15301910628) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 417827) (lf 14027448519) (lf 9372022478413690945710)) (node (node (lf 12684861595) (lf 138548666662936) (lf 12684861595) (lf 12684861595)) (lf 105015911211163) (lf 8120967241) (lf 17114718431)) (node (node (lf 99517413499043) (lf 136352864600136) (lf 99517413499043) (lf 99517413499043)) (lf 35738356260913) (lf 6778806307) (lf 3244315))) (node (node (node (lf 79791760533807327459983364) (lf 3285391) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 15906349229) (lf 128107132035271) (lf 132507057873125)) (node (node (lf 2080579607) (lf 12482723847) (lf 2080579607) (lf 2080579607)) (lf 3825623079) (lf 114912858317001) (lf 141303419314353)) (node (node (lf 14966595743) (lf 17047027752) (lf 14966595743) (lf 14966595743)) (lf 68723839311925) (lf 16980336797) (lf 141304224686305)) (node (node (lf 6912532515) (lf 126458199326806) (lf 6912532515) (lf 6912532515)) (lf 141300197728417) (lf 127558718357668) (lf 3260715))) (node (node (node (lf 1302663) (lf 3424633) (lf 1302663) (lf 1302663)) (lf 16040452267) (lf 129206375243971) (lf 9298240007368016167116)) (node (node (lf 88520954929301) (lf 16912539772) (lf 88520954929301) (lf 88520954929301)) (lf 35737953542185) (lf 5839151171) (lf 2089209)) (node (node (lf 106113677910169) (lf 109963645616186) (lf 106113677910169) (lf 106113677910169)) (lf 106115557138589) (lf 123710025195727) (lf 3227907)) (node (node (lf 128104447402149) (lf 128657893703776) (lf 128104447402149) (lf 128104447402149)) (lf 13356277955) (lf 136905372803303) (lf 3473719))) (node (node (node (lf 1812111379) (lf 1089553) (lf 1812111379) (lf 1812111379)) (lf 106114751783081) (lf 15906480331) (lf 132507192090831)) (node (node (lf 1270031589472165906) (lf 16912449553) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 106115288604825) (lf 6510272597) (lf 8255266875)) (node (node (lf 11476967587) (lf 123158187999296) (lf 11476967587) (lf 11476967587)) (lf 4228341791) (lf 9371954918370892693662) (lf 3260685)) (node (node (lf 10994520702001000833058) (lf 131957099724906) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125907840311491) (lf 9150666052579048063144) (lf 3227973))))))
set_option maxRecDepth 524288 in
private def p2449879 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d4447e850911e12d762998a1296b70a5c1564b598fbe0b025abc6fb0c5a1c125aac2710d512d4e2cc805a96a31b7c481481790c2205a412c86110492d3e14a8afd05962d2a5a6cb2f0e0923c647886e712052d2e43887dd05851f8e3fb87e2969300440468b1a8eb316643188758968b21bc5a24b4786e60e925a2c86d0e092d0e426884a963b189c58e4b418bd61b3a530c2c314c20b023c4c78900b12cfe37d86290e092cf6008810b16352cee41b860c967314bc28188ee80b718c42d5404d809a016c36f88fc966f1bf459ac3370e11289e17186ee80b7289c478805b00991ede293871f0c35160637e87b680bb06ec162405b91ea158428488f6809b289c026805d00b615fc297858096671bbc318885e966316645864b2f94fa21aa596c8791089289e51389029657217c3774b298e122c9e5598870964b19b42d085c696430a541564aff882a2c8253cc09114f12b4605482ba953b0c24057830e94f30f9c27648ed832229da440cad10fb10136440804d11ee23b447748f98c4a16aa476c5150dc623f2473c09b056122de0dd85c891032bfc026482f83761b742e48a9d10a11f7643087dc8ab72184417404f83220ab45478a78809b23bc4788b2511de01d42ad8077009a03dc472850511e101362ad88f111de01ec03b807500ba22dc026888111ce141447280f1016e004402786e1086e114c47c404f91de23c403d807500ba22dc0278881164e104428088ed0bca10dc2264b278bde23e628088ec91cf0bf4473476d882a11322adc8ef11e22c94477855b164e23c43b688e78a0a23923b6c8e9017623bc47884d900f601dc03a805b116e013c44080d7052a004404480f905920c1447388f90fc21db440d84f50a02105447684530bde104422648f9858a06ec37088f8964f01dc03a805b116e2c9c59488fd01aa0bf407c4b298a0623c2593c05b116e022406b4b258a0623f2591c2710d492c8633585c6963f29942d64b1d8b3616b258dc46b0a591fd639487128edf1dbc3fa4b19853a0b0a512ca2510492c5e25d86a2962b106c2e543ef87de16aa589c4df0ead2c460608b0f86ea0b0a586c1bb0b9518be2cd862f07e616aa585c6fb0c5a1c1a584c59b160f189c2d5475b90d21d6a3c3c78700b12c1614a82c296070cb41d14b0185c60a5c19682ac944f15c447a47798ef2012a42fca2710bd1d661f885aa8eaf1d643ab4aff8aba23d257ec33f0e112bee04d82ae95f316ac513882486db0f8423d841086d70db4028836a95ef1c4c2a68ab4952b0d9454a4af58a8e2a94389854915292bce24580570a92199a578c48708152bbe243841095db2b9c575c65d14952ba6573865914952b9e389836314952b9609d814707952b8e34484c50d992b8617f816b01ed2b7e1b082b695bb218c3774adb815e03ca56cc6cf04b21b12447c503111d2b5e0e181f28ecf1f3c3b38ad590ba1bba569c23b00ad2b4643c8820959f08ec15c47ed8f1620fc3f64acd8b422b2e20d85c6959313ac15d4ac785e62aba54cc2f315311e3e1a582b48ecb01643b2878e9143042c296489d91422b0444e4ac58ca6015a3dcc76f0f712b0e55e87089583007c00e8a86957f101c2dd4ab58cae2ad255eca250fa12aee2cc85c6957316642e547eb84c201aa1a4c7eb06912a4e54986ee956f21bc3e7482390de208a55ac65900ad1e6640f87988fe31f6443c87f08ed31da442f479b90ce1e6a559c76910be1bba3cec8690f392ac63188a76955f0a2c1e64aad8d12131c3654aab90c620c42e44aa98812015a3dbc3330e111dae3b587b6954f15bc232852c954b197402b4aa390ba2a86437886c8f671d9c43687088ee31f643b887b294630e1c5184a9f9046172454ec76710591ece3d981d8953706a415a4a9985160f3a54bc4670a591f5e3b787d6952b0d8c02b4a9390ba21bc3e782b0952316bc547c8270fa52a3653e885a9517217c4308848951310642e34a878b3216ba3f2c7710fc92a163238712950715a42cb480790b2201a540c7370ace165a531ca630f9d1efe3d0883f0f7d29fe14b8337055929f643c882a94f7121c02b4a7987e216ba53bc5990b5929d61ae805694e7090c0ff48099012219c3fe4a718b7e16f4244865500ad29be10a862294db166c313860c94d7166c316860a906f21ac43c883694d311fc119805694cf1b9c5094a659046298e437885c94c303140618a5c94bf0b042e487df8fbe20c6426883094bb06fc0e08a2b9456000252dc31f0a5929660c285c094af04ac1914a55870a0c8a529c8630b56209e3b5882694a303041614a4f83760b02526c48b0c35292e29e853f00ad29262bb857500d5291e3b387cf055d28e60008193147129161c6832894871874311823f08fe015a520c261030528fe34a869300d51e1e3c3877b80961d763ae877a947b19b42e447578eae000251dc4670c4128e6025875710ce1de251bc2c1146b216c519c8790fb1193e11983208c9b193c326805694630d2c1914a2f8c620cfc3834a2d8846118c1f24a2b80b21d6c434878694531e1c02c4a278e0a28963b4887094470f8430d4a21815e13b250eca1b143a0b6c16b81a9124d287e50f89bb0a3e264250fc5090a1a265250ec2c9056a286e16882d7128528664de850913b5284e5098a17942a269428489a8942b145428189ba942726cc4e284ff13c5) (ReplayFast.packedGroup 6 0x226c42c484d9156215a41fc8b310a9207e4528852903b2234428481b910e213a406c88310991fee451883e8fdf227c40f406d910a2072035c8891035012644c880c806721fc3fd4021804200ca014c87d0051005e00b87ee804b0094577404780420122022c021008901060108046803301b400c402b80da010200cc02b003101060158040801b0034035400b801601aa004c00900d5005646b801490df232400a4869918e0052433c8c30029218646f801490b3233c00a485791b6005242ac8e30029214e46a801490a3231400a484f917a0052426c8b9002920fe4698014903f234400a481d9176005240dc8c10029203646680148ff722d400a406180c2005202fc05f002900e601c8014806f00dc00a403380660052014c02900291fbe43d801480c7018c00a4035806a0052025c7ef009500063f780008f631fbc3d84059903a01623fcc81d10191dfe41f877e8ec720fc3b14761907e1d823e4c83f0f911d7e42c875e8f5b21643d6479590b21e523bbc8590eed1eae43487aa8f77219c3dd47a390c21e8a3fbc86f10a11f9e43787e68f1b21e43c6417b90f205ea3f4c7f70fd11e0e40f87828233207c08c47a7903e206a1eec84d07b91b7642b86dc8f47214c36e478d909e1b723c5c8550db90f763fc83dc8f071fec1ee417b8f4e05ea08cc7a3023101663c680588eff1e2c02c404b8f06012a3bec77d00951d8e3bf804a80031d8c00047618ec200023afc75f000129760178a5c897b1d0457444218b322db213bc66d159909d61828ba6818f0c145cd402d805a031a0adc07104ed027e038827480df01bc0ad401b8036027a139c07104e5065600e8194832f00740cb43f58062108200fc01f07e900fe03984bc8033006401f404180320102535c6fb14d52bbe1178ba095371cf45d54a7385ee1e3a26bc2f3153513560138af089a7009c5774437807210da219c039086510d601c8434886300e4218440f804e103a024c033009101ee03d84d689a301ec268429380f61352147c07b09a502ce01180b2816b008c05a40b7804602da03cc079051d0a3603c828c82db01e4149407780ee05b2022c0330089011e019804684430884539416f80ee05ba068c03501a1035601a80d481a700d406941cd806e07320e4c0370391035e01a80d68817009c20540b9804602e2148c079052105c603b8170839700dc0e541cf806e073a208c02708211036013840c8827009c20941b3804a06ca0d7c025035d06c601281b0835b00940d64b8b80ee2e2a5d1c023174523f623d88fc86db009c1b64bc98c9216f25e3c15905c20e8a5e2c12b0ab201541b84bc38dd2284a5e0c4650c412efe25f844c977b1d1c2fb86f88e631cc41c389b69777141c4c74bb988ca186a5d9c6c709461b3a5d2cbb3131d2e5623284b0907b213441e4b91808603e2524c1a703ed1f4643087d0947f069c2de483990de20e2477c20504cd21b6436885c9097190c32280568fb3193438947858f0a01623e7c23304311cc64db8b9f13661cc44c78bbb174a2e7c4d987311772251c16886ef10ba218c42d886f109a21e43e7884b0fb22ef44d486e7134a2e54134827f050a2e4414a88ef112229243528a3f16e226d251fc625118e23bc44886310c5226ac4d78bbf02c601ac51f856b0e4d2efe1e4832b069e0ab402b8185090e17025cac295118e23bc44883c7079a0cac0b582ad121a011c0c280c1172a07b25decb9f13661cc428f898e97732e7c4d98ba50e62263c1a583c90a3e26a40b58bb884a3094412782c097770bfc5dcc52512192ede04c8347055d2ed61a38708974b2e944db4781809620743c04bb38a1a26925d2cb9f13661cc44c7873717492ec637d8baf8c521c1a5d6c98f174b147c4d444858d8e12143664b7d96fa1a8a5c6c3db0b8d20060b483ca8eb71d6c00047c5903a2002398c731060226cc17f890d0a222e323aec27300961d743e24b8980960fd43be87ff90b21ffa5c1c32b06411cc65c68b83121a2e943988ba697071cc45c684ef174e2e0a524c8c711de19ac52487269707010c4488a1317062e225d5c3510e252ea60b58a12974f17ec37c4ba58a2226ca5c1c16b01f22e0c1e44ba38116047405b4ba182fe06ca5cfc6df136d2e760c083209737010c07b4a499492269a398c731136d21b6437886d0e0d2e0e0448b82973308bc1904731971a13bc3988b978e6e284a5cac1b505891fb60df85a50b910e06338867300b21fb41c04b93842a0c825c8c28b13612e3e1fd85ba971b26dc37389a4971704e408d816e971326cc4d28a130a2224340218ae0970f2694288890c970b18c45bf4b2d8d4620ae596882a97070d2c1a780b697031d2c26786cc95370d2c54d4b7f8d4a2df63838aa1108d2dee20285ba958b0ca4190811f1485198632a8ac48cbf197c02a866096f31bec536439580b21e143e14393872a01941c94b7784be08625baca6305592dce2a6854b00ad2dc62a3854900ad2dbe25d866d0c521a8a5b6c6ef151a172a5b5c96d066626125b4c2d316cf0a745b2c3750581214642886dc96c706742de4a5f8376297a5acc1bb16b2171a3f5c0370fd50a06140868b0d992d86466806a9673064459c88ec96bf236c0354b518dbe1b9c4e249f58b32166c4fa478590ce1e1259cca8f055923f61f0846a91e32d4447e88f111ea2d7c59c88f696bf)) (q (ReplayFast.packedGroup 6 0x1b844fe86e313920b2419b8b39127e0c04182898d12420dd451780c116952a2e3518a8b0ddd2a7e336859b05fa0c144ad893f163a06ec54f4c9f86460c9c12e87ce993b06a42de4c9b9046211a64cc6d90559325e237801e98f731ec2d548f78352192c32482b50572049c02b484f91ee002c004884e9473063451c459f868a18f438342998b3e0a643fb4c9588761a8a649c2f50f1d03460a080d099230b0c12682c4955313b40958aa894eb2eac53a4c8f80861142646ca0513fa28f62d08a3c9917002c00680349913146c4cf4b5b85ce2d6a292c525131d23d61b188998a6623d444c8b70990f0a241e54c8585121b2a111c17504460802641c6310d45320628189c28fd31fa443b4afb8dde2752170c2e115f531fe21e83df08192c760c88b1c98e315246384c7d8a0624aa63dc8270f1501ce0c881d880e301cc0384aa58a32269a32dc65b154931e61f88b0898ef140c4c74c758a1a264a638cc710fb11dce3c280198ee60062639c5a10fed30ae28189b0866b0a5c19a8c2a98e30d8c5b84c6f82c60f2a636c50312f131ae1968bf898d32f6c3774c6795421602632c33918c7317c3bc8c618c6e1c1262fc33b0e110ce619c83a58c721c1a115c22b0e0d0bae1758159074931760dd8bd4836f16940db85c89883310430e4c5b87c211ec2064c598bb62afa62bc51313cd30d64d18c3513cd315637489fc98a7141c4d14c518a2a26da23bc4b908ee1a8a627c407189b147c4d14c4b80fa00b2624c59913f9311e29c89d8988b148c4f34c438b7a17042f7840a957b2af415746a7880e13b2136c26d0c721a92038c0710d4d201640283f497e70cb45f94c4190ce16f25e3c32d178d30fe28489c6987b047404580b2946b06ec3778a3517a930ee32385c0987307e430e401b8036256a0c7c63d031d28de0dd8a370ddd30de23c84d091d323a4004800d0016206a607c5091391301609280f897df269c28a89d4803724fc1668c19127e279c6028bef00361e463eb8877166d148609a808301fd006e18888c3181e0a5c19b82af110a27cc59b887110d61f743f283190a4201fc00d87910f360b0c09a80fe97df30644db893f13ce0a5c602833717de283c59b88710fa21f741578885012227cc61b89210a4302444db84ed080e148261bc93f09da101c0238375131a0c0c37080f513fa02ec02e4247848e076a61ac6e30a0e27225f7c9b7052e0cdc5ad89f3166e21c43e882af0122147c5f784ec8ecf1d9c1574c33801601b2618c00b1099303e14b8337176a21c443587d10fca303a617c2890d9d30b623084d0983330644f34c2b813a0aca614c09701fd309e418878a984b0b9c377885d18472a8459b4aeb95d61c4a610c59f0b3a1d6a602cc0513cd307e3da81d6980b30646024c1d950a191c2f785bd0476292a60dc4d91391306628a8a0f09fe093e37189c88493092412781d68f7f03fc3df8200982f166c4e04c15841618720a9c32d02a60e8a609c4d90f45304609f83ca806f00340048036981f0abc0898318981b00f40ed4c0b8a46247a238c60d08e21842604c64b0b812d6e0c8876716b5301e0c885b0980b27645088c038a7226da5f2c53d0a7e2f92600c515134d139e15886d709ce16ba26dc4db09ba1d5a5ffc19114f3208c55b85af14f20ac25fec51f13252fee2df85bb047a06b25fcc27107412fde13886a697eb191c38985bb090e04ac2a84bbb977626a42808994977713fc5dd4bf384e20b7c1d04bf186061be25f7c40713452fb620083e497d7166c3fb479380361d843c94be986ea26325f3c54d0a962f963268a950e252d8647a8b6097c709c44304be18002200a346c5990b36273c34689d097bf1d7c4054bdd93821a344df4bdb97b60bb4171892297b7249c173894297b31bbc5ebc2db05a2248a43dc32d10f52f5614e82c097a7081c30f4bd1894212ac2294bcf86ea0ccc1d04bcd842a2b125e5c9310a1224b25d5c0b106be0ada482c2dd05b624125d0c9310a3e24a25b6c13f02dd2cc612f826303052bd610a884b0c392bc6425861a894f01a4253862310d2085a577c6fd0df625b2574c14901a9238e37d89d091ab235446fca050c5a27ca46dca05141627f446bc66d0c15235650288d113e5234e4fa862d0b5523462cd85aa917722ec4ff862d13d9148629089a2919f27cc49f8b3113f92336257869d119301942bf48c780c6017c2bf48c58d621adc30d48c38dfa25d2460c8c11186147c292891291872654291890a9183278c48e8521133d226e452889a80eb052406b404780ea011a45ec2d305aa241245dc6290c6227aa45cc9db0a46245245ac0c11221229645289bb0a22244a441c12909d901360268537110522be37e8964915701e411c88a7845a1872452c5090a46243a451c84f0a12215a43fc00f10fd227e37e8b370e0a18c44a7489b93c62714285891c912b25344a4850912ad224619b86fd0c62221455e8706911b16640dd888b8fee172c444c4f30589221e30d88690cd1219e0bf8866910b064453f48838a4e14ec434805690ff02a443ec2b9056e08ec0d7487b852e0b7c0c882ac90f30dd416983a090df119c1f248698c3608cc3114867845e06b2430c29d06ea0b4c0dd82c10fe31fc41d0418f831e29da42cc74315e90056453801490af22544374855912221a2429c88b10cd21464578860909f) (ReplayFast.packedGroup 6 0x3d409d81708b9f18c400a44f58f1a21aa24dc13f02e1116631e83410e190e9e325864900ad0de60dd85a3058a030c3af4369815e0ada1b2c5f508a9076620e841f145506261b3836900ad0266389836706d229ea015c6e113fa1b8c4e486f50de60b2448188b3052a0d941f3802b01322484182893f0376311c4db84d903b227cc27a89a3080a062450285a103b6196c3288a0b191a20b43fb89d915d61bfc1ad897483b71c4c2de812b15a5062660e8647150a2fd42de823b16e1028641685ca813300ac37189c9188e32a2049c7e30db900ae1b286e313921bd401589f3012618942de80991242116449082a7120622cc18381a70a0a26dc20480570a76276204cc02b13e61bd404986250b7a06145088295054e1b844fe82c9060a0c0c49f8867131a06ec19f82ad0f9a28cc160837306ea25d4194832104762a7a049c02b13e6284414a86e113fa1b8c4e486f50592240c48088e1116622c40498a0b01321ed43ed87f3105a211c24d8305060624fc4c681bb067e09c416282c1191a21840eb86a503b60e9c05d80c3018a0dcc1bc8975030a062433586710076053c56285bd17922f3451480f104661d6c02b83d1014220fa24dc02b13e60d9437189c912420f7424d4099805627cc50883650dc6272404c8921092e263422cc4590937268c2038ca881332a8450883030131024e01589f314220a9c37089fd0dc6272437a80931346106c22c898d07ba0c1449f81bb0936125c41644f58a0226da24dc5cd0b9619ac2d08a050c7e310224bc33f15421c3222cc6e313920c0c1eec50f1241024e01589f306ca1b8c4e48407136e024c4c6830302b3141449040938dc627241b2802b13e6101c4db84d914220a5437089fd0dea1bcc164833f0a0a2484182893f037605640c28093055905662de863f140a1bec2d080dd8f4621c438340938fa61f343e88831146621c416284f109fe1c2c4f386d10df6133c2e78a050cd618fc362402b94220d941f382950dc227f437189c9059216640ec8301060a2634490833f02b2024c15787d3104e16ac50883dd05921b8437189c906ca0f9c0ec8301131a0c1449080c1052a0cfc4fe815901260abc3e68a3319222adc3f9819303a22404458863b0ee600ac28789a280570b2437086e313920d941f381d903a210e401580dc87bb18c45a5415587be10da06ec2c90dc21b8c4e4836507ce0764180898d060a24840608295067e0abc3e68a3305860dec64887d110e21f543cc86f50de6240447088b102aa0f7431286310c76282c3bd80dd091a28a21eec2c90dc21b8c4e4836507ce0764180809999562632049c193031a030419f8599052a240447088b10132024c22c88750fc220cc3868c91058618ec1bd877d0ef61d7c51484df083a171c24b849b07ba206427a44598182166448088e111621164386877590e220942d544958a5e276222cc7a70b3218b431d804b0efa203c3af84df083a13d43c1849508b10566508898d067e27f42cc83e7052a0b2454882ac81bb272416480dd02b214144f389b7099e0fe4367843703ce114a0aac09902aa03723b9c33f0eea1ddc3bd87c702aa027c1d341d993fa16642d482951202238449f81bb03222a1c410882914fa28cc3dc88cf0b920b140ec841b083e094406280c10ee50d9614a82a70dc227f437a86f305920d945088cb7060a0c0c49f898d037632c419f82ad0fa61f343b5883114660b041b9837512ea2fa44f985991672189431881d70b92282c134866b0d8d2fa62df8bfb0342219c1908329153f047c1b84365852a1b844fe86e313921bd437982c9195a24fc0dd8cb1153e25d461e862506ca2fa44f98b3911da0cb4410898d14660c0c16280c112412fa648188b315d627621b2c62503760a5448188b306560ab459c87cd13e628cc32d82c106ca2fa261ec93f196227f40dd82950e2616ec19582ad0fa61dac41881d9196a233a54fc6e313921bcc48188b3153e1c4c1ac8b7116e62bde4f384ff136d2a7e656893f052a1b844fe82c9120622cc3128a9f06560d6c59c865b13e52a7e65686f5054e1b844fe86e313921bcc1648903116632cc65e89b713e6220c57b8c3d0fb2282c54f8a04995b1b8c4e486f305920c041828cad131932ce31282a713fa240c459893f037632c465e89f311da20844148a7d0f72233c28081d9082a32ca65ec5bf0cb6219c0908326996306140c88cbc995b0a541538903116624840608cad198225d466187db05860dcc6588ca89987248465682a7120622cc55b82af06561c4c6548c3d89da2dcc61e8233064d330614a8375065a32fe1618a47948e1f6a65ec5bf13e532de4908cad0dc627240608295054e1b844fe82c9142232dc3e68505146626dc16282c309da220c0dd8373187a24fc1808cb9197726341ba897499730c8c194823106e132de14a86f505920ac41578185067e16fc4c689f30602064449f4cb5882a106c659c03b08a2268a658c4ed187a2dcc653c32304620ca25a5c2950dc227f42cc82c9120223845a58ca5127e0c04182898d12420cfc65385ab07ce32b4657c2af0fa221c46554cad8122026c27689b699570cfc3864ca98a0a26da653c82710e61c32652c2950b3223b459c81bb10420cfc53e8a330b920b14160813707012d2e37089fd1696256c17b82fb1947263449f8ca186662f8a5a5c29d0dfa))) (q (q (ReplayFast.packedGroup 6 0x140c4e44d7f85ae1bba6beca7d14662c3436c82c49af706ec4ee4c3385ae205253ac59709060a3a40acd530ddd0d564788354902323c41b482b914ea1ee611d812b06dd0d2611f823d057906f605582f5056d02564088813102a1e143bd81bd012a1d7a124c8f10c9a1872113c8f1001a30ca0ebc1211a65045e16681bb0b3206442d78821105229f451987b90fae33cc2e582c1058a09240eb82ad0562126409b8227073e045c3c283489af323c42a0854500ad35de36887829aeb188430d825f042d35ce478800b001200340354d718e42186a6b7c2d714c135b612e82169ad723c439e8be49ad323c420385bb0b7e220c245823d00ad2ef61808bbc9acf23c4230853500ad34ce0a08d329acb048c03b4d638c52254a6b0c20d0c3933462fc8cd09abf010c66a4d5d89ca16ba6adc1bb037e06526acc34104de0e826abc85d15420d0c3864d5582d6165a6a9cc6710b935462fc86ce9a9f010c2264d4d85120f3a5b8c8f10d8e0a245b84cf5828e023a0f3ccf511e2079c0224c37893a30da6a5c0c900bd352634a895a838b07140f944ab89561faa520c8f108ce1184082810b00ae29040304d4791e217d426788b306060c04022836508a60f7c2694d45853a25026a1c47d08d535061658b0e9a7f13d43824d3d92d206444924d3b828e0e4269cc52d0242043269bc0510ab134d64b7863112d134ce046810c991723c40048c8a9a6316642d54d2f9a5a14b409084830ab134b624e8479052534ae1b6852d0242121c2ac4c27984e2c92523ca4714a134a6478800b001a00244284d27886e3496228845309021042687c04303ed334602181f49473098c01b48d38a2e243a01bc8f1006d1a6630388d28d2f23c408e80568aa71a5c03486988a9f153c0298552803b007451c41d98062076222dc45b19a11e661738798999b166c6664b3985be2ce262fc6fd18bd0ce637e8338894f12bc2534c978dfa343a639c3d5192d00ae36f802a82ff05fc63940d1811a0342691c451093e1152690c8f10016002400687fa9a3f23c40058009001a214a68ec0a5011d1fae47887ea806f002c01b45c3830a0f9c2e148058ce2201268dc33f16430b2c5904d1990ce0c82596c4bb0cda2cb413b4d17801e02ca68ac6fd066e21e2689c3330ee5344605782f90571343e19b87069a1b06a4685c2f30569342614a80071069341e3a38bf09a0b05fc0d74d03842a187256ec82715b934061ba8b1899ff0be40578b90994b18c46524cfd8dce33ee36f889a99f30a5416247c58f8a1f2a67bc8230b551dc63b882c499eb0d940aa845299e716642e44cf18c5a166c58585ad0656061415a4cef85da1bba676c6350ef133ae19f8295055d33a61a1870899cf18e413786a499cb068c15d4ce38dfa0ccc3834ce182160c9a66fc62d0b592be63188af899bb21c42ad85c699b72c0c1d14cd996de211c66bcaa1167d07265ce81c899ab03e407b808901ad334e229815508a9334632483ff0c3612b41f24ccf86ae0c82666c6270c15222636d8888999708543104cc585720ad40938cc499930ad41aac35306aa015a663c2b9056a16f42df81270912331611f80569483184c11e8a411589330e10986950c393306109832104ca187265ec323065204ac1188056996f0bec17e8044996b122c0958056996715245b88ab506b21c4a1f7c63b07dd32c63778a651611239605480b1021d2036472800b001a00244064cad852a0b2c1604099937e31744b140038006026253ac00314e9062600181889917000c645465b8006196a1d3c003074d1f6600187d897cf000c5f348f7800623da0edc00303b52aa60018aa895d7000c5754be580062f92573c00315cd00de001803695eb000c57a4bcd80062f32030c00300c1231e00188c695e3000c578404d8006013202fc00300bd00d6001803480c7000c0314039800600e25b9c00316e51986001866096e3000c5b84ac580062b12425c00310952bce0018af2956b000c55a4aed80062bb242cc00310b12a560018a94897b000c25e4a4b8006292a534c00314d129c60018a7080af000c02b4a438006290a326c0030c9932a60958121064932961668ca4992311ec2344c8d846e0a42639c22f042d31c614281ec98cb08bc15d4c47847a0ad2620c12502dd30f6168829516eb2dd43774c1d856e0aec17d81ae97eb000c5fa4a3987e60fb451c4249837209242e44bf58e8631c23c8c79114fd1a4634887b48927124c01f4b39865a0a5c59c4be987920f1435f874c9793131c3624b4b895e186a58fc271067e2dfa581caa10fe52b4e37e870695571bec384424d849a09141d044dd854213743fb4a9f86ae0aea548c6fb18e50cf619e82ad044a0e82542c509109929ee1328398948b084c52247b3867e1ecc3ed4a2b85960dd4581413b8276035a481c6310e1922ce3a385f50df121e655e87068fab189438243a98c761c121d2c3450749000e00188b2804f0ae41d482ba80470f5422b40078fc60b12002c6e71145000e00380050006008c37388568047001c00280030dbe21340138023000e001400185030fa9218637e8c6490671bbc3c6885a905f06ec16d8aab0ddd20661a583208fc319b42d0882e82a70ddc0a947d589da21523dac2130c391e9e451884c8f3306443c1cb1f0ddd05160a5814506491dde03384308ee709c443c46f381f2) (ReplayFast.packedGroup 6 0x26ee28989ba9d4f140c6db4ea5837628f2751ca1b05962622750c515141d29f65028a0b1d0a27244fe89a3104229f413b4e9f8a063a7628c89909d3739247424e998a2a259a74bc7410d953a564e48503141d3a4e4ba86ff14092c264f98a051612282a73bca0f1cee256a722c08b1c893a4657789730dfe280a747c29d1d1b13643f04b0793e2280c5838a089d1728946714c57936e315c4d14e89936a14544f24e87936a140c4e34e8591aa2842741c97312b2262c43d893c9d03110c24084129cff140c4d74e7d80a601541b7440f887a0f7c2074e6d8b6e39b273dc981067e253a73cc50d138d39de4f98a05141639d61688cb09ce7148c4904e718c52325a737c50d1391399e45d8e6713e139b61308e6b841e060a734c38d071e002a733ca030c4e2822732c9c50a0a2472731cda10ddd38865088e211cb139866f88a0e9cbf24fc50889fd140a282c46a81bb104229f451e4e5d9c22284272dc92d19de25ea72cc93f19de263272bc14709fa284a72ac26504ba1872729c93f141e256c173893f13fa28dc5074e518ac215c45094e4f9c9a24fc50889f313fa25d4502898d141609c43368333170939364618a109c971d2c3654df19be226da724c82710c61bbc5074e47803625d2722c11d0219390e2f88e418036257c4b1850712cd38fe4a4894d0a0e251271ec01b12e538ee50f899f138a141c4f14b15939227f458a89a29c7327c45048b09140538de4a8894912a609dc4a24e35839a060a091c0f501ee048c05b4e338b421722718c4d9137614544e24e2f941a2824501893d13f638b63368e2b8b4220ba6bdcd7b126138a600d895f12c6143c4834e2792c613644b04c0b981627926bec9a3127e281450889f3139227f4490841b0d3206ec06082d91afa2082712c9a31392141c4f34e2385ea0da2710ca6511a9387e5078e1d9bea26da70dc9c70a12279270cca11141e24fc4f988df0f32256a70bc06900ce0aec05a8c930731385647f8c9a9b370bec6cd4c9b9c2a268247fca0b13ce268c50289fd11aa326c5b7411793e2237447f89fb127a256414a8116994b2404470893f13e627f4652895a87bb0f744e44e15938e141c4f24e139342271c287891e87bb0f744d149f593ea27ac2d089e895ef2bdc4e44e118df62812707c2850c0938364e389b50a0a247a4ffc9ff127227b450389551c17166c3cc4e09943227ba607c9e7181e283a469c2b505760be405a48299052234c486850b1351234e27f8505122520a64dd88d313490bae175876f1051381e4a489570a1a2512702c2e31c070a5451b4dff9bfe255a700ca091316280c4f882e3196137fe4aa8953129e286c6584dfd820a049c1934a4d88c229326fdc05708c22bc20a0c141011a035a6fcc74b1aa937de6798a8d951a1bba6fac51513cd37ce2f58abe9be3145428189e70aba27226f7c37d06fe28a26f6c1a905e60af242cc54910b137ae0dc86770b9137a63a5816b05ea37a41e78a9905060a246f585971bba13340238057025203e26f5c5690aca370a6f4c2f502d61d2c6d2835d099a165c47885690aca370c14183cd1b821b2a6e1c00b1b85309e2d08c269bcf0d9c32c87129bcb1b2c3628253045a17b4146444f87ee113c6f1c47907c9378602b8da51b5907160cd81c4945f2c9c5174ddf890e36926eec4cf0b2d376e2f68d829bb32884057848716e606246ebc1a505792fe61768bf89bab032c0474dd38bb635a26e8c337192e373e3f48318816713b444180b29b9b09fc0f64dcb88ce186a6e4c51d0a32242a6e2c33f074537066e08dc494f329e442e4dc784ae1b2a6e2c14b095e09946e1c009001a20fa6e0c4af029609940054dbf8d9a1b1411c828c9b7b1eb43be4dbb8d061cd43934db988ce35d25bfc27116fd36de00680090016215a6b2cd650b2d0a460fa81f3046a0a426dac23500f136ce0d58cc50b8136c621484fc9b5f122c39e8daf0796049432780569b5f122c11c805702420c8a6d6c0ab056d36ae16886ee9b53197c1204da78d7e1adc1204da586be0d7402b4da390e22bf26d0c2dd05ae24226cfc6ff12c9086e118821a8cc70d8415a8713047a122c3314d9d8e7a2f9a175c27105d5366e0cd82b49b331a240054d97808a11326cac2110015364e1938143021d36461a7834d00ad0d6e1ad835900ad363e15a8a9d057532ce39f8cb29b1b0b2415c8bd6996b19fc340800891e323c465a4cb791e232da65ec8f1197933164788cc4999323c46644cb391e232ca663c8f1198d2fd64788bf4800723c4001418991e2062232dc8f10cb50e9e47883a68fb323c43ec4be791e22f9a47bc8f111ed076e47881da955323c45544aeb91e22baa5f2c8f117c92b9e4788ae695eb23c457a4bcd91e22f32578c8f115e1002e478800a801323c4004400d91e200325b9c8f116e519864788660958b23c4562484b91e2212a579c8f115e52ad64788ab495db23c4576485991e2216254ac8f1152912f647884bc949723c45254a6991e229a2538c8f114e101164788044808323c4020405791e2015a521c8f114851936478864c942b146450a851d1322243c021816b05fe33526c5c8f10a7614dc02b4d898572066c01a4833852e0b8c4194d87815e204266fc59b19bd361611e82ba986323c40068c3096bf23c42ba857716bd360e47881a9193a16fc2448cc49b03)) (q (ReplayFast.packedGroup 6 0xdac0a58edb0a5e3cdc7828edb075a101c2978e3b1e6e3cec76d852f0a7213ac1d6840706d616dc243856f1d560e5c30283931bda3b6476f4f2b9342147c4f24397829617b479583969e773b6c1d684070a5e3ce63748e3a9e6f1c8c1b54edb86d6052c1d685b7090e135462185db0be617ac7288edb1e6b292c1c9839b15da2a541da825d04813b6e7998ed91db53cce3758f0b8aba3c1c2ac436b9e160daa796cb371e53255459f89529e4726cc4e28f178a02267a783c12902560aea1b5c3ad0b6e0dac29784070a7613ac7838f230bb20e4c780802708623c5c7214f238a5e14ec2038f291e0210c47914f0180ce3c02794c52f09d616dc2ee8f289e57009c7234f299c8e009c1c94f239e2e38ea783c36b0dce1b7c1d68ef7880e14bc71d4eed967e25b271bce3712a93b4e50189a1138e27ec13b8a089bdb36946f6436b875a16dc24384d5188610f422185db0be617ac1b58ed30a6614fc78b8a129da7121c1b983931dda04a42ac83b11da63bd66d282b487630ec41d985969ddb0e4c1b980271da52d7628e8503121d0dae2438c430dce2d741b543ab8e5a2bb21b5c48718861b9c509853507560daa6aac7371aa90eae7848e450a5a23f403483910e6e165c0b583b107560ad405c436b890e1b9c509853500ae3c241b98e2f06d60e4439b8597076205ac1d582bd1dda399673289b29ddb36345ec885b14660264288850312190dae748837304ba095c1c4824106560dac77682c905713bb63848ecf98ba21c274dc4af00190eb61d68e9b0a4e3b3c0a58eed07361c940264eed89a6004c253800c9d373bb41d68ef5088e3bdc2758d8b07f23c1c7918e9b00ce01940a381431dc630547964f238a5e3c8c74d4bc184162f040054f1b81f2226a783c3ad1dea3bdc1fc8d8b0a7213ac2978443088e3bb42438c7f07ce3c6c783838b07123cc42f28f2b0d26002c7944f319e621a4c0058f2e9e632e5460a8f2f80121e9a783c6df1e0d1fa63f483169e0f362c2978f2f04ca3c1a4a1c3370666250a797cc151ae2395429583911a763cb6047805e9e572e5460a8f299a5200246b98d21002a1fbc792c6fd0b322be278dc3ad1dea110c2238eed090e19f451184110a5e13ac6c58f1b1e431cd46424f1b8dbe3954783c3911a763c8245ecbdb117a2622781ca37124928d64b989fb141a28d449e4eff92d216044c04c5d8fba1da43778971127631744fc4eed8dce0eb4776814b0a4e3b3c1cd4eed875a121c63f84fd028e3a6e72a839a875b3bb42978f071e36052c78186e31e36052c7838eed0a723a4429783e71dfe0eb47814e499dde28421d6cf1b029615bc776852f1d5614e478384eb090e0f9c1cb8e9b05920eb42fc8f271e490eb61f38f071dda14e478d852f090e052c2b786e9141e27d475583971b161034301800d04ca097464283ad1b4e06140d28e48872f0e5c3a88dc784ca371a793cda5056d3c96748801b12da25a44b9862d1ddd3c6e7838f1b1e120e6a791c1471e4304f478fc0f111353bd62438c5b1dea103278dc06911fa3bd478d4f1d8e8e321278dceed0a5e01a447e8065090e31fc29d8f071e2e103460785fb0dea14b4086887f1c8d3c66711889a9e2f3c5427e88fd028e3c0278ac4fd1a6614b2783c7231e0d3c4e5af8f11801a3b860058ee09e0f3c1c785c01107c23bca783ceed1e12362c29c852f090e0f9c20684431e0e3c2c36f86e71d220e447868f0f0dca27d2787ce671dfa28642d5882710e61c1470d4b079cce2c1a786c7350d123212785cf0911fa00247794f0980ce050c47e852c9e0f3bb4373844709d614ec297806900ca0e2447e81710a5a043404680f119f53bf64f78a0d15f2281a776c36d09a600447758eed0a6614b40a587231dfa3c163718f038afe3c06034839a9dfb1c8c7304e9785123a5a776c4870826111c269836d07ce3bb477e8ef69dff28447338eee9dfb3a4445d85f50bf6179472f4efb853a31ea45dca1111763be674a89b6917715742ac8129024a3bbc5078e9b11760b242fc80f912093bde1b684d31deb0044779ceeb0a593bc64da89c70a062832777c70510e220947424eed80223bac391852c960f208c5508705160d3bae090814302193ba61aa82ba9dcf32945054ee5841a1c8430e4ee38bea179434e4ee18012228a724c9f31d6239242d74ecf84ca186a42bcecf10ad39c64b88a01141a281c73889569dbf283c75886ee9dbb36945684cd9940a28444d18a0b13fa33644f34b59859a2d62746c975140a26dc505893f12b627f44e482971d1925464aa894112a6251c4918e8f12a13b6e5ec8a0e9db3217455089751422256c7628c969daf3b5c2f98eb49daf394c00d829512813b5628f89e69da725d414e8e529da336dc28188549d9f143440e4ba59d3e2e92763cec7136d11ee23d83e10815026604c892c93c327844ee89df1d4a24c2766cda505753b2e74f89789d9326d44e3850113413b1e4d1850113913b16502862914153b0e2b08a129d8325ec4bb898304ee261a75fc297065a0c6275ec0690721231e1f3857f118e12bc25083f907fa015c37086f1190a385275dc3f91c753ae647e83e100c53ade4e489a30a1a283a47fc8ff14213ad64f389a31d67147c5074d3d9a7a2502758c2d112b53abe4b6896912e232c44b74ead85f20ada755c44309021342754c1b10481) (ReplayFast.packedGroup 6 0xd64769800d0a660fec1ef83e109423a6a0f2c0e506d610041fd85b7004e392478483df07c2121c0f285850a6a015c0f589191e461bac00880d70a6a015c2ee80471c1e3b4c00683990abe14b418f82411c2e0ebc0918eb29da7097412b82409c1f14d418e83550a5a02dc2c480f11d65368e28089c492331574296831f063a090412b86e91c1e0e620f5c53500220e341c38f43001a14b418f831d04821b940b681eb0e421b9c46984b101ae381c05b859101e20eb4731885d10c61da455088311da6368c37d89af0a3a24626d1cda30e0a2614754c629130d16162ac81050a5a3d0c75a41e586d616dc01380e51c923c241ef83e1090e079429a80570b0a3a6e296831f063a09043608ea883cb0dac243802701ca0f841ef8e491e1210040f283fb0ab204142968f2f07060034250c56f1c7507961c681e5001a128426384f98a5a04842ac436b804e039472484f906d614bc1fc8f390bf939261f086211caa288c18f852d02963a6a1b5ce8109f203941ef83e1004e3c241b585331786299c2a98a131c920e0c006856f0961392652583590a661d4c389436b804e039478484870826111c74084f907be0f841f38e6706d63d1472e8e489dfb27bc500859b1df93d161c6800d0e4212c21b5c36b1e870e342ba800c89f3039427c83f90a5e3b947a0c52f1d693cde41388631b553cd6168894e9e5f1d4479983989c43083431044f989f2009c2998e8101ca0f7c1f081e51c3d13e624384130bc2009c07283e107be3a040f285f907ce13e4695852d063e28ec7104eb396ba26da754cda70482371c35a8e7789620032710c8bb1bf23cd437548bb9c42283a27cc02701ca0f841ef8e8103ca121c209844707ce052c1b58e55144619fc006436b9cba22ea0f2c38d071e00342ba868909610396013848706d614bc27585391b1607947548f3f0e9a39dc2db84070bba2c7c71d84f90eee0e141a6828504820c7c10481cf01ca0bfc46040e5879e07b462080e51a3a0082736ceb313cd13e6013848700d239b4030810b011e13e459e4e7786d614bc0f284871d523cfc275802707ce31fc20685e71e5e303c6c58f37163e39da797c5391b163cbc58f8f4080b727cc505805b14213d0672e8e67141e37fc7778e009e7f17b42fc840c9d530dac2978ea91e7e101c79c86049e13052c7844f3f86d607942978ea90bfe3cf63748c0e982f305c4de4f2f86aa3ba4117819f064e0424085806107313aa61b581e509d6009c24383731d5216dc2eb8ee91ca7256c14a8e528eef3cbc3bb83989e6701a47558dc69d530dac29c852f03ca362c2758027090e31fc20685e11e660e0c1c2834d05123aa479b8f189d533cf41068bc11d513cf64fa8e189e6f362c1a68ee91c4608bc19385291e6b034427e4f33890e10342f0844318fe07941b585390a5e1d446e386eb1e5f0e640a3814b09f907961b5852f03ca3c6e2038ee58dce38ea1d6ca01133e27e450389c5141a2cfc597827683cb0dac2978027070e14ec1c781711b1614e4275848707ce103422386e71dca08ec11783ad13c2079478d43ad8bf20eb415b8327061e05040784ee58dce3ba47724b958aea1a4c5ca4ee5871e0e1c1c683ad13c2179c67b820d178218743498f2e950b36dc542884e99ef37fc75189f51e1e317450086fb141931767338e010dde1bec42e8cf713d5278637285fe875b17e41848f1a86d7009c24384d309aa16dc21e84430bb617cc2f583ad13c214d402b836b163f3954106861d0c42296e232869c86d714cc72e836b141e3174717436b8a660d546648f3305760ec43a7836b061d278658f89e11caa395c772846514b61882772ce550dd613f46e2c147191527865078bd910c620c462889e098bb2f6442e8aa11d8a1c1258fc4871e0e33242ac800307661d4a45eca4b06b22baa1d6c4d309aa17ac2f985db088616dc01384870dce0eb450985351dca015a1d6c48714261584299838706e60eb438c8597029e38bc2538bd717b221744328aa10ede3ca46e28985167e261a253ca01127627e4503898912ae1bec314866d163d0eb61c3835519920aec187871906d703b42cb4027890e0eb42db836b1caa22f42538c5d0be217bc621852f09d60e4c37180271c81129e0098397094e052c0064c5d917a0dac72a8f350a5e31740a5839a9e6b22f41b583ad1caa135421e85db0bd6395c1cd81471e0b13f43754e578a4e186c257869c98bb22f41b583ad1caa317420384eb1e020e6c0a3813d1cae177421884fd1c75395e02380f11181317626a843d1cae0e6a45ec36b18ba1b7c45e47e98dfa250c3f48b3698bb149c392861a917b0dac1d685b7090e1b9c1cb8f050a6a14bc29984d5088e110c2ed85f300ae39541b98f351e6e051c09e838b061203dc45e8a3518ba21c479d8b5d12c22cdc4a34f3b92e22cdc4ab4f379caa0e445e08d551ae211946db8009101a141442a4f359e6a0e446d283b105693cd609e87190b2d3c1637383ad14ce101c71d4ef385b628da1cbc01108ce3bca1b5c3ad072e0fec2008f3706d63b5e3718ec68b0f1cf4576436b9e6e0eb41cb840107f60dac76345858abe161c2c28dc700190dae79b83ad06d6052c2db84871e6a0dac2ae8f371e0a0eb41b98ed7075a0e5c200848706d615742ac85b71e0d3c1679b83ad072e0fec76dc6e91d6d3b6629a8056872f)))) (q (q (q (ReplayFast.packedGroup 6 0x338a74cc9890c52338a60dcc1b136d2fa600d8e9890ff006c43f41e997d207a41e54f31840e3cbe13d8240969711945a54f2592b60b8c4c64eb38ece256a732cc3313192e1e3738e3b080e284a5aec041061607b218dce6504972d745c3420186360c6412582009d37384c02b4dbd8cfa1c9a632c96312f60dd404c4c4992c2354c4bc4add92e224ec4fc8a07194226223dbc8fd14ca15d439345899b7a0652067c589019d0c760448034819f0ed406741eb8c36097c31040cf863a07ac56e8c65019e1edc62480651cad31260f5831d15ba319406787b7189223345dc857e98930c7406787b718913a1650d86ee989315bc6e184d31b16149c103862080b727cc624805a9817081c60580609b1b002c45147b7863a1edc0674c0b8386060a45cc94f05a20aba067c1eb063a2b746328eb3141e1d342fe8d2b080610f401383e70a7613ac6c580cf1d0a283c70d8e09112a3a6c42e8daa819f3c5427e84651e4a033c64582070c3a098c6a48061019622e46054d498332060a45ccd491171033e03280cf0d3a36326a4cc8b02de09e4103861d1a923a6c42e86ef1cc60b241e64f25834a0aec15c8ecd06560be4731885d154239245084f2181e203d417f81709ddf019434e4eb383d60c7456e8c650bfa34ac221843d07ce1b9c2758d8b1b2a384c7988e851c36365444d8e09112a3a6c42e86ef05923a8c0af8b909d37208c5508e3f166e18c4698896a9d0b069415c82f91135392638687090dfa34d271fc96f166e2552709c695040e18726cac97113de28344fc8f25140d31962f382ea95bb0c740f583e70bfe134c2758d8b0dca17fc56e85d10c3a08c46324add9422006c5078969124a34f44a08d350b620b9c56e4a87944a325a18ec1eb07ce0c745438918996b069415a4b5b9d4637fa543ce9107ce121c1da840d0dce179c4fa8f0e863b0f9c18e891894cb12a447e49e184620aea18ec9e103d7162418e802707ce2d6c0f5848709a613ac6c583b518fe103479f82890bc229946d28a87196a1ac41e58ae5027e3c1265aca651b4a040460a805f011e388c620c0cf11352a1e2438da509a6362c14483b5063a009c54386b107960f1c17a8c40950f121c2698d8b09d618741178ecc94cb006c4b88969124a34f44a0896b05ce299243ecd950c3907ae5ad831d07ce121c26984eb1b160ed42068f3f088617840f58065196a384c2958619150e385c02f808f10fa03241874e17833e38d2709ce0f00be041c2968149011d383e1058620996b1d445ca41eb8ea22e543408cb50cfe07aa5cac8a70d95040608081071b1a015a543c01b12e225a469e896b17b629963778a65150d2d6e18e867d090e134c6c5840d08863c8418e84870dca19f42698f3f06d6013418e848718fe10342218b95004e1b9c33e84d31b16305479f83b509d61c9c462861d0a56081c117823105762d6c02f808f0192226a5adc009044e35cc61888e90fde250c5ad4d8d982a017a6a2c5610ae238ea5acc2951a892ace17a80f6863b162418e4a359112172a48dc2c91565204605782c91021145e4f1891d0a2e26ca43fc95f0a3e259a18ec31d07ce246209dc0f910fe04ec07a491993e628145088e85144a2d5a406c19112b10c7618e85898a72134a18ec2eb08860ed437385f9004e0c7439a8589101a1a2c463c2830d9520362ba85771e25162639a86e70bf2111c695872708061a2c34486b511fa14ec275852d0282162438d8139079a03c4186471b801204322c4cda51c462e2c1e543b58a5e134a18ec6e506d60f9c50984eb06390dae4b98a0d127a262c16d837514690c7674889f501ca21c441287691c121a642d78a01030a363437742eb890e103208bc3751301039677f870916ae2daa013c373090e009c072811700220f847248f0905d616dc1fd84010bd217642f886df076a0c741cc8a730dc60daa287c99d1386143c48d45859c6e2cbc794436b86d6256a18ec04706e60e0c769832b063a0d541ac852d178a397437186f50b12035c07b8e130e1221c42ad836b1c6d0ed652580570a6a3362175c027022e392407283e705d614bc29c83f9076a399c36f8e5d1dde1b8c64d43b5804e039408b82eb1b1613ac2978e491e12004c2fb86df076a0e641a6858503620bdc15b458585d6362c01380e5022e392478483e107be1b7c29783b507321b8c29c853b002600444638e9a876b1bc479942eb804e045c72480e5090e0f9c20985f50bf6179436f82eb076a397a250c55f09610ed61ac86f10e250bae5258e5e822f0394013848703ca045c17585b70bb2310c6c586df163d0bae08b848701ca079401383e718fe1044206852f0a7613ac29c8d8b088e110c2fd85e5163e0dcc1c68387071e2e540b88bc11a4200244278c8b1a52347c11380150fde03c431885990b560bac4064117890e03940f28027022e16dc62184eb1dd21b7c1b985d90be214bc2f786e31c7e0dae4fe89a314162724502893f0b42106c336829516b107ae005883e822f121c07281e5004e0f9c208840d09d614e42fd85e503d61b7c08b41eb86aa1bd415b41179cce0c4472e8eef022d07962f485f508190396013848701ca0f841ef8e491e120dac2db83fb03ca292c299835915d63b4c00681eb00f616143a983b504820c7c250852c8b0b3d0c38d84b083d703940138e491e120dac2db81e51496) (ReplayFast.packedGroup 6 0x3852760c529004e3e5a511c5271446187c106805c9c7b176429383e7076a3b040f589188bb338a47d085270bb217c471e88cd0c3633627cbcca700b938f67d085ef0a5e3b1a714cfa10dbe1b8c7d085e9090e17d4209852f0a72362c27581e5002617dc2ef8529004e0f9c4648e29197a08747b58f850362006c14482411c7a0cac7cb4e299f4217a424385f5082614bc6c584eb0bee011c0f28a3b16960834117857f029204fc0788ded1c513e964af892913322da44bb4fa19f4a3e827d4c9270ddd144e289899e9f433e842998fa914253e867d08fa58ae23ea47304fa19f52284c7d083e71f4a158448c4fa59f4a0fec2b0855d1d6d3ea62978fa507f23ea43738eb497430b6c5d04fa99f4a3e9e2978eba9f433e9429381eb1d823e845098fa50a4e07ac7d08ec11d753e962948487004e32f402e4fa384120ca27d0c56f0ae60032760c55f0ac6003272fcec1130933661f386e119b217bc72f4f9f86960bdc7cd4f9d840a099c11b83209f370c8412983c687ff16dc1ff8f2f9b223cbc02b4f9985060f2a7cbc96d0d3225a27cac6e306cd242e280850512153b2e6c88320975b31f47654995932a2eb208bc11712d13e164ba8a111f0a0ccc4c64f93867e013a7c8c34d1e5f081479749958a2a14644ca41df840a077c120492785ae0b6c4934f8f840a0c827c3c503136d276e13f8f868a0f26f44cb850713b53e364cd89c10a0e277a40ec50710393e2e33e861c9f130a343654f878386099a7c2c9f3140a1a6450848c78d161cd44634c5d9402283434c89ee90db399c70086ef18ba21b27c1c51d12413de64e0850d13353dde7558f76903f08247be8321036a0cac1a6881f14361bbc42e8aa11cba256c5028f791421207e5008a07103e28327c0c10906513dfe50089eb12a624dc0c88c3c9efb08240c14b3b8df618a459d8bae83bf077c133480d901a24f2705c9f1127a25647058a029ef3282c7bc898c9ef705ac18d4f79867e2eba5ccc21506511a5e02e80270d2e121c2758d8b06aa2e647744a258696388a34bc05d004e121c26984d506aa176c2f785eb0646042c34b46998d3228945854f77801639ac59882550d953dd6426806100c6017c41f86e71dc13dce4d68503137d3dc64d5850313792dfe72e8a1113fa282c49f898d140a3b143368b7e9cd739ac0054f6d8cfa37ea7a7cccb00c63ce630d81eb0d3938b650689b517d314644d0481f8df62ebc438855b0ed228f44fc8d7f13051a5e2db85f3080a0d54774832106461a5c1068209109a01b440f87fb1c5a0052464c0691191017665082eb00ba17ec5f48f4f1c8e017479c84eb1b163dae37a8ded04760ada7b4cca314213d3e65083b490ff24fc4ad887f13193ce665084d29c8325d44fe8a0b127e2f8c4c64ca180ba17bc2f885b717d23284275852f1bda1b8c7204f0b9946326a742caa116d537b637a82b8924722dc4914ca392ea27f46518a0a994301742f784d497d31b7c02e491f93ca271c285891e977724cc4ddcca1130113fe4b3896109fe258a43fc63116710d9e5dd899113762692067c2bb056a0bf405a405d819e16dc02e853909aa10f42f985eb10fe283c299853906ce2fa44db43678a6614fc5258539090e000c1b3875314263b3415a82f5016a02246f884fc90ff01742c9c5390a66299a02ec0cf00ba176c26a852f0bb63ce202ec593090e033c2db805d0bd617b426a84eb0a5e21fc4b889f91276283400d8ecd1312160443887dd16d121fe2978ded1d9a21fa6f6cded00363a144b9885d15423daa6f6c2bb05720cac16486ef10ba2a841b581e991861c2202ec593141e164c24380cf004e017426a86050a7613ac6c5852f0e9a38ec7a782851bda07a41958f2b11861c24218c8710ed23b7a0f4c1e9078e0bfc0b78b6d00ce2b9421884fc80bb121c2db843d080e17cc5c38f6900ba3c2c6d28f6d09fa04a404482b501c602d202eca1100ba1574723405d89fa02ec5ac8bd717b2217442d8aa114663dbc492805d12d53dbe59b895a9edb121c7664f69888610f4243874f1eda3c2c7b484fd025202242ac80b501be165a7b6cbdb0dde21745508a111ed7230c384894312e93da6221843d090e3c2c27e8f070572156418780e70b2d3d9e6a98c7c9ecb3d444b04c7d8dde0bb463e4f638a0625ea5c3cd81136d164e0678593170d3d865508f3a96d306ec5b44f5d82be0c3250ec7091286250457e895c8b27033c013852f09aa1b9c22384430be617ac2c9852f0ac23d7c56e8a0c8b2714bc2b085931d0e3d7c50e86ef1892216c2818a3318c92dae384870516d618a44b78581130d164e29785610656164c393866b1eba3d7e6aa831a9ebb0dac7ab87091eb321c43b486ef05b631f27abc6d10dfa2494417896a8b27121c29a805704620cac2b085930e6e3d5c7488f590a5a38bc0a0870910e21da473186ef1eb70b2407b4c7d98fa24b27acc8fd00ce38bc38488710ed2398c37782c919a93d5e38a861c9eab35fc7654f5392be14344b14f518a06258a79fc975140a27f449f8c1b053a06ec2d08f3f0f15215e00488569e9f3d2c5074f4d8c521a921dcc2b907720aea685cda51a153d2e4ba8e6514212ace0b58ab29e93282c5078a0513fa38b449f4f47941e26dc7a2c51913453d0e1718d6398da25ea4aacd6312a93cfe4188b149e6725d4508898d1d8a)) (q (ReplayFast.packedGroup 6 0x17641ef8f14839301ec65083fb07c200440f285d9090e009c2968121021a015c2ac806700ca04e40e486e707ea0eb451d8231045a161439b83ca8b0b3bc47918d631eca16045518f54875b3a4434d87270e6e0eb47788d6316d6143e5518d7e87eb01ec65083e10bb2072429680110242043409c81e5090e1564013873307ea1c9a253c92d137e27040dd8e3287a30f4477841c980f632841f085d907be07221fac6b30b2d072629681c90dd50f467b28f671ac507260908d3309f901ee03d86df039201ec29981e514cd072603d83d103ca1764243802707ea110c1fd85f30dce1a5c0e484a711de1562253c5351dee015a0e4c1c91426364429a80570e6e3554190830d08af08b41e341c99de2129c6b18c6910ba2a847948afd0df607221fac07b07a216dc0f285d9090e009c23d840b0c0a0044296812100ae156471086e707ea0d5446943f587ea1cdc6c88285103d0fd670383ad1e860eb47788d630dde0cfc42e8aa11556072670a89c080f70f442db81e50bb2121c013807b0be217bc621847b00220f7c29681210212015c710843d03920d643788aea8393048400880b70aa6015c02385590dc605040e48d911e5e003425884b30b2203c4511850f04d20fd422b8ec50d51115e4238aa1167e266c4e08501135d10f61aa80ce8393154c00981cb002202dc0e484b11f3a00320e4c0470b2203c40e483f5936a242c4e341c99cba161422b88710ab6397c19f8b7e80f70f442db81e50bb2121c01383f5149614fc299835915d61d4c797807b087a110c77b855310160fec59e88070be60fec2db8fa103923df203dc47b081601ec71083df0aa614b4258810900190fd6243802707ea015c477c1051979202e71484b087eb009c1e883f51dee0ffa403c80702123e8c02f4807986218460058ed087ff17cc7a443f5804e17640f2848700a2156423d840b07a218147108553194e04241ff801107be0fd430843ff87be01442438d9107fe0a1400684b10b1e1af62c883ca8c2338b4238ce5d0862115e38487051e52281419f8ea887a307942ec8487004e17a42f685eb07a211ec205801307be32f478d81cb0242042400680570d1609f447743d18b6e07942ec84870bd611ec205801107be14b4090810900ae0fd41e8835915d61af43588fad1b4d0fd62db8ee9199202d40718f0487a3079424385eb08f61764205852d0242156402b8e211cba04241ef80130bda16dc01388ff09de072c5c5866b0d6a28442188709065609044fe845707a207e410283f5091a003222bc83110c63b7a1faca0f17b2217441c8a050b4238cc23885c70c22115c405880718ee14641fa4c77837624aa5c5c52d02122e2c62d88ef001923fe0f285eb08f6121c2ec840b0a5a048402b8e210bda16dc0138ef111fe33dc3358e3d18ee27e44d6c503135931de63b883110c631a478b89b29c7b271474e89a498ef38545668c77133d385673f8a009afb38cc2e6841b133533de72e81e5090e176429681210ab2015c08483df1716316c006820504820cac38488710ed231a45074c5b898e12825c5c6c104fa39da47fc4870ab2015c3a582891b22207e7bd83ca83cb207c36f81e4903b069415c41e58bb2207429781e50a7214ec1f38b8b00ba00441f083f90a5a04340338f3911fd2e2e40e8539004e0f9c760484f846e099a40ec81f0a5e079429c8d8b0a76176424380270b6e17c42f7840100f6017477b8ca7021614ac08486e3103a3cbc102832106562dfa40ec553086612c4005884f103a36da0f2c81f0bb2121c2f486e303ca00442fa85f718b614bc29c8d8b09d614ec01383e70a5a33dc5c5810d00ce0194755869f1e3a3e125c5c047021205045c5817101e235f25c5c747051236441e583c706062e2a67bc81f0bd217d462d84870bee07942978d8b09d628ec7108231045e0aec723481f8a5e14e46c58487004e0f9c40f8e3d0dce3aec2fe83f900ba1a5c70a8ca702163dd410483211b2233da75dc81f0dce14bc75d8f0c9e371a2439386bd09613c3640f8027090e38f4373852f1b1613ac29d805d081a32f42238443021604240a08f0d02e23c7a786c8c71e1a3c446184e3d903e14bc78d4e159b163e5c7104d498b42172a40fc52f0a72362c2ec8487004e0f9c70a881f18fe17f42ff844307f2017471e855313ea39746538f0f021614ac08484fd107e12c464582090386352240fce150a5e14e46c585d9004e16dc203840100ba1a5c77b881f194e042c7d08e3a9def38a47104e158a72362c29d85d9090e0f9c77b8e1518fe3eac1f08f771e293eb61028e769f57121c70a85391b16009c1f3805d197a14ac7bbce211231385677b852f0a72362c2ec8487004e16dc2f6840100ba3e5c296810b02123e8410481831c2a07343a880691eed3e8601c803509f93e5e2958cbc9def14bc75d85391dee009c1f3805d1d83246471ecd8b041a362c3108e298a56329a70ac2891b22090266cc5e90bea104a573c2310c4117667d086e30bb123366c883248bb33e8436f85d88bcb2d5c4c245d99f4214a424380270bb2292c29985390bca104c2fd8ca70007391c378800291931cf457345e58bb214cc29c8fa10bde0d9a2ecce291f42121c2ec8e3d1192233420985fb0bca395c66c48cd9f421b844664a2387961bdc1e248cd9c7a362c76083f90bb238a41f388cd1446) (ReplayFast.packedGroup 6 0x248221dca1112ea17b431f828f12b60a5c19b85c1141e24fc4ad82e7030a2dd2123cdf9124106e619b8297062d061e2d2837882f706e4123415b94b20ac202cc07b0bd617b4350897513fa28142d089a3127e284450788e11162240475b84ef053a0b6c0dd8a370dde0dfc1be837510ba218c42d8a910ed620c45198e33161a0b1433a8417010a37bc02c87890eb61f2c3ca81fd02f6061c016815b18190a3e2d9800280f703442da828f074e3c1c03d430d8a7622ec509407b81a20a3c1d3864b00f617642f98a0f0c4a2f6442e8aa1025622ec3a6843b1ca60dcc1868ca904a601e22ecc8c9141d10ee50883ff931a32ac4ad428f80f60ffc21d807b01a216d42d986050bb2135c02a8db306a608cc77482f906420c9c084839900d20a3c294874f1aca230221dc07b07fe10ea238c34d0c9d10ee5078f4100f61814238873117d201ec21d447180f611c221dc43b12b511c62388a108bb3122c332407b81a216d42f6807b0cc10c361e383cb02ca0c3203dcf0700f6041452b44c1871e0e3400481c986e60e341c78d211862089c0e488e8893f17ac068849f0e663b9224fc0270b8217b406888c5141a280424f81ab03462fb419583550696120c2ec8aab10e2156c260838d071e0a3447f88ef8d121b2a260cc8501a1127e2f680d110ce127c0d68d8b1176130224fc5ed10ce034411a823b093e2ab468c8ce1071a0e3c61848c5804e17042f588ef118932162f585ed0652042c29481090e4e1b9c335868b0d12129c1138d21037635f25f6c447020a14a402b848317da0e341c387211f112fb619087270d160862462c5ed01a2219c462849f035a362c260c4c102562f1402b838709060ca446385290212366439344c1864e0c84082838d070e39a402b828d0d121304365449f8bda219c06882350476068434b8ce11a320dcc1c6838f00da003434484630d96127c5f648c58bda219c45d8235047633845eb832106e60e341c78aad044e348470188e881a3009c46280d10b822d2c45e8c7f14962c7c77b4c7f8bda1ac4433861c98ef14644db40d1918a009c2e08b7701a23d225bfc52f1f0d2dde0d38a4a969706ac52548c5804e03445bb8b7f171620fc5a588c496ff332c10a8b7f08c2119430e81a100ae1a740828e5517312d2e5a585271e7123160858a750a5a2c7c72a846108ca015c46280089717119c1f2861b095a3ce25bfcccb042a060c232861d04c61a725bbc0d11422283c21d895b004e17040d48f48887728144fe8a0b0cda16847628cd7105a211c42e85c70d461bbc21d82e7134617cc49f49df93be14244e04b6b884a0f925adc1a71b152c1e5018b25141129d60858ca7064614b46c588bb025611f42ac4a2d945a018a511c34d173a3df24cdc2f51bc123160a388c491ff002461848ef835623266c588bb13292316094808e90af002c00688568f6b1a043da48bb8a623b62436c4650cfe186a40fc3831f31206e2978a1e81a317ac0688eb48b0b003c08580a90b0a14dc405c1ab1dd1201e51088c08ff7329c6c546f78476362a359c46300191a5e02a8d368bb32ddc6f245858a5a11f41aa844786460c9c12e821888271d7c3de421d990a015a0f2c9fb127a28344c58e0512b1077e11d837080db206c3fd884d00da072616d8e0281a3009c2f685310a6a015c2e081ab10ce08ec190807b86e6394a013c0030dc2000c372802680bb0034084852c804f009c29c85331786000a013c003004e01743748fa71df1009e01380d11b1638a4068807b1b160f9c7bb40d180f6121c0e4407b8006176c76d400383be1b7c06881df03ca121c03d84130bf614cc00185d903ca121c03d841303be1b8c068853311920db4296853f1496111c1ac81090e2605c40a086f701ee20a20efc1e501a214cc53381e500f60db424385d901a214cc29f8c7f03be3c5450941df83ca01ec1b6848708221764068852d14963a0463f802706b23884084821d0bfe154c258800d04f2077a10ec1e500f60db424384110bb20344296810914960d647408c7f004e1c4c3588fad0641034606886df043a0794243807b01a23364208801106da17641f38d2b0a5a14d408680671e72246210ec1e5090e01ec0e4c36d0bb20f9c69585351eee015a068c1e500f6121c20880110826111c740836d0bb20f9c695852d0a6a034437381c91a66043409c85970e661cdc7788d951eca358c2c088710ed21bbc7ad831a8393009c24381e500f610442ec8d2b18fe0344373853500ae0db429680111d020f9c0848e21039217fc7af89f500ae08741aa81a511a5087677885851bfe2d6c10e45859dfa1bec500421d9ac60cfc43641c99e361ccc006868b0e4d034624381e500f610442ec8d2b0a6a0db429680111d020f9c068810d00ce04e42cb8919118a3ce2068c0d10dd505b64c4833f12ad034624381e500f60db420885d91a5614d402b8e211cba27d4296810908263a0463f802707ce13f40688a0f0bfe154c58384b110ba0034377827903be0d4c6c88a1a81a314b40688df90bf222ea03dc16d0a66079403d8ca107f63e540e4416d83921b7c24385d903ca16dc03d8ca107c20fec0e48cd90be2004c008852d0242043402b855900ce019409c8f39043a05b43a48a7482db05b4120832b1c810fd63788a74875b048429641c983ca07242998a1300f632841f081c90a7e))) (q (q (ReplayFast.packedGroup 6 0x24643e6824712ea07a46f0c01b1b16279c50785231242288405782f5188b0d2400149198a5e1f364db824712ea2844461803d13e627f42cc8a0f1232256c19b82970f9a3782123cc4503d200f44f989fd0b32283c12389b70a5e362c4f38e3d1c3239062fc8c4c9c7b0d343228e3c848f07a45078247069a37a645d8df49bc324fc2fc8f44848f091c0f44c4583d2283c48c8a25124214bc622491983d2283c4db85030a3a27244908de91be9091e01e8a0f1bea27cc729891907e2268c267851d048d33d629c8c5083d307a4450ca0f0a7214cc70e41e9807a27cc4fe8a1118ee21c46f0832b03d20cac50788a11b1608ec11b835312b63c9450786ef10ba2adc5088b0b140a362c32287b500aa14bc38487510daa1d9c1568091032224fc2fc8e410a5a119426886cb0cd61a046fb8dc319ea06d47be805e9c8314ac0858e0f107d228650789b714220cac5858a0502561c2442587b51c820d5423e8ccb114220fa720c6d512b63c94377885d156e146415689a3032217e449f4de198ee21c401e8a11131a283c72085811cfe25d263bc03d13e627f42cc8a0f0ed2396437785f91e4a268c6f08c769c8328445078e1111be2464720870507ce26dc43887691cb21bbc2fc88071e4939fe72989e71cfe191474ecd8b18a139fe72987b51cfe2bc472f883f08ca228273fc1091c3a362c73bc20d064d397e5788dc3107e084c6704e538a6a22ec4258e3d9c7a083433f86811b8604241934e41942227cc70888df12321c141f8887113461da42fc8e589c7b08343da8c1519c220fa547c5af151e2c82608c14b1821097612e83229c5b0a5c3c64e2b8462290a714c6b505060a2447f805708ba12c26aec7db05811f360c882e7055a1f4c3e688271aba1e3270acd9107060f2a273c823156e139c3fb4e07857a073c00780b49c0b0bcc0d281ec9c0714ec4a64dff90d2362a6f0c8251066201a6eac2f91239372e0528dd49a0b191468248078a5e201a6e4c9770a3225e2578c86d15e2002a6dcc0131b712bc6340887c929b119c1f28aff15e117664b38b37129910ee377843b0a3e17626d9c199041609026d3c2ff02d60f3a6ccc46710d135964b58581130534de4af858112ed34ae230812900ad33d653a8cf500111ed6233886d0f6a0172682c353050e08340d2824099ef2a1c4764cf181d220b266cca91105932860a58ca0995323fc650c1090ff532565e68dcb109932160858a75154e0ca42b98213001131f66658b9308c23642635c29d0f45318e2338b6a986336445314c2b8c8a362a152c2a503b12fde6b08d8a892312442e34bed8a2a25fa5bbc28911752bb66d283c8843b212c10e4a7f86aa298e1918321020a083402b403190ba2a84674402f806200bc2e54a3d96d2260247cc645117520ce1f388f900051d4e1178d048cbb0fcc31d85aa8c57208c5508cf08a4b05ac6ee4475852a1fda1edc4cf1bf104d60c88cde81d32a845ab40d181d2113204ac425007102066e48525121901ee02a8db2807b00f4147807b15da1d0c040864701a217045a58b771c8d020601e807b01020d84686803d00f612f47a44081807a01ec576874313ce283c0408e470be63132040ca0f007a01ec25e8a0b13fa28143368aed0e86279c06886251e923ac42f98a8b0976268a03dca0f007a0a3c4c6807b0c8e03442e08975030a2d2c4ad8a2714c62c0203dca0f007a0a3c04a85f3134601ec0d485c10cba362c63b407b812a17cc4d189fd140a16845f68a0b131a283c47088b11202256c7928a2710ba218c42d8865156e1f9c4188a330ede2c9451e8417083201ec4ba8e93160220cc14b832d02e61d9c12680810eb628a41bf8134812b02545f68a7e812b26345f68a0b127e09c450782ed0c0a10e44fe8a050b4219b447088b1120200f44ad8a2710c621945a188310ede2fdc3528b25147a11d424886250c5603443a989751d26391c1958833052e31ac2c1852f07b61d9c1bb803f012a26da5f6ca0f007a17ac4d185331da929fe01e875314af14f40c44a3798fa358a09ac29d1d7e350409a808314b91d4e57585330ea502f60d585c080f700f4068853f0cb500f601e8a1100f625d4507828f1e9602f451b88f7141e256c7588edf0e9e217251bc5f31346284450589fd140a3b143368b3f10e221cc2ad8b43192a2c9205ec07b12ea0a7401e8a0f1e96284437e8a0b13fa23844588901127e3d2416d86ef146e21741bf837d15420ce45f680bd0ce229fa05ec9fd03760b6c4ba829d0dde216c51982c510c620c442e8aa1105e1fb42d18a0b12ea2384458890110c21d5c05e892105ea295a606c55d09f92fb64ba8a11127e0b6c377885d15423dba5f4c52d02420e9a47bc2f311ed295e1478a5691ef06a447b85c096eb30ac4e14b5b9426288444d4aab9cfe270253fc78518c529662e081ab1175295e52b85b50c92331252bc5c114ae06ac0d184651ae9295e2e08f39035611846f049458b46171a49bc2db127218a449b48c992d62494715896c918b2884483474f956e2a843a7477196b630246c5474f992e29fc3128a588e9b1bbc21d851f0a32016429785d985a2253221dc2d1128901661688946807b01ec14785ed0bd6016431f8975127e268c21d85c1030a06ac0d18d7508c2119c02b883f0206029c04780bb141e27f4375829d03760b6c0658771007a) (ReplayFast.packedGroup 6 0xf4601e86e707a23dc45ca803d0d7e182444683d10dce2f147438f5916ad2f1601e83d10dce2f125cac03d07a21b9c0358aaa911b379c52543d18a5e00f41e886090dce22945ad80af000612246c5823d1dd11826446803d0dce0f4403589f5172a17e45ed860915552f6e5ae803c972b22345ca4b5d949619641ac87f4911b2d742fc803d0a7222325aec52f14792b4e29487fa8d7f00f435f8b5d0bf200f4394888d80d630ac37389f50c1331a442d8a3310c620c442e8aa117b62b4c5508b5713f625644e3893d052a22dc3cc8609111930ae5018953130b261419f8f7e96bb00f43998a3c95a72b4c4f84af18dce00f2569c6fb13022bf44a743d187a214cc01e83d10a72299a4c5c06700d21a241c88726929b1c6c0068b1a87a301ac01e8e91129a1b9c1e885f906d603944388769146d0f4601e83d1129b14bc01e8a67007a1b9c70d803d0dce01ac51e85f915a61bbc4a6898b18d12b4e0358e9110ba2a840724a3d9dca00f24c5c8a50592000c24480af0692199a4a6c8a51c7617e45108c6891f327a451e89328d7f1adc013873310a110ee63485f908750d3e17f83cc861b0e345e68060843b299c01e406d92862b4a035c03d00d61b9c322830d109501ae01e867d069e2fdc035834f11f200f439a8dfd0cfa3784578852f0a76087461685f9098a01346f0872706e60e241cb806c80d730ac01e834f00d619f4026406b807a01ac6fe867d0dce0d3c3938e551ae20e4469d8467020214bc6c58c1500be3474452406b9856387c47c803d0e6610ec431883110ba2adc55086030e521afc1a780270cfa14ec6c58537182a38f47208d3713f627c44c5897312b2166419682e3052e2c044a682af030a01ac080809116b934de01e88f90e521ccc6158e1f087621745508d370a3e17625aec08f039e03245ae4e4188762174550886d001200340354e3d869e362c01e82071f15387e47c85f918d2216c519885d15422f6c615803d0e661ca4373836b18ca14242ec4e19811613b2615c34f1856362a616cc2d0aea13426fec05300aa3db2616c67d0e4e35c44368c2c9adb38645254bc58bf22e921a7c34f0bf22e5601e83d18dce2e921a7c03d0c060f441a784bd172a1cd433e8de115e21b9c30e8d6d1d861c9a1a7c03d0cfa0e1c615861b1eda11841a78a6287a337f45258bc5007a1b9c1e84bc59bfa292c47c8dfd007a22ec5e2867d10da186c260847d14c537f601e8dfd1c33014433e824904621fd26fec03d0c062e5634b867d0e66133c5ca4c2b807a19f46b0406d801201b247cc8f9185637f2701c0511b1537f601388f9007a14bc428c6e716b501ae03588509bc30e2c2bb872691f300f447c8a6690a716044b1406b80d616044294d379a6e26826e5c0cb006923e601e88f90e6619f4373861d117608b436584cf174909164188b430ce633cc12286a487ff083429e8a3b107d00f61ff89e7141e33d401e401d812e007255cc51d136d244e098806e86b72ae41ad47f980461f2e3fc87ca921b244c4d4890c9227147428a89129353148c28e89a8990b34b414984a30c3514f61068ce086b714f41ad871298c7042c0314bed97da25e255cc53f0c99201611d823703d913962728a271ac513964a3850312910ffe299803c87db0be40558167172107a6149844c80b7069402b403d941e016c4f3803d1ce505de631883f0216321455383850706370a01ec05b02ee0fb476f803d03d2283c4f98a0b142227f42cc805b13ce17f40bb83ed12b614544db863110ba218c42d8823154220c45198ab11066325c0c28975168a1b5472e8497181e0ffc631883e892f08540c181b50b923ac433582c106e62b121ffc10b1b950fb64f38a0f0a2a26dc15fcdcd1ce505de0f48a0b007a27cc5088631141e26340bb895b144e091e24b885c82ef016c4f38a0f1ce6016c4f3803d03d2283c2ff82f90a2a31144db405b87fe3b7c5078de103d200f42fe8a0f07fe37f43778a110bfe14bc4db8503048e20b402d88c30f9a324a02dca0b13e6284431889fd0b32238445884390e0a21c4412805b156213941f687a302ee0afc15085c915721d6c4024dfd9afe26321ffca0f07fe377e5bf89c887ff00f44f989fd0b3221744118833142207a4505885b14662a843188a0f0bfa17fc123895b192e25d41ff8b450daa39746318ddf1bc3248428e852f136d377e4ad82ff02d6010c07c80f71d62024405d831d05861d9c10a83731705091e01e81e9142227cc4fe8a0b10462ac40c286310bfe091c1798b450f1e230a123c03d03d227cc5088a0b154218c42ff898d19c614bc4ba8705048e39724eec9dd0a1226fa622c0af144231146c54dcd9442377c7114c778386373248cc2d1160922864698dfd05751f360d288ba848f14d429888bb06aa06941068ce111a507a64508a0f048e17e44d18ed5048e17e44d181e9141e1574737424783d2283c12389750f9a24646f08e1e848f00f449f81e913e627f42cc8a0f0f9a091c63b8e3d12b6386417387990a6e1bbc3128d9110c6009c4188e03181e15bc2b98e5e9c7b279c5128e7298ef39840f44247848e07a248cc52f1be11f3601e893f142207a44f989fd0b32283c4c68c771cb20bb4438885d10462adc419824713ce37c429189211442256c19f8191055a1b5457e42478a5e39820f4c1e9097a283c48c89e71c82)) (q (ReplayFast.packedGroup 6 0x19b430686a5199a07ec13987c518e505b61428067104a1da43778a19114a0b242768a7700860284052818503da0efc5168181048102866af88a4813301ac01e869308ca026424588868133119401e86930c3501ae01e806b0bd6351401e806b01421ca404c85ed02da127c0e487290cfa18fc22e449f80d617ac04c899f13f200f405086e7138a106c3948a0d0bda24ec1d68a01093e168437d8625169a2c320b6c03d0e521adc358816d10ae117666187b50c3a23fc10a880682db1adc01e872910da215a050c06b0bd600f46a2809912e201ac2f5899f0bda24ec4fc803d014218241d586e7140226244e285a10d55028604c845d136625c403585eb133e17b449d89f9051e00f450685130dce271420d84d901420a740dd816d1312206c47f8de10cd619f46be8cd9140105b614e89f90b6a28d41ba85a10fb6280433e8b94814325c4344872702da280414e81bb0b422a440504a3596d227e2289c09900d6117401e89b30e66278c2f5851288bb14e422e481b8d160e2439346ab883616d222ec099141a27e401e806b051e117450085a10bd6267c2f6893b0dce271429d841b0cc22c342e0882d08763d822dacb690fbe2c3222ec67d0c7e05b42e08727087631fa04cc06b0bd600f404c872908ba15c42b08a1e88bb01ac04c803d0bd617b440d845d10ae072624f86530cc21aac59e81050e4e07247348355193d117601e806b0bda17ac04c845d10361a2457888570e4e0dcc1c3849f175a18942da866110ba2a847838aab03ca22f637d870490af1adc24f481b8cfa18fc66187b50c3a21b410a86e710ae201e1c78a7500bd117601e845d0e531ca445e445d807a1ad422e849e8d6b19546c5445d8cfa18fc5fb4099807a02642b0806b0bd615c450f409980d60a3c01e80990ca21fd4525823b0b81026603585eb0bda0a3c01e80990dce117439386ab0d6a170440d8e870e4e19f4345866b0dce287c45d8807146a2ab611d8c6e900f2eb442e886310b620c451984a7100e3e9208dc13902361c6a403caa115562b346b244f1865613c41e58f5d078d117601e86e700d617ac3998a1e887706ac6c54099807a01ac147843b02da1174403809907160e2451a4a618b42222a51ac8bb0a6a14c432a8289155a253204cc6e706e617ac2f68bad10b628cc7d2850d0131201e01e86e700d617ac50f46bf88fa14b204cc09905b624b2278c8e9066e35ca0b6c67d0c7e05b222ec03d0dce01ac2f5881a887701ac2f5803d0e6610ec4ca41b98dfa06e221dc6b1007a1ccc35b806b0bd60a3c0b68e911e5601ac14785eb100e00f439a873308762a8c50e416d9caa18740bf85c080d700f422e8b5d00d600f40b68b5f0ae2158422e838d15a6284a0b6c06b141a11744f789f9007a05b439a83870dce1afc4e2416d80d600f422e8a0d13f227bc27886e716a229d435f86b70e661ac40138c95142601ac0b68295178905b60358a01141a11744f789f90b3205b45ab841f0cea33720b6c62d0df626244fc859911f622a40b68c2b16ae34fc1bd895710e2137c2708a5d1d461f742ad8a3489e301ac4c4803d08ba28344f78373071a0e3c47f86890dce271453089b3075a28044fc859916ae1404438899f0fba156c2fc893b05a606ec2e584f1058d0eb623283ad17b529864e2803d071a0e3c47f8a0d13de22245008a61052a255c615c9f90b3214bc5ab8871104a20cc5ad4a61940200f41c6838f11fe12341b98a0d13de05b44fc488988ca37fa0b6c62d0df6166447d88d9115214dc5ab8d3f10e221dc26f88250fa21f743b78a6102da337c1648185199105b64c488fb1152255c0b68ea3169e32b41d182af00fa04c452e445d88ba21ee2c9803c8c1319046b6445d80d627e44f78599007a283430487350dce271422e89b309b221ec72886be90f725c41c5838911fe0a743448971141a1bf43d1887116ae34fc500862517711176035803d0c121cd437389c5141a27bc4fc845d0d7e15840358971007a18244fc89ef141a1cd437389c508ba1afc5af829d0dfa166443d8a010c5a30ac3ed882d1c7617e449d81bb19ee172c4ab888906563c62444c9f90376280450689ef0b32317458583e710e228843d1891d05b22222615c06b13de18b45a2487b807a1a2c02646bf8b3221ea22ec45d0a5e1afa22ec06b141a27bc304803d07160e2447f853b17b62804316897113f2166449d81bb19ee255c22e841519e2172a22ec8ff0c06131401e873517b61a245af84b11c521acc22e86cb0cce29a411e8e351dba018a5edc84b10d918260358a0d12e227e44f78599007a262437389c50c1226cc26c8bda90f71c9c43d867d105a03a45004bdb8dfa0a744efc7a310e21602304c52f0c1121ee393866b159617244cf81bb0bf224ea304c9df00d628344f7897113120ccc58588710fa21a641f3803d0dce182449d887b178b2d6c4ab49df80d62624506897113f200f4500867d0dce0dd414e89df172b0ccc37e8aa10fce338c18b86251871277e3ed8b690c1224ea1e8c6ff1c5901ae01e83d113be158403586e7174a133c7af49df843a01ae01e86e700d614bc704488b90b628cc431883110ba0b6c0dd829d111501ae29786bf007a1b9c035885d0dde22941648c4517b101ae01e85390dce386c5508b5700d51afe01e86e70c1317e471d406b8a5e01ac01e86e713bd) (q (ReplayFast.packedGroup 6 0xbc1648ece87a700f40358015011a08741dbc52f1d221b9c3e28a36872b110c297828f0dce2f645eb885d0e9e25442e7437980ce019434d421d800617cc01e821d13421b9c73c421d800617cc0468e91002a0a3c035803d0dce3d4c10e874d10ba218c4188e3705a21d3a10ec8bb07a601ec48d8870811b00f400a800300d602340b6828f043a1a541bc8d29044e17046da87150e4222ec556836a86f300f410e86950cd60054001808d02da14bc14786e70e2a1c847ab82271176170411a81ab17b22f5c42e8aa10b9e1c242788bd90a063122136c00d0012184210ec01500060a3c10e82278a6a0e9a10ec5c10c3a08bc45d416d8d26022445d40f98d262ee2046c01500060a3c22e88ba806716841e84015802a0872014c08d0d7e2d2200ac06b002a00a47488003051e00f43738e1b072a21c43b480f88053000c2f9816c802b005421d8e88802b000c28985f3076e00f434a86930cd60a3c03586e70e2a1c847ab80f910ba218c42d8aa1168620c451980150faa17040bf8db5147618842308029034606ac02f8057020e029c047812b01922b9418782b680532a8430440178d2e122200acd731a4200340058db700121bf400b8227006600a400a8c5f0e0a09b40db8637053a0b6c41783790ef910ee01e86e71c3600f4001828f076e1a4c34a85130dce17cc335806b0e2a1c8407c8f5710ba2a843ea85c11b6a10ec304ca1d09e21c222e7c9630e9e2522289c003051e01ac3028771132912262338be91b7111760d38c08876f000c03583b708ba12242f98e2e89130edc4d08af11cf11176001828f07223a241dbc03d076e299a221c8c912d625bc336896c87a71c1431285c1035202621dbc003007a01ac14786e702da17cc07c885d15420a3c1c88e9107290ece2d088d6872b02846c543918a76362c1d38c09045e18720b6c03d0dce287a07ccb5b17b1028638286250b8206ac04ccf2d1dda38fa044c46510d100be3828625126e17040d58f2d16b23c0c4b54003807a000c29786b7007a01ac2fe8099000614bc2ff802f0cd61b9c0b680a10dde3dcc18d82c90a62010c1c8806502c21a6c45d859701f203dc0288443087e02244378035016e066410588d303060cac1ae81b51c921ca45978cf287231bbc1648a3919aa05ac0b384e50eda015c34a825f04b220140d28da881431b9c297885d10b62a843048391072a1a54050816311760a141e5832b1c910e567488e670e090e46132838b014335cc690800d001636dc00486fd10aa1fbc14e84d9014105b62978693094612b432f802708b900be01e806b0bfa0264001852f0bfe1b9c393802f02da1bbc18d82c90a62010c35886ab02ce05ac3f5805709ca069440282b482db217455086e70c1237841c4800d1ae6144c1d940a18b321e32017c03d01321c9c373806b0bfa000c297806700d2130c7af83908007000c4f2803d0dce30fa001c03d14ce00f4373806b0f6a00f43e5872100d61b9c1db80990d2a3c4401786ef0142215c45282c9000612240af83c9047e19a2017c03d00d61b9c1db87cb0d2a3c4409687210cd602642ff885d10c6208c550802f073a0744724832b02da090471f889f072905b6179816d078d0e565a18969117e25bc47589671a6a091455886a50d4608a413984b7072900be335806b0e52216c519886310622d0c42e8aa1104639242e78d650da21b5437e8703005e2b0469885c712de23ac4ae8963083e0f4c352839f1add1f2e01e806b0dce0edc04c87270f9a1f2c42bc6ef1cc60b246228a1a8f9b0e241c58f108f97216c519885d1542208c1b987291c92173c36886d50dfa1c0c419895d12c632ac16b8a51118a25021dbc5370f6a1a4c1db47b59d22197c7338705004e21c43b480a0876f11944434099876e00f404c86b78dce3a1a1dbc03d076e1cdc04c806b0d6e3a443e286e70f691f16742885c8d6f00f438a86b68f6b35fc6b1476d9afe347a35bc03d076e1cdc04c806b0bfa17fc37386090dde398c1648a1b07da0dbc3e682b486df290c118836e8c131ca442e86090d6d1ca64b48c3313011ade55085ce8d633354355c13d028e03da304c6fd1ec9176677f85cf8e0a1c2469a86310666261a2dac7cb04e5144e004800b0b9e1fba24fc2f31e4d0ede04c821c87671bf4382424193ee227c4b540998a5e01ac04c865f004e3a444fa84e30bfa10e401e824113f625cc5018a090cda23744568e670dce271c050829d10ba218c41188390fee20c471c860b07ae13843f68be118e5090603580990cbe009c7338e91007a1b9c42f80a082db078c15a40a18dde2d6c1688894813314bc01e86e71c3600f403585ff0bfa02643aa86e7014205b44ee4181850a0f120b6c6e702da1a547888d8b0a6e0a1414988a505fe010c0af80f9078a13ac11f8231089a28ec21b416d9b1614dc4348467086e05b41f3800309d6189411e8ecd030221c44128d311431060600186250e0a176437e850912c505b629b82931a9e2292050c75507160ecc1db80a0813300f403585fd03021b9c261873702da026432f80270bfe0904743445d9a9e0c6a120ce9101ca21c42ad8b7515563dcc18d8b250393010c3b64181843a05b603580990cbe009c2fe85ff007a1b9c29789f513ba1d541ce84e31cce197c748843903a2362c787821f02da20ec42488710e0a28244f889731406) (ReplayFast.packedGroup 6 0x14dc6c58e4f05ee369437882b5046a0f1c1e7813d02dd0b663368a048373001c30080010372009c2018669047a1bd466241b9800e06e400086010a5e288427680450a6e362c05486f505b20ad46628231190a2e2c310844d08ca10da16cc23d033e2e2c41f407b80f6362a0fec1b9000207f42f7828f06ce1bd403d88ba83fb000437181fc854708d411b82ba83fb00040fe829b8dbe28420fec08713e60a6c003800103fa17ec4db89a307e229f20fec007053607f40008e4f0e920bdc29888bb1b4a01447b582b5046a0f1c1e78f0102d6058c05a8e4500222c6a14dc1fd00020a8c4d586df137a000414d85fb0a02265a14dc00713da25a40008933053626ea151c0010dbe0a8a112c631136e268c112898c8547001c4ba8001054617ec4618599054a18c44db8c1b13460fc477d42a5938626c4280899c8547000436f800103fa001c7b4829b8e920bdc29888bb1b4a0ad40cf822f047a08d451d861d0c420f1c1e7883f04ca11940b18008844b3a2c3ac41fd800204ee36f8af6800f000436f89fd00021b7c2fa85f7008e17a44d1897503fa14bc37189c90836391c4e4893f0276233c14e81bb124220d416c80c1000d07f600086df0bea3b5a09dc0af05fa04ea0fdc997135614044de41d7925a25ec4a482df052e013a0dcc6e3000105b6565862b1059055e25280d081fb14044cc40878dbe0002017c13d0b2d005e11a823b0795000e1bc8de0800300f403580030002005c5038971140200bc04385f3133e1b9c506862913f219b437f85a1138a2b3420d882d0ab62a8441c88490c1a2dbc4f1852f141a1bfc4d984d9175e0c4c61340d183ae14b2043c003127601ac00b802f00020a3c01e86e7140227e44b88a07138a021c0dd8ea5053a20b441a8aa10fc639c4510891d01820b641624087940e1bfc74789b2805f14cc000802f0be628f2017c003127601ac000803d0756262400b89711402281c4fc8a350fbe3a9200bc001051e000c4b8806b140e27e401e80170c8e0eac2e089891696255c196802f17c624ea017c45d1495005e0438003141a00041478971007a005c017893b0dce03441138a590b82255c0c282cd0f2103464b88a0d0d261a5447f838b1276284c6c58c09030a08ec11a81ab12ae1e4416482e5078a057c48e402f8006000414785f30ee2267c4d98af11b45005e0438001051e000c035803d149a0e44017860515e203f40ab88ff11560e2c6f087371a5e156400b812b024a048421b83c5029a03446cb415787220e245cb872681fb11940b684f8805f000c000828f072200ba043c001051e021c3b88003005f2bc40174087800628340358adc805f17cc7914001800627e403585ff000200bc0fd800313de01ac503802f1402189c4b886ff00020e7407e866b13f216642ff81d1007a14e437389b3138a0a7426c878d0f46309c3c58c7b1042211441d841f048a0fcc53b86a5076608941db402f800200f4017800313de01ac5038a0d0c6225c437e80fd007a1a4c34a88ff025a000433589f90b3217fc47d88a90e0a21c4439855b010e255c0ab89b30dce271422182450b8e0a8c152415793f201ac50386310e0a21c44128ab1030a14dc685408780d6281c31886fd0e0a27e44388825156204b414b818d15e218c438288710ab621cc4fc859911f622a44e28d3f048a171c27081d88003000c0358a0712e217fc0e88989010e21ec000408790f6000c303898913f227bc2cc806b12e2281c50686fd0c62338c199887110d606e441287e51562021c2d540fd800601ac2ff803d02ae03f42c989f903f728341ce89ef140225c40e880e9108e281c500866d13de189c35286a3141a1bfc77e8b3f08e621c44398825107a2ac41d98a6d044a07ea00ec09d003903f6001803d00d6281c4b885ff03a2055c4c48593000327bc500862713f219b437f859911f623644548a0d19c60ccc5c2887110e6317459d81b904de20945a1883d03fa2ac435183b308e60f542478023101e1ec40258765000206541bb80fd05363742244c0c3012e32fa0abc87b02ad118e1c4838b11fd112614e86fd0666338c1ba8dce82af000c4f7806b140e283431889710dfa17fc4fc87051b2a21c443588250fca2ac40c2815708920bcc5268ef4889328344f789f9140e209455889710dfa181c2cc8989066606e4043c8d911520a741ba8319062e1e8c0ba822307ae021c2094157941a27bc4fc806b140e1bf4318870510e216644ab829702ae14bc4d98af10887304c4e241b984d619cc5c24157941a27bc4fc806b140e1bf4318870510e220945588957031a064c14b88731686181c2cc85fd087217fc0e888d9115200f44f182450f460f5c0ab839d0dce271471884e10ebe00043e3880304e6007c25c86a882af255c19b88770ede21ac3f286fd13123a8c1ba83a31d7e06e40ab8087011910ee525870f01790f4e254846a800721ec00141fb891e07ec1dbc7f904e50e564df866d138508760338ebc823f019c0088463021a14b2050c23b023e015a046c3a10746090c09787be805f1cb45f2401586ea347a001c06b011a0874717801500d60874302852f011a00f40178379076e1b9c00186ef06360b246aa816b08923352001c06b002a000c0468e91051e217455080a1117500be01e806b000600540468e91043a0e5414783d30e6e1c9c1b988bb00f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19c451443b58cee070471942eb89ea2872049c9c912ea24844c68c1b053a024c0eb42e5835616f2170c4a508a500ce01982e10e760d22170c0330a661b7c00382e101fa059c72342e18dc620a214dc6cf17661342019c6e3006508960cc81a903ee07cc13f81ce83d3138458941998346331a04dc4870b7500ce019813b0dbe272400380a10dbe01b2027c09b059e291a019c29b000e013c09d80330dbe066408b8f6883331b7c003874502da03f41ee411783520bec66340fd85fa1be2036c159136d00ce08b86df0276013c0198975131a27f44e4895b000e2d644db84d91286181c4618a0b194632ec165848900da18942de81a7117501b6165894300da3454224887110d621dc04e87a30fca1dbc2d280fd062d00ce36f8975022e1b7c4e4895b13fa26dc26c8f33140a00cc43541178276013c00386df02da272408b89fc82cf0c1437c4117822e07a45d1814102ce0664175897882cf1d1437c8305008e03c40b381610cc204342dd801109a907a629688bb08f619542dd41178c7e045c29885bb0b7a102c4338a3a83332d644ba8943136e136449081d70fb62adc54882e112a505b63a284cf0df2165c0f38167117629c433082350d9d045e31f85bb0b7a11ec0d3819d1ae903f66ac808c809f013c14d40ef8e8a1be407781e6809f1b8c1da80fd009e0eda050c74917e1013e2cc86fd069202843a4804f000e1be416482f706022d6436f8c1b12b61b740b687d7110a24e2050c0a1137a0d2408b872f13e5045e02789ed13d2001c37c82c9130225a437e81e9053a045c18282fb122a253c3d98a508143028407ec6df12e902865cf80a1033203f44df41998142013c1a481990e5e08920ccc0a1009e001c0cc86df07b902860278349000e028417289f7130618c467188770ede344c49a83ab860a010c1cb86f885cb02841a4804f000e0b943978f6900860e5e2c783ab08a90b96050804f000e066637c830505fa1b7c0cc40a18dfa013c05089f7130626fc48b863106661c1c43887dd03af0a7416a8b108143028436f89c8814316640508599173e013c0eb82fb0dbe3da20ebc6df03ad02861a48b9f009e001c37c872f03ae001c050852d0b1e0db422583e3094a10da0ebc4d90dfa2d643d1887100da18c4505404f86920b941648b9f03ae351c17b830106061b8c1cb8b5907a6013c485896287a7242c4df404f8b32242c4c88949009e24b20ebc6e306920b945cf82c9000e075c4b5896912ba16641e982fd060a03bc4a08b59124a3e4c4af43d392c6141448341d783ae0ede36f89fc83af075c1dac6df13e50e5e4de85051229075e1a482e5173e001c2cc839712f60ccc1da82fd060a03bc0eb8990876b001c48783b50a3626421dac6df03cd0e5e2cc86fd173e001c26c839705fa0c145ac87f70fb603bc2808fa481df1d142678ddd01de0d941d5c45307be0ed21cbc0070dbe242c0f3c745099e165c09288bb00ee019c03281e706ef1b3c36686450d3d0b961a4874505c90d2636f816e85d7141448440a1816a0adc15c8e7d014102d6045811d01690b9600386f8809f0cdc0274007800e14e400041fb80220f4c296400180021b7c0fd42a594ae2baa0fdc001000e14cc0b7c6e315ed021e043873d05ee198a043c7391119001e043800713f901ee3f88cac800f021c00086e30002001c2f7807b02de14bc721416f8002001c2f78ec6800f0004371807b000205bc2fd80070a5e1b7c723416f80021b7c003852f1c49001e00086df0002001c2fd81fa82db0b944ba400782da0004003807b03321d2445d805102de134c1b68027002214b411c82ea83f701ec00380010dc63b245ac82a5118607ec2cc8631136e268c60d83f118f50b964f9893f12b60a3e16688908333282c508897510fe27ca0b7c07b000e00040b78e911cce2d640cc85fb0dc63b244fa8c1b1a7d066603d800700021b8c7488e8c82df001c000816f0bf61b8c147830102de0d24003807b000217ec371828f0a6a0b940cc428f9d9225d44f98225844a282a0fec0671ddd066629a80010bf61b8c45d80070e920a140fe84650a560fd40b1816b1b86035405c808f107e066460541fd8a6a14c445d852d051e07f4175c23f05d50d2600085fb1f290c4e245866885d73bac637810c846326dc0d8c159139105be00086f5000e180403d80011c8e22ec7b4874902de06c4012823d046a08ec30e8e0f078e12a41328ee282df14d445d8001000e1d24371816f04620e5c5c58239047e0f1a118c0010e9214c445d80070c0220fc1478465086e0bac1188239047e0f3a118c749046209ec72a83cc85d705ac2c88d9684631d243008ee31156370c30e816304620f3a147c52d110e041c0fe8239047e0f1c132839a83fb3ce43108f010462115a0b7c20b0306073412a826304c2290c1e3416d9c8e01ee00086df000207f40b6852f0be217bc00386e300f60bdc785407b82da0a3c03d81fc82db021c000816f05f617ec0fe800705d614bc37189f50a0e3e3464d8a0b1346272416c816c85d7000417d85fb000e0c4c175802707fa19a42758348862700042fd86e305f6001c70182e5062620fc0cd8d9b0a6e362c6d28cc51816383c52d836e862702a440e8d8a85cb21bc08f843482df000436f816e83d32eec4b441b98072018c0f4416f83fa000400381b90cbe009c701852f1442) (ReplayFast.packedGroup 6 0x3540e680d31b86157c53a858681ab0d2429982908173048c1a48ec70bde163403280d5033a042c04780b904b9067603280690b7201840e1819d1cd516e61fd876d117516367638349024614cc2f7829101a6370c2af8a750b1a1ac40ce86350b7216fc5ce84051efa015a358cb630b1916e631a86b08b1b28b41fd806281a714cc2b1810901a50a46148858d1b850a462b1874e82470d242998ec70bde048c2dc829102161d32148c78b041e0c841948291020a1ac42de478b97f60fec03045b98bde14cc3df81cd1b86157c53a85870a66173c6e18a630abe11943c583dd14ea3d3a2c6c4650a6a1e4c45d45878b1a1f943f483fb080a16e42c380628fd334642df47e59a3216f22c6c58d0b7e16ec31a81de8b1b0fec2028063052216f42c3cf7d0cc90a46433858703bd048e2f783490086059c182873b0522019466a858d14ea035c09142918522073c0ce8b9d191a07da3ebc1f904cd1f3e2988eca8f9b14c461847c7898e1f1a3e5c65511751f1e5bb86cc819f0c8c190810502161d4c06747c584262b1221ec23d087910ce3e78a690026002c2198c5a8f7f04243a647b584661ac419347b38df20576015895a81a729d4069814d02ba32e23d8c2570d9900ce019897484f709ec70a4793841a0e9c310435b8e760d6a23fc76d0b7611fc02b478b88ce22ec1ee8e208ee30f74193476d8b7e08f42dd474f85c2042453a8b9900bd0b86032806705c11d3665388ba8e7b02d415d472f859e239a394c1cf03e91c96082825d84ba0c9a388c6cf0d8a0964146470388a6114424082928de3350c296412785962c1205cc127017114fe29f8a4b0cb628fa358c23f06e11a6e55e870882b3168426c81588cef0a843af46098c1227f2331c0a30192023a186c2a5001639a418646538ea606bc11d8ce08c93194c5bd463580a60144332461780a206ac538461186aa015c08284468c1326345088a0b140a24fc76282d90c033a944158b228bfb0bf42e345cf8c9211840f58f391cae116c296810b1e9d171e1aa8cc9056e06ac05580568b87170401385bc8433329c10c45a5883a25121ecc41d07b2171a2c3c1050651104e20981fe8a4309d44144501871e0c32152c2a502162912186c109173201942bb880705c3119c02e42a58d2a084c18684670c45084620a844a812f1f4404b4159852a34fa043c5ef0df100ce01985630abe15840ac8dc313fa021c4db82e105ee1d244e48c1b142227cc5058ec70b320a7431881e10fee1e3463d86f9127e20b441083e70fc2141446788b71562281449084150cd6061443781bd1bda0ad452180a3042220fa0acc0330abe05642b08ec6812700cc2b0809312e905662fa84fe8127095404981590e760a9227fc745099e1be465b8cd282b300cc2b089b7139205647b484f385f617c46c141598e8a17a407e81588127024c019856113f9024e12a8533006615844e480330ac20b84049859913e50b8637e8a1081270b8426c80330ac2024c505898d142227cc1998631053a0372049c2e10066158426c8745131a024c14e80fd0fee17dc3ed8b69127d0b860198561136d0956019856112b504ee09d8a12835b34b4170411183ee07cc12a81ce818f13cc2e540878b0e35ac0434001800201b40638561141d031e509806d8002031c088856100da06b44fe41e186022e9a0d6c5990e9227cc76385ef05bd01b6299856113fa158476385610abe158c0d689c9142201b4651802b04ea010c2c68cd4835b16842cc84fe827f1d142fa86f9099e04fc36785bd001608d40f081ac89ff370c4f98a050c7e04fa088c001018e15844ba80c70a660442183c3070df1044600080c70ac228442b086fd052e306c08844e9899e2ef4181c04519a50b7e01586f8827f1d142fa84cf15b1031e00084ff0dbe20a415380c7003503e618188b2813b0024006809c818f0d9c02185fb17a215fc0a4813f018d02760058854812f0b2c59082af031a1e4a000c033000227e42e78097013a16644f785a11402283c18d816b0e6e14d445d83a701f2118c00b85bc813b025c2e78033013a27bc42c803312e20a5c4e289b309b2283437e878d10d60b7a19ac285034e0f5216fc2a71e7504463c6886b1669027604b85cf006625c42998297138a26cc26c8a0d0dfa0cdc3c6886b013a281c318870a813b26cc4e2874b0a02267c292831a812f173c299803313f217f42d08a010b3227bc2d285a312e2283437e89890b9e27144d984d900020b7c04b8111013a33a41d38871102e1f4427485c306690b7e10f88ba812f283437e832d052e23644548afd10e221ac3e887dd0fca025c16f8456812f1eb404b875e85bf1e7c3de85210401025e04b82af05660b7c0cb45fd806625c450686fd13120a5c4e289b309b2277a2e7c0331425064e31a819314ed164e7498f3e8a27010c79044f9854e144a027c295009d0d7e27c8a9a837b0d7c0de455985f2376228dc73f1bce226203dc2cb00f506e601081b88a270a5c3f440e595de0392283c3831f3513e63888dae89e3185c52044b98a0628521d6c575075910ee21d82a489130e0c7cf447b8b4237aa237c74b16e1117614b8d1488af0a546a0430d8d2a0c32221c2851c0910d632c8e9688171cd440d43fd854e3a8a011c46f00450fd63928dc087e70f8464843dd847e23c21eac2ff1a1d0f4e32385bc876f)) (q (ReplayFast.packedGroup 6 0x32f4378838f0d650176295810900ba36320e4ca0913f6280c33689591cce072425982d115150ace37283030a7614dc29c80690526362c102838d13ea399c32f81c904f221c45c1870c84f320943b486ef1e6a286c13c85ac839325640e482d1151909e60c28f2e839327d473383b113f6072458341d5987a25620b3c3030dbe15c40b3840716b61b7c13c8a0107b225c437f8a0702ce0c0c4ab82971b1614e45068e71066e21c43e8855b080e374c27689f9012219b434d82b30eda17cc71981d512750f6636f83d904f30c0c0b384070ae21b7c5ad84770dbe14e418181670ae2374c6b485f304f21bbc44a82e7179509e6748885d1542026413c8a0283d315dc2ba81e9001606e223bc5770aea15c41ad8f1084f3271c4fd893d14c225ca0b3c6df04f2280450389ef0b3611dc2dc816688ef0f9c29c8a0d0df62be20b3c6df04f227bc4ab8a0113c615c4181843909c614e45068b5710e221cc43588250ab62d0c23b89710dca059a23bc6df07b30d6c5af4167866e27bc50386270b36271446c88a913f21a642d6866d08ee0f6400f81670ff916566398809004509e62bb85750ae2165413c85390a5214dc2b8835b1d22173c054808f15d228846c383e705922b542fece670bf9173e29c835b1d2209e47338d8b0606173c1f383f909d601840cf82b905921bbc42e85fd90462a843828e388b9f09e42dcc6df0ae22d6a13cc5391cce197c2ba85370526362c2bb857106061b7c2fe800906b63a442dc83e7004e173c1f38e911136382444a83d104f2071c02181f503e20b2417f81851d5e1e4470045fd8aee15d42b885fd0c1307a46c645fd8a72399c32f85750a6e0a4c2b883030dbe0d6c74885b907ce009c37285cf93ea334c44d8e09008627fc57c83b08b73226c7488e671c1222541e88043089a115420a85e713ba36ac42e8863154220c43828b0687a3399c5eb89ff1666382a0b3c59b02ce0f42120c24113f516ce225844d008617fa2cac1e91dc10eee1dd83bf19a916361c486950e4d161e28088fe81fb3054034846501fa018c30f80a902fe27822afc67d0126362a29ec72d17cd141e30f822d0d9113fe19c8b031ab10c0e297830289d30cac10744c38dbe1cd420583870e4e1a2465444a1946a075c6ea893a86071b9c1814489850a2922235c287034a07da224cd8b0c2e03920fdc10b00da07ec296849d0d9208b411b8ce0887b06842de420f8016083c734832088470be46c143b193e225643cc893c875f041c37843ab8b66009a1afcab71542039474189f0851f27bc506893b12e20a3c4ab4307860e2d5c4a9435b871a2b4a183cb5713090c0e36f8e3a852328044f7862d141909ee4f88e7b1171095619f876680a7034423586f100a634ca118cee906a608bc1934219852a0cfc657419d833a33520aac1550e0507a62ba85770019079e19f8cab052a0b2c55e41e18d2622220e1c009001a00820cec12502e105b637d866d16f9059e0c681e8802b00546b94113814a13b204bc2cb06661bf464b8879089221c40898096827f0f7411e8ac8823f119c69c40fd8a5a048408f40ef89060a4a06ac0650173086419440a18dc200ba049c20d0c8a1872036c10b00d9021e1d786f880f711943478a6e80db1afc59e404f852a253a017c6df005d00ce252844a805f1b8c1a486ed1d8e00bc036809304aa1d2417b8087006500be1a48ec7005e01ec45980f90bea133c17b84e90abe351c1d8804e80f70d2401787491d8e078403d8a7306960bdc2448db5010e0f3c15b875302d602d4193407b869200bc3a485331d8e0784188807b01aa0e0c1c28749010e02842af8dc281430e0c1c283b10986370a03dc349005e1d24763807b0abe158c6e180b901421bd428380cf8a623642050c74903c2028418140b98992162c6c8827b0e4a015a03dc02f06923b1c1af807b0172197c2a98a750a62364465e832102120414012805714463e4441f80d31b8502e61a487cd005d01ee1a4802f1d8e013e3a485ef03c214c46c88cbd0fd20c8408283fb10ce015c2388c42805f0d24763804f0e8a17d426786f9005e01ec27f80fd0abe079a017c0b90ac600ba03dc3491d8e013c2fa807b0bea05b42af85630f9604fa05cca7b0f620e6203dc0ef0a6214a465e404f8692013c03d80b9019e14cc30440cf86920d6c0ce81670a620d5433480510a7a10f205cc07b009e0d2405c80cf036314c41aa40b980f6013c1a48ec70bde14cc05c81c304621324202845503620112118c3550c9e19920e1c5bd0b76068c0d584050c2106c61a485310bf9048e2d0860c8173173c53f407b86923b1c4db807b024606c203dc04f06923b1c27985fb05f61be439d80b900f6399c72e89fd141627cc50282d90c5620b44238b250d4610542598705089621c41f3882511a101ee03d8348817317ec17d86f90e76284203dc53114fd013e05c8373069214cc0278a1113fa282c4c6895b127e0cfc13881bb00f5013e1a485331d8e02e41b981231c1a26dc4e4898d12b6248419f804e833b089c0b3cb1f1175048e02183050d560e640348122817302e411841238bf6010c0b3830519a6165466a40d38986108c35984a0817302e41888ec7069214cc06980d59dce2842069c3490bf60eaa05cc3491d8e17bc09180b9008a0c1c06980690b1e334a069c0b902460d242998ec70bde) (ReplayFast.packedGroup 6 0x2364500895712e227bc50689c5052226245ab829705d6137c27088710fba0a5c0eb8096804b1b9413e868b004a226a09fc513061203ca012ca1b16b213b4048813f0132010c228841501fa06d40f880250e46099a09fc9f11cf6047e4f5894f13e21bec34d40fd8842277204cc35f10ba31a2027cc6910ba2adc7bf804f01d220340ea404f809e09ea002c52f01320c0c36f811f080e100c0aa8167000a02a429c84e9027e05b407e81070cc6310404740fd80121a4c07e8d8a82db0c0c08f84070806055400280990a7207a409fc16d0cd1001636f8303023e1b940aa83f9013204fc002805f1b16082c0cf86e71c6a344444d4005823e055409f86df060602641fc81e111fe002c002413f81320c0c1fc84030a72078420380650d2a018443e813f0cd1059e0aa80990aea15dc25b80a900121a540b3416d847e08f456841679b16149c23b8bd282ab1b9c36f811f02ce1b941f38303080e14e404c830d09d2128c00381cb0cd61a4c0aa816d0086226a0b6cbd910ba218c4118aa1106205b412041cb839614e436f811f061a226c18184030a76015c1818403080e02640448887001214ac2c2c0c91a39072e36f81cb113507a67098d8a83970c0c08f840701321a5420185390dbe059c443806905260f9c372830d09d2128c003800f0a76029466980570a56010c1038e13011e072c5ec82390176099c42d81e9071228cc47c896889d30a940dc41e987ce128c44a89dd0b3213a4669804303d22f646bd885d0a12208c4e18b53138d13a679b883283d307a45eb84c18dde2d642604167813215d4186857702ce0022260c85b14660b12186c09903c21b7c15980990606047c1fc830d00be14e428084b70dca1b7c37384c08947281c4f78a0d0c62128a260c007080e100c1f3853b02aa015c02181e917b221744318823154220c412084c10cd605b60b68599124616bc0c88d3d101a227c49c44c1982a1894698894f12d22cdc4f8430d8dce33ec3738303023e100c29d80570dbe101c29c84b70dca0fe41f38099061a001c0aa80210086002c0f48e1317b2189442e8823154209046988e08861b0a941868a84896f1b7c181811f01320fe42b887a70aee15d40b3800a8947255c4b889ef141a27e45438d3088ef0f746c2411f8dce047c36f8b5a823f1b9c36f811f051f044c44d41b983c21404004411f823e02ca0b6c9ed12d2227c4f8411f82da047c04c86e50a7214dc6c583030dbe06e40038d6907a21b9c14743d180ce119469c428f800e0a4c669844b0086105421b846710d219ac0f48bd910c627747048831157507a61478a068373026418181e1061a14040dc411f81321b9429b830300d20a941498007023e004437381e8823f02640348065054a047c059430b861607ba08fc007060613b422580a5023e1b9c21b41e9886e112a0b6c16d0dbe15c444d41ad87fa286c4ab416d8a6e026418184ed014a07a40b3c6950099026629783030dbe06b404c8a01140e25c437f816707ce101c37289ef13ea14e457c8a0c81331b7c1818167080e06b404c84030a723a441f386e70bfa217437788111135059e25b8099835a0c0c36f816707ce101c04c8a01140e27bc2cd86270a721dd473840998606059c20383e7035a14e437289f51d2217f442e86ef1cce11dc79a87750131059e0b3830302da362c0d683d1000e1db2247c1cf03dd0f462ed876c82db06b418184390dbe138c29c8e671d220f445008a0713de255c50689711ce20cdc439883d0dca27e433683b302da123c25143d1835a059c18186e5000e0f44696852b0896129625283e30de10f460b3852d1c3206b40b380d10a5a1b7c37285391d220c0c69c8eeb06f21b9c09c872707a21d5425680b287a30f4470444ad85fe2e6a0d6c167035a12b42c286e50606101c6c5853706a60f6425984e9041e06e2256c6df098228044f78a070c4e278c181843909c612b2260c1ad02ce0c0c26083f90806362c27582311dd2042c0cf8fa1114513060d684b78dbe2142259c38d1f1d06b618186df035a101c6c585390dca12dc5008a07141a27e459f88710ab63a94259893a896f059c0d686e50606101c6c584ed096e13a408580a50a5a34b4252844b089a17cc02244b7860606b420384ed012212dc260862512aa0b4414a85c1030a2a4a260c16700da06b418184070dbe12dc37285371b1635a41ec85f317b2130442e8aa10e1a0cac190820f040a06e600681b889d301a41818407145a1db40d082090be638d225bc6e50a72362c1818407140628244fd85a10cda12cc417893c896717cc3b641ad860610e436f84e3035a280450389e313de189c256c539141a1b944fc866d01d2211c35184b709471bec2cd8b3f15f221cc41e859514d50f661c78109194d06b636f81ad056509e608481c98dce3c420d6c6df02ce14e40e4865f004e1b944fa84eb06060fe41f38e670a6e14ec23b827907b2019c37384a30086144c0a081ad0a59128e4ff8bd910ba208c55085ab167e27aa1ecc16700da0f6213cc06900ca09e4036887100c213a43864477940628244f88e7512b1072636f81c905671b9c44d41c989da029437282b30dbe0c0c0b385390392399c6c583d90dce11dc5168e09112a0824251838714361bbc42e8aa119561792251c72706420d343aa4477895a128c2d943d98a6e059c373805d0a5a))) (q (q (ReplayFast.packedGroup 6 0x143958737027f140c08d411f871a047c12d8321027e055e1ee85c2827f009c45d823b0965047e1c68027117612cc102884e823726d44d789791362043637d862905ae2caa083c15f069d022604480b882030424378408980261bc2007c4650112188c1e8800f042d014e339805281fb1cd46de40e787aa03960be81ce81a30b444a4406d8352017617c82b480a70704679404f81460c3a014c99f07e227ba013c6df000a299a012c32f0ef50086352860d002b09a43eb40058a5e0014012867d06061b7c076853b1b16212c00a8735005100566c58005004a19f429d884b182a36640138539002a0084027805f06de18740bf8ad0809f0c0c00280250cfa1b7c0768d8b0a76212c02e8027009d008600a8303000a009433e86df01da362c29d884b00ba30546cc80270a6e14e428081b90042070c01c84eb08a100566c58005004a19f429d884b182a366436f8537002a017c08086e70b0a226a00ac025000a009c029853b1096005202ec4c508ca141a00ac0050cfa14e41d6861d002a23a46b98d2903f213e2029c55f0009013e0e488fe804f001401285370a76009a014c2890d8d009e4258e9a804b001429c83030dbe03b4012802700a6102c39a8029080e0fe4201804f1b4a0174296853b1b160a24571806d02363bac1e540538dbe0acc01280270a76362c29b830300520fe427580210dbe001429c80ed00a61a0c532868b0d1214b4068811b15b633fc164836b0dce112443887dd0ed23194377809992e212844c44053804e362c181802909d61b7c00280ed00a6131423b82a30d91014e01280270a76362c29b830300520fe427580210dbe001407686f100a6019437281070272017c67f819f1c2e086c15d405387f2014c27585371b1614ec0b8894d01e211dc13e84450d91008636f83551dd208c41ec82b7034a067c0858171061e008401a80f08053009c5108cfc804f009436f8303000a03b429c8029080e0fe4201802708161cd4027805d0a5a14ec6c5828915c61c6c08d806d1e12017c1e68dbb07961b9c10d823b1c6a0bfc44d405d8e6a299447e84c515c61b141448666809f001439a840b09860e1c39387b70d1209e42964033808603c2013ccfd005214ec01984eb06060fe420380250dbe001407685390dca009c021804f00ce131404c815708a5013e3788053013204e40784033860600a420186df000a0094076853b1b1613ac02780fd000a14e4373814101ae1ed40fd4029804a1b7c181800501da14e4014805d00661cd407286830d1214ec6c58537051225341c586e70eda226c4fa8b591d22057c27683cd0796024416482ff0656047c07381671efe18b470d40e792ae2834148887881cb001439a83031bc214ec6c5853705122b8c4a6406d875e2532019ccfd1b161b7c181800501da1db418185370a76017401480250dbe001407685390066019c3728027191e010c0364075894a14b2036c0051b161b7c29c805d004e0a1c5ac8029060603b43738437002613b40e7809103ea07c407382c9030a386c07288710fa20ac444a4033860600144a68033022634e202ec029004a1b7c181800501da01d402e8735070e01b439386891b160d341ec820f001a070c01c845080eb1b7c002830301da1ad455f405d8dbe0174159406d800a01b4181405d804a1b7c181800501da14dc036804f00b901b6036810b006614b202ec025000a0c0c36f80ed005214ec29c805d098a1b9c22a80d7112a3824021809907fa02440738e1b0dde2a8c183405d801a23fc00586f11f420172027c109071e32f2019c4c5006500a636f8005004a0c0c0348065081614ec0278075002200a43788e4501fb0acc04cc171027d01d6027853b00ca009436f8303000a03b469c847f0dbe0c0c00280ed00ca00940278d390a76043425286e5081614e40138c8f0565009e04c8026809f00146c5827d004a102c34586df060603b429c86e5071a08143738267036a1db4259832b113613b404880e71436013c0218e0900ea1142073c957141a0a444c483fd043101d620a80fc804f0a4403a4025804a009c05486df000a0c0c2ba857700121a2c0768d8b04fa11dc38b86c6804f009c00285750aee0094004868b0dbe0c0c076853b1b1614a4275827d02da1cd41c486c707ba0f2c1e3808f01ce2db20b6c6df0ae2226c29d849b000a14e401285750aee00241ad8e911b1609f401384eb06061a2c2b886df01da04fc05d87170e461b3436384450466335413382c9036a13044ab8971141a26241ba8b4e82ab010c0f840ed8bc201aa03ac95712e227bc4c489f9167224ea013c0250ae21b7c14740258aee15d42b886df1e260c0c076840307f200942b880050dbe1a2c03084eb0a76362c13e819f08ee3b3401386c9093601d42228f1e81db16e4012c5770aea15c436f8f13060600941fc84070dbe001429c85710d16018429d8d8b0a5213ac13e820302aa3a4407686e50e6a0e244ed806b13ea1b1c312816712ae25c44f78a0d127633dc4fc416797b2217c1d840ed893603b444d4155871a3e8a076c07501e603c40218308804b15dc2ba85710dbe00943048b5e804b00141818025012f17ac6b44025800a1a2c36f853b1b1609f4372806b004a1cd41c486c707ba0f1c1e58b6d01da13b2012c303000a1b944fa86df00d615c46c5853909c60d6c74880251152) (ReplayFast.packedGroup 6 0x29bc45d852d1b32318a014c005004e1ccc0018029000a009c39b872b00421b9c027c6071d0e358c074804f053a3d42027c2d70dde21943b7885b146621743f3804f0dfa0ccc1ba84ff16ca2c3c0188317063205e4041808c809f3d44074402993621b9c6404021800a0a94280809d0dce3a9a001c0270ac201ac00181670dca022450386890e4e008400387c7043900860b380270ac2000c0358089140e1a243938373000a26cc5a884d9023e283426386e513f2019c5008021070e04344c481c30052073449d8dbf0c0606ec16980d302360a544ab804f033e194c426404f80aa3df47748cc9009e213208dca911ab900a603581670112281c0018689004e131c08681c313de047c14880511402283437d800513662d4426c86e70dca27e42d0806700420a1c36686cb0bf210cc11e823f0052072c63d829512ad0226373800500d626cc4e284d90dca280408f8a0d0c521bec4fc85a1023625c414e8088823701ac3728a01023e283431486fb13f219b408d8989070e05f40fc8b3f106e048a08dc06b115200144d98a01023e283437289c513f2046c14f82a1062223640dc811f00d6280450686e50622271437d89f911f62364454813e82cf1b9c03580270e66281c50086e513f219b43958a0d0c521cdc4c481670c0224ea0b3c06b115200144d98a010006009c3998a070e5628344e286e513f2046c14a8957053a25c414f82a10cda1bec314848d11b2059c4388873104a156c41e83b3024607e40d889ef0352072c1a9810c8397001467088a083731bec314866d10e620f40918b4310e2156c2d283b519ce104a0d8cd310b4a2f7c011416780d622a447d8005136628040138733140e1cdc4c4872b141a271437289f902360a7414f82a10df6236409fcbb118c233a41a087790f761d5c20e866d0df618a4592882d0ab620e4424812304423d3208dc5a109b21bec31480898f4621c445e40038dce01ac01088ff011206c44b8829d023e28340028a011366009c4e284d90dca27e400085a11522255c41680030236262423181631bc22b1c33588b71275046e001806b004223fc04481b112e20a7408f80051366271426c8a010dca27e45068a910fb6009c2b081d7123a05846ee8f16800701ac01088ff011206c44b8829d023e3a4400289b3138a136450086e513f216843d18871141a281c0018e9881131b9c0358a01004e1cac50686fb0e66281c31480050e6e26244d989c509b202244b88ce310e21b944fc85a118d50226010806b11fe0e3c08480270ac20222035c6e7023601ac013856102ce072c3728007027e07540dc813f03961b944df85a1000a26940338395105e12e449641b980d6009c2b0816703961b94003813f0372075634487c6837304fc0b386e502da01ac01081d50a06168401385610dca001c2988005136218a433681b9105e369449582f30a6a015c14281a51b4e381c0f741d5800a26b209fc06b004e15840b381cb02da0014380898b027d072e3738167000a0084013856103961b940ea89a51b6e25ec0018519049614944c841d58dca00840b381cb03a907860d38a7083ab00146368503004e1584002809d0006092c2868525131d072e0b6806b02ce008400280270ac21c041ce813f039626944b1833306ea319c16b87f30746053c28c8ddd1321072e00280270ac21c041ce813f0a060274125850d02c237744c7406b8dce01ac08dc0051555043645d802680d700840b6800502ce043437281b103962dd4013806b098e1a2436286cd047222ea086c6e50df6009c2b080050c52043408d83870e4e19ac29888bb167e36442388873064220f40fc822f02462de42e189e882371a843808f630235059e373816683970014136416d8dce05b20e1c6550b8608d4365416d823e05b20d8c027071e1efa0bec7cf004d0086013856100421b94373800502fa06c457781c3136628044e289f9000225c426c85a112ae0a743c6886b0396281c20585811311072e14e86290fc22ec4671893b0656262413f82f307120f1a0e1c005004e1584010817d03621b9400381c3039607542058c8083ab1c0409f868b0e4e095c36684cf1d3d072e4d289b10d161c9c12b850d0d9a133c4c741c3800a2aac01080270ac21b940be8701000a06c4350813f07121c9c13182590cd6001c0328f730386335c41685030972129a0e1c0050386168433589a50a1a20bc4c7892b05e607d4021831a838718a45ac81b9038621740e4c6ef0a0603420e1caa115222ec426c8e27066e25220dcc961128e01645938c96836300140be80270ac20084372838d0e4e1b9c345825f06420cac0dc89b31402271450389f90df613645d885a110d61e3414a81b112ad06e601080270ac20e34393825f0642033c01080270ac20e34393868b0dce05f40028b75004e15841c6872704be0c84373800515560cac0138005176221c43b481b109c905f608f8a0d000a1ada0b6c0051d0d047e299802680431b9c01040e998662582010c6e5000a009c39587370e66059c4d98a01138a27e45068a071312136437d85a10c5200844b8829d09ea338a010c1670e2a0e3437289f91402009c3998a070cda1cac50686290b421bec08f89ef01d22cfc416884710e638cc41e81b5004104fe09f896312f630cc4e34167804e1cac39b873302ce270c4e0897b021a271a0b3c0270e66)) (q (ReplayFast.packedGroup 6 0x2ef44fe88cf0dc6106c4e44007942227cc318898d052a025421c855b0fa2209448088b1009a1b844fe859911da2ac40c98d3100a60fbc0c283e7000e1d244f384bb022613b404882af08ba0d1c4ba875d0d52211c55089d90e0a362c70880d3107e3df437181b51629034e4378aff1b31001e0038094809b28444f98631012a156c41282cd0dc227f42cc8ab1032634c402983ef031a0aac15483e707d20134003c113000d01364c6890111c222c43a4870d13ce21cc43a84bb16861a8c354867104e61d743e187570f0a03ec0a88118800f28444f98825012a1b844fe8ab1030a166421c855b05be1b8c4e48b1504ee2b2c0da8a050cd627640268d8b1b32001c7be883e819318cc6764095936e14640388a0e80b727f40dd8cf880931c4c1ac8898807b07d40f98285036500de17f804301ce07d201ac035095a010c17f80f501462b840578037007a057c02d813b09fa10947d0403d806e00d46d8803d022e010c2f3842b08a612fc02b81a5050a0f5201ec069006a12b40af82ff008600f42fd827507760f0c6cd8728807b00d402182ff01ea02bc5708a12806f00d402182ff01ea02bc570803717a2179c2fd811f13b215e45094037806a12b40af804305fe03d40518ae1006e016c04a804305fe00d4256815f00b62b8401b8117007a012202dc19b18ee002a024c04305fe00d407a80a3015e1ba402d85fb023e012202dc2251a4900f601b80130dd21b9c371857d007a0444227805a806f15ec000857e806b0bfc02180c9006e17cc2fd811f02363734065811701a60d8406b8035084a2b7c15a80df034a078c02b83c507ee043c06e844c8247122c2a840d381a6048c087c11b019a032c06480370bf6047c08b810f05fe010c373813104fe09840f684430336015c01a83f708be2daa098cc8b073610a41a58327041a085402b803507ee2efa091c0d3006e17ec064811b0be6373406680cb0bf20bfc021865f026200d4091819b1d02103c1b68c7719161b9c4db8a0f0aa612c42b28df48263045c08d8dcd019200dc2fd811f0be6010c009842501ba11341fb8da500ae06942218ed3039d045e17f80ab02ca2e4206ece8107ca11e424e846c81a7046c06680cb05fe010c06e8123084a11346f182ff022e2e440b280d2822f0bfc05580df022d048e01a819b18ee322c214844d097e3bd206ec11b019a032c06482ff0086037406f81650246322c06983f7006a066c63b412380d2362400983f7039e110c02b40dd8236373401b85f3081e17ec17f8043172202ac08b83f70dce26dc50780dd1be9046e08d80af09da121c24f411b806e17ec17f804302362ea466a411f800200f208dc0370bf60bfc021815f02922e44055811b087e284c6aa8ef88237051c08b85fb02360c741fb844d0992284a08dc147022e17ec2f9801301ba284a086c4d91371037626484d30899035e0cd836111a500de06482ff008600dc03380cd02be089467f80d70026349a06bc2ff006e057c5c880ab019a0324021806719a604440d2848300ad00de01b80c905fe010c05780a30156037c074831d01ba114421280d681d3004c0cd819915ae002c06b84291a49037618e83f71b4a015c14280e881930bfc02185e7021a0324645842b01ba028c37480d68193179c17f8043038a03240a3815f00be2e4421380ab08a6114424081179b4a060402b410d838e09fc0fa40e98e5201a4032827f03ea1fac1e240dd85fe010c5c8845308a2059424080d39b4a375c02b403785fe010c15b803703ea0ef45c8403785fe2e4417f82b903ba066c15b849f008605ac0af83bf01ea010c06981c70baa00dc25f845281a7073c0348263090a1c0c27d84370022035a068c5db0b7502d62f78d68813b0a341298257064102662a38188811317ec08b40838a162482038c0a113b101ae0998131058500a60008a10804f008c0ff860e80430004607400f8002283c29c8002800b0b5c6b140039be2000636f80270ac2000c00780710042009c2b0800300d61b943738005023e00a400089570a62118c2c6808911fd01c601080270ac21b943738005023e00a4000895712e20a7450686fd000e26cc4e284d913f2262463387db146a026449d8d8313de16644ef406b800a00844d980270ac21ccc39b872b140e2624506802912e21bf419986e50dce2d444fc800715ba000426c8957053a319c3ed80991b0627bc2cc863101b9013e16a891c8053008400182a50b0d008600180270ac2003c0018029009e009c2b086e50042001c373800516ea19f445d80598c8a229c363404f800600a4002811f004e158437380210c0e05b402785310b1a01ac041872100b23a9c45d821f011202740e48b59025a19ac37e860710ba218c55087e7168620c40388503112603444a488610fda0cdc3b38bb50f361eec6148200813b140c5ee4089804e158445d81630b1a1b940028da507960f241428235045a08e41dc82f51c6a28ec18e80b5029901660018029000a047c0418721004e158401086e7009e1634298809d02c60164377876910e2022202cc2c915da0162044c003000a009c2b086e50042001c45d816d00d61bf459b87051666251c31282e51355020e0138561000a008408f86e7009e16346f0826c80d7001401086e71ec9008608f80208053000c01385610052003e0348693001e119434980270ac2) (q (ReplayFast.packedGroup 6 0xa0c36342a9880613b2152c21d0e4d07ce37081f28287058c0a142a19bf2231c10e42998caa37ca148c5e7023d0a3e2ee811e84ff0b441a38b28836f05ac3a581b684bf061412f426d831a09b414c427b8bf20a02030c27b00c109f633e8549113238ac0ce427b80023a4a136c6d30dae1b6c273420f984216b42d5818d041d07660ec8c9c81f300043bb40e581f203920bbc00102ed061e36c8186842f166410b410b80020ffa065c0cb1c9902a6000868c80bf02a402f40a5814a017a051c0a300bd02de085805e8023004405b4257879e095c1e44227844e00040508a0e844f09b43768227178509b600082270c9609b413ccd8b1c3909b63258d8b000200bc50741038206017a133c26d04ce028213ac185187909b61138001141e099c0008df504d909ce0058aa7142509b600089b684cf192c6c5425784ae36d2131c2950b320b345ff407383760b3403940d781ae0da20e3c1c7141509861c383c884bf2b0c15641ef815e1bca0e6c2fb015e3ab437b82b880c70284370822100c6073400086e31cce27d4271816d04be10e4382887110e620942ad8b43107a282c4fe89f303de236a12fc00100c627244f38e67036328140d88a0a844314bc05041ef9a62085c2ca41cd80c600a2059c1cd0a5a3ae405941cd8022019c1d741b193462cb44fe416d82da00040318e5c82fb238c4eb416d8dbe2762090c261039904763498695001502760a384fc811f2f544b240458dbe276402285df0a7200ba043c08f00bd011636f816d0cb22dcc08e864115e61b8c131811d02da190432c8af314961b8c5b980450d762ad4094812107ba195c39c86e1010e0adc65b82f7051a01a46698366810f03ec04381ef06cd021e65e80870139050e1c583ca80c3367c4e8404582da2ad4094865916e604743208af307ba195c37181b102860184110825f06ce004c022841106c9050e39c81b10d9a05b432c8b7314961b8c08e864115e62ad4092812107ba195c312826302861b8c37086df02fa1a7c12e859284c71ce42908366836305b432c8b730dc604743208af3156a1ce40d8826306cd05f637186e10dbe099c1e7817d197a164a133c6df02b9098e0b6865916e6292c371811d0c822bcc3708ab502420f743128739098a14840a180610442004c022843708a1050e37180fb0dbe1b840f7832306e6050c4ad41ef93ea3a4c5ac86dd0fc620a407c81ee84bf0bec15b41b18dbe0f7426980130df201840ae416d82da151c2a5834882db1ce438981890e721b7c3d9411d8ca217a439c81b081170d5c54f8327011604740b6425b82d61d2c1e742598bd61922125c001125d09261418389079907ee24583dd03f5090644c83631a990526710814909520fca091c1230e2508d64f98001139908b60558c048367026439581b30e25029e053805e843b15ac10e4225936e00044d3422185fa36b203cc3c9079e095c03c421d8ada002a10dc3f30952187210cc67f0d02002a10bc67109221a8a0bec06702f9050e4f989fd127e0b340a1420f8eb60fac3bd41c58bf2071204ac6410cfa02545084143852a23b44408a4e812b19f433d863f0d0219fc00583dd027a050c35786ad0c2a19ac312837313e627f42cc820f059202541c98975053a085c54c8a5f127d085e4ba839313fa27cc4ad8cf7127e0c042188c96812b1a0430a867f0016050c3b84007800e0252107c3cf064e0e4a105c48709d9081604189e68407138c0384201864e0c840a1839881df03bc66941ff8a7600ba0fdc32308e2048402b41f3805e273a0f8c2950e5d07be4fe898d127e2da44ba41ed842a0c9a0f4c90d0a2d06be11e81ae8103020448e8c891365078e1c2800a83bb015c2a882851b4d076e374831a83b3122c015c2f31756369401541d59e7a07542c786e91392283c0ea81d90bc619ec364864503b5076635c82870cf6076430d41d583aa0a1c50786e91392076e2818d79136d07560ea8a0e83b3359c4ec41d58cf6178c36684cf13461ba473741cb8d0e1a1400541c98e862a541e441c78002274a0e2c1550615070e116807882a3010c0a84039884a00e20dcc5f3084506de17f8aae809301240d9c5490cb506c62dd848703b506762a487d882fb01a41cc417b93b2018e29c80a080c301440948c1c80bf018c030805f001505b61ab8d93199d059e5e8870282bf27f400089ce8033216c51981bb05b6218c41885c90db20b1416081370b4617340db876b0a1a030406181d90eae00640bd4151899e17e4229414d851617e45c0400b80121b7c6e1400982a223fc6db800b001a00242818855029a228a0a8c6e71b8505362978b60829301441068248827f192c6b0413389be169c3fb40e9882a13f2072c04304ea0c140ce806700ca334c3618cd101ca07da065c9d91cba362c33d80928073010c17c80cd019603a401c40778b2e049403b413187ba04ac24383e115ce015a08dc8f300022402087c001021d04660288554804b0cc40124117864e0c840a18a7a8227237c508410f939a275c31689d0821b22d44dc40fb821a269a073c069051903760dd84190ce2173206bc35508062882026c98d12b633ac508402b996a015a003c2a70ed23b7c14a89f3142210e42ad87d10056001c37082cb067e27f41568599030a064449f86e30bee2c544ec81b503de0a1c6c540078ab626340038a0b0dc2) (ReplayFast.packedGroup 6 0x283c01e86ef117621745508b3f01ea28142e1843d030a06ac11d810b0435022600080110112283c065895b0c2e055a065c001002202240658a0e811300040388089005d032e06582a7000205bc0d089b7011207fc72341a18002032c6fa816f800205ba065c0010022263419f80cb136e00bc507851513ce14d413a8a708197000429d808914e201c40c28c3d141d0046000809b002226343708a0f0342279c06b85d7057e2844113895b0a2a0a5419f89b70a76032c12f8a708343000429780b5936e1b8405a40899b1614ec0f04011800200440d08247044e01c42f8808903b2315a123c2cd0875089e0008a0f0342279c01e85d70c2e3a7207ac00101e9068600088bb0a5e14d40d589b70b86099c3308063016b283c281830e8023000405a85d70dc2283c008816f8a5e05bc4db401180021b845078011124226a405a85d71b1614ec53881a704f102d600080111242089c0d085391b1600f405a80710be20c0402084888343000400881a11241089e000852f034306843708a0e8343000455c416f800222ec3a582890caa1b3c2678f44802f1a440054011800205bc0388a0f0022282c76f885d1542005c078c9e719ea00f200bc001117614cc2978a11040e2cfc1a68a05044e06842e14011800205bc038824704f222ec29785350e9605ac3b682890caa29c400b86cf0556051c267804709aa00440784279800201c41238a0f13ce391c0ff8c5081eb189413380f483ff362c29d876d0caa0d345388401087a08bc05b832682df00042ee816f0a72362c29d852f0dc20b620b7c0010dc2283c4db85dd02de0cd46f4416f80021b847a341298be2047a04dc0010252099c04d8a0f00c6198437081fe82af22ec13c409b8002026c16f895a8253000404d895b0252170c0d388bb1b16055c16f8a0e82af00040b7412980e224fc1738a0e81370b24000812902ae06ac0d48a4b117601c401e824706160cbc1ee809a82af055c15e4129800204a450784f300e104a609480010dda0cc40d58a4b00ae22ec2458487007a091c2dd43318592055c15a432f86160d541ee8da50f72170a185c2c9056d0c0e16d893e85bf00041538eb085b3069c538803c859b0eac15fc0010a7226dc29989e70a7e01c475042478bae047a115c10914a9029641781bb058a0b1c14e8380807b283c4f38c51141e279c62680d7007a283c15f89e6807b10e42718a0b01ae091c166885b1466218c418885d156e2a844118a110c62283c4f389011162256c0528c0f007a24fc603879905ce1b442ce822b07522e22052c3470e1900f650886311542256c64b897513b2208c50785231242010c17f8eb1052a029405d8cf9036a00f407ace5d0e0900f662a8a0f0b5217145588599023e061424b803c814b010c3188aa112b6325c4ba89d91046283c37480f513fa047c5588599060606145a280a5092e3842166ca0f13ce145429189b71242373476f4263870607ac2308c30834306840854247941e279c62889d913e6098c29b824684c73ad41668abe848f091c1338eb50cca0b343b64247941e279c6288a0f189e279a06bca0b04c639b44d182d91422283c4f385230a2a24844db82df13e6091c1f3840306160bf416480d71b0d0bf637782fd16650c2e4c6895b1e4a28bc37782fd8da2294a123c98d1442256c79282470ddd0b7e4c6840709da2884048895b1e4a095419f86d516510b6673689a304c628445078a0b13ce189431889f30a2a26dc62c8abf023e2762166c5db023d098e4f38ea104c504c62768131081909de3d7819684c7300c4ec421b927e01c44ba895b141e0b9c3c842079ede25d2101c6810c3a081c6fd41f3967e27020bdc4c9080a1152039c21b0c4101c603981f3016a01c2039c1f30406256c3708263131a05ec02285f5142200ee19f89f313fa166449f81911a362a3c3e983e70ed620c403988cf00761054228417b84c6263403889f30dc227f449f820312b6282c138817a84c707cc038820312b6098c03182771b3a284213bc1f30406256c1318a0b0dc227f449f89f3032218c4558882710e6325c65242638bea1d1c16f42038dc2080a102c50b1391080e371820313b20bf40178d8b015e2b3c1b442039392080c10242219c42362a0f9c203186906c6057830a82f706ec166819104c6307a0b6c61d0c4212a4234415996621a72031c17b00e212545028a0b142218a40d8887316860b6403182211345018e19789b7140a282c508862900c6256c0b686e303e605644e4422194162c5c4f34063836221c42ad8a0514161b8437189fd139209dc75289a3127e02240314203844227620d8c203136e1254505817b14222814314833113ce1b840d84331840626dc05a8a0502f628445ab89f2865f02d403141b18362093a031c06313b1092e125893e85b31b840e382d900020cba16cc2d913f90cbe4e7866d13a10c864318831119d0c7633d861c861f1ba44e4422b868a08ac64c430d86c2095c15a430b857206ac55482b6860f252c000895a83df1f7c527419b8ce60eda0b0c2651b8903de3188ce280730be40f74009884a10a4021803901ea03dc051816103362b5c004430599b61c22181c42507f2323a087c10f11bd0bde3a5828b099e354216ac4c705a90bae2b2856900150b5639a88ee856715cc2b7800a821f1c0408742ab8e96072c5e481cb0016))))) (q (q (q (ReplayFast.packedGroup 6 0x5fc0b58dcd006a0bd4017407982ee018c007817f026205ac2648a8114221bb401a848716520cac0d085ff04220222007c079001e37342a7407980f2003c6e686971335037e000806302ee00d417a86ed01d501e606f807881d710542168425011203ac08f819881d7028c6e580f281bf018c3748177006a132c37680ed000209640448415090e112a03cc00f0dda000401e400f80c605dc01a82f50dda0d8403c8001097a003c56f80eb01be1ba408f816509fa0ad420a8b4b0111059627b8166801f0bd456f806302ee1bb4007836105ea0ad401a8b4b0ea612f418680010dda292c387819f0146109451d86e909fa047c07084510dde0f9c42e8823161101e61b08dcd03aa01e2044c3210ddd01e601a80631b9a01e41b082f515be0ad405585510906121c23e86e900c605dc01a86ed0dde218c4188089082a109405181a3119d022622585ff03460f94051407986c20bd403c4063806a0bd4044800103b2018c1b0817f00f31cb40ea81230e26059403c406382ee02240ec86ed00c6284a0e1c2530385018e00081d9006a0bd40b5873700c6078437781e7026221741958aa10e12275a0f3c001005d07861a5826083b302bc71182a91b4902264ec80891b160d7471140898112285a0eac741037a048a044cddf011207364dc81a58a06269a0bbc2db02ed068617a82b5056e06ac0d180a313360fdc212847d07c902260448e2280c71cdc0b580630a4901e61e7823900f100be017807882ef00d40bb892b0a2a24c40bf816b0a0624b417a8037127e00045408737005e13246d28078806f133c6fc803705d505fe0b5803505ea1d0c120830c82ef00d417a80af1c460ae411d8d8b125d05be608859682bb290c10a836e82af232c00088e0829b0a7c33b4131915e275a094c0650401045e000854903b904463138a8a821717e42678281029a0bdc145868900160f740a140f585160bfc66840f186a207ec38940ef8be635a2065cd11034a35e204dc541005502560878b2a811315046d2407b88fa188202fc921000e2ae45074003812a01ec04d80cb000614bc29d8d8b0a6e02244ba800703aa19ec00d861d040630546cc8da502fe017c15d40898006362c10f8537002227cc003809b0196025403d897513fa047c077893f000e283c45888e112020a7416d81bb1de602245948df708420df41bf863b067612643c340ef851203bc6d282f3034a36cc798848e81df026c0038a0f12b60cdc7588b288007026c00180ca81cb058c2c882191c95033e17a825a800726dc0038a0f0006145428c851d13ce268c1ed8920819700444f98701000e283c505803d01962cca04ac09b000e283c38086250112025401e80cb8a5e26dc28189c90dd200741814095800e283c42585350a763872044c0071656283a03dc08900f60e0c0fd407b811207ec03d8007141e0e146e18465012a21a4311831f0a5a03066c58002812b11941c2808904ce27cc0038701012a0fd4347803d0a5a27f445d80b70b32042a03dc08904ce27cc0038a0f042a0304537866b0196370c10c807b13fa1664417801d127d032e1c28f808183184c23281e3179902260448c7d1996098c1c284651b85022604489b7000e283c0678df48137230c70889d9013603bc06580c11996033e07288ba81971c044618e11013603bc4ec80cb0da203c40038a0f1096033c5c983831b86119403d8a6f13fa007433580f481e32764461809b019e1c044ec8e1104ce230c04d80ef1096032c36880f11176042e0038a0f1b3211c433583831b861a3c00e89fd01eb20bc49f40f1816e0c9c119831281df14d44ec40e5869a042a065c563070a1d3a04dc09b183226da060c4611b22015c131822b1782042a050c2f30f1d026e4618e110e02276404480070a5e380c425803c8113098c110846108ca3644115800a81070a1402b4073936e3a54003c00713b101c6349800a80d3140c4dc406384920872026c5991379011628689b8808307e4039403785061d2c0b5825b079a0f746e3402f80aa01442ab401d8002001c50780f1000227f401789c9141600444f98599000e283c08f88e1023622ec299852f142226dc318851d0a3224844d1803712b63ac476f829516661e0c17e885d10c6216c4618e11030a00741f38ab7106228cc24b8177009900de02181a505f2002408880131a4900be0008007141e13bc5bf8021000f000400889f300e2001c50580a10a72362c2978a1113ce18c401781cd0dc2256c4fe8041104a34c41f384ed0122079c4c682850dc600dc4e44041800200444f98007141601c4050802f0dc207344ad8539142218c42978d8b10e232ac4c68285049e26344f3807109de00de62985fb008600dc03480ee805f000449080a10a5e279c3718204800f028437080070a5e000403889e70bee1b8c4e480e50105001e000801113e627f42cc80711b160a1c29b8045142217dc4d186e3139200bc031895b0082341c003898d10e20b2c5ab8207140a024c106866b022e2b2c098882d01222adc02640419392248402082cf018207d40da8d091629018e2fb81cd008211aa017c07105f60572008c0010022018c01782bf1421018e000811f025201c2017c08900020044065809b005e018c6c58267034e170a04dc0010e02026c507803d0dde22ec42e81a7154203d42e140cb8002282c380809b00e2) (ReplayFast.packedGroup 6 0x2c26385651bf100e61c5810680671ba408c40218a222442007c6ed001e1424509803300721bb401080b8807314e44e540338dda003c2848a131b16272a00dc04305f200d401c400f8dda226c5098a1f0036225400780af09da25ec1f3840708060fe401989c7009a24b472d803f10ba06145508ee910a5013602182f9007308b401c403f937a25ec16b81d10dde21744118aa10b5e16c42c0804d182e18944b186e506aa33047748753040100ce4de80af09da0f9c0c4853916e60aec7568477030a08bc72d885d104616bc0b68c1680370a9c14a82d1007e26f4019892d032230f404589c70a72047c07b8b730a9a305c326814912c6006c196853d12f5022e06c829505a200fc019892d137a048405686ef10ba208c61281350116258c4e089c30cf6024c09140ad937a26fc02681bb0249022e0c886311aee2cca019c11f052a0b4401f89bd0252049c4e186ef10ba208c1f3804301b2022c05689bf009a34c42d781250c6206140da89c716e600cc17f8c708253024404541278bf20f9c14a82d1007e26f406c80ad137e0134377885d104616bc0c2808b024a06d40aa82870245049616886ef10b628cc4318831052a172c6fb82c119f2094424c813718961e540bb41239b1626e2019c97b05a21bbc42d886514661dbc092803301760504093845706e6048a092c97b00a2053c0b8813d027228ac091cca712c503de53c86ee8117022c4df80ad8dca2722045c29505a203dc201808b0246015c056854d024a271c5c8825505fe25ea045c29505a200fc4de83e713861bbc42e88231a6218c404589c681ef1bb407b411f852a0b4401f89bd09da024409080431106047c22a8d230906015c1498123850e0b4414a86ef0ece21741958ab7056206141ea897b067e271c4e486590fe9048649681911525047e2768091052a0b4401f89bd0dda1bbc42e8ab70562064449680f7852226e201fc40709da220c0488d690bd6270c377885d15422adc01f815a811714e44dc403f8cb60e9c0f989c6804b27344d3802512fa00fc4eb89d913a6018c4ea892f005e0b6c4c986ef10ba208c3ac86e5139d00fe17a8361061a06f40b58122804b274c497806313aa27344d382ed0dde2174431886510462d0c3b7811f01ee0094195835717f20dd44b240259396225c389819d113218944e8823d04662c8c5aa8c790c5e19bc045803f12ca204c012877281ef272c497806313aa0bb44e986ef10c62d0c42e8aa1139a275c31880f7164625943358705018b27640be80c50f8a0a9208fc06317dd04661f1842f1e71031638089d902fa22bc1c7838d00161a4c246838712fa0dcc44b86fb0daa1b4403186e50dce1c644ea89cf13723bcc4978119139a047c0e380c50349047e31f85ed0c36127436240c58da21b5437d889706e62764457838712fa0e3c1c6800b091a018c4ea86e5139e1b9c4dc8119139a3bcc49782d70dde217442d8865156e28cc3b782c30582356408680c5037e070404e817f12961eac19f81970559046616b8d7f10ba218c42d8865104620c4519876f05860b040f080c3018a07042d2817f02ca1eac42186790c621e0c6ac8d5703f2356a080c6e71371026604c87d881cf23dc204802a81ab052c25540bd83de3a9205cc055023102ce6a5808681633b4c7c7409d815e0be40d482b880eb1c4414d80e709a1019605880bd00ad00ee0008065021214bc059803b0026040404e80b90296051c6c580750a7214dc1a98e5d04620c9c057822f00c60ad427e82c9123e0254507409d8a72018c080810900ca035415980750a6e027465e410180760b842338d8b041a388411f814481ab000472e80d50a5e02cc0d68a0f012a386a06ac03b002604041c280d482030e1408485371b1608344664067821e1c1201dc109194214e40598d8b0002329c1c28101041a04a411b823b07ba14bc0a3853700ca019c03187510c3a19ac01d8183036a174c08f86eb02b204841bb829b09fa11040fb82c901f3283c4f98df713f900ee08081091b1608340008ca7070a04a41ee861d00c614e40598353046e08ec297837300ca061c37480f9023e073c0fe81c5060e079401d898c830f0004375831d01ad04060338ca1020102ce084806301661fea06ac10901a902ce05984ed0212362c0a383ab1e121004133843d010d02ce08483850296362c0c384eb0eda047c2ed80b3051e011c18486aa816704246c584eb0eda14ec68b80b30ba20e420c3c537046206ac6648a9d09d60a3c2df40f18e5a0e1c07841578db2216c51982db0032061c1288176829b2894057820b1b0d013602689be8237055c0a640a582ae046c052419b82ae046c0cd41f98236055c107402582360092064c11b019100660ab811b003107d608d858883cf046c3ae41e182ae046c6b741d98236055c6f7418782ae061a0eac15709b506860ab87608333055c3af417f82ae046c514417782ae046c3c441678236055c3c2416582ae046c3b2413182ae046c3bf40f382361d8a076c11b0f01012e08d804a81d7046c3be40e182361dea06fc11b0ef102260ab811b070101e608d8a5c80c71b7c0034037800e1baa017c0630dd20bd4031800f006e05ac01a86ed005e047c2988da50342037c60682b7056a03841cb8256805f0bd4031800f006e01e41a5802e80f3003c03c8da5005f00bc39b89d8805f)) (q (ReplayFast.packedGroup 6 0x1b9c4dc88970cd600644978c7513b21b9c4dc806313aa03bc0d2407d8106022c03e89d68117152455a407d81ee01f4041862500c62cac4ea40838106264c3a5808b0172024c4ec408b8106264c26782a113b1020e03189d50106275c2a18aa48107020c4e880710116273c34189d8811701f403189d50dde01c4335886310622b3405289b8810701c433e89d880e3022c4eb80c3017a01c404189d30142022c4eb874b0042252c42e8c2312ca276439382a5118e162c40f40bd8106274c04589d70186217455080f70fa90286195808313a6022c4eb80f700fa018c59489d4811701c404189d311ea1d2c04580a1156a1aec40040a18e9611bc36086bc8107020c05089d70042252c03189d505ce0ba405e40838192274405089d700c62754010894b010624bc377885d10b2208c58e89cc8107018c4ea808305fe24444ec86e70219020e05089d700e2151c04140c981422fd44eb40a193b20284038802112961cdc15280c30f8a21746118964817302e448840c380fa0322041c743152a07241e38169010501c601080ff00e102f649789110e86150c2a488990a8e0d8c0ee407180e22762047c38303c501c61b9802112960e1c1c58389052a2594005807117ea1b944e889cf011e274c05e892f0e6e1b9c4dc85431132151c4d3850506c6045c488408f898e022a038c0211296275c611885d0191008603889d30e96047c07b807d00c627544ec80e7125e02b44e781bb0dde2174431885b154220c4519808f01fa159c10e89b90d160a0c06180cf004103f639380fd0cd638cc4e8408f86e60e1c04740e780c6275403889d30e96276408589930dce0112061c32b1b4a1c1c26686251c9501c603889d88143018c4ea807d0dde217455080c280e3047c03889d10d4202844e6812100c6275403e8629165501c605089cd0d42039c0388964824322bc03888e28143018c4ea811f00fa0e74377885d10b6208c51986e5139e2ac42cc8185024222bc1a58a311926028439e412180c6275403e8b32823f275c08f81158a86269a086c511137101f6380806313aa0b2407f807d021a269c08a897d024224bc178814d1221048607f807d021a269c08a809b12f9045603189d505da0bbc088c92f01962442086c0ff023e04844be407d80c6275403e82db125d01f603189cb13aa30044e5806313aa2ff407f80631396275400d807c81ff018c4ea82d11295036e145825a8193018c57d405d80c6275416b88970c62032406d805d0dde209c5a18831037e0a7c42e885b1a6229dc3f68aa11466062c160837b0336240c1a1839f01c211cc35440c980c627544318d7e80bb018c4ea86311afe217441180db14ee218c5a18831042e091442d8a3315420b5c06480ff16aa1aa413789031956027c1cf894b032a017416187a9122202fc0b340ff8192018c4ea86311afe217441180db14ee218c5a18831042e34c4122885b14662a8416b889708e6240c22c8cab068607d40708a4f06f605fa06dc0ad139d032603189d505ae1b54599405d830a018c1ce832b00ba269c0658d8e81872cfc4e840a58dce2762050c91100c627544be82dd014228c415d892f11ca04b405286e70219027e4ec807f80c62754373800e80fb148c488406b8b32010607789cc805b0dd403189d50246217455b8b01030a308c4eb82e3052e0cb415788650ede216c519886310621f9c411802d06220cf41d183a117e624bc035826b0da21bfc030807d139a0f4c3238c3b0bba17cc4e7899300fe010418a407f822a04bc03f80ff0f421e74098819b151101f608a832d052e225c0c6807d04460c54097807f01fe1e7c3d0879b033203cc06483eb0b5501f603189d505c6225c3e087bd0f7603b406485ab07d6066403e8d0080d70cb403189d505c6048c432876f07460a5c42e8ab7055e04540168bf307420cf458087e7112e0c5c75f8175025e01fc121808d01fe1e7c3d087ad01e604c40cb84b50cde0442016c9d3065a0a5c188806313aa0b8c06183750246217442d8865013e01ac55b8a330ede2c041578b671a020cf41d0824d03a601f406d802c8247018c51389d48187018c4ea82e30dde21943b78a2a813f259442e8c2313ae018c4ea82e3052e0cb455b82af160221943b7885b1466225c04f89cb13b21cfc13e89d100c204cc5b38d011456075c0b980c3022a244c0d087a4813f048c03189d505c613bc377806313aa259419682e3052e1a8442e885b10ca2adc519876f16020abc0a9837516ce340419e83a1178e074c126807d005b00b404f87c90f2d048e03189d50b06003a07bc0f7115d048603182d713a9047e03189d50a3214744c9802f1221017603189d50a3a244428c8993005e25f416b8b3300c6275428e89110a32264c017897d1afe218c5a1885d1046225c1a18515045218c4368865d01c2204c02e8b2309262d5202ec32b030a017449741198002018c61989d4820f0ccc37e806313aa0bb459440e7800206cc4eb86fd00c6275444b86e70dca26e40af829d01ce092c16d8ef30dde0dfc44580190ce2055a073c0011372018c4ea80e7034901c61c3873709ae0d2c40c821303860a940a1807080d721943b7885b14660dec03583a281ef1c044ec88e30e6619f406240b980c6275428e89a6815b1b944ec4093899e231c10e8d790b2e0a240b182d50015022e21a8898807f) (ReplayFast.packedGroup 6 0x14e00380a100a6387204ac11b02ed01ce04a80ad043100b64c682ed127d0076039801c8017003c005802d0039026604f80c91b4a0a2432280e5079d025605b809515ea010204ac0950c3501460b58051011e03241a6818080a3026402880c881af1a3c06b4079802a01e206bc0990c3501de15382e700ed034e14480c9813e029402b40c7899e2d02062cda5099a37e2061c3230172364203ac4091dd216dc0d580748183168433a8a88817b0764779402d85ae0b4c016405180a21e4a010c103004102e629b8020816f041401040ad82120082054c55d0041029629a8020814314cc010409f8a62008204cc46500410256233802081271c040008bb481231c040008708811b1c040008b3281171c040008afc80130be40044083847e311a040c0550461002e005813a80ff192c172407d9ac60072014c88f005101e6758800680ef2f5c016407392ee147c4bf407182f20232031c063035901ae03180f880d3018c06b403d80c600f2004c0630011018603181da809f018c040403b80c607a201cc063063500ce03188c0805b018c49d402980c622a200ec0631311006e03187508023018c302400d80c6180a005c0631136006c71d400380c6368402789888003000c0be80011cb9000e01080011c9a002c084800d016e08540018623158a340c2788465011e0e62001c0011c9a002c00680b7042a14ac31080011c9a002c084800d016e00a41ee8b93000600e2006c063000239340058109001a366410c84671c4218940308029000e27cc01e80030a5e26dc28189c90dd200744fe80691cb100360318467000239340058109020a015c45d8d8b090e122c5268a1307ca0864019400b800239340058a97000e030454b84670019002e03180011c9a002c12e8323064e07b410688bb1b1609cc0a581470a5a34ac043400b80160004726803b001600a40398011000200a44ad8e4d00e601ac003832b0daa00b40388ca701220dcc04386ef0176216c519891880e70004001406b800200a4003806b00063c92035c0010016393401dca4d06a90046095815c8017018c0008e4d0daa19ac035846108ca18643098329064e3954047816106560d54005803b035a04ac01681df0022021c048807180023acc003401180c606b40008e4d1efa06d403980110dd203e2035c52d00c60004726806b11760fd419482130566303a035c20d064e08fc310400d9b3212bc1068e21047e0c940a28265001901a6368885d10c6208c41885ab07ce034a030c109020a119c133879303d6015c22d800a80bb018c77840239442121c0118d110ab20d543dc40538a720082024c53b004101162978020802b000400a4041816e008201cc11d14f500b60958370800f001c507402599820802011c0af1d59005600a807e8043005404f40198dd2003a00ac9d90dce018c4ea806900c6275400a8993014a011200ac9a7004225f403189d5015a273c16b801913a627642a189d701ee018c26789d51af2005433e82990129005600a87330b2e053c07b802112fa1c9c1b9813d060a01dc19f894b015e0a8c23b86ca8033018c4ea802112fa0b5c377885b1466276400c86e71372008c4b2802d03ae2da4088894a804719ac33689d1004225f42a18d7913ae04fc02e89cc8033276403189d5004225f416b86ef112e008c035892f00320402011c06313aa00844be82d70dde218c41888b7125e00844be854313ae0174020401593b200e44dc806313aa31d400a894b052a018c4ea802112fa0b5c0298733043a00e44dc80250092133c13d86e5125e273c0dd802310c6216c4188a3316ce33e44b287c513a232cc2d089d7018a031c3c6401580c62754010897d05ae014c10e80250092146c4eb80f700c20054377406180c2269c10e89650a8235e41aa84b280c3018c4ea803900d10056432876f10b628cc42e87e706ea0052029c02112fa274c02989d700ba273402480c31aa6259442e8aa100c235e459f813f13a1018603189d500720732029c0391372018c4ea85030229005614e833316ce2f3c18b81b5002900e62b389d8804b276403189d500e2274c02985670e3a0e344dc8965004a24bc01c89cd00c231d201cc02112fa00e408c89d680c3018c4ea802112fa2594016894b053a0b5c4dc805d0dde275c42e885b1466075c48883ed0132032c4e8806101f62faa012c06313aa00844be802d12960b5c0e8810713ae00e4377885b1466075c4888543004901c6029837300c627544ec871d071a259414e80711326133c13d86e5125e3bcc4e7407180c627544ec85670089014e0a58021043a0e62024c71f13b100e6010897d036601244a5802d12c9008e03189d5004235fc4be40218042252c03189d505a201f44e9806313aa02b44e789d900e219ac010894b073a225c377885d10c620c404189cd015237dc55d803900462744373811d137204b42d2841f052a01e427087f680471bbc42e88230326218c4188b4310722c743138cb10c161a9410b82450b6a008a01cc9d900e2020c4e680a900c62754010894b00fa274c05689cf0dde218c41887370cd6014c417803913ae022c08e80f100c1022e5fa8378807324bc36a806313aa1bbc42e88230326218c5a18ab70cd60e7444b86311906238c3528d3108e61a4c34a826903ce002c01c8bb71221020e03889d900c6275405689cf0dde))) (q (q (ReplayFast.packedGroup 6 0xd2c01a80db1329000e00a8002800b00240024003803200c400c800b00062412005c01f0016000c00c802f0042146416d892880430b6c495400b80060064482801f00320b24510848701bd000e00f80030032002c4db801d806a3d12001c01f0136000a005c2dd1241000e01e8019004200740058003000a0062001c01f0006032c493400b803e002c00c401d80320074493800300720026001892700120b5c6e44009803e05442fc80088073032c00f401d803a028400c401d803e00640018927009a0b5c00e403185ae2632011c023003d0086010803b0062011401c403b803e027c0648da50512033a018c0190606008400c82c9015200c4022804b009d00c600f80c501b500ae2f58b8e8043007c00c8021120a00bc5d04021803e00ac01d4019802a035400c802100b22e92010c01500b60184377802110ba2a840754021803e00c403385db00fe374c03086e919761bbc42d8a33004218940324021803e00c403385db01a216f420283fb0346015c0538021010e01ac05d8b1880d700c40338dd31ec9019e02d80610dde217455080f680cb0184377885d154201f46718f6480c3017c018801900c1017e017801e80b700c402d80190dd2017a031c617003d017e03e88151ec90066022801880b7007c0188019005e1d2c03b806080b31ba40184019803200c600a803080ab007c05786a680a7376c00f403181aa00c473289748067187430d80591bca17ac61b403181aa00cc4ba89fd14161bbc42e8aa10062014c4db8c5f11620ce407c80e1053a218c41880551346016c49f80dd0179016e01e809f003e36946864055803e00bc7c14053808a00f2019c031006626dc0698e1c806f2acc00f403380aa014c01b803280ab007c2a28d7900aa06ac3308ecd09d60192029c01f05ea06c201bc01f080e1a9c05c805f00c900c60188036801f0114007404b803e0bcc17b8083019100c606a80530062260440a8968806303540298cbb00b627f44db8975131a1664199829d0dde217442d88650062208c55087e7011628cc3b780d71616012c035807117a9014e4f9806700b603bc08786311416014c027801f0e960bd404c4053803e02a4087874b099e014c2cb806307820262033c01f00b600ea031c625021e0864365405b81aa016c377885d1046227442d8a3310c620c4550897513fa08d449f88cf0b320a7407a8c5f031e22dc52780e10932076202dc05b102a25d202dc98d0057007c05c802a803f0054003801f00c603ea00fc015000e005400f4043938614344ce401f80b62724021801f01ce374c5c3805b8dd2007e05f8079060e007c00a803680a3083406440298052224a021c50d1345007e00a89fd011e02a407f80150622031c1ce86ef10c6216c4188a33003e24fc02d81bb052a3bcc05d8137011203a42e6401f818e1bbc42e8aa1010a216c519886310622adc04780ff002a007c2d481d111620a5407e804300a2011449089b703e203e403380ed012e09da021c01500863b1405a4067810a03e403340ff860e0054377885d184625d2028c2ff00a1031e02181c6817f005406a4097837e1fb416280bf0335023e00a803d008701e400a804280bf1894077405382c61d2c2678a828087001c02180ff012e014c07d89b71b02031c02780a90e9605ac6fc84cd098e03246c8808f190d010e07f809700a626dc06a800712b625d461187db10ba14644d185eb0202017c4c68cef127e010c052817b00ae2d9c0d38287036a0552080c9b7000e034e28c89a3018f031c0528660818f1d2c06980c681ff011404bc0071c3a025c00340fb81aa256c4c6833f01f5025e02989e7012e3132049c0490cc1014e00a805280cf024c0704053803e001a000c00100cd00f6029803c81fb000413f40fb80022ca207cc00118c103de00085d88063000401840f180a6399a075c0531e65037e0298d8681870004674408b80021372042c001074901ae00083188037014c00d405d80a626d2025c001062d009e000870a803f00544f9801500a6007c06f803c803f014c00f86ef10ba2a840458a10803f039c02e80d501e2256c377885d1046227442d8a33052a007c12881c100d5007e02980010b321bbc42e87f710462a8406b809301ea012c40780ed10821f0407587ff1846218c418883909c602140898a0511aa16b41eb801f031a0304013408580021664377885d0fee25d442d8a3310c620c4350860701860dcc04782c1123212340df80850cf22e340cc40f5800218ec59540c380e6030a078c0e713f9022e045895a81af000431e8707045216b2045c08b131901de2f084cf00ee35e411f82390d9a072c0b1816e802f035c00b40598c3a01643638253051903be377885d016b2a8405a40e78dd2003c06fc04500b902d6000870480ef1d2c2f084cf185e35e202ec015000e01744d58077136201e4029808d1369017600a805d12b601e44f980df01a9017603c805d0a061ba44de405d8dd2014c03b805d011a2dd203bc015000e01dc00a8e1c80ef00540038225002a01da039c0b7109601ca03bc9f31e8a02d44ad8f8301aa01dc06fc9fd0b32000445886ef10ba208c550826d0cba167c5da80df03aa11d206ac053142101de031807707b6054407a80d5036d02d600a80b48003014c000403b807600bc4ca40e5805e28944ca4053802a014a050c2d717d9) (ReplayFast.packedGroup 4 0x1bbc42d8a3310c620c44d1898d127e22c40dd850d139202a40078a0508f603046a48415082e13f405d82c7058a0dec04a400f803e027c039800f0191006600f80af144235e4204880a8027002400080050036265400f8003001a00240578a21012601d2006c01f05f2014a005c063019100160008005003e17ac05282590c2e015a002c0010012000c00f801b0372001431f800b00e600ac01980a301660862002c01f0bd6096430b835500ae02dc0558ce5088d000606a800500020032007c3551ced0006004892700061bbc42e8aa101220004195807300a20c9a006c019132a007c00280190012006c057801f0006003c2768049017210347748057002606bc15186e9001a0a6a00cc0031c3a007c05784ed009202e41fc80571dd2067c0208080800b035400c801f0006007408780cb00120014077401d803e34140644019803200744ca400b803e01cc005401d8012008a00cc01f0012013470e400b842a07b41aa864300f5002600f82f5000600242e3809f0031002600f8003144a0054004802100b9002600f800b00060024512801d0043007c0178f44803b26ac010808d1361006600f80e50005002e00a801f0006289400e87308013002402f8047003e000c512834b132a2e940b5874b006e207c066803e8013007c0018a2505ea)) (q (ReplayFast.packedGroup 3 0x18a47bc801d1af1004e00280010085002e0068005004600ac5d2400580160024002800b000600b400680190012007c015832b004e143c6e4400b80060024016800d0c4a0054054809f0192003c010800b0162004c10080e3041213f42e083df003500360018009000200b40068015006203ba006c0150c4a03c4064820d001a0092017c009000900b60048001002a01a200fc06d003d00ae0dc801e8047027400f40218b8e007a00ec07f003d006e051801e80273ba400f400f86aa007a006c353003d002e0d5801e800300540004005924e03ba000c013000200144fe85d7001500160098009000600040068005005a) (q (ReplayFast.packedGroup 2 0x2449380ef002200140168045000200240058fa910ba00a4432876f1542249c0018015001a160c06c86250c6e18e44c6824b1d8a030c138809f002e03cc007812d015a1e94191806f168d0046016804500210036005802f000a003400a8b86802300140008b74801b002c0068005005a000402a80110026) (ReplayFast.packedGroup 0 0xa8007002a00044908ab900022484291804513cd000600a80d50016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449879 : (runProg 6 (evenMask 217) (s2449879,get4 s2449879 0) p2449879).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h44 h45 h52 h58 h59 h63 h64 h110 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u108 := (R u44 Z2223 44)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2449879 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3639,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1027 u5 5),Z4159,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1727,Z2696⟩,⟨⟨(R u1 Z377 1),Z3902,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1196,(R u70 Z1944 70),Z2836⟩,⟨⟨Z610,(R Z4013 u63 63),Z610,Z610⟩,Z1419,(R u44 Z2225 44),Z3158⟩,⟨⟨(R u65 Z830 65),Z4095,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1558 u63 63),Z2434,Z3378⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3775,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1060 6),Z1768,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z448,Z3927,Z448,Z448⟩,(R u57 (R u27 Z1232 27) 57),(R u71 Z1993 71),Z2859⟩,⟨⟨(R u110 (R u70 Z668 70) 110),(R Z4031 u63 63),(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,(R (R Z1476 u89 89) u125 125),(R u44 Z2241 44),(R u123 Z3255 123)⟩,⟨⟨Z878,Z4111,Z878,Z878⟩,(R Z1609 u64 64),(R u57 Z2499 57),Z3446⟩⟩,⟨⟨⟨Z164,Z3824,Z164,Z164⟩,Z1105,Z1832,Z2781⟩,⟨⟨(R u27 Z484 27),Z3952,(R u27 Z484 27),(R u27 Z484 27)⟩,(R (R u27 Z1344 27) u59 59),Z2040,Z2904⟩,⟨⟨(R u71 Z723 71),Z4049,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1496,(R u110 Z2366 110),Z3305⟩,⟨⟨(R u27 Z916 27),Z4127,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1630,(R (R Z2592 u113 113) u122 122),Z3524⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3861,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1153 71),Z1886,Z2801⟩,⟨⟨Z555,(R Z3977 u63 63),Z555,Z555⟩,Z1387,(R u57 Z2080 57),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z772,Z4079,Z772,Z772⟩,Z1520,Z2411,Z3323⟩,⟨⟨Z988,Z4143,Z988,Z988⟩,(R u65 Z1673 65),Z2679,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3661,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1035,Z4163,Z1035,Z1035⟩,Z1736,Z2702⟩,⟨⟨(R u65 Z396 65),Z3912,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1204,(R u70 Z1950 70),Z2840⟩,⟨⟨Z622,Z4019,Z622,Z622⟩,(R Z1423 u91 91),(R u44 Z2229 44),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨Z847,Z4099,Z847,Z847⟩,Z1569,(R u110 Z2465 110),Z3385⟩⟩,⟨⟨⟨Z88,Z3783,Z88,Z88⟩,(R u6 Z1074 6),Z1777,Z2755⟩,⟨⟨Z457,Z3933,Z457,Z457⟩,Z1280,(R u71 Z2000 71),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z4036,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,(R (R Z1480 u89 89) u125 125),(R u110 Z2306 110),Z3292⟩,⟨⟨Z886,Z4115,Z886,Z886⟩,Z1614,Z2541,Z3488⟩⟩,⟨⟨⟨Z190,Z3828,Z190,Z190⟩,(R u7 Z1120 7),Z1844,Z2785⟩,⟨⟨Z501,Z3960,Z501,Z501⟩,Z1375,Z2048,Z2908⟩,⟨⟨(R u71 Z730 71),Z4053,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1505,(R u110 Z2371 110),Z3309⟩,⟨⟨(R Z945 u91 91),(R Z4131 u63 63),(R Z945 u91 91),(R Z945 u91 91)⟩,Z1636,(R (R Z2616 u52 52) u59 59),Z3548⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3868,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1163,(R Z1900 u69 69),Z2805⟩,⟨⟨Z561,Z3984,Z561,Z561⟩,Z1391,(R (R Z2142 u46 46) u58 58),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z781,Z4083,Z781,Z781⟩,Z1526,Z2415,Z3333⟩,⟨⟨Z995,Z4147,Z995,Z995⟩,Z1696,Z2684,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3689,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1043,(R Z4167 u63 63),Z1043,Z1043⟩,Z1744,Z2726⟩,⟨⟨Z421,Z3918,Z421,Z421⟩,Z1213,(R u7 Z1965 7),Z2845⟩,⟨⟨Z633,(R Z4023 u45 45),Z633,Z633⟩,Z1428,(R u44 Z2233 44),(R u110 Z3204 110)⟩,⟨⟨Z860,Z4103,Z860,Z860⟩,(R Z1581 u91 91),(R u110 Z2476 110),Z3412⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3789,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1091 70),Z1795,Z2764⟩,⟨⟨Z466,(R Z3937 u63 63),Z466,Z466⟩,(R Z1293 u58 58),Z2005,Z2890⟩,⟨⟨(R u7 Z691 7),Z4040,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1484,(R u110 Z2357 110),Z3297⟩,⟨⟨Z895,Z4119,Z895,Z895⟩,Z1619,(R (R Z2567 u52 52) u58 58),Z3496⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3835,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1130 7),(R Z1849 u108 108),Z2790⟩,⟨⟨(R Z521 u91 91),Z3966,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u27 Z1379 27),Z2059,(R u57 Z2923 57)⟩,⟨⟨Z743,Z4057,Z743,Z743⟩,Z1511,(R u110 Z2377 110),Z3313⟩,⟨⟨Z951,(R Z4135 u45 45),Z951,Z951⟩,Z1640,(R u123 Z2625 123),Z3566⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3876,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1181,(R u6 Z1915 6),Z2812⟩,⟨⟨(R Z575 u108 108),Z3996,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1395,(R u44 Z2179 44),(R u123 Z3083 123)⟩,⟨⟨Z789,Z4087,Z789,Z789⟩,Z1533,Z2420,Z3341⟩,⟨⟨Z1000,Z4151,Z1000,Z1000⟩,Z1707,Z2688,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3721,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1053 u69 69),Z1752,Z2742⟩,⟨⟨Z433,(R Z3922 u45 45),Z433,Z433⟩,(R u57 Z1225 57),(R u7 Z1977 7),Z2854⟩,⟨⟨(R Z656 u46 46),Z4027,(R Z656 u46 46),(R Z656 u46 46)⟩,Z1451,(R u44 Z2237 44),(R u123 Z3244 123)⟩,⟨⟨Z872,Z4107,Z872,Z872⟩,(R Z1585 u91 91),(R u57 Z2490 57),Z3437⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3803,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1099 70),Z1799,Z2768⟩,⟨⟨Z473,Z3944,Z473,Z473⟩,(R (R Z1319 u89 89) u122 122),Z2025,Z2900⟩,⟨⟨(R u71 Z714 71),Z4044,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1490,(R u110 Z2361 110),Z3301⟩,⟨⟨Z905,(R Z4123 u45 45),Z905,Z905⟩,Z1624,Z2586,Z3515⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3854,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1146 71),(R (R Z1876 u5 5) u45 45),Z2794⟩,⟨⟨Z527,Z3973,Z527,Z527⟩,(R u27 Z1383 27),(R u57 Z2067 57),(R u57 Z2927 57)⟩,⟨⟨Z758,Z4061,Z758,Z758⟩,Z1516,(R u110 Z2381 110),Z3318⟩,⟨⟨(R Z975 u52 52),(R (R Z4139 u45 45) u63 63),(R Z975 u52 52),(R Z975 u52 52)⟩,(R u1 Z1650 1),Z2675,Z3572⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3881,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1190,(R u70 Z1935 70),(R Z2830 u63 63)⟩,⟨⟨(R Z579 u108 108),Z4004,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1415,(R u123 Z2215 123),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R u1 Z804 1),Z4091,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u27 Z1539 27),Z2425,Z3372⟩,⟨⟨Z1004,Z4155,Z1004,Z1004⟩,Z1721,Z2692,Z3627⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1031,Z4160,Z1031,Z1031⟩,Z1730,Z2697⟩,⟨⟨(R u1 Z379 1),Z3904,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1198,(R u110 (R u70 Z1946 70) 110),Z2837⟩,⟨⟨Z613,(R Z4014 u63 63),Z613,Z613⟩,Z1420,(R u44 Z2226 44),Z3167⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4096,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1562,Z2435,Z3380⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3776,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1063 6),Z1773,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z450,Z3928,Z450,Z450⟩,(R u57 Z1234 57),(R u71 Z1994 71),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u70 Z670 70),Z4032,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1477 u89 89) u125 125),(R u44 Z2242 44),(R u123 Z3256 123)⟩,⟨⟨Z880,(R Z4112 u63 63),Z880,Z880⟩,(R Z1610 u64 64),(R u57 Z2502 57),Z3456⟩⟩,⟨⟨⟨Z187,Z3825,Z187,Z187⟩,(R u7 Z1113 7),Z1837,Z2782⟩,⟨⟨(R u27 Z490 27),Z3954,(R u27 Z490 27),(R u27 Z490 27)⟩,(R (R u27 Z1345 27) u59 59),Z2042,Z2905⟩,⟨⟨(R u71 Z726 71),Z4050,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1497,(R u110 Z2367 110),Z3306⟩,⟨⟨Z925,Z4128,Z925,Z925⟩,Z1633,(R Z2593 u122 122),Z3545⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3862,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1155 71),Z1889,Z2802⟩,⟨⟨Z556,(R Z3978 u63 63),Z556,Z556⟩,Z1388,Z2117,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z775,Z4080,Z775,Z775⟩,Z1522,Z2412,Z3327⟩,⟨⟨Z990,Z4144,Z990,Z990⟩,(R u65 Z1679 65),Z2680,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3665,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1037,(R Z4164 u63 63),Z1037,Z1037⟩,Z1741,Z2721⟩,⟨⟨(R u65 Z399 65),Z3914,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1207,(R u110 (R u70 Z1951 70) 110),Z2841⟩,⟨⟨Z625,Z4020,Z625,Z625⟩,(R Z1424 u91 91),(R u44 Z2230 44),(R (R Z3183 u46 46) u58 58)⟩,⟨⟨Z852,Z4100,Z852,Z852⟩,Z1570,Z2470,Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3784,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1076 6),Z1778,Z2757⟩,⟨⟨Z459,Z3934,Z459,Z459⟩,Z1283,(R u71 Z2002 71),Z2886⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z4037,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1481,(R u110 Z2311 110),Z3293⟩,⟨⟨Z889,Z4116,Z889,Z889⟩,Z1616,(R (R Z2562 u52 52) u58 58),Z3489⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3829,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1124 7),(R Z1846 u108 108),Z2786⟩,⟨⟨Z504,(R Z3961 u45 45),Z504,Z504⟩,(R u27 Z1376 27),Z2049,Z2909⟩,⟨⟨(R u71 Z732 71),(R Z4054 u45 45),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1508,(R u110 Z2372 110),Z3310⟩,⟨⟨(R Z948 u91 91),(R Z4132 u45 45),(R Z948 u91 91),(R Z948 u91 91)⟩,Z1637,(R (R Z2618 u52 52) u59 59),Z3550⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3873,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1172,(R Z1901 u69 69),Z2806⟩,⟨⟨Z564,Z3987,Z564,Z564⟩,Z1392,(R u110 Z2161 110),(R u123 (R Z3050 u91 91) 123)⟩,⟨⟨Z784,Z4084,Z784,Z784⟩,Z1529,Z2416,Z3335⟩,⟨⟨Z996,Z4148,Z996,Z996⟩,Z1699,Z2685,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3690,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1045,Z1745,Z2729⟩,⟨⟨Z424,Z3919,Z424,Z424⟩,Z1214,(R u7 Z1968 7),Z2846⟩,⟨⟨(R u6 Z638 6),Z4024,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1433,(R u44 Z2234 44),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z863,(R Z4104 u45 45),Z863,Z863⟩,(R Z1582 u91 91),(R u110 Z2477 110),Z3417⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3791,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1093 70),Z1796,Z2765⟩,⟨⟨Z468,(R Z3938 u63 63),Z468,Z468⟩,(R Z1294 u58 58),Z2011,Z2891⟩,⟨⟨(R u7 Z694 7),Z4041,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1485,(R u110 Z2358 110),Z3298⟩,⟨⟨Z896,Z4120,Z896,Z896⟩,Z1620,Z2579,Z3508⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3837,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1139 71),(R Z1850 u108 108),Z2791⟩,⟨⟨(R Z524 u91 91),Z3968,(R Z524 u91 91),(R Z524 u91 91)⟩,(R u27 Z1380 27),Z2060,(R u57 Z2924 57)⟩,⟨⟨Z749,Z4058,Z749,Z749⟩,Z1512,(R u110 Z2378 110),Z3315⟩,⟨⟨Z952,(R Z4136 u45 45),Z952,Z952⟩,(R u1 Z1644 1),(R u123 Z2638 123),Z3568⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3877,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1184,(R u6 Z1918 6),Z2813⟩,⟨⟨(R Z576 u108 108),(R Z3997 u45 45),(R Z576 u108 108),(R Z576 u108 108)⟩,Z1412,Z2185,(R u123 Z3085 123)⟩,⟨⟨(R u1 Z795 1),Z4088,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1534,Z2421,Z3351⟩,⟨⟨Z1001,(R Z4152 u63 63),Z1001,Z1001⟩,Z1710,Z2689,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3722,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1054 u69 69),Z1754,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z437,Z3924,Z437,Z437⟩,(R u57 Z1226 57),(R u7 Z1978 7),Z2855⟩,⟨⟨(R u70 Z661 70),Z4028,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1453,(R u44 Z2238 44),Z3246⟩,⟨⟨Z873,Z4108,Z873,Z873⟩,(R Z1586 u91 91),(R u57 Z2493 57),Z3441⟩⟩,⟨⟨⟨Z141,Z3805,Z141,Z141⟩,(R u70 Z1100 70),(R u44 Z1804 44),Z2770⟩,⟨⟨Z474,Z3946,Z474,Z474⟩,(R (R Z1320 u89 89) u122 122),Z2028,Z2901⟩,⟨⟨(R u71 Z717 71),Z4045,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1491,(R u110 Z2362 110),Z3302⟩,⟨⟨(R u27 Z907 27),Z4124,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1626,(R (R Z2588 u113 113) u122 122),Z3517⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3858,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1148 71),Z1879,Z2796⟩,⟨⟨Z528,Z3974,Z528,Z528⟩,(R u27 Z1384 27),(R u57 Z2072 57),(R u57 Z2928 57)⟩,⟨⟨Z761,(R Z4062 u63 63),Z761,Z761⟩,Z1517,Z2382,Z3319⟩,⟨⟨(R Z976 u52 52),Z4140,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u1 Z1655 1),Z2676,Z3574⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3896,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1191,(R u70 Z1938 70),Z2833⟩,⟨⟨Z581,Z4009,Z581,Z581⟩,Z1416,(R u123 Z2216 123),(R u57 Z3110 57)⟩,⟨⟨Z814,Z4092,Z814,Z814⟩,(R u27 Z1540 27),Z2430,Z3373⟩,⟨⟨Z1019,Z4156,Z1019,Z1019⟩,Z1722,Z2693,Z3629⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1032,(R Z4161 u63 63),Z1032,Z1032⟩,Z1731,Z2698⟩,⟨⟨(R u1 Z383 1),Z3906,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1200,(R u70 Z1947 70),Z2838⟩,⟨⟨Z616,Z4015,Z616,Z616⟩,Z1421,(R u44 Z2227 44),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨Z845,Z4097,Z845,Z845⟩,Z1563,(R u110 Z2463 110),Z3382⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3778,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1069 6),Z1774,Z2753⟩,⟨⟨Z451,Z3930,Z451,Z451⟩,(R u57 Z1235 57),(R u71 Z1997 71),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z4034,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,(R Z1478 u125 125),(R u44 Z2243 44),Z3257⟩,⟨⟨Z882,Z4113,Z882,Z882⟩,(R Z1612 u64 64),(R u57 Z2503 57),Z3472⟩⟩,⟨⟨⟨Z188,Z3826,Z188,Z188⟩,(R u7 Z1116 7),Z1838,Z2783⟩,⟨⟨(R u27 Z493 27),Z3956,(R u27 Z493 27),(R u27 Z493 27)⟩,(R (R u27 Z1346 27) u59 59),Z2043,Z2906⟩,⟨⟨(R u71 Z727 71),Z4051,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1499,(R u110 Z2368 110),Z3307⟩,⟨⟨Z928,Z4129,Z928,Z928⟩,Z1634,Z2594,Z3546⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3864,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1156 71),Z1892,Z2803⟩,⟨⟨Z558,Z3980,Z558,Z558⟩,Z1389,(R u44 Z2119 44),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z777,(R Z4081 u45 45),Z777,Z777⟩,Z1523,Z2413,Z3328⟩,⟨⟨Z992,Z4145,Z992,Z992⟩,(R (R Z1687 u105 105) u113 113),Z2681,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3668,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1039,Z4165,Z1039,Z1039⟩,Z1742,Z2722⟩,⟨⟨(R u65 Z405 65),Z3916,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1210,Z1958,Z2843⟩,⟨⟨(R Z627 u69 69),Z4021,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1425 u91 91),(R u44 Z2231 44),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z854,(R Z4101 u63 63),Z854,Z854⟩,Z1575,Z2471,Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3786,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1086 70),Z1780,Z2758⟩,⟨⟨Z460,Z3935,Z460,Z460⟩,(R Z1291 u58 58),(R u71 Z2003 71),Z2887⟩,⟨⟨Z686,Z4038,Z686,Z686⟩,Z1482,(R (R Z2328 u105 105) u125 125),Z3294⟩,⟨⟨Z892,Z4117,Z892,Z892⟩,Z1617,(R (R Z2563 u52 52) u58 58),Z3491⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3830,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1127 7),(R Z1847 u108 108),Z2787⟩,⟨⟨Z507,(R Z3962 u45 45),Z507,Z507⟩,(R u27 Z1377 27),Z2051,Z2910⟩,⟨⟨Z735,Z4055,Z735,Z735⟩,Z1509,(R u110 Z2374 110),Z3311⟩,⟨⟨(R Z949 u91 91),(R Z4133 u45 45),(R Z949 u91 91),(R Z949 u91 91)⟩,Z1638,(R (R Z2619 u52 52) u59 59),Z3563⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3874,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1176,(R Z1902 u69 69),Z2807⟩,⟨⟨Z565,Z3992,Z565,Z565⟩,Z1393,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3052⟩,⟨⟨Z786,Z4085,Z786,Z786⟩,Z1530,Z2418,Z3337⟩,⟨⟨Z998,Z4149,Z998,Z998⟩,Z1701,Z2686,Z3610⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3691,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1048,Z1746,Z2730⟩,⟨⟨Z428,Z3920,Z428,Z428⟩,(R u57 (R u27 Z1220 27) 57),(R u7 Z1973 7),Z2847⟩,⟨⟨(R u6 Z644 6),Z4025,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1449,(R u44 Z2235 44),(R u123 Z3242 123)⟩,⟨⟨Z866,Z4105,Z866,Z866⟩,(R Z1583 u91 91),Z2481,Z3425⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3792,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1095 70),Z1797,Z2766⟩,⟨⟨Z469,Z3941,Z469,Z469⟩,(R (R Z1317 u89 89) u122 122),Z2014,Z2892⟩,⟨⟨(R u7 Z697 7),Z4042,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1487,(R u110 Z2359 110),Z3299⟩,⟨⟨Z898,Z4121,Z898,Z898⟩,Z1622,Z2580,Z3509⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3839,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1142 71),(R Z1851 u108 108),Z2792⟩,⟨⟨(R Z525 u91 91),Z3970,(R Z525 u91 91),(R Z525 u91 91)⟩,(R u27 Z1381 27),Z2061,(R u57 Z2925 57)⟩,⟨⟨Z751,Z4059,Z751,Z751⟩,Z1513,(R u110 Z2379 110),Z3316⟩,⟨⟨Z953,(R Z4137 u45 45),Z953,Z953⟩,(R u1 Z1647 1),(R u123 Z2640 123),Z3569⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3878,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1186,(R u6 Z1921 6),Z2818⟩,⟨⟨(R Z577 u108 108),(R Z3998 u45 45),(R Z577 u108 108),(R Z577 u108 108)⟩,Z1413,(R Z2196 u59 59),(R u123 Z3087 123)⟩,⟨⟨(R u1 Z798 1),(R Z4089 u63 63),(R u1 Z798 1),(R u1 Z798 1)⟩,(R u27 Z1535 27),Z2422,Z3352⟩,⟨⟨Z1002,Z4153,Z1002,Z1002⟩,Z1715,Z2690,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3756,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1056 u69 69),Z1760,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z440,Z3925,Z440,Z440⟩,(R u57 (R u27 Z1229 27) 57),(R u71 Z1988 71),Z2857⟩,⟨⟨(R u70 Z664 70),Z4029,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1457,(R u44 Z2239 44),Z3247⟩,⟨⟨Z875,Z4109,Z875,Z875⟩,Z1587,(R u57 Z2496 57),Z3443⟩⟩,⟨⟨⟨Z161,Z3806,Z161,Z161⟩,(R u70 Z1102 70),Z1828,Z2771⟩,⟨⟨(R u27 Z477 27),Z3948,(R u27 Z477 27),(R u27 Z477 27)⟩,(R Z1321 u122 122),Z2033,Z2902⟩,⟨⟨(R u71 Z720 71),Z4046,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1492,(R u110 Z2363 110),Z3303⟩,⟨⟨Z911,Z4125,Z911,Z911⟩,Z1627,(R (R Z2589 u113 113) u122 122),Z3521⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3859,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1150 71),Z1880,Z2797⟩,⟨⟨Z548,Z3975,Z548,Z548⟩,(R u27 Z1385 27),(R u57 Z2074 57),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z769,Z4077,Z769,Z769⟩,Z1518,Z2409,Z3320⟩,⟨⟨Z978,Z4141,Z978,Z978⟩,Z1661,Z2677,Z3575⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3897,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1193,(R u110 (R u70 Z1940 70) 110),Z2834⟩,⟨⟨Z583,Z4010,Z583,Z583⟩,Z1417,(R (R Z2218 u105 105) u108 108),(R u57 Z3112 57)⟩,⟨⟨(R u65 Z821 65),(R Z4093 u45 45),(R u65 Z821 65),(R u65 Z821 65)⟩,(R u27 Z1545 27),Z2432,Z3375⟩,⟨⟨Z1022,(R Z4157 u63 63),Z1022,Z1022⟩,Z1724,Z2694,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3645,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1034,Z4162,Z1034,Z1034⟩,Z1733,Z2700⟩,⟨⟨(R u1 Z386 1),Z3908,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1202,(R u110 (R u70 Z1949 70) 110),Z2839⟩,⟨⟨Z619,Z4018,Z619,Z619⟩,(R Z1422 u91 91),(R u44 Z2228 44),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z846,Z4098,Z846,Z846⟩,Z1564,(R u110 Z2464 110),Z3384⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3780,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1071 6),Z1775,Z2754⟩,⟨⟨Z453,Z3932,Z453,Z453⟩,Z1269,(R u71 Z1999 71),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u70 Z676 70),Z4035,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1479 u89 89) u125 125),(R u110 Z2304 110),(R Z3261 u125 125)⟩,⟨⟨Z884,(R Z4114 u45 45),Z884,Z884⟩,(R Z1613 u64 64),(R u57 Z2505 57),Z3477⟩⟩,⟨⟨⟨Z189,Z3827,Z189,Z189⟩,(R u7 Z1118 7),Z1841,Z2784⟩,⟨⟨Z496,Z3958,Z496,Z496⟩,(R (R u27 Z1347 27) u59 59),Z2045,Z2907⟩,⟨⟨(R u71 Z729 71),Z4052,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1500,(R u110 Z2369 110),Z3308⟩,⟨⟨Z931,Z4130,Z931,Z931⟩,Z1635,(R (R Z2615 u52 52) u59 59),Z3547⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3866,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1158,Z1895,Z2804⟩,⟨⟨Z559,Z3982,Z559,Z559⟩,Z1390,Z2126,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z778,Z4082,Z778,Z778⟩,Z1525,Z2414,Z3331⟩,⟨⟨Z994,(R Z4146 u63 63),Z994,Z994⟩,Z1693,Z2683,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3670,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1041,(R Z4166 u63 63),Z1041,Z1041⟩,Z1743,Z2725⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3917,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1212,(R u7 Z1962 7),Z2844⟩,⟨⟨(R Z628 u69 69),Z4022,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1426 u91 91),(R u44 Z2232 44),(R u110 Z3198 110)⟩,⟨⟨Z858,Z4102,Z858,Z858⟩,Z1576,(R u110 Z2475 110),Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3787,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1089 70),Z1783,Z2759⟩,⟨⟨Z463,Z3936,Z463,Z463⟩,(R Z1292 u58 58),(R u71 Z2004 71),Z2889⟩,⟨⟨(R u7 Z688 7),(R Z4039 u45 45),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1483,(R u110 Z2356 110),Z3296⟩,⟨⟨Z894,Z4118,Z894,Z894⟩,Z1618,(R (R Z2565 u52 52) u58 58),Z3495⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3833,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1129 7),Z1848,Z2788⟩,⟨⟨Z513,Z3964,Z513,Z513⟩,(R u27 Z1378 27),Z2054,Z2911⟩,⟨⟨Z739,Z4056,Z739,Z739⟩,Z1510,(R u110 Z2376 110),Z3312⟩,⟨⟨(R Z950 u91 91),(R Z4134 u45 45),(R Z950 u91 91),(R Z950 u91 91)⟩,Z1639,(R Z2620 u59 59),Z3564⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3875,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1178,(R u6 Z1912 6),Z2809⟩,⟨⟨Z570,Z3994,Z570,Z570⟩,Z1394,Z2170,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z787,Z4086,Z787,Z787⟩,Z1531,Z2419,Z3339⟩,⟨⟨Z999,Z4150,Z999,Z999⟩,Z1705,Z2687,Z3613⟩⟩⟩,⟨⟨⟨⟨Z35,Z3710,Z35,Z35⟩,(R Z1051 u69 69),Z1749,Z2736⟩,⟨⟨Z431,(R Z3921 u45 45),Z431,Z431⟩,(R u57 Z1223 57),(R u7 Z1974 7),Z2853⟩,⟨⟨(R u6 Z650 6),Z4026,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1450,(R u44 Z2236 44),(R u123 Z3243 123)⟩,⟨⟨Z868,Z4106,Z868,Z868⟩,Z1584,(R Z2486 u108 108),Z3427⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3801,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1097 70),Z1798,Z2767⟩,⟨⟨Z472,Z3942,Z472,Z472⟩,(R (R Z1318 u89 89) u122 122),Z2019,Z2896⟩,⟨⟨(R u7 Z703 7),Z4043,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1488,(R u110 Z2360 110),Z3300⟩,⟨⟨Z902,(R Z4122 u63 63),Z902,Z902⟩,Z1623,Z2583,Z3512⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3841,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1144 71),(R (R Z1874 u5 5) u45 45),Z2793⟩,⟨⟨(R Z526 u91 91),Z3972,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u27 Z1382 27),Z2063,(R u57 Z2926 57)⟩,⟨⟨Z755,Z4060,Z755,Z755⟩,Z1514,(R u110 Z2380 110),Z3317⟩,⟨⟨(R Z973 u52 52),(R Z4138 u45 45),(R Z973 u52 52),(R Z973 u52 52)⟩,(R u1 Z1649 1),Z2674,Z3570⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3879,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1187,(R u6 Z1924 6),Z2819⟩,⟨⟨(R Z578 u108 108),Z4000,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1414,(R u123 Z2213 123),Z3096⟩,⟨⟨(R u1 Z800 1),Z4090,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1537,Z2424,Z3353⟩,⟨⟨Z1003,Z4154,Z1003,Z1003⟩,Z1720,Z2691,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3763,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1057,Z1763,(R Z2750 u125 125)⟩,⟨⟨Z443,Z3926,Z443,Z443⟩,(R u57 (R u27 Z1231 27) 57),(R u71 Z1991 71),Z2858⟩,⟨⟨(R u70 Z667 70),Z4030,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1468,(R u44 Z2240 44),(R u123 Z3254 123)⟩,⟨⟨Z876,Z4110,Z876,Z876⟩,Z1589,(R u57 Z2497 57),Z3445⟩⟩,⟨⟨⟨Z163,Z3823,Z163,Z163⟩,(R u70 Z1103 70),Z1831,Z2780⟩,⟨⟨(R u27 Z480 27),Z3951,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u27 Z1324 27),Z2038,Z2903⟩,⟨⟨(R u71 Z721 71),(R Z4047 u63 63),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1494,(R u110 Z2365 110),Z3304⟩,⟨⟨(R u27 Z913 27),Z4126,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1629,(R (R Z2591 u113 113) u122 122),Z3522⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3860,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1152 71),Z1884,Z2800⟩,⟨⟨Z554,Z3976,Z554,Z554⟩,Z1386,(R u57 Z2078 57),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z771,Z4078,Z771,Z771⟩,Z1519,Z2410,Z3321⟩,⟨⟨Z981,Z4142,Z981,Z981⟩,(R u65 Z1670 65),Z2678,Z3577⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3901,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1194,(R u70 Z1941 70),Z2835⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z4011,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1418,(R u44 Z2224 44),(R u57 Z3123 57)⟩,⟨⟨(R u65 Z824 65),Z4094,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u27 Z1546 27),Z2433,Z3376⟩,⟨⟨(R Z1025 u5 5),Z4158,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1725,Z2695,Z3635⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449879 ok2449879)
