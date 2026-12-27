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
private def s2473442 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 132507192074417) (lf 286725) (lf 286725)) (node (lf 88253503491431971867082756) (lf 3473789) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738221977629) (lf 52232641470487)) (node (node (lf 1302673) (lf 1157563659344150720) (lf 1302673) (lf 1302673)) (node (lf 58827831877675) (lf 1785863) (lf 58827831877675) (lf 58827831877675)) (lf 106115691323553) (lf 123710025195727)) (node (node (lf 118208171532435) (lf 3408169) (lf 118208171532435) (lf 118208171532435)) (node (lf 1450033) (lf 102265856147496) (lf 1450033) (lf 1450033)) (lf 118211393167559) (lf 15503777959)) (node (node (lf 1302559) (lf 3277139) (lf 1302559) (lf 1302559)) (node (lf 1396149972701069334) (lf 128657088397396) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 6376005711) (lf 110016824881924623630434348))) (node (node (node (lf 1089541) (lf 9445818464107209818288) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 11274616837) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139100906021021) (lf 8120885321)) (node (node (lf 1450129) (lf 3514795) (lf 1450129) (lf 1450129)) (node (lf 837765199746654370) (lf 10200743953) (lf 837765199746654370) (lf 837765199746654370)) (lf 1597507) (lf 15101321377)) (node (node (lf 101715631349911) (lf 3391797) (lf 101715631349911) (lf 101715631349911)) (node (lf 132504104607919) (lf 116560312827956) (lf 132504104607919) (lf 132504104607919)) (lf 128106595147973) (lf 136904835899561)) (node (node (lf 14966579355) (lf 3514795) (lf 14966579355) (lf 14966579355)) (node (lf 66524279119913) (lf 16107913328) (lf 66524279119913) (lf 66524279119913)) (lf 16040845519) (lf 139104127590605))) (node (node (node (lf 1368199) (lf 141303956185273) (lf 1368199) (lf 1368199)) (node (lf 1035923583082487942) (lf 15033171973) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 35738356244511) (lf 122610245001371)) (node (node (lf 29138736029715) (lf 3260687) (lf 29138736029715) (lf 29138736029715)) (node (lf 11611234469) (lf 1785873) (lf 11611234469) (lf 11611234469)) (lf 55531042021443) (lf 7181459491)) (node (node (lf 1270031589472165906) (lf 3309885) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 3959840803) (lf 125356808634426) (lf 3959840803) (lf 3959840803)) (lf 129206509478091) (lf 13355938164705535475786)) (node (node (lf 106113677910169) (lf 3178861) (lf 106113677910169) (lf 106113677910169)) (node (lf 864792845361676440) (lf 136354877866086) (lf 864792845361676440) (lf 864792845361676440)) (lf 132505178595529) (lf 7584210991))) (node (node (node (lf 1286289) (lf 25636487230) (lf 1286289) (lf 1286289)) (node (lf 128105521160359) (lf 10200743943) (lf 128105521160359) (lf 128105521160359)) (lf 864796144299262110) (lf 16980287693)) (node (node (lf 117110136316053) (lf 3178785) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243499) (lf 92369177608216) (lf 4228243499) (lf 4228243499)) (lf 7822338331541218279556) (lf 129757943210148)) (node (node (lf 2214830107) (lf 3342663) (lf 2214830107) (lf 2214830107)) (node (lf 103366442524820) (lf 138551351017536) (lf 103366442524820) (lf 103366442524820)) (lf 7315529805) (lf 68727060930667)) (node (node (lf 3422871587) (lf 3473779) (lf 3422871587) (lf 3422871587)) (lf 104466222637226) (lf 1744981) (lf 1080995317913796814)))) (node (node (node (node (lf 548899) (lf 132507057856721) (lf 548899) (lf 548899)) (node (lf 99517145063587) (lf 3383707) (lf 99517145063587) (lf 99517145063587)) (lf 68723570810925) (lf 14967038151)) (node (node (lf 1433735) (lf 3187075) (lf 1433735) (lf 1433735)) (node (lf 10994520702001000833058) (lf 15301640199) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115557105825) (lf 122610245099727)) (node (node (lf 963857191810515078) (lf 3162411) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 62125695672361) (lf 117659019165736) (lf 62125695672361) (lf 62125695672361)) (lf 7896134315035445444742) (lf 128108608659657)) (node (node (lf 6375612447) (lf 3424597) (lf 6375612447) (lf 6375612447)) (node (lf 3825639449) (lf 14631485526) (lf 3825639449) (lf 3825639449)) (lf 6375989319) (lf 132507057873101))) (node (node (node (lf 565253) (lf 811059) (lf 565253) (lf 565253)) (node (lf 56627600613411) (lf 12482723845) (lf 56627600613411) (lf 56627600613411)) (lf 139101174472877) (lf 8120967253)) (node (node (lf 1812111379) (lf 3211529) (lf 1812111379) (lf 1812111379)) (node (lf 1417261) (lf 12080021521) (lf 1417261) (lf 1417261)) (lf 5033746499) (lf 15101206689)) (node (node (lf 101715094446217) (lf 3359031) (lf 101715094446217) (lf 101715094446217)) (node (lf 132504104607913) (lf 125356405981236) (lf 132504104607913) (lf 132504104607913)) (lf 1044949476249747652) (lf 132506789159081)) (node (node (lf 8191210140627843104918) (lf 3424613) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 66524816023577) (lf 126458870415456) (lf 66524816023577) (lf 66524816023577)) (lf 62127843434569) (lf 8855504637150434525356))) (node (node (node (lf 79791760533807327459983364) (lf 208915598770236) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31338833174565) (lf 15435874309) (lf 31338833174565) (lf 31338833174565)) (lf 532543) (lf 16980386011)) (node (node (lf 46732801155093) (lf 3522835) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685025453) (lf 15301640209) (lf 12685025453) (lf 12685025453)) (lf 97926090784102505085681668) (lf 55531981545509)) (node (node (lf 102814874558611) (lf 3440961) (lf 102814874558611) (lf 102814874558611)) (node (lf 33538661834773) (lf 136351925076026) (lf 33538661834773) (lf 33538661834773)) (lf 120410416439491) (lf 131407546245323)) (node (node (lf 123705863938201) (lf 3211631) (lf 123705863938201) (lf 123705863938201)) (node (lf 1116998273120665752) (lf 138554169589866) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 132506252353741) (lf 7449960527))) (node (node (node (lf 1417349) (lf 141304224751857) (lf 1417349) (lf 1417349)) (node (lf 128105521160357) (lf 12080021511) (lf 128105521160357) (lf 128105521160357)) (lf 35738356260913) (lf 1135030266031145116)) (node (node (lf 7822230220957683957892) (lf 3424547) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449600047) (lf 109961363914776) (lf 7449600047) (lf 7449600047)) (lf 8412670172896167501956) (lf 1062977070777794724)) (node (node (lf 4093911069) (lf 3195211) (lf 4093911069) (lf 4093911069)) (node (lf 3825623079) (lf 123158724870216) (lf 3825623079) (lf 3825623079)) (lf 13758980293) (lf 59930565189709)) (node (node (lf 11208532131) (lf 3408249) (lf 11208532131) (lf 11208532131)) (lf 104466155389082) (lf 5704818709) (lf 1974385)))) (node (node (node (node (lf 1597573) (lf 132507057660081) (lf 1597573) (lf 1597573)) (node (lf 125906229436579) (lf 3506559) (lf 125906229436579) (lf 125906229436579)) (lf 106115557187765) (lf 122060220711062)) (node (node (lf 1695919) (lf 3260675) (lf 1695919) (lf 1695919)) (node (lf 129204361732267) (lf 15704342535) (lf 129204361732267) (lf 129204361732267)) (lf 141300197695665) (lf 1004422578034032798)) (node (node (lf 2214797335) (lf 3309867) (lf 2214797335) (lf 2214797335)) (node (lf 91882494582086001678942224) (lf 126455112319016) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8486466157489704943750) (lf 132506789404841)) (node (node (lf 6375596055) (lf 3490135) (lf 6375596055) (lf 6375596055)) (node (lf 8120705081) (lf 128657222615126) (lf 8120705081) (lf 8120705081)) (lf 14027448519) (lf 130307900350637))) (node (node (node (lf 1613957) (lf 2040023) (lf 1613957) (lf 1613957)) (node (lf 6912532515) (lf 13422362629) (lf 6912532515) (lf 6912532515)) (lf 7084401006900703232156) (lf 8120868889)) (node (node (lf 5570224147) (lf 3195149) (lf 5570224147) (lf 5570224147)) (node (lf 7315234859) (lf 12885426193) (lf 7315234859) (lf 7315234859)) (lf 97322144410151951708749891) (lf 6913040483)) (node (node (lf 828750302635278484) (lf 3506487) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8855301943827497287824) (lf 136351522422836) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 1044949476249747592) (lf 8855486620552901755048)) (node (node (lf 53330676293663) (lf 3408231) (lf 53330676293663) (lf 53330676293663)) (node (lf 136902151184565) (lf 138553498501216) (lf 136902151184565) (lf 136902151184565)) (lf 62128917192777) (lf 1957999))) (node (node (node (lf 7379454313395251101828) (lf 208915598770236) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10920688686960707141640) (lf 16107044869) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 4228341807) (lf 14698586269)) (node (node (lf 86321931657363) (lf 3277077) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906349229) (lf 15704342545) (lf 15906349229) (lf 15906349229)) (lf 125907571876035) (lf 1603336999258325028)) (node (node (lf 120407194820755) (lf 3178821) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363464596172608782372) (lf 117660629778496) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 981897982156300482) (lf 130857723322570)) (node (node (lf 8264866511433774596240) (lf 3408241) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 11584834534455804051482) (lf 8855446076609906966672) (lf 110620845065368920025317422))) (node (node (node (lf 918828892453732484) (lf 141304224686273) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104984289417) (lf 12885426183) (lf 128104984289417) (lf 128104984289417)) (lf 11806208975238779502624) (lf 1826911)) (node (node (lf 2080579607) (lf 3227941) (lf 2080579607) (lf 2080579607)) (node (lf 16040468655) (lf 123155503644696) (lf 16040468655) (lf 16040468655)) (lf 56630687899719) (lf 1612349146651181126)) (node (node (lf 12684861595) (lf 3342667) (lf 12684861595) (lf 12684861595)) (node (lf 4228276263) (lf 131954818023496) (lf 4228276263) (lf 4228276263)) (lf 1712333) (lf 68727060930661)) (node (node (lf 1351717) (lf 3506553) (lf 1351717) (lf 1351717)) (lf 35738222026781) (lf 1761367) (lf 1657386792661942320)))) (node (node (node (node (lf 1335443) (lf 141303419117745) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 1089553) (lf 125906229502117) (lf 125906229502117)) (lf 103916399665325) (lf 5839167513)) (node (node (lf 401425) (lf 3350935) (lf 401425) (lf 401425)) (node (lf 102816082649251) (lf 16643981319) (lf 102816082649251) (lf 102816082649251)) (lf 9445602264933595545760) (lf 53332689952801)) (node (node (lf 88520954929301) (lf 3244337) (lf 88520954929301) (lf 88520954929301)) (node (lf 106114751783085) (lf 138549740404776) (lf 106114751783085) (lf 106114751783085)) (lf 5436416071) (lf 136905372803301)) (node (node (lf 12819112095) (lf 3342687) (lf 12819112095) (lf 12819112095)) (node (lf 35737953542185) (lf 15034171488) (lf 35737953542185) (lf 35737953542185)) (lf 14966972619) (lf 132507057823949))) (node (node (node (lf 319495) (lf 25233924152) (lf 319495) (lf 319495)) (node (lf 127004935774371) (lf 14362001413) (lf 127004935774371) (lf 127004935774371)) (lf 9298010295745849426076) (lf 8120770585)) (node (node (lf 10403094675) (lf 3326221) (lf 10403094675) (lf 10403094675)) (node (lf 4094009381) (lf 14227767313) (lf 4094009381) (lf 4094009381)) (lf 111063963566275) (lf 7181492323)) (node (node (lf 1269787) (lf 3440955) (lf 1269787) (lf 1269787)) (node (lf 3557187603) (lf 116560715481146) (lf 3557187603) (lf 3557187603)) (lf 58829174300739) (lf 61030211084387)) (node (node (lf 87045020344130017658339344) (lf 3359083) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115288604825) (lf 136354743648356) (lf 106115288604825) (lf 106115288604825)) (lf 114912858317001) (lf 7584211047))) (node (node (node (lf 368669) (lf 16980484285) (lf 368669) (lf 368669)) (node (lf 97318121824421) (lf 16912449541) (lf 97318121824421) (lf 97318121824421)) (lf 106115691405487) (lf 16980386005)) (node (node (lf 117108525670547) (lf 3162395) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719399) (lf 16643981329) (lf 3288719399) (lf 3288719399)) (lf 117111747322053) (lf 130307766132901)) (node (node (lf 981871590655615122) (lf 3342661) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363464596172608667668) (lf 126456722931776) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5436448843) (lf 129758144315562)) (node (node (lf 1335331) (lf 3539313) (lf 1335331) (lf 1335331)) (lf 105016045559979) (lf 5704933395) (lf 132507192058063))) (node (node (node (lf 385055) (lf 141303956119745) (lf 385055) (lf 385055)) (node (lf 8560118005452542083208) (lf 14227767303) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197744829) (lf 6376054863)) (node (node (lf 84023517438318590189256710) (lf 3211559) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819226791) (lf 131951596797976) (lf 12819226791) (lf 12819226791)) (lf 98531217785703672605851654) (lf 13208364209366475784230)) (node (node (lf 1319069) (lf 3342673) (lf 1319069) (lf 1319069)) (node (lf 1396149973103820838) (lf 14631469140) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 1941709) (lf 68727060930605)) (node (node (lf 29140078370853) (lf 3375485) (lf 29140078370853) (lf 29140078370853)) (lf 68723570860085) (lf 6376054855) (lf 132507192107217))))) (node (node (node (node (node (lf 548871) (lf 141303419363537) (lf 548871) (lf 548871)) (node (lf 88255274378863047984037892) (lf 3506557) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 68723839311925) (lf 47834326425623)) (node (node (lf 1433745) (lf 1157563658807279808) (lf 1433745) (lf 1433745)) (node (lf 58827026554915) (lf 1785991) (lf 58827026554915) (lf 58827026554915)) (lf 141300197744817) (lf 123710025195679)) (node (node (lf 711652314142883974) (lf 3424553) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 35737416622121) (lf 105564391079976) (lf 35737416622121) (lf 35737416622121)) (lf 127007486189767) (lf 1071984270166769830)) (node (node (lf 2214846491) (lf 3342675) (lf 2214846491) (lf 2214846491)) (node (lf 1515577) (lf 131955623329876) (lf 1515577) (lf 1515577)) (lf 7449747535) (lf 110016824881924623227781164))) (node (node (node (lf 73733) (lf 9445818464106941382832) (lf 73733) (lf 73733)) (node (lf 8412526040113757855876) (lf 11275378728) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115557138605) (lf 5839069209)) (node (node (lf 1712273) (lf 3547567) (lf 1712273) (lf 1712273)) (node (lf 1053937981860438178) (lf 10201735192) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 4765294659) (lf 123710025113761)) (node (node (lf 101715094462601) (lf 3424565) (lf 101715094462601) (lf 101715094462601)) (node (lf 106114751766697) (lf 117659824472116) (lf 106114751766697) (lf 106114751766697)) (lf 128107132035269) (lf 128108474212521)) (node (node (lf 12819095703) (lf 3195235) (lf 12819095703) (lf 12819095703)) (node (lf 66524279119897) (lf 16644784248) (lf 66524279119897) (lf 66524279119897)) (lf 8781650092566125297862) (lf 139104127590573))) (node (node (node (lf 1630343) (lf 140754200363192) (lf 1630343) (lf 1630343)) (node (lf 1035923583015338118) (lf 15033475168) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 4362592315) (lf 122060489179290)) (node (node (lf 29139004465171) (lf 3293455) (lf 29139004465171) (lf 29139004465171)) (node (lf 12684992683) (lf 1786001) (lf 12684992683) (lf 12684992683)) (lf 55530505183301) (lf 106993846205060452603936802)) (node (node (lf 1270046982769180699) (lf 3350935) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 3959840787) (lf 126456320278586) (lf 3959840787) (lf 3959840787)) (lf 120410282221763) (lf 13355938164705535475754)) (node (node (lf 123705863954585) (lf 3195245) (lf 123705863954585) (lf 123705863954585)) (node (lf 1116998273120764072) (lf 138553901154406) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 132506252353743) (lf 7449960551))) (node (node (node (lf 1417361) (lf 25636356158) (lf 1417361) (lf 1417361)) (node (lf 101716705222821) (lf 10201653272) (lf 101716705222821) (lf 101716705222821)) (lf 105565935485086) (lf 16980287645)) (node (node (lf 117110136348821) (lf 3277089) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468971) (lf 98966247473176) (lf 7449468971) (lf 7449468971)) (lf 8412634141899923931268) (lf 1062977070777794724)) (node (node (lf 1946378261) (lf 3424585) (lf 1946378261) (lf 1946378261)) (node (lf 101167217803412) (lf 116561655005256) (lf 101167217803412) (lf 101167217803412)) (lf 7315497029) (lf 62129722712141)) (node (node (lf 6644097059) (lf 3539315) (lf 6644097059) (lf 6644097059)) (lf 104466222637210) (lf 5704933445) (lf 1080995317913796782)))) (node (node (node (node (lf 9518817198302440767492) (lf 132507057856689) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905424130211) (lf 3408255) (lf 125905424130211) (lf 125905424130211)) (lf 68723570810909) (lf 122609976533143)) (node (node (lf 1695879) (lf 3195139) (lf 1695879) (lf 1695879)) (node (lf 10994736874783114616866) (lf 15301927012) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197728433) (lf 122610245099679)) (node (node (lf 1253401) (lf 3195179) (lf 1253401) (lf 1253401)) (node (lf 62126769446957) (lf 14631108648) (lf 62126769446957) (lf 62126769446957)) (lf 8486430125394151096454) (lf 128108608659625)) (node (node (lf 2080595991) (lf 3359063) (lf 2080595991) (lf 2080595991)) (node (lf 8120639541) (lf 123159664394326) (lf 8120639541) (lf 8120639541)) (lf 7449731143) (lf 132507057873069))) (node (node (node (lf 1122437) (lf 679987) (lf 1122437) (lf 1122437)) (node (lf 3154452519) (lf 12483338298) (lf 3154452519) (lf 3154452519)) (lf 139101174472861) (lf 6510256153)) (node (node (lf 3422724115) (lf 3227913) (lf 3422724115) (lf 3422724115)) (node (lf 3288703019) (lf 12080783412) (lf 3288703019) (lf 3288703019)) (lf 5570617411) (lf 17248821409)) (node (node (lf 101715631349897) (lf 3408183) (lf 101715631349897) (lf 101715631349897)) (node (lf 7084346957107568115856) (lf 126455917625396) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 936859236700815496) (lf 136904835670185)) (node (node (lf 1318945) (lf 3457381) (lf 1318945) (lf 1318945)) (node (lf 66524279021593) (lf 128657893703776) (lf 66524279021593) (lf 66524279021593)) (lf 62128917192783) (lf 9298240007368015970476))) (node (node (node (lf 110512261243017) (lf 25502392380) (lf 110512261243017) (lf 110512261243017)) (node (lf 31339370061863) (lf 15436128358) (lf 31339370061863) (lf 31339370061863)) (lf 4362592303) (lf 15101288605)) (node (node (lf 46732801187861) (lf 3178773) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906250925) (lf 15302008932) (lf 15906250925) (lf 15906250925)) (lf 97926681079912863791333380) (lf 59930162274341)) (node (node (lf 120407060603027) (lf 3522881) (lf 120407060603027) (lf 120407060603027)) (node (lf 33538930286629) (lf 138550948364346) (lf 33538930286629) (lf 33538930286629)) (lf 129206509461699) (lf 131407546245291)) (node (node (lf 123708011454621) (lf 3285391) (lf 123708011454621) (lf 123708011454621)) (node (lf 1531963) (lf 136355548954736) (lf 1531963) (lf 1531963)) (lf 132506252353737) (lf 7449960495))) (node (node (node (lf 1417373) (lf 141304224751841) (lf 1417373) (lf 1417373)) (node (lf 128104447385737) (lf 12080701492) (lf 128104447385737) (lf 128104447385737)) (lf 35738221944865) (lf 1135030266031079580)) (node (node (lf 7822230220957885309060) (lf 3522851) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702699) (lf 116558433779736) (lf 11879702699) (lf 11879702699)) (lf 1630279) (lf 1892455)) (node (node (lf 4093878293) (lf 3244363) (lf 4093878293) (lf 4093878293)) (node (lf 4228325415) (lf 125357748158536) (lf 4228325415) (lf 4228325415)) (lf 1679563) (lf 59930565189677)) (node (node (lf 11476967587) (lf 3424633) (lf 11476967587) (lf 11476967587)) (lf 1548349) (lf 1531270608053633044) (lf 62129856946225)))) (node (node (node (node (lf 1204359) (lf 141303419314385) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 3539327) (lf 99517413531813) (lf 99517413531813)) (lf 106115557187757) (lf 6510272597)) (node (node (lf 927837191354318982) (lf 3285391) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102815948431523) (lf 15704580202) (lf 102815948431523) (lf 102815948431523)) (lf 141300197630113) (lf 1843297)) (node (node (lf 1677910025) (lf 3326251) (lf 1677910025) (lf 1677910025)) (node (lf 91882494649641645491191824) (lf 128654135607336) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1646665) (lf 136904835915977)) (node (node (lf 6375858207) (lf 3211615) (lf 6375858207) (lf 6375858207)) (node (lf 3825541145) (lf 131955757547606) (lf 3825541145) (lf 3825541145)) (lf 14966989007) (lf 139104127639757))) (node (node (node (lf 1105927) (lf 1892567) (lf 1105927) (lf 1105927)) (node (lf 6912598055) (lf 13422862408) (lf 6912598055) (lf 6912598055)) (lf 9298023808194401697964) (lf 8120967241)) (node (node (lf 5570256915) (lf 3244301) (lf 5570256915) (lf 5570256915)) (node (lf 3288703013) (lf 12886089792) (lf 3288703013) (lf 3288703013)) (lf 13356277955) (lf 7181475939)) (node (node (lf 828746454143238280) (lf 3522871) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 434227) (lf 138550545711156) (lf 434227) (lf 434227)) (lf 1044949476249731208) (lf 9150634525732254580904)) (node (node (lf 35736342732825) (lf 3424615) (lf 35736342732825) (lf 35736342732825)) (node (lf 101716973658265) (lf 126459138850916) (lf 101716973658265) (lf 101716973658265)) (lf 101553310987325458780586000) (lf 62129856929895))) (node (node (node (lf 237585) (lf 17249050861) (lf 237585) (lf 237585)) (node (lf 10920724715757726105608) (lf 16107217008) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 4228341791) (lf 16980336845)) (node (node (lf 99516071190675) (lf 3211543) (lf 99516071190675) (lf 99516071190675)) (node (lf 8707709976289488486564) (lf 15704662122) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 117111747289283) (lf 13134568224772871192612)) (node (node (lf 120409073901723) (lf 3195205) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363464596172608782356) (lf 14631305280) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1053955576194228418) (lf 130857723322538)) (node (node (lf 8265006124671624773776) (lf 3441009) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 11584834534455803985946) (lf 8855446076609772716176) (lf 132507192090855))) (node (node (node (lf 253969) (lf 141304224555201) (lf 253969) (lf 253969)) (node (lf 6789194545579406164104) (lf 12886007872) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 11806208975238511067168) (lf 6510338135)) (node (node (lf 5838675991) (lf 3309861) (lf 5838675991) (lf 5838675991)) (node (lf 11745452199) (lf 125354526933016) (lf 11745452199) (lf 11745452199)) (lf 56630687883331) (lf 1612349146651181094)) (node (node (lf 1286299) (lf 3391821) (lf 1286299) (lf 1286299)) (node (lf 4228276247) (lf 136352864600136) (lf 4228276247) (lf 4228276247)) (lf 15906513101) (lf 62129722662989)) (node (node (lf 29139809902627) (lf 3539321) (lf 29139809902627) (lf 29139809902627)) (lf 68723839311931) (lf 6376054867) (lf 1657386792527724592)))) (node (node (node (node (lf 1597587) (lf 9445818464107210014928) (lf 1597587) (lf 1597587)) (node (lf 6641602578041397330052) (lf 1187973) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 103916399665309) (lf 6510272585)) (node (node (lf 663569) (lf 3416479) (lf 663569) (lf 663569)) (node (lf 129204361715875) (lf 16644104312) (lf 129204361715875) (lf 129204361715875)) (lf 9445602264933595480224) (lf 1585320401457250336)) (node (node (lf 84122774184073) (lf 3260721) (lf 84122774184073) (lf 84122774184073)) (node (lf 132503030849709) (lf 102266661453876) (lf 132503030849709) (lf 132503030849709)) (lf 5436416069) (lf 132506789388489)) (node (node (lf 14966595743) (lf 3375457) (lf 14966595743) (lf 14966595743)) (node (lf 35737953542169) (lf 15302606948) (lf 35737953542169) (lf 35737953542169)) (lf 16040714443) (lf 132507057823917))) (node (node (node (lf 581639) (lf 17249018089) (lf 581639) (lf 581639)) (node (lf 127005338443943) (lf 14362386518) (lf 127005338443943) (lf 127005338443943)) (lf 9298023808193998979228) (lf 14967070923)) (node (node (lf 10403111059) (lf 3162383) (lf 10403111059) (lf 10403111059)) (node (lf 7315234853) (lf 14228267092) (lf 7315234853) (lf 7315234853)) (lf 1613893) (lf 6913024067)) (node (node (lf 32437673631771) (lf 3522875) (lf 32437673631771) (lf 32437673631771)) (node (lf 483379) (lf 117660227125306) (lf 483379) (lf 483379)) (lf 1486230763086635074) (lf 61030211084331)) (node (node (lf 87046200935750735069642768) (lf 3391851) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 136902151184553) (lf 138553766936676) (lf 136902151184553) (lf 136902151184553)) (lf 123709085573325) (lf 62129856897103))) (node (node (node (lf 630813) (lf 140754468831420) (lf 630813) (lf 630813)) (node (lf 101716168335525) (lf 16912523388) (lf 101716168335525) (lf 101716168335525)) (lf 106115691405471) (lf 15101239453)) (node (node (lf 117110136283283) (lf 3195163) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228259887) (lf 16644186232) (lf 4228259887) (lf 4228259887)) (lf 125907840344261) (lf 128108474179749)) (node (node (lf 981886983952629915) (lf 3162439) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 101716973625493) (lf 128655746220096) (lf 101716973625493) (lf 101716973625493)) (lf 5167996997) (lf 130857655943338)) (node (node (lf 2617548835) (lf 3359091) (lf 2617548835) (lf 2617548835)) (lf 105016045559963) (lf 5839151171) (lf 132507192058031))) (node (node (node (lf 647199) (lf 141303419248833) (lf 647199) (lf 647199)) (node (lf 8560118009301034123400) (lf 14228185172) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691389105) (lf 6376054815)) (node (node (lf 87421443301523) (lf 3227943) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040452263) (lf 136349643374616) (lf 16040452263) (lf 16040452263)) (lf 113812943986883) (lf 16040927463)) (node (node (lf 12684861589) (lf 3162451) (lf 12684861589) (lf 12684861589)) (node (lf 1396149973103820822) (lf 123159530176596) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 1695823) (lf 68726792429645)) (node (node (lf 55528357437477) (lf 3391869) (lf 55528357437477) (lf 55528357437477)) (lf 68723570860077) (lf 6376054807) (lf 132507192107185))))) (node (node (node (node (node (lf 286739) (lf 132507191877809) (lf 286739) (lf 286739)) (node (lf 88255274414894044026257412) (lf 3539325) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 68723839311917) (lf 52232641372183)) (node (node (lf 1695889) (lf 1157561459784024256) (lf 1695889) (lf 1695889)) (node (lf 58827831894059) (lf 15033171975) (lf 58827831894059) (lf 58827831894059)) (lf 141300197744801) (lf 123710025162959)) (node (node (lf 963853893275631750) (lf 3457321) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 62125695688745) (lf 109962437656616) (lf 62125695688745) (lf 62125695688745)) (lf 127008023060679) (lf 132506789404901)) (node (node (lf 2214846487) (lf 3375445) (lf 2214846487) (lf 2214846487)) (node (lf 4362543157) (lf 136353669906516) (lf 4362543157) (lf 4362543157)) (lf 5302214727) (lf 132507057873125))) (node (node (node (lf 172037) (lf 9445818463007429755056) (lf 172037) (lf 172037)) (node (lf 1368103) (lf 12080021509) (lf 1368103) (lf 1368103)) (lf 106115557138589) (lf 8120885273)) (node (node (lf 1204243) (lf 3383707) (lf 1204243) (lf 1204243)) (node (lf 1053944578930204834) (lf 11274616849) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5033730115) (lf 141302345490593)) (node (node (lf 88520954912905) (lf 3473717) (lf 88520954912905) (lf 88520954912905)) (node (lf 132503030833321) (lf 14631206964) (lf 132503030833321) (lf 132503030833321)) (lf 114912455598217) (lf 136905372803273)) (node (node (lf 14966579351) (lf 3375461) (lf 14966579351) (lf 14966579351)) (node (lf 35737953443865) (lf 16913219708) (lf 35737953443865) (lf 35737953443865)) (lf 1712209) (lf 9298240007368016167116))) (node (node (node (lf 40134926082057) (lf 2072701) (lf 40134926082057) (lf 40134926082057)) (node (lf 1384489) (lf 15301640197) (lf 1384489) (lf 1384489)) (lf 4362592303) (lf 15101288661)) (node (node (lf 46732801122323) (lf 3326223) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218155) (lf 15033171985) (lf 15906218155) (lf 15906218155)) (lf 55531042054213) (lf 1876069)) (node (node (lf 102815008792731) (lf 3375425) (lf 102815008792731) (lf 102815008792731)) (node (lf 1482805) (lf 128655343566906) (lf 1482805) (lf 1482805)) (lf 129206375243971) (lf 13355938164705535279146)) (node (node (lf 123708011454623) (lf 3309933) (lf 123708011454623) (lf 123708011454623)) (node (lf 1116998273120764056) (lf 131957099724906) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 123709085556937) (lf 61030076833871))) (node (node (node (lf 1679505) (lf 210014103650366) (lf 1679505) (lf 1679505)) (node (lf 97318121808009) (lf 11274616839) (lf 97318121808009) (lf 97318121808009)) (lf 105015844126878) (lf 1135030266031145164)) (node (node (lf 6641530511650192507012) (lf 3359011) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228243495) (lf 102264782405656) (lf 4228243495) (lf 4228243495)) (lf 8412670170696942895236) (lf 127558718357668)) (node (node (lf 4093878299) (lf 3457353) (lf 4093878299) (lf 4093878299)) (node (lf 103366241058964) (lf 117661166649416) (lf 103366241058964) (lf 103366241058964)) (lf 12249124497688531386436) (lf 62129722712109)) (node (node (lf 6644129827) (lf 3252619) (lf 6644129827) (lf 6644129827)) (lf 855787295844155546) (lf 5704933397) (lf 1080995317645164718)))) (node (node (node (node (lf 1204357) (lf 141303419347153) (lf 1204357) (lf 1204357)) (node (lf 99517413499043) (lf 3441023) (lf 99517413499043) (lf 99517413499043)) (lf 95507501207548606221221916) (lf 14967038103)) (node (node (lf 1433759) (lf 3219847) (lf 1433759) (lf 1433759)) (node (lf 10994736881380318609451) (lf 15435874311) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 141300197728417) (lf 1008928926708908190)) (node (node (lf 18143619768341) (lf 3244331) (lf 18143619768341) (lf 18143619768341)) (node (lf 62126769446953) (lf 123156577386536) (lf 62126769446953) (lf 62126769446953)) (lf 8486466154191170060422) (lf 136905372803303)) (node (node (lf 6375596059) (lf 3408215) (lf 6375596059) (lf 6375596059)) (node (lf 4362543145) (lf 125358687682646) (lf 4362543145) (lf 4362543145)) (lf 7449862223) (lf 139104127639781))) (node (node (node (lf 1220741) (lf 203416228479026) (lf 1220741) (lf 1220741)) (node (lf 56628003282983) (lf 12885426181) (lf 56628003282983) (lf 56628003282983)) (lf 139100905971885) (lf 8120868937)) (node (node (lf 5570207763) (lf 3260681) (lf 5570207763) (lf 5570207763)) (node (lf 3020251173) (lf 12482723857) (lf 3020251173) (lf 3020251173)) (lf 6644359235) (lf 141302345375905)) (node (node (lf 6789122479188201341064) (lf 3424567) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8855234388183685070992) (lf 128654940913716) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8560226109437932765320) (lf 9150666052579048063176)) (node (node (lf 53328528793629) (lf 3539301) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115288703145) (lf 131956428636256) (lf 106115288703145) (lf 106115288703145)) (lf 62127843418185) (lf 9298226494919463764140))) (node (node (node (lf 6198790635083801870468) (lf 208915598770236) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 31339370061861) (lf 15704342533) (lf 31339370061861) (lf 31339370061861)) (lf 4362592287) (lf 14698586317)) (node (node (lf 83417800140907063963435012) (lf 3195157) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12684992677) (lf 15435874321) (lf 12684992677) (lf 12684992677)) (lf 112713432342723) (lf 1603340847750594628)) (node (node (lf 120409073885339) (lf 3547567) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538930286613) (lf 109964048269376) (lf 33538930286613) (lf 33538930286613)) (lf 129207314800843) (lf 130307900137643)) (node (node (lf 123708011454617) (lf 3342703) (lf 123708011454617) (lf 123708011454617)) (node (lf 34638576115755) (lf 138554572243056) (lf 34638576115755) (lf 34638576115755)) (lf 8265082710607389065360) (lf 7449927759))) (node (node (node (lf 1679517) (lf 141304224751809) (lf 1679517) (lf 1679517)) (node (lf 101716705222793) (lf 12482723847) (lf 101716705222793) (lf 101716705222793)) (lf 11806208975238779568176) (lf 1135026967093543068)) (node (node (lf 1237015) (lf 3178789) (lf 1237015) (lf 1237015)) (node (lf 11879702695) (lf 117657945423896) (lf 11879702695) (lf 11879702695)) (lf 56629748359235) (lf 61029808365607)) (node (node (lf 10805813403) (lf 3260747) (lf 10805813403) (lf 10805813403)) (node (lf 4228325399) (lf 126457259802696) (lf 4228325399) (lf 4228325399)) (lf 15906480331) (lf 68726792478797)) (node (node (lf 11476983971) (lf 3449251) (lf 11476983971) (lf 11476983971)) (lf 35738222026805) (lf 14295802005) (lf 1657386792662171728)))) (node (node (node (node (lf 1335431) (lf 141303419314353) (lf 1335431) (lf 1335431)) (node (lf 125905692598437) (lf 1089543) (lf 125905692598437) (lf 125905692598437)) (lf 106115557187741) (lf 5839167561)) (node (node (lf 139273) (lf 3293443) (lf 139273) (lf 139273)) (node (lf 129204227498147) (lf 16107044871) (lf 129204227498147) (lf 129204227498147)) (lf 7121298999747529801888) (lf 6510338129)) (node (node (lf 3825410071) (lf 3178801) (lf 3825410071) (lf 3825410071)) (node (lf 91882494649641645356941328) (lf 131952670539816) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 4899528773) (lf 136904835915945)) (node (node (lf 10805829787) (lf 3277151) (lf 10805829787) (lf 10805829787)) (node (lf 8120639529) (lf 136353804124246) (lf 8120639529) (lf 8120639529)) (lf 16040730831) (lf 139104127639725))) (node (node (node (lf 73735) (lf 16644882646) (lf 73735) (lf 73735)) (node (lf 88859811084653856798556166) (lf 14227767301) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9298023808194401697948) (lf 6510157849)) (node (node (lf 82814444134824463330082835) (lf 3260685) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4094042157) (lf 13422362641) (lf 4094042157) (lf 4094042157)) (lf 13624713411) (lf 6778806339)) (node (node (lf 828750302635278472) (lf 3359035) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3959857203) (lf 105565599039546) (lf 3959857203) (lf 3959857203)) (lf 1663051) (lf 9150666052579047833768)) (node (node (lf 53330676293661) (lf 3457383) (lf 53330676293661) (lf 53330676293661)) (node (lf 136901614280873) (lf 128658162139236) (lf 136901614280873) (lf 136901614280873)) (lf 101553901283135817486237712) (lf 7584211051))) (node (node (node (lf 368657) (lf 141304224653501) (lf 368657) (lf 368657)) (node (lf 10920724719606218145800) (lf 16643981317) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 516143) (lf 16980336797)) (node (node (lf 117108257235091) (lf 3227927) (lf 117108257235091) (lf 117108257235091)) (node (lf 1433647) (lf 16107044881) (lf 1433647) (lf 1433647)) (lf 125907840311491) (lf 1603340847750348836)) (node (node (lf 120409073868947) (lf 3227973) (lf 120409073868947) (lf 120409073868947)) (node (lf 11363446580124630417428) (lf 123158187999296) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1053962173398221003) (lf 1071986469458493610)) (node (node (lf 8265006124671624741008) (lf 3457393) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 11584825526706189451290) (lf 5839167571) (lf 132507192090831))) (node (node (node (lf 385041) (lf 141303956250849) (lf 385041) (lf 385041)) (node (lf 8560118009301034123428) (lf 13422362631) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 11806208974138999439392) (lf 6510338127)) (node (node (lf 5838659603) (lf 3326245) (lf 5838659603) (lf 5838659603)) (node (lf 12819226795) (lf 126454038577176) (lf 12819226795) (lf 12819226795)) (lf 56630687948871) (lf 1612345298024710182)) (node (node (lf 10805813397) (lf 3178833) (lf 10805813397) (lf 10805813397)) (node (lf 3422871575) (lf 138551887888456) (lf 3422871575) (lf 3422871575)) (lf 1679557) (lf 62129722662957)) (node (node (lf 55528088969251) (lf 3187075) (lf 55528088969251) (lf 55528088969251)) (lf 33539064504365) (lf 5839151175) (lf 132507192107241)))) (node (node (node (node (lf 1597603) (lf 9445818464107210014896) (lf 1597603) (lf 1597603)) (node (lf 8412490009117514285188) (lf 10200743941) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139100906021045) (lf 8120967255)) (node (node (lf 1187977) (lf 3449251) (lf 1187977) (lf 1187977)) (node (lf 129205167055019) (lf 16912449543) (lf 129205167055019) (lf 129205167055019)) (lf 9445602264933327044768) (lf 15101321425)) (node (node (lf 101715094462613) (lf 3309873) (lf 101715094462613) (lf 101715094462613)) (node (lf 106114751783081) (lf 105565196386356) (lf 106114751783081) (lf 106114751783081)) (lf 44535120437257) (lf 132506789388457)) (node (node (lf 10671579287) (lf 3408225) (lf 10671579287) (lf 10671579287)) (node (lf 66524816023605) (lf 15436824678) (lf 66524816023605) (lf 66524816023605)) (lf 14966972615) (lf 139104396091597))) (node (node (node (lf 1122439) (lf 17249018041) (lf 1122439) (lf 1122439)) (node (lf 783718705347707014) (lf 1785861) (lf 783718705347707014) (lf 783718705347707014)) (lf 1564735) (lf 14967070875)) (node (node (lf 84672462880915) (lf 3211535) (lf 84672462880915) (lf 84672462880915)) (node (lf 7315365933) (lf 14362001425) (lf 7315365933) (lf 7315365933)) (lf 55530236715075) (lf 6913024035)) (node (node (lf 32437673615379) (lf 3178813) (lf 32437673615379) (lf 32437673615379)) (node (lf 417827) (lf 14631256122) (lf 417827) (lf 417827)) (lf 1486246156383649867) (lf 59930565173291)) (node (node (lf 106113677910173) (lf 3441003) (lf 106113677910173) (lf 106113677910173)) (node (lf 136902151184537) (lf 128658296356966) (lf 136902151184537) (lf 136902151184537)) (lf 132505178595533) (lf 62129856897071))) (node (node (node (lf 630829) (lf 7449862207) (lf 630829) (lf 630829)) (node (lf 128104447402149) (lf 1105937) (lf 128104447402149) (lf 128104447402149)) (lf 105565935583406) (lf 16980385997)) (node (node (lf 99516339658901) (lf 3244315) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449485359) (lf 16912449553) (lf 7449485359) (lf 7449485359)) (lf 125908377215173) (lf 130307497435301)) (node (node (lf 981886983818403986) (lf 3211591) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103915996881045) (lf 131954281152576) (lf 103915996881045) (lf 103915996881045)) (lf 7315497035) (lf 1941613)) (node (node (lf 2885984291) (lf 3391859) (lf 2885984291) (lf 2885984291)) (lf 103916399583387) (lf 5839151123) (lf 131407411994831))) (node (node (node (lf 647215) (lf 1157563659344281824) (lf 647215) (lf 647215)) (node (lf 8560118009301034107016) (lf 14362001415) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691389089) (lf 12913153249393488019486)) (node (node (lf 118207768879251) (lf 3309863) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040583343) (lf 138548666662936) (lf 16040583343) (lf 16040583343)) (lf 118210990497987) (lf 15638257831)) (node (node (lf 1286293) (lf 3195219) (lf 1286293) (lf 1286293)) (node (lf 1396146674166186006) (lf 125358553464916) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 5436465227) (lf 68726792429613)) (node (node (lf 55528894308389) (lf 3416479) (lf 55528894308389) (lf 55528894308389)) (lf 68723570860061) (lf 5839052823) (lf 141303419363561))))) (node (node (node (node (node (lf 548883) (lf 141303419347177) (lf 548883) (lf 548883)) (node (lf 95119098552483) (lf 3359103) (lf 95119098552483) (lf 95119098552483)) (lf 68723839311901) (lf 12617996332616565440534)) (node (node (lf 1302663) (lf 3162371) (lf 1302663) (lf 1302663)) (node (lf 58827831861283) (lf 15033491552) (lf 58827831861283) (lf 58827831861283)) (lf 141300197728441) (lf 123710025162911)) (node (node (lf 963857191877664902) (lf 3522857) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 35737416605737) (lf 116559507521576) (lf 35737416605737) (lf 35737416605737)) (lf 118211393151171) (lf 136904835916005)) (node (node (lf 4228128799) (lf 3391829) (lf 4228128799) (lf 4228128799)) (node (lf 3825639465) (lf 138552693194836) (lf 3825639465) (lf 3825639465)) (lf 6375989323) (lf 139104396091627))) (node (node (node (lf 303109) (lf 811091) (lf 303109) (lf 303109)) (node (lf 2751782947) (lf 12080685108) (lf 2751782947) (lf 2751782947)) (lf 139101174472885) (lf 6510256201)) (node (node (lf 1543675923) (lf 3178761) (lf 1543675923) (lf 1543675923)) (node (lf 1053944579064422562) (lf 11275477032) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5570601027) (lf 17248821457)) (node (node (lf 101715631349909) (lf 3522869) (lf 101715631349909) (lf 101715631349909)) (node (lf 132504104607917) (lf 123157382692916) (lf 132504104607917) (lf 132504104607917)) (lf 128106595131529) (lf 136905372803241)) (node (node (lf 14966841503) (lf 3391845) (lf 14966841503) (lf 14966841503)) (node (lf 66524816023593) (lf 125359358771296) (lf 66524816023593) (lf 66524816023593)) (lf 62127843434573) (lf 9298240007368016167084))) (node (node (node (lf 79790579942186610048679940) (lf 25502392428) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786663461) (lf 15301910628) (lf 26940786663461) (lf 26940786663461)) (lf 4362592287) (lf 15101288653)) (node (node (lf 29139004497941) (lf 3358995) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686309) (lf 15033573472) (lf 11879686309) (lf 11879686309)) (lf 55531042086981) (lf 59930162520101)) (node (node (lf 120407194837147) (lf 3408193) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538661834789) (lf 131953878499386) (lf 33538661834789) (lf 33538661834789)) (lf 129207314784459) (lf 13355938164155175485482)) (node (node (lf 106113677893785) (lf 3342701) (lf 106113677893785) (lf 106113677893785)) (node (lf 1116994424494424216) (lf 136355146301546) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 132505178579145) (lf 61030076833839))) (node (node (node (lf 1286277) (lf 210014103650366) (lf 1286277) (lf 1286277)) (node (lf 128104984289445) (lf 11275395112) (lf 128104984289445) (lf 128104984289445)) (lf 1581121) (lf 1008926177527169180)) (node (node (lf 7822122132367603810436) (lf 3391779) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449468967) (lf 105563317338136) (lf 7449468967) (lf 7449468967)) (lf 8412670172895966150788) (lf 129757741613220)) (node (node (lf 2214830101) (lf 3162443) (lf 2214830101) (lf 2214830101)) (node (lf 846777897163456660) (lf 14631370824) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027432139) (lf 68726792478821)) (node (node (lf 87650737709102135901454371) (lf 3375481) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 103366643761306) (lf 46734814781461) (lf 1076488969238724782)))) (node (node (node (node (lf 1335429) (lf 141303419347121) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 3473791) (lf 125905692565667) (lf 125905692565667)) (lf 95509714830349899919622172) (lf 14430036119)) (node (node (lf 1695903) (lf 3227907) (lf 1695903) (lf 1695903)) (node (lf 102816082665643) (lf 15436144742) (lf 102816082665643) (lf 102816082665643)) (lf 106115288670369) (lf 1008928926440472734)) (node (node (lf 1677910037) (lf 3260715) (lf 1677910037) (lf 1677910037)) (node (lf 91880723694654925561987088) (lf 125355600674856) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 8486466157489772093574) (lf 132506789404873)) (node (node (lf 4228112407) (lf 3424599) (lf 4228112407) (lf 4228112407)) (node (lf 4362543129) (lf 126458199326806) (lf 4362543129) (lf 4362543129)) (lf 14027448523) (lf 130307900350669))) (node (node (node (lf 1351813) (lf 2040039) (lf 1351813) (lf 1351813)) (node (lf 6912548903) (lf 12885991488) (lf 6912548903) (lf 6912548903)) (lf 139100905971869) (lf 5704851481)) (node (node (lf 1812127763) (lf 3178765) (lf 1812127763) (lf 1812127763)) (node (lf 4094009387) (lf 12483436602) (lf 4094009387) (lf 4094009387)) (lf 5570650179) (lf 1153045214564843680)) (node (node (lf 720660063086346376) (lf 3473719) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8855301943827497320592) (lf 131953475846196) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1044945627757707400) (lf 9150666052579048063144)) (node (node (lf 35736342749209) (lf 3359079) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115288703129) (lf 136354475212896) (lf 106115288703129) (lf 106115288703129)) (lf 62128917192781) (lf 9298240007367613317292))) (node (node (node (lf 7379382255801213173892) (lf 208915598770236) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10920724719606218145828) (lf 15704563818) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 516155) (lf 16980336853)) (node (node (lf 83418980732527781374738436) (lf 3227925) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906218149) (lf 15436226662) (lf 15906218149) (lf 15906218149)) (lf 117111478853827) (lf 1603340847750594596)) (node (node (lf 102815008776339) (lf 3391811) (lf 102815008776339) (lf 102815008776339)) (node (lf 33538661720085) (lf 116561118134336) (lf 33538661720085) (lf 33538661720085)) (lf 129207314768067) (lf 131407411765419)) (node (node (lf 7084274890716363292816) (lf 3375473) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 11584834534455804051498) (lf 138555109113976) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 8855378520966094717072) (lf 7449927727))) (node (node (node (lf 1679533) (lf 141304224686305) (lf 1679533) (lf 1679533)) (node (lf 128105521225897) (lf 12483354682) (lf 128105521225897) (lf 128105521225897)) (lf 11806208975238779568160) (lf 1135030265628426396)) (node (node (lf 1677910035) (lf 3195173) (lf 1677910035) (lf 1677910035)) (node (lf 12819243183) (lf 14630977560) (lf 12819243183) (lf 12819243183)) (lf 56630151028807) (lf 56631493189671)) (node (node (lf 10537361557) (lf 3293515) (lf 10537361557) (lf 10537361557)) (node (lf 3825524759) (lf 128656283091016) (lf 3825524759) (lf 3825524759)) (lf 14027432133) (lf 68726792478765)) (node (node (lf 93469629776035) (lf 3473785) (lf 93469629776035) (lf 93469629776035)) (lf 35738222026797) (lf 14295793812) (lf 1657386792662171696)))) (node (node (node (node (lf 1597575) (lf 132506789224625) (lf 1597575) (lf 1597575)) (node (lf 125906229469349) (lf 1187845) (lf 125906229469349) (lf 125906229469349)) (lf 139101174472891) (lf 8120885333)) (node (node (lf 270353) (lf 3326211) (lf 270353) (lf 270353)) (node (lf 129205167038635) (lf 16107233392) (lf 129205167038635) (lf 129205167038635)) (lf 9445602264933595545776) (lf 6510338081)) (node (node (lf 2214797333) (lf 3211569) (lf 2214797333) (lf 2214797333)) (node (lf 97318524526761) (lf 136350717116456) (lf 97318524526761) (lf 97318524526761)) (lf 40136939708425) (lf 128108608430249)) (node (node (lf 10805829783) (lf 3318163) (lf 10805829783) (lf 10805829783)) (node (lf 8120639513) (lf 138552827412566) (lf 8120639513) (lf 8120639513)) (lf 13893198023) (lf 139104396091621))) (node (node (node (lf 188423) (lf 2039929) (lf 188423) (lf 188423)) (node (lf 96218610196643) (lf 14228168788) (lf 96218610196643) (lf 96218610196643)) (lf 9298023808194401632412) (lf 8120967193)) (node (node (lf 10134659219) (lf 3293453) (lf 10134659219) (lf 10134659219)) (node (lf 7315267629) (lf 13422960712) (lf 7315267629) (lf 7315267629)) (lf 13624729795) (lf 6778806307)) (node (node (lf 828750302635262088) (lf 3391803) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 3557187619) (lf 109963645616186) (lf 3557187619) (lf 3557187619)) (lf 43435877294147) (lf 1925227)) (node (node (lf 53330676293657) (lf 3539303) (lf 53330676293657) (lf 53330676293657)) (node (lf 136901614280857) (lf 131956697071716) (lf 136901614280857) (lf 136901614280857)) (lf 101553901350691461298487312) (lf 62129856929871))) (node (node (node (lf 630801) (lf 17249050813) (lf 630801) (lf 630801)) (node (lf 10920724719606218129416) (lf 16644087928) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 516127) (lf 15101239501)) (node (node (lf 99516339626131) (lf 3277079) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719403) (lf 16107315312) (lf 3288719403) (lf 3288719403)) (lf 125908377182403) (lf 130307766132933)) (node (node (lf 837756402579759250) (lf 3293509) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363464594523139899412) (lf 125357211287616) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1679437) (lf 1071986469458493610)) (node (node (lf 8265006124671490523280) (lf 3482023) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 11584834533905444192282) (lf 5704933443) (lf 132507192090799))) (node (node (node (lf 647185) (lf 141303956250817) (lf 647185) (lf 647185)) (node (lf 8560081976655523119240) (lf 13422878792) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691421881) (lf 6510338079)) (node (node (lf 5838725143) (lf 3162407) (lf 5838725143) (lf 5838725143)) (node (lf 16040452267) (lf 128653061865496) (lf 16040452267) (lf 16040452267)) (lf 98530627489893313900199942) (lf 1612349146650951718)) (node (node (lf 12684894365) (lf 3211601) (lf 12684894365) (lf 12684894365)) (node (lf 4228177943) (lf 117661971955796) (lf 4228177943) (lf 4228177943)) (lf 15906480325) (lf 68727060930637)) (node (node (lf 55528894275619) (lf 3219847) (lf 55528894275619) (lf 55528894275619)) (lf 33539064504349) (lf 5839151127) (lf 141303419363565)))) (node (node (node (node (lf 873787397950718084) (lf 8892402629997261095088) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526037914533249156) (lf 10201636888) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139100906021037) (lf 6510272537)) (node (node (lf 1319057) (lf 3482023) (lf 1319057) (lf 1319057)) (node (lf 129205167022243) (lf 16912539772) (lf 129205167022243) (lf 129205167022243)) (lf 9445602263833815416992) (lf 17248821471)) (node (node (lf 88520954929289) (lf 3375413) (lf 88520954929289) (lf 88520954929289)) (node (lf 132503030849705) (lf 109963242962996) (lf 132503030849705) (lf 132503030849705)) (lf 12101424440460528091144) (lf 136904835899593)) (node (node (lf 12819095707) (lf 3490145) (lf 12819095707) (lf 12819095707)) (node (lf 31339638497305) (lf 15705260138) (lf 31339638497305) (lf 31339638497305)) (lf 16040714439) (lf 139104396091565))) (node (node (node (lf 1237127) (lf 16712016057) (lf 1237127) (lf 1237127)) (node (lf 1035920284480454790) (lf 1785989) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 4362592315) (lf 14698504347)) (node (node (lf 1220629) (lf 3244303) (lf 1220629) (lf 1220629)) (node (lf 11879686315) (lf 14362484822) (lf 11879686315) (lf 11879686315)) (lf 55530505150531) (lf 7181459523)) (node (node (lf 10404224882845128286226) (lf 3277117) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 417811) (lf 123157785346106) (lf 417811) (lf 417811)) (lf 113813212455107) (lf 61030076801067)) (node (node (lf 123705863954589) (lf 3457387) (lf 123705863954589) (lf 123705863954589)) (node (lf 136901614182553) (lf 131956831289446) (lf 136901614182553) (lf 136901614182553)) (lf 123709085573321) (lf 7584211023))) (node (node (node (lf 9887797121271134814212) (lf 25636487262) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716168335497) (lf 1187975) (lf 101716168335497) (lf 101716168335497)) (lf 105565935583390) (lf 16980385949)) (node (node (lf 117108525703317) (lf 3277083) (lf 117108525703317) (lf 117108525703317)) (node (lf 3154468903) (lf 16912621692) (lf 3154468903) (lf 3154468903)) (lf 125908377247941) (lf 129757943210180)) (node (node (lf 1286173) (lf 3227975) (lf 1286173) (lf 1286173)) (node (lf 103366442524836) (lf 136352327729216) (lf 103366442524836) (lf 103366442524836)) (lf 5436448837) (lf 62129722712165)) (node (node (lf 2886000675) (lf 3424627) (lf 2886000675) (lf 2886000675)) (lf 105015911211163) (lf 12470386349580669698066) (lf 131407411994799))) (node (node (node (lf 9961593105864873607174) (lf 1157563659344281792) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1400875) (lf 14362402902) (lf 1400875) (lf 1400875)) (lf 141300197744825) (lf 123710025195735)) (node (node (lf 118208171548823) (lf 3375401) (lf 118208171548823) (lf 118208171548823)) (node (lf 8781505959783715651750) (lf 98967321215016) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127007083520195) (lf 131407143297191)) (node (node (lf 1548445) (lf 3227987) (lf 1548445) (lf 1548445)) (node (lf 1396149973103722518) (lf 126458065109076) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 5436465223) (lf 110016382146554406048989228)) (node (node (lf 55528894341157) (lf 3441021) (lf 55528894341157) (lf 55528894341157)) (lf 35738221977645) (lf 52232641470535) (lf 132507192074449))))))
set_option maxRecDepth 524288 in
private def p2473442 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x226c44f89011356210c68f8a450e42263c5104cab877a0efc5168a21105e29241178449195532e652a8373144a349c65c8a4110f221ac43a8a2d14b229442248cca99730dcc5128d3f145a21dc5288673004e00944178a4906661ee465c4d3f86e62894013802506660d5448f88a5140e34f63398c669a4f349c52a4cdf94122692633c44910c5263e013802318cd26164f6898e86e7349c08a8a1d130a0dca633c22f04a5262e504898a930b349c4c28a2d10f2290408a8a1d076e184c50b8a3486e70edc421882f142e292451a861514621cac66f8372930b349c2fd844910c6281c45289850bee045450e83b70052009450b85eb1469285e50b802101c2319c1b08d3b859a0d8a65dcc6913490dce38f871306e632ea69cc69708e534de4d58861113e283a1b9ca4906e6291269ac2170e3a1b82699c6b91a6313c43784d2f842e1c743c286e08b0716042c14d2b875a333a694c3ad194133ee208835e99e70eb41948494918b01fc44c88c49127230444989950cf92f7e41486f4920b292468f8a4486ef0ccc1aa411581e604521b9cd0b1a3d045651c811501da349c52a86310c7228d45188d29145a33cc4198a4906ee0dcc67188a5135e281c4828a510f7234ba482c027004a008c41c89e913de226c44f8921134e24141aa8d1f04a628945228a210e362f7a67cc79900e133ce6798637148218e451881151066292467d8027004633944308cf91072288469589f299f7045467d4cf381da18dc520811510f629444198cf314920ddc41c87b913ce22944d78a071a5f1bdc42f84eb1a5b19c43084d299a4e295451c84490c6e290431c8a31022a04444198a491072279c4528a0710c21ee452885cb1a5134ae12989079146241a694c83913ce27a44f588a51136227450389a71292218468f84730f621f0c5228301149a1c6c3c2881e9a4f20c451c4d258f9a217a481c9ed1205348e64889a49a4334644254d1f8052009c6434d1d89ba1b7a68dc799104933d63ce8cf49a332fa44914d178f72345635886f09a271ac437a4d118d62343e3dc86f29a1b19cc4314d0b99ee2402684c85f1922266a683c2f90125341627586f09a0733fc4a345838b06217a680c93d081d32ee01380230e5632ea64ccc99107133fe4fe892099fb339442f4cfb9062295431b8639148228c44198a49045e28846738cf98f621ee452885cb0e520ca44114cf793fa269a67ac79f00e133ce41988311492295431b8a4110f62944678c8390f72325263acc7510c133be3e186f899db24a4504894499d722744f54ce999ca218a46cc9f511b1339e4308ce5940e2294671c9e7107133864f589ed1291337e1178a2099bb22744f5883899b7069c2314cd990c6163443048db93ee236a66bccd1123d3356649886299a71efc42f4cd1914a281c4314ccf86521272666c41d07c5332e013802508060d6448f89211246229444d889d140e251c4ff886108da1fac4244cc9842e1c8c3704cc793de30d43794cc589be01c2661c3f31095330644f8904997f1a242a68642997b1e8c0384cbb84a6288265cc355123e32de4528a0710bd32d646d89f711a532ce4f48cb193fa27ea657c89b13f6212a656cc91123d329649488a5194932ae013802506660d541bc8ca997fe247a653c89b136132166428904994b23fc1294ca3842e0d7a650c329093d327e2a78642924f228c4934c9d914a281c4304c9b885201c264cc9e913fa24841aa498793fa261a64bcc27124932564308c9393ce32465048a06991f31a44f34c8d8fe2322e4f589ed13a5322627786f0990f1ac43684c8593ae27ba47dc9e511f524d6452893499070cd4640c027004a0d5263fc4dd0a6531f603f8c77117931ee44488d9028131e63c6885a98ef223446d814098eb27b45064c738d0e1aba638c8bf12bf27944af4c3f987e2482637c8df121f272c4874c6d866a0fe41a84c6b8d76176c4164c69941226ba633c5ef06c205fc632c57500e1318e26286d098c31ac43674c5f8eee1de402f4c5d884601c262dc2d7051131664b389f512a1315e37286e10aee1e6c0384c55853e1d6a629c6b30ebe1d0a628c7d90125313e35987670e813136359876717e61d04625c9f9137328244dc4c498d661d1a623c56d058a01c2622c7b31751310e14783e49883269c61fc9fd13d130f641c8bae987703dc07a8c3298730de43798c37925e30d64eb89b4986708c41198bef97de002a618c3df0c8530be0f886e6985b02fc1aa4c2b82fe0f8a614c45b07c5309e44f89aa984b03cc1bd4c23845e0de2610c5790ea1307e329865500e1307644d892106a5306e445800a980b002c0ff8c0498331d4c3ad82d10ada01c260bc2f903dd305645e8c1380be304644688b0981f1ecc3794c0d91120314605c887001530262a78758980f002c602c05f110e27d44574c0386f230064f38bff941224a25fdcbfb11752ff616283e097f727d44ba47938f2a1e4c0384bf988220f8a5fbc44f10c12fd63b88bf3880621225f8c4fb0a9212e25f7c07f111627dc45e4bed917a01fa5f5c84717d322744ff4be7896a1d425f2c0db0bdd2f8e104836297c303842f74bdf89ba085c3724bdd97ba2e2c3198b6497bb18743108b6897b70e2c1c88b1c97b32e3430e8ba697a32f445ebcbd516ee18745bd4bd58c522f4e30b8b8a97a32e145ca8613175d) (ReplayFast.packedGroup 6 0xfac21e8aaf1cd31d4431f83e29c732b0c324864f1c722b1a733c1031ccb02ec1f14e638146027452f80850a6214cc26785109b0b028c05087b1104236143c38acf0f862b4a730cddd10bd375e22489e913d627f44f689fb141a211c6c788610eba375a72fc7b110c131fe38f8c7e9cbb27ec4234e5b941e1fc472cc9d713a9395e26e8e558c362ada729c5510eb1394622188609c9f13c468a4e4d8ebe370a725c71b10493926414837898770dec61d8378917f22fc03f4e478e0a1b7a4d0c7b11041267e4d0899e9c8b1d844234e43803605546e04e418a562ada71fc5ef09761b3271ec64f17a1312e62587429c7702fc2f74e398c522aea71bc0ed06f538d63228617157538ce3b886cc9c631d743704e2f87f2212a716c39d107131fe051809d18fd382e3948aa69be308bc1be48a58e1e1c6c56786b11595228645288a1010a020434786450d2122966f78df11c162b7c45086711c362292715c7b910bd38a641c8e278ee22faa452c0a1013e338c4528a0710c6319c21e8ab3093638961f58e109c4731a44fc4e2190521bca6f8cdf11bdd387e3f68e1d940e382650489ce9be30214040869f0d1a18f45638e0b114219c441b88811c36382423f84871072279c4528a0710c6113c6f84e098c6e18cc5518e09156d386e04f809d07060e2c1cb8aab1546038409b4e199956212a70bc8471c2b32ac42f4e1397d620e2708c84b1c1f33744ff4e0d99622672705c8a1010a020432786590d19382645080a3013e027409a81370c16381e2f6852a9c0b1ecc35c86f09c07126c5594e0186660d426ffc75d10b5372e2758dca9bf302fc6fc4dfd81b60d926fdc3c301c20f226fcc4bb0bdd37de0fe8c6099bf337c4944df187c62aba6c2c0a3014221a43868822914336144508ac71be22aea6fac75d0d9937ce27b8c7100fd37c63148def90622b6a6f6c0c906a937ae38f872b15962a9c3588de9845e1bca6c2cd851141379e117882d0de6329e65389dc9bcb11246338de386f237865068ddf93da24b26eeca0d1bb727b44d94dd983fa0d4464b8c629baf1ec43a88ad29b9f1bd41178aa6926304d455148a195762afc6e78abb013a228404f8931026a2a8c30c8abe9bab0fac425493191422afc55d80a3013e02740428a5f00c2286c4988619154604bc074801b1bae20bc28885311ba9375e55d8abf014602740428a5f00ca286c6eb84e70c2a2adc38985110a55375e38f8dd58c2a2ada6e9c1fd190d24c61db89309323184c56348a195762afc6e78abb0ce2374c55f88a11263186455148a1955603b455d8abf0baa028c04f809d0102297c0328a1b02120ccc00d80b7026e0e0c1df8aa71baa24c445089910c0e18542758ab70a621c7c273852a9bab0df4117882f159d374e04f809d0102297c6e98dd515b6041c1db81369bab185c55f4dd38102297c6e8c0b70211373e30b8ada9b9b0c343f74dcb8f621bc26e4cca906f5371e3da885e9b8b31043674dc38d661b3a6e0c5530c85252e23788a39146252a6dfca07114a26943674dbd8f861bc244ec9ff113a26a43674dbb8ce6217a6dcc33b06f536de12387ee9b6b213c5f4cbe9135136ce2d887ec9b6316c43f94daf8f861bca6d6c379048e11b26d5c4c30d9936a62ed88889b4f03cc6d2c43f06f5368e11786f49b43175c2ec8c069b3f1acc3b484c70d9936763b388489b3711246ccc3791b2f31d44964c1b8d6630563af86cc911727dc445488d911a130460d4913982a01fa44cc9130a7622644b84d9581e60df26c9c33306f536463a387430aba14ea6c7c7c3113d36361f6846e9b170e7419a83ed06a122be457805e97d72fac4f54d8986722222605c43d07c122264448c0a9b0f0fac24d4d858cfe2b0a6c1c4031095360606483529aff1acc3b38d7d8d9a35ee5f589a892cf27d44b34435896a15a42734433886a01ac2194d7990e235e43308c9a9af3216c3318cf49aef1ac43598bc10fa62f1a6bac84b13f235ce4528a0717ed346e2e48d1a993710ac64d4d718ae615bc36f4d6f8cba32f442d865f193535b62b585509ad715e4038865f0f5935a62ba84e09acf15d42734d659abe358e3d18c1e9ac3357c3cf8c1e9abf216c2148c1e9abb065c0d1849a9ab70ee46acc1cd0269355e213836098a31f6c6284d5593de20e2650c1cd1941354e26b801e9aa305e467a4d4f904a3536178881a9a97185c51a4d49859e01c26a3c23704f125964eb89649137248444d8d4593d220e269fc7b119f9285e2278d0c935729343b38a44931f0b34038489f889221821b9c85b0caa1e4a1b7c85b06c205f43c9411594aa0dcc4d583831a7e20c44178a3914920dbc1b68115144a0e1c51087210e56263c5224115905e29244188a39022a287450b8a350c2a17ec5188725113e29446a1c9a50f72229450388669a7f0e0c42149ab86e629544d58831105e28e4524836f06da0e14516887910ee29045288d0d0f72283444e89b31a7d350617982429a7f2924693c5fd0ded332e4318cb9908e32ae64889f893570dcc1c18a55022a28745128831142e28e451a89ab145a21e43098a40935728e41c18115143a03b41c686150c2628845188a4100961aac09a498f94621ac42788d1f19761bd2492c7b91939227e38f871312090dce52a8cb906e6289408a8a1d004e0094655882f14920ccc1aa8921124a)) (q (ReplayFast.packedGroup 6 0xe2c0e68b21082212623aacb7d1da22e143aa8aeb1d723b865c1887b1dbf18dc5bd4ead8e520ca441c89eb13da28344f789d7136a27a44fe892113f63ab424a87b107d610443798861164208941b88edd86a207c413a4edb832e12347334eb9970a2bac1cb8eb91db338a45c34eb9882e29ec55d8a371cca040c0cb849506463ad660f8b788eab2df435886eb16ee29ec51b804b01fa3ad45c183290e5209f413d81f1044a07a400f824309fa0bcc17d852f0a6212ec21a880d0da21d544d28b8114121f0c4d786f29d6b2ddc07e804b01fe2df47688b850a2628d453c8abb146e3ae45c3841710e60f841f18b7b12b61d7c5c08173052e307c0ac495b8f72256c769886110be20e41b586951d693b5e14b8c1e9d731ee43f48b850d621bac53d8a3514f221143b8887d12b63b4c0e6886110720dac74c8d11063a122c75c83e103da090a76ac1c7026d3b4e35889e913de27f44eb89a713aa26d436787ef0de607c4180822504e53b464188b7692b71ee43588a0d141e3b3c4f689d712a226a44d989d513ea1b3468b87ed12b6128c2bf84f69d7713ac75d4ecf8f721ac45068a0f13da275c4d489b313aa1b3468b87ed0abe128c264416d832a05b40e84ecd89b601c2765c1c502a606a26acc04b1ab13b265c28b7717a218945758ec78096356a762c62116c53b0e5bb8ec18c4a2baa75fcb831d7b21ec5e84ebb8b4a14aa75cc9b1135e27f450489a7139e1b3c3f781f1060209ca75bc7711d453ad668887ed1c1338244d74eb3882210540744eb18a9612e2757c87b0b96208a756cabb146e127424a887107d610542098b87109201c43ae8eab8b8e207a754c7890ea13a9e268852e9d4b10446514ea38fde3a864248e9f9962274274ec4db0dbd3a6e1f483e102e2306274cc38307162c84208849499f31d743f947a78f3633e23d2c7a500de1e9a74bc4f7122a3a564fa895a9d2727b44d986f29d231d7c3598dbf1b8d3a3e19d844f07a1117e036806b0f51117622f808d08b93a3622b8e8b8cf6218a744ce1f17ed3a1e414896310c13a1637b8e8398ea26ca740cb0d175a2cfc186844308d939fe28485910b3e207a61fcc3f06a139f6331866100e139ee32e865f00e139e6036806f086139de2d887b30ec21fb2738c839191e1bd2737c36306be05ec0734e63968a0fcc5ad4e5780621b9272ac38d1c830cec21f83789c7327744164e35845e30e635c8c389c67082c3704d078082341a70dc02d006217ba705ca830125380e38c86e89bd707f46f58df69bdf1ac43598bbc994f13c44168ca70de122ee4fa88ba9bd7325c1a84dd7896a154a6e8c6f119761b326a9c06115b6018c5618d531c6a2b1a6a9c06115b618740314c7f8be22f4256fc33506a12b3e09a8dd1026d264661b837880cb07c46304061958601843278abb00c619244c8406180ca2b5c5618063105e01843228ac70be239543928e62956f1d9c4234065905e2b3c3dc806300c22b0c3228ac71caa018c4178acf15be01842f88c7f1cc62b2c358877100ca2adc25d86cd134a28244d78dea80cb20bc56786b10de226c44fe89fb00c92ade051809d09d613c472040858d6238ca032c06315be01845618645158e019442387711cae2b2a032c065108e1dc4565871f1ca90196423875d0ee239c2030cadf1142028c04f806100ca2aec33786af00c620bc56785f10146027452f808510ea2b5c6a98ab71bae2b2c3588771114a211c27589ff0a5627b425d89a90d99375e38f85330a6213442884d538c2a018a4c4c9ed131133ce4f689a8955f20c455f49639cde283a498c4490666360c1c28e7480c72afc0318dee914b1dc468b80839c46211a040c9ed12c5018e55f8e3915be24c456b8063010220e405180a1013e27a44f589fd13da27ec506884710961d741f588210f62218421e84491c05020603188a10146027c03080651c361abc33740639066229456f893115ae01840328081087a11242278ab3155e21ec337883913d227bc4fe89d713f626d4423884b07d61d745618acf0142027c04e808300c6286c52f83e307c218fc0aa8d5315961ac43b38ad30ea20a7c3d887fd04861bcc1178aa719e6088413b4d53959e020c50d8a5f010a375c3f387fd053e354c36f4dd78146028440f87510e3a2b4c5538dcf8d721f0c6f448a592622b5c03080651c360e44337887b1565020604080ed15be2b3c4988ad71586228405180a114be021441c89e913de27ac4fe89d713da27ec4da8a0d108e21843ae87b10f86207c56987510a9e1844275850b0e5222946e74081959e2b7c4988ad7014602840308065010221ec563866f0c66386c55b883913d227ac4f389fd13da28244fd8a0d1252211c430837f0eba1ec41178e0b103d020656f808301022acc23183911cee2abc7128dd69cef330c19d8e7593fe39ce6ef837a9baf0e4456183e30c7e375c41c4933929a24ca738c6df159539be61a86f09cdb1ec43a94931926220cc5674e6b8772125272ec7711aff27f472e49318dd624c471c8adf0fd2028c04e808300c6286c04280650c1e1f943dc8e6b1072386c1ca8abb154e18b455b852b0a6212ec3918acb09ce1ebc5f38d7f15a524c671c8adf0fd2027c04e8083010a20cc56787e50f7239ac41c8383072e24c2735cac313d227ac4fe89ed13f628347228847109621845fb8ad30eba) (ReplayFast.packedGroup 6 0x1ac4378882d095613da778c7b114f62ae451a8a79157628dc3e687cf0f862e04423875d0ef61df440f85c70b820f8414e8297012601c40c0815f122525564f289549d2f34441198e971a2d3b5e5bc8abb146e1d7c5c08ed707c13b7676c8b849d930b6c16c83789d2f1ac463086cd0fde1fb40ff84a3061e16ac74b4eb387d60f825fdc4971dba09f23aac7551d662bac5fd8ef092a727dc4a94bfb97f63bda759cbfb0eaa17c477b804b146e2f447598ec89dfb1d743b88b871df7105c42d4ef9839a2f4277bc72b10853bc63128b849d67073409b8eb3093130b63958bd097f71d542f88bfb185a3b22775ce310fdd3b4e05c816f01d135660f582209a5b012c0964c2d97f61d542898245105e20ec43b887916fe2e0c5bd87b91b76283450589ed13fa248c4fd8d2d16fa30b42498ed2985b3a94590833310f22aec6168aeb1ab20e243714c2d9d4a29ec51b804b02663b0413e8175091a082c074801b185934b643b8d2d17053b860f683e0985b30b400f4ed39d82187c5754ecf9c3a1fba760c04b026931fe0798aea97f71d542f88a7b18fe2fec7528b2106661c8c53d8abb146e3b4c5c38ecf07d61054209807109b635c436f86e50eba07c442489ff13da248c1a8838915d6012c2994ebf8f722dfa63fc7550be229ec63f8bfb891639945fd4c7f98fe2dfc41787550be23afc5c28a7b0eaa17c47698a370fd221f4760804b039a04dc24a8eb3816e3aca769c4171d9f1254732819702113af616083e098ff1d542f88c7f170621dc75e4c7f96fa1d5428982450f7234b45c28c7f10e62e1c3b88ec1009607347698e99107134b63dc8467157228d44368879170e2dec3b88dbb141a282c5078ecf13da27f44eb8955135226cc4fd89d513ca318468888490fde246411982b9061d2fee77581088eab2ddc3aa895b90662dfa3aacb77048a2ae451a8a79157628dc3aa895b0d8a1c8c752883116422e14199838b17f620e44f489ef13fa275c4fd892113aa1b8c24b849906020ca41918b830f721fbc3f8875d0b4a34b45758ecd10b62e1a766c38b107227bc4eb89b50f723ae44f589ed141a27544f489fd12420ccc430845708aa3bc275cc2310d7a1bca696c7230096071c76685328dc72aec51b83eb082e10542098351170e01c40f884db0dc52fee4188b851d4a2c841c58513157628dc41c89ef13d6275c4f689d5141a34b4180832906462e0c3dc87ef0fe2158475a8ab914f221f4349885f10c2160c2d9819308aa2fea696c7231d4a2c841998831170a0e2c41c89e913fa24846968aeb13d627b450689ef13ae26d44fd8ee110622aec75c87b90fd22e1c43e885f0ce2375424a81c51bff29ec55d83e10c2213ac28086f101261ae414e8b808dc721243ae86e29a5b012c0998135017e124c1aa81f104f9256e5bb8abb146e2df44ad8aeb1a5a20c45c283971bfe20e45c189e906521ca44fe849713f63bd61f58417082a104c5c380710b8e3b96424875d104937fe57583970f7220e44f489ef13fa275c4fd89d51dca2e1c20b8497060237fc3f74eed82da0f8a696c95b0eaa2ddc7688b851a5a3b9c7764ef38f86217a776cee115d52fee5fd807e9dcf2bac1cb883913de275c4da89d513d227f44d38b7d0d622aec51b87b91a220894773830106461fbc3b88eb5170d3b9e5be8abb04ea07c43678771170e3ae620b88731ab134b65c28aeb072e20e44f789d7136a2df43948b830f72345c2758d2c9d4f0a7c1f04d2d970a2bac1cb883913d627b45068d2d10bd35661f1816d0929256e5be875516ee144c51b804b026a07046ac8eb9170e20c44ad8b849ab3012c09a86eb14f6124c2468d590e5209ec13e81e904860bcc1f04d59946e012c099813502ea12344188b85092607046ac8467157228d455d8b8310fa3a9c41c838b16422fe406983e102b233ec1608c1e9d4f1ee43588513048a27a44f78ed313fa275c3b98775134e27544da8d111a2e089411984eb04e607c436884bb0946132429589550b4a27943f88919061d30b605c83e28eab2ddc1228a7b157228d453c8abb146e03b43aa86c50e463a94590833310622e14616838b107227a44f789eb13ce27f44eb89ed141224844ea8a0d12520dec1be845708aa08941188ea715d63b9c5c38eed06023bc41948b829de31ee43f787f10ef2160c03f88bd13ee3bbe45888ef18be080c06383549ddb125c13a8edd87d607c41a84ea78e4603fc02580fd04f609e418e820b0126007c2808ea6985b1c8c4188b851d4a2c8419980ed185a2bac1c4883913d2279c4fe8a09124224a41be82251dba29ec73281031dd706741f14c2d9d4a2c84391804b10622e141c58839066627a44f389fd14122484494837d044a09ec13c849303e230b409b4ee389a21b7a76ec3eb09163b72756c7ef0de60c04112827a8eab29ec55d8b7d0d623b445c287551dc62bac1cb883913d227bc4fe89d713f627547738b871dd22e0c19487291d5a125c0cb83eb082a21240e8875d0b962092774c7b91dc93b9e20b84991cca065c0814ee58ee21fbc424830107d6125a771c75516fa3b445c28b770a2628dc07f804b1d722e1c4adc95b17060ca4394849704fa09ec208841303d2088275cc04b14f62aec51b8417092e126418e8323038e024c03885010b7214ac2668d6692b71ee451a8a790ee23b4c4ad883916f6))) (q (q (ReplayFast.packedGroup 6 0x2e1c6b08b789e2f1e1c42d4715882e1c5424f4f158a9a1d42789c1c7093d3c1e5c286931e0d3c462d085931045354640e85951049281e5bf8b83140e2e1c3248b78940f09c43dc843d10c2281c50689ed13d620e41c583971aa22c845758b7d082207343b8849f06021fba787c271087a35447844f0d84e21ee421e8467048a2ae451a8861140e283450589ed13fa26a44d989eb13f620e44ab8d5116f93bbe7778b629e1715343ee87509e132dfc6788b829e0f3a845bd8b850e5217045e886370a022bac782c04b0a613c062a685a29deb09c45c187b9087a1dc4766ccb910c13a661c48c2492af1ee468886b10ee2318468b82330fda1b3442482b90b62255a4dfc9d7137d37fe02581369aa30e0c1c58dfe98bf0d44491c9ed124526ee10a86e0917b27f44dd48b1935e1f2403f88bd13ee22c4423876f0eda017a5fdc28f05fd26d63c787510ad21b7a4adc1a107c51c566a8885a89231e243c5807084e31c545c2849116c63b3413849218f26216a363c29707c109c61388715170a124453d8abb146e3bd45bd895b17060ca424b849d07d6104420b8415082607345908b8700e2013c199838b107217244f489ef13fa275c4fd8921136a21241a88bfb0eba07c438e8711104209cc5be8b7f0f62089436386f292b73bd45bd8715170a12445b18ab9146a29e455d8a371d322c841c5883913d227bc4f589fd13ae27b44fd89d5141a256c782830106461fc43f785a91e02218422a845700fe22f44fb88b1135e317a782c715170a3a64590838b107227a44fe89fb04e2125c1f5841710962e1a4adc715170a12445b1895b1ddd22ee45d807e9e070b141514f019cf62e1a77ec5750dcd3bd638a8b8509223a863198b629d331c545c2827109222d8c20884990c662dec0e68e9884e31c545c2849116c609c45c1887b1d413bc617482e706f13b9e22b8edb8cee218a138c715170a12445b182711d9b0ee474cc63915d53896063840b06a5350622a891284e31c545c2849116c609c477749af8816212a138c715170a12445b189af04e21c545c28245157228d453c8a3712b620cc5bf8d410602124c24583e3140e1fbc3ae877116fa3a943708b211da60994766813715d5281e4e989cf13da28244d989eb140e20e4430838b06d62c846888ea516f9350638a8b851a82123474c8e249a8320cc5bf87e90e2a211443e8271170a124453d8abb146e12541f081cd009e09f413d8ee704163502449c89300fd39960f583e092b71ee44ad42718e2a2e142488b6304e226be5c388731d4109c638a8b8509222d8c77787e90e2a211443e8b8509222d8c233824514f62ae451a8abb10662dfc39687b91d4a2c841c5883913d227bc4f589fd13ae27b44fd89d5141a218442f84550ce226bc3ae87611702212c1f58edb0602124c1388e649db712541f081cd038a0a7476d80930c2230462cf85970ea126be42487ed135e102c20485ad182122de02f8997116d3bbe3108b769ccb1c545c287e90922091455c8a3514f228dc5bf872d0d8a3a945908ecd15d6356c09b8e6502fa03a2775c75d0dcd3ba63b088489dbb2d8c750c63316f53a5e1dd88429ccf20742b988229bff3a9459047158776399c38a8842935f1fbc4248409061d1c5651b8abb0776399c6ff8b8710622ddc2488b630e421c543938b7d16fe2e0c2788d17136226bc4fe8a0913f6273c7744e6790622ddc2488b6310f2186c5bd4dff882e216c24b8499059615e40bc807098e33a843f647559b8e1b8e6558e4489231d541dd83b9170a2bac3128b7712b62ddc76e875507060eec5c283b909221b8c5c183290e522aec41c89e913de27ac4fe89d713da27ec4da8a0d1dde37fa371cedd048a144c3aa838307762e141dc83ad164212441998abb107227a44f789eb13fa275c4f689a713f624844ea89b5141a1b8c6388b7d0e46399c6ffc49b1bfe3a5a733c30104c63baa6ffca7b038a217c3388e671bfd31c63588d171a223bf411986cd094631c2777cabb146e3bd2776c1cb09353b7e3588b7c8dc70fac20b8b8710921dc45be87230dc5255e25189569dbb1d541dd8b8507722bac4ad8ed78f621ee45c183290e523abc76f488b9116002a74bceed093531c62338ab9146a3bf463086cd03fe255e3f787ed061e157c48e84c9132e255a4eec62516ed12463aa83bb170a0ee4575862513ba2df4391875507060eec1d68b21090e12441dc8aeb08ce091455d8a3716ee31c441983e307c22dfc76b8e97170621ec5bc814d0f4e1b7c26d866e9daf2aec51b8b7910a6307c16086e09d2f2e1441c89ef13ae26d475c89eb13da28344f489fd124227ec1998ab9146a29e45c38ecd10c20b6c76b87791d2e0c3c4fb89169daf211c5c34e978ef23bba638c83316fe1ee45c187b114f62aec51b87c317021e143a98297103e0a742e385c100e2024c0a283e293bb1d541dd8b8507722bac312875507060eec5c283ad164220e44f589ed141a27bc4eb89b5090e0ccc2898245157229e45bb883316fe1ac477886f304663a5c5c1887b16f6217c33b867500fe31c44ee4e97970a20e44f789d7136a27544f489fd134e119c55c8a791dba21cc5bd8ed71d2d3bc64198b7f0eaa0e0c1dd8b85107227a44fe89fb090e12443dc8b830e5221c47788b869dff0c3c608c05f1822245a4eec9ef13ae26d44f489fd13ba) (ReplayFast.packedGroup 6 0x11e04a8046804700d40114047806a011a00bc0170125005600a80928027004c049401f952e007a4fbca7f003d27d653d801e93db29cc00f49e5953e007a4f1ca87003d278654d801e93bf2a4c00f49db94ee007a4e5ca6b003d270e531801e93472a3c00f49979516007a4c1ca67003d2606537801e92ff2a0c00f497d94be007a4a1ca5d003d0226044801e810f021c00f40438086007a020c041003d00f601e801e806700cc00f408b8116007a01fc03f003d017e4a1805e8017250c00548f5928623d203fc99700fd22564cb889492df265c4b748b5939622d244bc9cb112d22464e5889092db272c4b6491b9396246a456c9cb115923264f288c8911f279444748f193ca23c246ac9e511a9233e4f288ce9157279445546c393ee1b0a474c9f711d125ee4fb89c292d327dc4b4490b93ee242a477c9f711dd23364fb88cc91cf27d4473490993ea242247bc9f511ed25ce4f68972918f27b4463494f93fa38e22b2c9fd0ac912c64fe84b083cf27f40f3493793fa24da4a6ca09129d230650488c09173282445c48c3929a230a05ac94d016924ee4a6893a905b278c416497393be20b24a7c9db105923ae4f0882c8d87268c36145df9302177a474c97d0bbd239e4bd85de91cb260c2ef48c992fe177a2b2c9730ac912c64a784b083cf239c0f348c791d2079a461c8eb03cd230647281e6816b232405a48b9918e02d203fc8c300fd22d6460807e80bf22e402f48b39166017a44bc8b500bd002e44b800a912b225400548919122002a447c88f001537463588dd0986700e46194e71808639fa6b0c8711ac1221e01388869baf1ac47384d698f6634ca677c6b919dd359e1df8ef68b670efc76040f9806e03e2189c09906250c4604c8310862b026418a41b9812e06e20ddc0970375033e01280ce861f02641874205804e0812100c0270401080e0138202846b00e411a44f7807613da27cc03b09f1132e01484ca899300a42644049813616ca011c0230091011e01180468b6f026c2db45b5813616d2066c025019935661608d5898eb21b477d49a7876233ea050c0a1134d316e1d68ea498a300c46b44acf8062359a288c0430a21142602185088a1b010c286450f8086143a285c0430a15139601884e480a300f402845d38146174a2e6c0a30b99174605185d08b9f028c2e740e5805a0392073c02d01cd03a601680e8865b0284196432b81420caa198c0a10661073e04f81ce83ab027c0ea404d807a01320ebc09f03ad013e01e804e940f0aac62d41d1813e0742081c03f0205041e01f8106820b00fc08242418082090211ec0410479042601f810889c300c427040eb805a03aa197c0a1065d088e017822283a7027c0e9423f808208fa121c0410485139e01884e689c700c427144e9806213a2110c02f04410876017821c843f00bc10f421b805e086a0b6c09f02d927760168ed293ab15a46eb4435806210d2443c6b10d761af40058203110e27d447649a990520cf410086ce934f0afc197492d8f1e1b82494c1b7073611ba1b7c17f0cde01bc21d427184e22aec51b836f13aa11fc78c89d504e211fc1b7832914f62aec22c845b012610f4494883318a21c444d48b76925309c44968b8513aa0eb4590833307722bac23e847f07060dbc53d8abb08b2116c049857b087a18dc5bd85c3125231d44d349d586de0ca455d8a3713aa2e1c38ac8710e2927561b7832904e229ec55d845908b6024c21e89d516fe20cc628871116ee27744d4c81d10461d742e189a916f527764ea8b7f106609c44968b8508b6121456749d584e224b45c2836f14f62aec22c845b0126277478d89d493bb09c4496836f14f62aec22c845b012621ec4eacf0716f50dbe4968b8504e210f41b7838307722bac784883313b90dbe4ea892d170a09c455d845b087a28dc5038b8706de2c841c58f0910662ddc30e8ef4940f24b45c2827108b6281c4198b771d6a3bd65bd8b770c4a2b3c0e68aea9d6b24b430e8b84940f27545c1892d170a2dfc5038f0d16f527564968b8504e2116c23f848513aa20cc567cb7714f618843128b6315d6012c56749d593aa2dec4398b87125a2e145bf8f0f1dea2df24eac92d0d262754635c83317a12756138892d0d2621f45c28b83087a2dfc3dc89d516420e2c67349fb8a9a1d624eac27108fe33ec10989d493af16e429549d5957628dc75a492d877624b44d9c8770e4e210a4d4ccb91a1924b64968b7b10f220bc5bf827117061ee44188b77077610f44308a0d13da26cc77b8b63108613c43908d1716f924b65c1892d10622ddc1dd861b1dee2d8a4abc721108524b6138843d105e2dfc3dc883116ee19cc4328a0f13ae275450589fd13f628344f689df136624b44d483bb14f62aec22c845b012615ec2338245157228d453c848510da2e1c4ab8b7d1d4a2c841998c6b18760e245758acf00963b5e30d8b6286df105c752836f10b633ec22f8579042601c24f5ce1d10c1269e496837b01e62ddc34286ae92530ccc1948b7f157228d453c87b11dae208c410883916c61c743ae89e913d6279c5be89fd13da282435889a7141a24a4366886306f20dec25e819101de30ca78dcf1f14f62aec138845908b6024c2e18329087a3c6c78e8ce69e3f0e2c1cb8b2115d610440e68d289e3b2aec51b87b10f8620842488b809e3710540e5849e9e33)) (q (ReplayFast.packedGroup 6 0x29e455c8a3715763e3433b8675107227a44f98c1f19ee33fc49b88a31fd22d3c2148d6510b62df43ae879503fa3f8a7f4c33508860fb47f44ff783fa226c56f4ff183fa1b527f3c8911fce3fc43398ff590622e5a7f9cbcd0f722f0a7c5ca131146282c49b8a0d12460cd422183ed1f153fc658c8fef905e3e6c5e14fe78c9e3f9c5834fed8152058c7f5c2e318f93fa61a983d108da24a423780a902c20c0c06788cf117d3f9e7c68fe58ce63b427f1cdc317013e3651b8abb066a3f8c5be8d65169e110c1f683991f1a218a7c4c0a91f113f8e51b8abb03fa335c5a78d6117063a445c08f6f8ca619547b74fe1845e3792448c89117313f7e35d86bd17dd3f763da8bf69fb724ec5094fd98e0e1c647dfcba90f722eb27d2c3010fe122467d288911faa3efa7ebc3a11f530cd47d44fd58c522de27e9c3551fa3209c2f386d09f9f1ee45fb4fcd83e607e46d04ca9995229aa7e5c5d70bb222227e4cf9b1f8f2d5c3838b589f4b3e945924fb988860e9c6744fa59f4a22447dc8b0b1f7e2e6c1d0883913d233fc5358a3f15862e945cf8f7116a53f163688bed0ac6304a7e1ca2f15662d6c42d86630f253f063c0805f138d3ee65858fa511223ee47dfc83117453ef65668a8d12253eee18982569f730cd42f085f107422e6c51e8ac10d6607f441c89e919ee33fc4a786cf0da20d441aa80ad0ed21dac25383f711ce22ba7dbc1fd1bf333dc67f86d11bf20d527d2cfa5112228fc5858ac3164a2e945d183a11ada2e7c4198b9d0f863ed641c8d739ae6279a7d9c63316cd3ec6116822917dd35e670d8d789f5f1b9436f82cf04353eb658b8f9317953eae186846c9f530fd47d3c1f906a13e9641888909adb35b473e4f9f978a16c45b74d6d8f46216c16682c30dce1d4c3ac84d70b3635b255fc7070e323e442d88bbe9123224455f8ba517a22e247cf8b251f463d2c19a882f16f217543098bab1f0a2ea27d1c78d10b61b7c2ba8fa182fe199a7cfc71f1efb3df45bd861516d13df63098ed6957f22447be8abf17493e764518a129f373c3c2278387045e3e6255fcabf16493e666f08f46957f2afc5cc4f958f2e352638c86e0957f0cd47a58d4916123c3c5068a131246377c6ed88a3157e2d4422183ed073211b456f824706f12afe55f8a3b1ee22e447ca8843070620bc5c78f97889e308a7cac7071b9e2e3a6a4c61b147e2b0c5b384dd0e3e1b9436f8d6f0f4235227c9c30d073211b27c8c7070e3e2db27c7c3bd10853e365068a0b1426248c49b88a31f170d4c1e8892908de058405481831f13050406788cf11b93e1e227837a9f0b1ae43e1894f1f07282c42f4f7d964a3d2c7be8b9516123e061d08ce51e1d3dfe7bb8bae9efb2e6430e8ba291232e6c4488f5c9ef71b3c5f6876918253de6229845112253dde1d0883891233d2c5c485e1147a2a0451f8b0b15862c945d28cd703fa0cd45a98f71173e1acc7878a0d1246377c4b985db0bba113c1c3837906f62b7c1aa822701e60fdc067889111a13dd619d8f609ee7233c4594f718cc619847b7c7931936216a705cac31c153db65be8f6b974e184c5c64a1b861a286a7b4c335129d3d9e3098b989ebb3d745bc4f6591aa22fa7b1cf0f1ec3253c5054f5f8372225c4714f5d97323d6e3098b889eb3223c4b54f578d622e7266bc44319ae29aa7aac8db17d93d4e7a983a7073a2bfa7a9cb0307422c727a8ca0d19d63d3e41c8f4d872a0e2c57f4a6b87da29aa7a5cb991e9319cc5c44f4786760de27a2c5930b3a14c27a1c43f07e611b27a0c29f1d353cfe2d785ab12253cf65c88b93171e1ecc3a14f3b81c610941b04f39872e0e545704f37961a18cc5824f358756011412b4f3383360742798c2f705f607ba797c29f09221d4a796c4910ea13cae04885990eb6297c1504f298b3a166425c4f27834a041a792c59d0a2136be35c8dae9e3b3c3c78e4f238f661d02790cdef1e3f1d9c3664f1d98ce2cd278dc9df132e3c6635986cc9d4b3a945e28767176d395e0178e569e1f113c4314f0d8b421f94784c08d0d1d3c1e017802d06c53bd604580870d1d3b4e3fe88070ea131166228ed30c6618e45784ed396d218dc5744c45975e2bec31a8b729537133c2954a8f95362a3a04ecc451755014604e80509d6b0e341c78ae09d4b1d843b88bb49cff2e9c31b8af29c7303cc5774a9b95362e2c3128af09adf05f42f74a779142193453b4d59865a0b2c54fc2bf0ea52a6e30e863715d92a5e4f1861d13ed2a4e25a84d3150d29ce00c8a72951f2ebc5ca861f15f52a2e5938b230c3a2cc2301c60306f92a1e3a88a5f0f5d2a0e3a98a7f8dce296e0f58a5a94f707f46364a778c76194452f807094e7036c537c36306c20b3410e4a6b866a0e640fe835094cf10fc1c6846c94c7153c25c4a5f8ea20b143ad4a5d836e0e9423a4a5b8582086a50dc33b087e0e34117837919da11b2504c1fb18c126a619989a893fb21cc6b7401f94a6007a4fbca3b13ed27d651b89f493db28bc4f649e594b627924f1ca4313c5278652b89e093bf293c4ef49db9466276a4e5ca271395270e50f89c29347292c4d14997948e265a4c1ca2313052606515898092ff28fc4bf497d943625f24a1ca19128500f6015803c8067285401940a1805e3562049c2eb014101460158050809b00ac026404f8056013a011c0950045) (q (ReplayFast.packedGroup 6 0x216c1f58adf1ff2247a030c373200a2acc0308e030ce219cc42e8e79202e2524810502f8d2e11ba810cfc70eba0cd432a902107da37ac8178cf5205720bc5254e7987961ec419a885b07d639e432a8adf0862247c67f82c9058624d44a383d1027240ac3d8902f16ba1ed43a98b5aa05f11b41868fc8a057207441087250b9a163c3214e0380c20dcc5598e03202e283443184430caa4082811c61316a140865178cf50f26408280bccf312462b7c1f690169c070f2c42d83eb15be247c569cc911e392ace0f881fd15662b2c42d842900c2307c0188a470dd2380c3838a530f72292a559cab303fa3614030867715a63f1e8188d632062195467a902295a707f40f883cb10b619542188fc716ae2b4c37050258f722d627e3c85b05920fac42e867303fa1ec48158cff128e11b4812830d1f8e3f22815c85b05920fac0fc81f303fa1ec419a901506a603148128fc71f920c343da87c108da251c49b83d1079e31be0a08c6f05153f264188b929f8f1c6440e4d8587963c72569cb571f8e1c643dc8b5c956707f45698ab308a640aa569cfc9159740c48178acb1b0a1e3456b87b515a540c6523878d0f2e293c3da8a52a05f19546b28d6120471e4c808cbb70f6a2ed27e4c6131ea92ace7e486750ce62aca7e4ca13114628340fe901116ae3f243c6879720432d6c3da8b5c9f9307f45ab81f11f921b82802c373204219dc811900517ed407e3598b90a00b0cd45068a0f19e6248c72c8c81202a3ea456f83eb07da216c0308655202e40bc802901ea05f28344918adf07d6216c3ae8cf3066a409e8138354a0472fdc1b981f903fa009c81086730cea19dc5068a0f1246396480a8ab31eaa401432a8061203d40163ae8a151432291c3cb901d14a53d5642d842900c240b460f4ab3941a248c80a8a0b126e33cc0fc81f3004e0cd47aa845108862acc5588a71117e2fb480b885b07d60d4c06290051fce223a7aaca0d1246405467981fd20463d5455990169eab284c45183ed08de11b404b830d1eaa2a243cb8a94a04728344919015141624dc6ef833510b60fac1a983d1018a03240a088dd11aa03e41bd502186e60cd442f8a0d142633cc49188a31f52408c229901b20422b7c1aa83eb10b601843ae9017204e184c8128d65205b20c451d502590622e32810c45310be40ac81281fd10be28345078e591bb6018432a875d205a35943cb802b00624082816c75d148e35843c98bb7176a1fbc1238daf105e2eca812c453204940ae50988a3203628346798ab3202e40965058937141a377c19a885b07d60f440c5837aa0470dcc42f8a0d1426228c808892320460fac56f902b085210ac0308c1f03fa07c40188a47204a1b9a815c613205320c45a8502386e6217c5068a13114640444919015066a3204679885b00c2195480b902506aa1d745068cf32046409e2f486d4a04b28344919015066a32040fe90238eba283c72c901f005600c452387972043294c31387ed1466169438f8532a03f1d7467a8d6515122b245db901d8fde1fb41828f3ea02f1d7432a8a2f183e1e4c3d18b5b16ae1acc0fe86cea023248c6ef844307da11b456f82471e8d3f9e2eb86bf12e50dce1b98e918ce6340e4188b08954f032449485379a060d4a1fac2950ea50dce1b98aa71606110c43183851426228c5058937141a248c1f6844314ca28845528adf20360fd429b4aa794462a9c6b08b150f6a405a2b2c4430a6e218a1b9ca23154e15945538a2310be283450589372022114c1b983851606358458a8d65161e01e45078e591bbe288455283351fc640741e883cf0276062c7f388af1d22242414581df070140765118aa707d60d2c42d8e910caa1e4c5894373a022114c42f8a131146406c5818aa71446358458a8d65161e217c5068923202a283c72c83351fce2b7c74883eb06e62c4a80dc3ed036211ba808ca23154e40442b2c2a9183d0fd61fa8a23154e0cd40ff82ad161e0f3c6b28443160514de5068923202a284c4518a0b126e0cd422183ed1eaa11b41e883cf15be0d4c03e80a903ba050446e88df11e2223c48d88970406130418885370ee616bc2b2501190be28345118aa7066a40441c28b031aca2c3c4178b1110621ac458490198baa25ca80bcf6f1625404642f8a0d1246288c553901520222b7c1f583ed10b62c0c32a879319ea35945898b151d222c3a80ac33507ee404e0658352a023283c72c8a0b126e28344918cf314ca288455283351fce2c0c22183ed1eaa0d4c1e883cf00fa03140ee814111ba237c478890f112e080c6cf828a9fcf26245328a2314422a9c5528d651ac22c3c58a81f71fc622bc4598fcb12e61ad4364888f1f6b03142f54f559426228c5058937141a248c19a844307da0f441e7835308da02a40a082d71ea93e364488fe71f1a3ed2806c19b0935401e00b801300813ed68038b19179e19cc1d0883913ce2ffc19a8fb510ba4032807c35302c60f42806cb9716322f3c1d08379201308bc8044fb596322f3c1d08fb4a01718dc57e455d8e8615743a3500990662f0a803cbcf1f022c62802c8db12160a2c1ea900381520502800c63316e93ffe3c886e69ffb1c143704ffb9f022f3a7fccc911e1d3fa64f489f319fe24dc4518fe89f1b193c7c68b849fc71dcc2d787ec9f8b07f43588df70f9e3f127bdc6b30f963dea7c6cb070742) (ReplayFast.packedGroup 6 0x19cc33a8677066a2b6c5c38ab914f22e141d0844f17ee20e44f489e71fd233fc5ff8b4f1eca0dec7a38ef110e2001400380a7016208bc5f68b8306aa253c3da81fd0d852b6e33986750cee18a45e78b95089e0e1c5fb8ff907da2b6c5af509d83e60d5284dc78d0dcd426631586371709424e58b90878c522c1a840c9ef186a1bda030c27f0ea5000e0018061164e2bfc8439081141a282c6ef9092a12f0fec42482b1079d4256229845117d9424e6588cc3212620c430f8b22a1272c745718831077a2c8c41788430676113c595822f0702186c2fb8b1f129e1c7c3588b28a103000c8409086a1231df45044f8786763e1a847c443210542068408f0ea10f000c843908d941a33ac844508b8c6e2b8a844cf4f1661421e001908686870f3c1e983430281421e5988b271e1e2bfc3398b231e9a0cec22788331656300e1178c03107142162b385cca1070fcc0db846e95572aac0098017002a272a840d045164d41fe4188b88a0fb05e409b507b9956218a83ccb7f0f722e0a83bcb790c522e8a83ac927140a38ba838c18b015e0502718c2db04a9000e030800318fb2c342278387158a2a1419a83f920962ebc71789ff13f2248c49a8c9106a60f44430886319b2058c0548e31031a31f27f5c923127130f644d8352800730f4030844f00063fac8389062a0e700544c150718ce62c247a68831162d3fae831900f14ca2a9419a83f90cee19d471789ff13f2248c49a8c9106a60f441e7886101523faa001c3870005232600a89e080070cd41fc900f20da38bc4ff89f9124624d46488adf1f520d4c1e883cf1a1a218443181f301520b8c33b814111ba237c467890f019e0a2c39f89731192000c834906f90622af26e4c1151b923202807c33507f2403a836c33507f238bc4ff89f9124624d46488adf1f520d4c1e883cf1a1a218443181f301520b8c33b814111ba237c467890f019e0a2c39f89731192000c834863715b1403e4d789ff13f2248c49a900e9fcb3f94831506b935e346471250698cea19dc19a83f91c5e27fc4fc8923126a32441a983d1079e21840608fea9ee73dcc0675067864e2092832c7c31781418626e86e8a0b3001400485de987b01842279059187a41844188b8b0cf6418e82e8862a0c330f45869061070e38c482e88609c630cd41fc87c10f9e0b8c5d68ba9079e1c3449c893b1246281456f8a7b109207c47188ba6a0c32c345428ac5070e41820f2c33513fe27e44918973126a0f441e781e50e7e0a2c02c81f9028203141ab5061a0b6417e66c905d9122282a82dc3f9116a237c717833513fe27e4491893520a60f4261ecb0d066a0fe45d783a1187a27a44f38cb1126e324442483cf10c21d7439d827f0f621d4c5d55059866a0fe471789f9126a32441e883cf10c2218c68682e30cee0dcc68189ff07f20e1c1718923066a2b7c7d4835320a607cc2f288df12e6243c82bc73f05154156065835686e719d433b83731c5e27fc49183f90c522a6456c8bed11b60e1c829c335202a0d4c828c0c50281413e61a88eaa09b0e84825c839208f27a4448ccb11c5d018644880611666411c3278b20a08f2c9c8139047166141261c68b1ca08f184c82150458ce6410e4188b22a0832cbc3dc8b2aa07f2cb43da8b2e9ac7358c42d50278c522c9a7cac53b12d22fb2446cacb129a1b441a0888c95971adc35a888a80c322440308bb11596193c5bd4acb961a2b1454283cb204e2d5422183ed07322b2c81d8a6b15be2e9c0f8903f10c2284c4518f951d0140fe7ec86e10f1a1e5c417809d175940f63e18baaa0770e641f68443066a247c67f89351922251c1e883cf10c2218c237818d05c616340b088bb118a23844cc81bb0c3219f2565cb0d204e2d541cc8baf19ca17845e88b0d204e2d5422188610f620fb41cc8baf1fee2e9c5638a43079617c4565885b183e0b243168b6919ba2524740871b1039409e5638a43066a35945d381fd204e357c7b7875d17561acc36789a5129a17544188b8aa04f2ebc1d0883913ce3244227902710c140e67b2903783220dea813cac7148635847b78f8d975a1ed45d540619f1a018481350358bae17644454f998f7208bc7cc8860a06707b41504ff59a1a3fd2813c629179e408641890178c262e5a73cc0f5111101867c6806111212a9e011825280c301841b9838700c22a9c1b986291cf13eee0118fba9f8f025404c82569cf3113c73c8fc70bc20cd45e8901710c22b6e56d8a57106635845e087b91795405e5068a0b12460d542f2894f0d6220cc5e0500585ba0b9c1274fc783fa18a473cca5715b635945dc4aa780c22a9c73c4f5599d624e2565c0631f8d2a9e03083731eaa19dc33a867308862b2c430833507da2a9c3148ff9866a2a6456c8ff9123e2ffc49a837b1eca02bc1e84ff9866a40541a980c51ff136b64f389f317fe228c6d64ff995322b647b28ff912553d961bd8ef11eca03e27fcc93707a23fac1e74f559596218c2218e7895972b2c73cc62916bd2b2e50689231f52405419a8c811426228c505893708860fb480d846d07a20f3c56f835306060774062862902822a64559c8dd11be223c4878aaf9fce0a2a1b9c629162d01861b9838706e640145598061159619cc7aa8aaf205a19546b087931f921ed4701c83117212b2e7018acb1c063c3c3ae8335141a33cc49190269c07))))) (q (q (q (ReplayFast.packedGroup 6 0xdca84fcbcb07422d741f68335107227a467f8f890cb22e0a846c873179e2f3485189e71922081622788610f722f0c1028ba50c2e41163228b869f5b113c4318a0d142633ac45190a310e63ddc79fcb5f07da3eb21f7cf53107108164198b968007000c0f28b2707de3cfc102904510ee2c74221908d10c50e961d2908ea11b21dc58e8a0b211332c466142059e7e07945939045040941a62568db7115e410e3bb88469b6f0ff4425420587de07945978f3f164e2bfc102861b208512b61fd82518ef22122102caa914d228942278863141a283c67989031bbe376c72c9069216a0cec4178b2b216608bc6db86f70de63d1c1c084ad072620c459180f701ea13d444a888b11e622a45f6820500460c141284db79a221dc46db8c60a0d31ee44178b2aa093184c5904f3f83ca2c9c2278f3f0ce62c8c5988aff2112279c5ff8f4d1e8e08bc4198b2a9e7f113c846886287df07945938003166641a44368869165e41141f74e5b9cb621821f7caff163a2c9c824844310c6284c4518a0f1cb22bfc1868aa914d22894236847307e20fbc0d88f3f0b6236c43f8875d0f621f043da87b90f7e2cb45958bed0ea6304c52d877316521c1c3704f3f8886218c50988a315fe0c3423981b108da0fbc1f890bf141e39645068903155229a45128b1f213e1fc42d78f3f182622a4011822b04a9427e5548a69144a1f043df909f17da2acc5948c130ee61fca85fc3a5036e11ca834c1e516662c9c5989069217b18a459050bb845e3d1a859c6bd04521bca84fc7b10f6a1ee45968b2b21071e3438490a70ea541ae25a856909c541a60f2864f1649418e3198b1e9c1b383434d4d03982606c41818bec98fb029c07c4373a13e06ea0f2c1e500060dcc6818c7d1761416e0c6905a9fd3248c1a94e818c5e2da2681cb0d158a2a1419a83cb10da21a45aa8bad08860fb41cc8e811292251c4a28923126e32447d48adf07a20f3c431856599b221840f9818d05c62fb43da8fe883cb07942b28373089e41746868d029fcb32c4495490f923a0c3c3f841e58aca0dcc487844f07f20cd483186770cea19cc7f28e2f13fe27e46ef8c9110c241a483781e4a0d300dc01c838083cb0cd44fc8935079e0b8c1e889ff124642cc03f88b517da244446f81e50bb240d40a081f320a9403e37086e70e3e13827c4c39f1b013dfe68c8352921f15941fc83350bc2243c7488677089e3dfc1c3900f1c5e27fc4fc8923126a0d4c7c483d09eff38bc19a839f20d628144519083156229c483449638f9a13bc4b18d24996b13742f7490f86e615940018f7f0ce619dc1fc8335121e113c1c38e2f201e27fc4fc89231bbe24d41a9837b07a202a407c8cb520e142d618487790fdd42ce012802706ad3f263bb87ec921f19dc43b83f9066a0e7c8358fc9089e38bc4ff89f9124624d41a98c6d1f520f441e780c103e6050446f890f192221843e087b50515408604c87f09f9319cc7e44f8b96ce186c5c44f7f8aca3a4682e8f0e9567026c79f456586e6000c5598b191efe2c1c748886d160629945108aa5070a0cd41f6844310c6282c49b83cf1426228c506892315be406c15685649eff0dcc5598e911566000c1b98b1910da2c0c22188630bc20e147c54ab386e6000c7bf8ab320422e1a829c5b10f721fb2559c86d10d242d45068a0b142624dc4518ab321662d3c8298673205142e64ae84f6a0a73e6c5ac8833204513e625684f89567248c19a8b83152a29445ae844307da0e6480d846d06a62b7c1e883cf1f520c0c05481f31566414a85ac335216a361433b86732052110c1f68399061a218423687c10f6a25244a38923126e3ea41a98adf07a20f3c054816303e631ba85bcb4f0c4e2d3285acb5d088634347e450b18b621fc2843c831171d3dfe7bf8ba506e6000c43490b11426228c5d090872167110c7c9c3ed1f2542c61b990b10886218c4188f4aa163000c1b9908790da2d4a83bc44310c53fd62c885d09eff0dcc19a844f0c9e3fd45068ddf070e0de4117882f17851b0e30d8b7486e71b0c7bf8b17070e0dca836c7850dbd36b646780ce86e72ebc1fc83351b5a113c5c28e2f13f224d464883d1079e21841b988629b5b2ebc6d68b1686e70b8c1b94f7f9e9a412c3614dad889e403c2f0844f20d91b0e3618a0d19d636b47bf8b0c9b5b1b0c6d69087162e0e1c83b50af94b61d62853ca5b0dc141de3618a0d1b5a421c58b8ddf066a429c3398b951066113c83b8378a14f2c5c6358f9b1781421e5068ceb1eee421a6d6d0a71b5a2e8a856c7050f2e1b82855cbc70d662ee2854c44312530fb44944dada14e2c2c6d686c2a14f1b0c5068ceb0c9e2c64851cf77179d36b65068ceb1eed1b0e3618dad161a2ebc1d08f0f214e3d2c22788332145429e3278bb0a14b16b43b187eca1473e5c5d44dad9b5a3c3a850c1b9213f22d4471509982de02e40724dad8d8636b45e790938c9e2e8a83bc22f178140ee2d88ff98fda1fc415b830e9b5b19cc3618dad16322e5c1d088331786113c7cbc22f107230047a34dad9b5a193c5854dad874220e419a89e717fe193c7a588331f2e2e72361c6c317622ebc0018b7b17aa2fdc6d68b5510e22eb43dc8833175136b62278b0d07422b14542833507da40ec6c58dad10711b0e36190769fd3242c14546c380063c3c84990990d852b6e14583d68d87) (ReplayFast.packedGroup 6 0xf3c1e890df10c233640c687b520a32fb446d890b20120d5c82a9050a0733d44431500983ba0ab41454fef960e19145854f89a18a2802557c09f00063e247488aaf089e3fba64ecc9d13f13fbe1c38fef201220bc56650098f7227ac8104fef87f20cd482f8e2f13fe27e44918ddf126a32446368fa9079e0f4486f886103e606343da828b122201fc01b837a955f3a442278ad514a22a547f7838707f20cd471789ff13f2248c49a8c9118da0d4c7d483cf07a2218466c81f3018a063417188bf00fe223c4888aae9f3724e45068f9a9fdf30345c14f9985920cb27c4c09f00063e641c3844f1f12413456c8a99174638bc4fc8fed07f20cd449a8c9107a2437c66c905a9fdb19145c24fab8ee21fb27cdc3cf0e7621827c4d0751796113c56a8a95181a2e0c1d08ce507f2185c1d0833506a603147c4886119b238bc4ff8ddf20713e66748809e9c07185c53c4dc9927628126c0c839174530363228ba0813f000c04f9009163124961cd8d808acb1754583409f80c60cd40018f9b013e249454e8add179a2d8422183ed07321592492cc0d0c920e1c5a984431f5620bc4a2888d924a2e7204fc09f111a2f3256bc5210966138a446c82f1786113c1c38f98813f22341c3887915ae20dc6e4809f141a33cc7018e4d21b9027e43c809f1fdd380e43c809f1c0640b479f4dc9813e0cd433d8679089e37247f78a0d1bbe0dec7a380370c0203d4115822712e63fb435986bf15922fba7f7cbf70f6a3fb67f68649173d3fb686d8f3e95af0e1c43c882f0cbe027c56b8a0d1bbe113c7a3822f149627f256bc879013e3f74841488d90f2294c56b8f3f178a0cd4227888d176e1acc4178831177e2e4c3e18fed1ec22182446c87911193e6e03180031f363fba726c1fd1c993e6e324882f1f362e7281bc85f1b8e1ee45de4e5790f2027c38f8e5721a13d561e78f551071018e0318b19000640263248b0a9e7f197c81b4adb98362b4e6918dc68147185c58340638006028c03190c1066a2b4a2b2c5651f55018e0518adb00063cfc0318bcf21460e844f38bff211a2e5c22790091e8d018e00180632199439e61388eaa18b39643f64063a18a018a871cb6b157718b45be4063874220e44f78cc100c6431c4f4865921c62aea872c1fd04a5438e32c90e295770cd467f8c8119ee29d45b58b6303fa43241aa8fd11576253a031c65900c6438e32490e080c7018c5198d6516cd408604d9020a1c318b45bc50df88a232f63e088608f431e8465e50cb898a306a862c6212189431e7e381fd159143165b3864f213f185c5b150839fae2e7c5278d649fef18b45b54fd7a18a1e347e1c02f00621b9a762c63915ed228630b8ec4813f228404f4f818cb228da79fcbcd181b19245d04abb8d6a1adc606488d94a62b5c6b28ba081472b6c00180a3218222345e68b612146110c6708faa911b4304446909f089e3cfa446d0c1111a2f2c8658b5e911b430486390cb107228b45588a7113d2279c67b8cff19223f5c431885f1b8e1ec43dc87bf16b62d648418b571fee0fac1fb8fc31ef243245a740a395b6000c7c0888d014643345e7420593a21fb2051c003074220e44f38c91040a0e8441c89e919fe3f5c19a8c8113de330467b851300062aec80a80a321ba07f48648fc706aa304c0648fd11152253c01186b50d6e094c01c8c0ca1bb19245cd5037a06e2482051c0030ce2436c868809f813e028c35750db8c9228fa868c65f13f92aee1d0883913d233dc86881fd1fee0fac32c8abb146e197c4908e4d17014346868865916f9436645d90d7914e008a868d0d1157628dc6b28b78a1a3193c32f8a3f158627f2446cbcb179a0e846a283a114a22a542338513066a33dc67f8fd70cb22e0c8688bb703fa0d5441c80c91fa203144f789e7111a3304454891721ab008c869c25704a60b6418950d18cbe294c56b89fca19f1ae44a74ffb8c2e2e0a7c0cffb00063e04866c6491745415619a83f720a9303619a8fa9202a0d5460688aea193131c3b98ff0a18b31e421589fca06f10a473d4fed8baa2e0c7d6c64f17412b6e19a80031f5a2b6c8608ad395a63fb481b8a9915b22d7c22190c4a06f0cd4349883913ce27cc5ff8c911146113c7d58cd910c22ac45388b4d0f82188481b88929fdb430419a8bcb152a2b545ae844307da20e44f489e719fe24dc648835307a20f3c66c8861031a3fb2569d0c1079643248658b5f10722b4c4f350cb88863eac7ce8862a1932f2c863cfb916b92b6e19a8873153a2b745e78bcd21462dd41d089e913ce33fc49b8bff19223ea47fd8639211a113c1bd8f4717ee089c66c819105ce1ed403f8f65122202bc56d508d8c422dd27d6c0031f5a423443f844f2182427c79fc92719fe27cc4a38f3ea1830e841cc8b5ea13f427c22790c1218e1ec43da87b9219227cc4518fab16b220cc5a850c1889e4304863c861141a284c67588a31e7f20e479f50c1a13e113c3d887b50f72430432790c7219320e45af8bc7178229ac8418bb8a18f27cc4518f3f1f56430e30b8b4ea183430486150c59e7e0fb42b2c949128e2514491893719223ea456f83d10aca0f3a7d5c3ed1f55430e5a98a6b173543065cf90831739427e19a869317962a5456a8b5d0742110c1f6909f107227a44f389f319fe24dc64888a306a60f441e78cd910c211bc0b3818d05c6)) (q (ReplayFast.packedGroup 6 0x18a406780a706f625fc21e8e688c17287c0e6887b0c160044007800d1f0327d4460c64512fd0d3e1998a150042253c87c86b5111203bc06080b484a3102412840f188ae03c41bd410f821e018c1e5803100560044007800d005e23041948f81148621ec1a789db0e52172c13b8eaf0a5a0bec37f82429f032304008800f001a18cc31b89db143e1ca48b148c1871600c4008800f001a00bc00f8e29148e20e44f48cb10d973bac423434f806200bc1a78a470e3a1b921a7c24507160ccc50c8011001e0084006883913d227bc4f38cf7196233fc4b28c3519222ffc425884721fa102c3ae877b0ece22bc4598c1313be22ac8bb8821103a169438889a30d62253c1a7835503ee1b2c460851f0c72011a460ca19142a008427784ed111202c41bd90ed22fd0d3e358890917fe0ccc50a8021015a0d3c36884bd111208c4460837905c20a32087c011001e00344f2810f13863e048b9c631146d3e06008800f001a3e02816c9f51f03193c4bf4a2b881e225c49f410f871620e41dc802d005604cc4f38bff077246845218063082e0e2c1998067001a03b41bd843d07c606740ac864f232d018e515810f205a018a305c031005a00ac008800f001a185c316812f0c1627da031d173143e0044007800d13c227948c889cb22f618a452181cd10e600b4015861713ee04dc09783b900c600c40158011001e00347c0860b93b6172c305852aa2c70ee48b1517b801e00340089164a2e70044007800d13c227948b989f50c6e19645215173801a003c008863113c140b6006800f0022043c4f290db148625fc327902d146d45461de91a0821f28ac8b9810f144e45448c68a56a2a3043c513918f19c6113c19d802d0022003c006802f19222ffc787837b06f217ec4fb883306c6268c1d69150821f0cec1fc917b021e41d41a9410f87f2113c19d8a19142a38bc6ba89ff13f2377c648893506f63c3c66c83d1014e043c0c585fb1ec94686016802b219945ee016802b07060e248bd51739456113c008800f001a290c8d089cb1c5e27e46488d0d13ee45cc4188a56a34300b4008800f001a00bc8c6836313c20ebc31b89c288ef0d8c23b8364a33f129429d519d9baa0f8a8cdc93306f940b6309902ca2e70044007800d22e5103644b893f081946661de812ca31b00b4017918ca32f18a451b5195907225344f34cc7845e0e546638838a327105c1f05191805a00bc21383649f0318b43198f811485463e1c1838b1e0e289a8c6c3b106c5462e20883e0a3131ecc35c8de6a0370bc419644418882406a8c3c4531db5461676487f082d311cc0b4846ca3071efc33a885ea3031ec4432517f88ae2fb28bec23b063a0bfa8a5c031005e452a8bdd0cd143d45e622a8ef110c145de50c8011001e008400687b10fa6218442f89a308aa43ec68a5175853a1d4a8b9c62922c945c654b89e0a2df33644494111835603b4016802b022204bc50f516d88920de28b5c83913c1182e30586aea2c700ac01791629b8b07f46e28838a2d3069c0d083e4a2cf068c09651659c3627d28b1c32904f9265645a89950c2e19f28b0cfcb11da08028afc6b50d6e22228aec62b146d325e0fe8c96a2b7023c28551598f723a8a533c30d14cd455e1db8a1ea2ab04dc099819703a5454e3c387509feb14bc7fa8532a2a308bc4c1514f898e45362608c06a2971d743b886e7148d45264a689f8a28f1df42028850a28b07fc6e151438f221e3c0385141845e1aec1be80f5111d44fe1db913d81c20d8289dc06d00d61eb289cc3eb06c944de3928532a26b13cc27a8beea26710b4217807098cb216c216842f18c9263e42d86e102fe263a898c933105944be2e58530a25b12cc288512b93fe33cc36651298f622072893c2c507cd44961bd8c1d983a24aa891c3e307d20b0c21d512187c60b0c1f44d0f8d6237dc11789a518d2343a88fc3f3143544763f6911b991620e288cc2df03be0a2288bc3e307ce0bd47815115842e1b82889c403073207f48854e7588920ccc73a8bf2a2231acc3da86cd221f3734886ccf713a1439e35990e71c99442e67989230d9e44264148350a20f156c2645105a1ce1b32881c2170f221e3c1af836302f601c2563cac7002a004c4f150ff8d6e0cdc4b94c0583ee301287ec4090efa212287cc6b7066e253a452c8a50ee243f487c50fb807643ea87cc7b92202217c2c490ff0076218487c81930d621dc481087ed117623144ba89611afa1624251855f09ee19cc02451018ee232e287fc7b90ee243fc28c87eca1ff1dc487ecd7f13a143ee60990f0a1f31ee43b882e505b6344470487eea1ef2ffc4a6837b06f21aec07780f1186543d61d78cfaa1e7067408150f18b1243be0c98beca1db0dec172837ca1d7030419c8352998b17bc0bf8cc498bb3cec62e50e98e464376025852e981f1ae460750d1802a005c01f50cd839a04da853c62f16e5428e31c8ba2a11b18e43118b94a0bf18e45b14c9786aa325c643505b89be391a561c429147f19245618a3f1cf54146193849aa0730c9c4104fef8cb219145d2409f8006027c5578b15089e299455283f9066a3fbc81c8b1720ba218c86f886119b21ec43da87b916262c4482d89ff13f2248c49a83cf07a20634828505b87f221243ae8771161e1d4c38390a6a0733fbc5328aa507f20cd481c8e2f13fe27e449189351922) (q (ReplayFast.packedGroup 6 0x28be282852e87ff0ffc0ff8358944f19e46924a23914a007a50fc499092a205443e4a198f86218250ac301103d250625e86b50da12306280852c8c17089413c45b78b86206a0f0c5830b6d06ce2268912835f16843a8413f830e062443141179c121fc2033c30d08063a8a031c46d00632124017ccb1128d00b60e6849480570ce44a7401185ca0042010c1e103b60d42008c2d908d9003e19f85d9129d0036006800f0022019c513802b0676260408b89e50062018c517802d005e11240108a4306c60d941f5884b13fe281467588a3107211bc52b81b722ad0086006800f0022019c513802b0676260408b89e5005a00bc1b1836507d6008400f813f2296212209fc063145e11240188067144e27fc5028ceb114620e42368a57061a0ed4511402180ce289c016802f06ca0fac0318a2f08920034007801100560cec4c0811713ca0cf419f88290062286450a8021109627fc4fc8a051bb633ac64888a310723364430886308de11b452b82dd0ce206240d58875105e182c5f686af1346222c2e586f509da28ca08bc02d005e044620e8364805700ac0318449145d00ae015803180ce289c1c18f068057019c5138063145e00b4008800f001a00bc015892b125e377c4998cf7130e30d44a489f31072295c1b18365076a0edc1f58983138611bc2368303061a0c1c0d781b314a6182c41789a30062291c35891651432285401086f50de6162c5f68c13098e321c0fa9035022e17aa018c031005e1c64372402b8022003c006802b129233ac8b5837906f6019c513802d0022003c006802f06c60ed41db8983138608bc0798a4b106627da015c37b022203b40338a2700c628bc016802b0022003c006802f06ca0fac237846d03560614764812f138603cc0db89408223044409f460b80ce289c0168011001e00340178363076a3e0209fca131146019c5138063145e00b4017913908dd019e0318a2f0892182c09f8a131146019a09fd1511476018c517813f1a7a290a305d151147604fc5218063145e0044007800d2026182c4f24067827e230450f833300c628bc1c28067005a00ac1bd80ed181604ba7d3c3ff1f4d45761ff8351056611b205ac0c50169302e0d581d3033206540318a2f070a0044007800d08de36341f58c0aa2a30044007800d22ca00340078011027e290c418862913c1436e2c486f0a063251c355ccb11b0504fe0318a2f001a003c00886ab13ca100c4608a1f027e0ccc1c28a19142a00b4015844920260dec076812f035611bc4a48945124632441a9886119b245dc0538f648d570034008800f027e27dc355867f12fd1aae0318a2f0892230450f800d0022003c1998385005a00ac818886b13c220e44f38bff06f603b4355812ea063018c51784491182287c0068011001e04fc4fb8333070a00b40158831106627844d1883913de279c4f98c3519222ffc4518d8f06f6277c076812f0c2206ac275846f07d6216c63c8787148e345c00f502d91f608d2815c29d0eb5293e17e8462827f0044007800d027e0ccc0318a2f070a112486d89e52026293c1bc5013880632bc4954a4f8022003c00688c1143e17c452783bf1f033e044c14ff1880611241998385141a284c7e1c9231bbe228c1a88379048e28da7c0c22f205528de201846c827f04fc51b8011001e003430b89e09e6b0ccc1c2844701ee0dea78bc401202536361c2843f1b19386e3da886098170f8c4c04a4f805a00ac0068133026e25460cb81089283286450a893da2de218a460c00d001e004446089e122e624f409f8a4291832304521893d9c364572460c00d001e00444188a3b0c323e02305c6132059018e007800d0022018c8b2413f8022003c00688c080c7018c52b88311476184c30c8a4322a2287a087c8770e4a210a034cf7f1091018e031802d005e01a4513841106c901a60318011001e00340878983027e291c034860b13c91b2e3e488ba8c170e2c41c89e9196200c401786ca8a3b1d74423406986660e2c008800f001a260c09f8069148e20e44f489e7192214743ae8fc28a3b22f452384170a3a214c7e1451d948e31e442d8a4f20621d0c430827f181501a6523841700d2019c0188011001e003401788270dce1b943ae87970f1a40c400f8a4f1072462488e89e7149632443848861146610f42d883e107c6290c1518649011a056209fc3cb0022003c006813f13ca105c3058975127a0034007801113ca07f41c5833308ce20e44f489ef13ce33dc67f8e59198232441aa835102d6103c02e82b5057a095c6e28ff1228a1ad44ef851d148618cc4a888a700460324264451d8022003c006869310e63c5c00f87f30b061474024460b801a003c00889e503fa0e2c1998a15004220e44f48cff06aa0d443058dc50d6e1ad444480c52059182e0b5800d001e00444f28467143200843ae82bd081e250445b877314a60d3e438885a827f07f41c583330796119c50c8021107227a44f789e713e633dc6588cff198232445ff90fd06aa0d442058e69182622bc459891711b225548bb860b0192030409f834f104e37143688771094e132479a8ec9062545de22b837b22c706444314e698ef6211a305c1fd071620e44f48cb121fa00841998cff06a2102c50c88470ef622cc46789e7192227bc61a8e2914a60044007800d0ece277c8bb875d07d60d545ff860b1486) (ReplayFast.packedGroup 6 0x13c46e852878e4a14a2942c33b16354a0e2b585529b4b0e146d252818baa45268a48846a4ff2d1c5a08b011a1e2d0a93ecb4103fa2c0293dc06b0cdd49e65a38771168149de05d8156a1a3354c00990d0a4eb1ac4366527381fa03a409b5271a4de190c0b985710cdd49be2c785670ba149b621a864302e615d433741d583a607540ba804b026549ae0bd843a983b307461252699aa6005400b801313c9499e28892658a5e14c42b784e6a4c7012c13e5261809609ea8f1c2fb200d46fe3158aeca00f354c8034aaf848a2aba888c75f222107961a281e4a28b0e3c8f14f218e6e3c823f1c76b22891f866a9816f00e119a63f080910fc51996332806d0cd145ee414917a83f7009c0fd4a57804e295a89ac03b2269027e1a2809e9f9b009c7e64fb180723ec229fc53f237d39d61c28e749b8b0e846e250a1812e42827deca491f7946de35991b69f4f0e647d3505b8f32416a795c5a11e5536f635c8dbc9e37026c78d50f1807643c2883c4a5220d40ce1799032a40f165c9034f9583d63e52879c0bb21e5497e29785910a6549766a980150026005c4d1525b9aa60054009801713d9496606a80bc9a0f354c6835007802a401a92bd017170d495600e821aa4a707c425d86e8a4a310f4430524f889e3d1a737c019042239ba700c3851c010d3e213834ea40b32f4902524d94b60f82925c6731b8d01a61fc8068a49303241c48352a48f0fcc53352458cea3492921c0e124830ecc1b1523f87f2212291ec21724770eb41af5239889245ba8cdd19b136d48de43b8f8ea46b0fcc8f5802f14cd48ce0f5821ca46307c420e835ea45f229c01182549a0b3414295522d853e1d4a6aacc271aa948ae00c80e8a45310fc6dc5227876603846ff4d0f8ee2343a912c33306f9488e35b81db0d9d48863e7886105ca4852652cca506f93a661998e98a43f006c072521d9bba219290dce1910c1486689b912d0a61485e15a8310a42b1ac437952138ece1acc6ce86cf07d607c41af5211874e20e2907c775115d483622486b1045e3a0c37949eb8f6a27ac6e6520b845e3a4a904c27d04f607a41105207896e142a902c7c10fe1480e1218272a403100c8ffc33306a52a4e26b8a92a3fb101c42551fb826e04d405b80e8a3f30e441bf51f78ef20c2c3f751f58dbe1b9c1348734a3e70e3c0648403066630748f151f18f8247be22a8860a3db08441b251eb87e621228f4c0e706c9479e202846ca3cb16042c687eca3c7112461251e18722477e2248ce6a3bb0adc23651db98821b428ecc15507cd475e3b386cea3ab19fc7054d7d8ee235f28e9cc35141e36ea8e8c02f08dd473e73b89d1196239128e6c5b1098a1fb488686cca3973b8411e509d866e42728e4c4550f8221928e3c137026a02dc08451c58eba207a8e1c6d110520d528e0c531225a14ca8dfc78f09aa1d442cf84b8a37b0ca440e51bb88561e4a8dcc41d07c146de3af87408c0720ac30151b59b9e2d128d9c17d18a246c600d80e6a35f0a7c3ac4c1786c60d7c0bd8c16a35b0d7c8d5c419083601c28d4c36306be1b84372817b0aee305e16880708e931d241678c171d35469e14e83e105fa1d4a65ec2db197946961f183e902fe0b0c03851a3876a0edc02651a18af205fc03851978cbe39ec67a9191883e216a884ccf3124644243684dab8ef636aa0dec877232212640de8070a32321dc1938496a31f212c50288a3205d46364308cd9027e0b745f6517f8052009c36a517b801e0cf4447477f80be271c3bf51739072310460d4aa39546005400b8013138545be199838506f145ae632837906f608bc0798af498cb2e3c85d8b3a801b00346324c5d801a3172899c00d2265434600690d08f4300343d05143801a450a490c00d12413dc60068f70a2070034881498f801a263a662c00d1989358e0068d629edf00347b74d5f801a357a803c00d200d35b60068d6c9e5f00347974f41801a3d02044c00d01113bd60068ef49e5b00347964a77801a29da043c00d010d00fe006803e811700340454041801a0102021c00d00851c5600687149cfb003473e47a7801a1e9a73dc00d1cf53a6e0068e9a892300342484e6f801a39ba6b5c00d1ad533d60068cf49acb00346b249fd801a27f264dc00d193535860068d60983f003460f4c47801a311a62bc00d18ad01c600680709833003460c4793801a1e4a8b2c17f02e60f928abc57709c545462b48550a2970b24197513982e2055a703c17d1c0e199a7cac2c105413e06191827292fb25f443689e110e6278c4bf864f0c5227d2783c2c106c925f600684271e0e25f47c089211f2a216c3d085790f5243be167835e9e0f109c1d889e11e0e216a83ac17903a140160b981589f2b00344be8d6112fd30fe1c58333187e20e278dc58121dd3c1e00688590af23c1c4ef875d12fa00cc4a18f810f4233d40388997003e0b3c35987b506be0e0c41c911d13d2279c67b88bd19223c6c62987411b8e21842c1855f05c212940c98f949f0319544bf4f07801a25f43ca8f069e7f0d841b283b504393c1e60f897e9d9310bc605c17d06c1292e0068a4a980b077c11a4a57898e13046024a478d6207ec5238a5314ad291e6308a09148d295e7d88bed049e0adc6094a53845a40143794a4b90e63cfa0fdc1fb148f07d46034a4383ee0cdc1aa4a3ba0ea31b2519c7df22e9)))) (q (q (ReplayFast.packedGroup 6 0x1f1c37953ad86521c4413d53ab885a1e7c42d53a98faa1f5c86853a79042206c17582bf0e3a0caa9d2c4cd0a5a4e8e2b384b8a74301c49aa935aa73f0824952539da736360a707c39d1c1e2fd29cdc39d1c1d4e662ba9354a72f172c35753958e3a4c429c9cbe101c215d473e91332723084c1b3538f8e124b829c6c9e913de32c472c89af04a240729c5ce4d0ebe443a9c4c3f9247e37241e840e58bde35bc0725387863a09ca9c2c54f0ea14e0e318862d15d14e06201846e9bf337e44f4537f85de20829bec82310360b2c195537b8a9e0a829bcc30d1d454dde0098042a6eb005c009801513ed4dce2bc8070a5b34b643575371809a14c2197c27b04f20b1c197536f96d62dd46ce8b6ea6db0b1c196536b8b2214229b4c219182e1b9a9b3c5010c214d9618f881e91ef076c16f82ad11ed4d8e1dc81cd02613426684869aa6c315e44369361093605e45fe8070a6c315e4165807126bf05cc1f1535d8776125c24c832302f201c2365c7cb0d954d6e06e8360a6b320e430b86290c5a2e345d38b6b26b20e54587535987064d641c88b56a6b3012c6ad81cd01fe37fc06e9359063a0c8c86880710a0216fc2ba852aa6b3012c6ad80fd039a37fc06e935b01da09cc1129359092a104495d8b40a6b7084c1048071132e171427e84cd0a554d660258d5b01fe341c17c85010b7e1194298825d21e94d5e1c58838902b205440382d2a6ab10942118070a6a7100c008846d06a2457412388f7846a23dc101534588921bb49a2535193fe360a61dcddf12e61aec61d534f87160e541c88b2b16222d6410b90f4a69b107c363534b872e0e44573534990b64d1e3309132a68b2184355c6ab14151ea6213835f10b60b3c2bc87a8a6871f0c7308daea68321b47b8533f8ebe2e4299ec30d217d4cee104835e85370a6c00a51958d7246527aac4431ea94ce61f3819f02b14cde20a841300e14cd6210841f00e137ee1af8dfb06c9465e4379196a6671acc6ce87671895477615e91dca6630e3419e822722d94cbe0ac8071033e107c14983e0a65b0e0c1b18f4ca3771f543eb80129aa7354c8dd47499aa61d220decd53037946866a991a0a347354c8d151a59aa6469260bcd53182d46b66a991aca32f354c8cb51a99aa646a2525cd53149500366a9800ca267354c89947a19aa61e82841cd532105450e6a991429243354c4904f719aa63dc27ebcd531fad440e6a99102931f354c4c74cc59aa633126b1cd531ac53dbe6a98f6e9abf354c6af4d6d9aa635b2797cd531e5d3d066a98f409e5b354c79640159aa60052009cd530025005e6a980168e2b354c38a4e7d9aa639f23d3cd530f4d3a6e6a98e9a8923354c2484d6b9aa635aa67acd5319e935e66a98d789acb354c6b249fd9aa627f264dcd53193535866a98d60983f354c60f4c479aa6311a62bcd5318ad01366a9804c809f354c02740719aa601c260ccd5318311e4e6a98792a00b0f9c1f0819f20094cae2eb85d918654ca60ff8c61057a0d42993c70f0fb2140c38153259aa619443268070a6470d8c104803ea64305dc89e531f81c2317298ec8b3027622fa8ebc6b323ad4c6e1668220a633354c899885b262f0b3c1b248c99aa6005c46453159116304c19b8fa6a627354c73e87aaa623354c10b91150dca15dc60b530f872220e2986c44916b94c2e414837ca61308bc5d4530787224c0a982c6af0ae2173a981d2c7107146ae6a991aa98bb354c89e836318ba4c0616692ff82fe10da97ec2d1059e0d9a97dc02f23d54be606e83af06c14bde6a987930ea54bd66a9841f183d41ce6a9801720e534060b9927692b7069c4ad4469870e08bc35881fd0da226944d68c6917fe241c49392150dea0de41be8a53049e0d441aa858b031e0ad4234816b11763402979cd530cae196c03852f190ca4bbe6ee9214a5db1ee490e8d10a5d7112443242a18eb21d4417b82a0a5d318ac57252e79aa60054009801713014b9617a82a0a5c7354c329865522662482865cd5310da3dba824c3bb13662cbc4178b2b10622c8c8658b1f0e56210c43c886d164e2ccc4528b2920924b866a984dd0dbe1b946b78579059e01c2865c9b3165e13c43dc92e10de2354c1dd89b3165e1ee44d88c3519ee283c97188430e422ca44528b330c362c9c5258b2d2196196459052e390f236ec59352e187761ac45948721108621e430d8b2693670eec4d952df8b2e12dc2a852dd803a152c15152db9aa6151c3258070a4ef067493b52d982ea073a96bc14d07cd4b5614b8752a5a71f0c59652d18e524982967c5e30da14a560d39294a59b21ec8de48f791ee23b2202c405061611b2965c89511e54b260e686aea58f42244f452c58e522092961c327093d39ee6a9881d064e39ea960c101010d4afe0d180bca4334864136cd5304da013295ec2ab062142162c79084a577113c19d8380a57303ec04352b780062c6a95ac8471956319a959c7df0fae4ac659592af914a2cba956c81d25570afc19552a99aa61a8c0e5849110414a9e7288cab23d54a9611c8278a54713146e852a1929e282c433529f9c2a2ada94ec59d1a0d4a6e16683e0a5331f0c6e852979aa6153c2a3814d02aa01c43a48088a52b1a045555293a3d64a466559076a51f1f0c9064f1f8d663c7a946cd530e4a172c08783bd0776013489b853109662b3a945c4c52513) (ReplayFast.packedGroup 6 0x2cc2aa1c68128d555063da8c94aa7f4d546fe553d94322d0c19a83f91f3648faa8bd4610baa545aa9dcbc91786373c58c5539aa72535459155398666027c5a2944f16862c048c48b46a9ab2cbc58d8b2d16422bfca6a8b2aa7130cd49c455379e9e54aaa59d4b30e46418c4318a0d19d64d5ca8acbc72a2a2f3aa9acb73172a188c57d51b5968646d458055338ba6168aa98d3750c2e27d2a97c62113b53bbea6e8eeeaa5b15a425a84e0aa572d2404f8b3098cb31945845529975a2ea45d594e11619549e9aa8364aa4b2d24598833507a1548e5a5809f1665548659d809f1645547e5c3951d972e546e30a8b74aa332dbc30a8b90aa2f1d845c8551596e62ebc5e091cf1795544e5e38b73172a2f04a88ca1909e237746de550f968a1d845a3550d96ee2d8ca85c62315d554264fa89e30c2627daa83cb51169a2d646b48b5caa0b0cd41f683d0aa072e145a48bc7172a2f0459883350baa540635c8f611431320e6418a28a9ff2d6c50c8b589deb19c425d868f1dea16842c984cf09a601c4417883b2072509a9f6c6710d124fb2a7ec7c310cd4fb600b93eca9f7133ca3554f993aa12d4045527da4fa2c6aa7bcb4516822cec59f8b470ce62b6a969d2d3165553d65e48b33172e2f0c57e87c31d32378443353eda4d2265c4ef86b30ece4fb2a79c633174d52bea579076a9e32f24a77c7c3178553b65b58b8d0c462bcaa75c3b306c153a6291856f0b99539e10f82d2a9cb004c00f54e38c4e2e2aa70c22f181d537e5ed838516bd537630b94858c5a2d92a20d48510c6283467588392881536e3148b3ea80f2eec5e486b3280d53664388820a9af02e4a3e54d58676534e2ea9188a9a31b348828c27289e28048f54c1597762f2460a8bcca99f22945e554cd970e532e3148bb0a9932e1ca63c617172d53165b7862d1701530e291856f09d153063148ba6a97f4d645be54bd8c2e2e02a5dc06d00de10da272c52109661392a56c6db295952e65ab8403165152de10682d2a96b0e4467254b390c6324ca4854b18ec248faa57cf9d0749529e75294a7177552b617c94ab853207baa54c671280652744318a0d19e61b3475294a797921d7c5e654a5972a186457d54a3a69620e2a50d40313d2279c67b8c910da250cc432549f87060d7aa4ecb0f17662ed4a4dca19293337746e75111977e2ef48888b58a92f2e045a78b7d17062dfc58387b524195256584921116a1524e0d1861117a152460018f4f1691523e4318861282a1ee4a0b548d98062b82a45c2fd05ea1d4aa44c87b1041521e33886d1290b33444d2543b83ca2d2c5808b4128762d12a41d46d2903000ca3fcb41168622945a3547d82de055aa3dc72128f3000ca3bcb3728eb2ceca39c61b167d51c65918b2728df186c58f546d80062d2aa35cbdd16e62e5430d8baea8d32cac5918b2d1ad22c7aa33c24103dd5196099813502ea03a2a31c6b90de551865c185d51725517e5c086b916fd51765e78bcd17922c645e1945b8f66516635c8cc6a8af4c2458654558006514e59b8b3b28a3188c572544f9676175459c544da0162ec2a25ccf31bb6511ca24d4032885511e5da8b8d17662daca22c4f11b79510e3688f21165a07f45895441978e2ee478f8bcea87f11fc23d8820a87b0ebc89e543b8ece3712a1ccbc914322f0aa1bcbc717722f045e78a191a463c82a1ad43310c141968328bc6a8672ed43e18bb2a8632e5ca17c61d176150b61958881104150ae048808f06ca039c87a8462a85308bc9a15427a84a504299dc3b526755046a088b74a84b500c7529299206e28346798ddb0d9a2ed45c68bb31ad22daaa11c3b506bd4a667528bbf178a2edc5c99409253150865dd8a9d15ba2f0c58c8b3308d30ccc234541f845e4bc2a0ed4152832506e5cb867317615066a0b88a527d74fac5c65417975219cc5c75415972619cc5d6541396b22ea45c78b11177a2bd49258f9d267950465cb861b1761503e5df9343178950365ba8b972817188c57e5409977e13c45b85407979a2e5c5e48bbb17621d7c36694059a46492aa01cdef176a1ae45d95401914a2ca29f2d3e517054ffe1918734a7fb2e5c5c393fb8c322bf29f7cb93175a19cc9f753f9972a19cc5d753f7978a2c545db8bcb165e4fd63598dc4a7e70c8c16953f197b22ee237ec20d0df94fbe5e28bb70d664fb64318d230d994fae3398ba6a7d31a243408bd0a7cf0d7c1b283b301cd4f965c993e38c262eb237ec6fd03dd4f865e68bc915b62eea9efcb7d17022b6c5c153dd974e2eac8b98baea7b7393458353d9971a2e4c60d8b90a7ab4f549ec8aeb0c3e2dea9ecc61327af186457853d5971646fc5bb53d396462cc49e8c621163d418e593906316614f3e1ce93cd8666300a9e5cb4f0c622b9a9e4cb31165e2cb45948bdb22e543de21080709fbf43dc4a684551fbd4f1e035817902fa4f1a6cac22f1b294f1e00b8013007a43440978aa30c6218dc4fa92f313c54f166198378a7870a5c6108071029a32fc14e87510c861d74338868b183e4694934843d199530862a38c209447288c4cb53c180e24efe2a38f2ca77b1d4c3c48491277746ac96b419d834606741f453b985f2118a05dc19d017604229dbc06d00de10e29dac1fd0732094a964c87b25914ece90a8c8f10714ec638d8d1ca75f085c1d6836693fb197c4fe47c7845a)) (q (ReplayFast.packedGroup 6 0x51aaac3c051025e3112ab4cdbb1675524e628852129261192ab1cb491c5e2cc2ab0c013154618644fa53af872a300a4eac01b0a9e558a230c4790db615d44ea81a7275e134426b84610e321c8441895610d02192c00b807105ea0bbc169959726aa1172ab0c1a72ac152ce4368d6488c311e49d784d709a200744ea81a70db615d4ab494b32b0e307c324868f012211841538d651936120c1695587834e10f4ac387352b3a1174232946b075a4d54177869f0d42127aad0c6810d3e1a749bf8016ab0f069c22e94d908ca1a3c17e82ef0d3a5222a59c47913aa069c36d85752b4252caac0cb8516e655d63138baea967275433f956908f219c421e95752b0e1c74a59557588f24ebc26b857513aa19fc33786db2a8155a623c93af09ae13444ea86db0aea1c1438588332b2e069c22e94d908ca4d5434782f505de0b4ca9bc64b00e14ebe4ea81a72a6e1914ab4953708f21374322946b2b4654dc322864f264a17b423c84dd13aa069c33886db0aea10f434494e92aea1cd422e8465275e0c8c17a958105a60fac4318a0b1962212cad3cb752b4b18cc5d85575834e10f438e957508ee561aad1d53708f21374322959b906651aaa87d59b2a1e211aa9bc9d5034e11e436d857518a2403c38487230e3654dcad0cc1f08ba11946b28c9b09060bd416955378ce210f4acf8cd52a6d567e41a956b8cfe550433749d5aad62752ab7d56f17015676a8995852b16547cacdce2f2b332cbc7228b2cab2f562ca90809f1642565630a8b1eab271ed45c15591970a2e54ac7c61516e556361d7835eab172ce459b86151675562630a8b96ab0b27e464894c529ba55be50c8b7eaa8305f40bf836493ab11e436d89d50c8a137432885ed2b125504383845d29b211dc285956f28f55506322865109ba5504a6c850b2b09536604794d8aa8319142f686db087a1c2c22e8477000652445a29541168d56264ea85ed08f2191436d843d0e3a1c1438c958708ee1172ac3c003168a2d0c5a48b0116361f0c1d08ce6ab0b55bca35558389ba1914a355581978e2f3c5d78b7317822f2ca588e9f9d3e39daa34d469165d55ee5e48b75172e2f0c6b48bcca75f4d549d749d588f21b6c2ba8c51201e148429187090e461c6c4ea86490caa55bc5e849d58aea11744ea817d0cde55bc23e95392acf4d541af447d88fa11fc35749d588ba2754325956f08ee54e24eac5750cde05cc5e886110346190c232809113a9559659c809f16415556318861715d953de19d9188a9eb52945c24c158b42005a23cc4792aca3052a1fc1a708c93056a1f847929ea149cab385ed264a133ca7b8c15011e02340d1819f2aaa0fd4abd54f78c8a53dc60a49fb852a27ec00a557f802645c2abec3f907e62c72abdc0bd010d55e67a98eb516bd3e5e5a58bc3179e3e5c58c55779682330c5ab50bb9bbe33ac41c8b49162e42ec5e0543f88f250fcab2c1a70c765534232543f88f215d456b861103463056a45846488f33054322943f034e5584418943f034e19c460a864f0c8a10f425d955108f25582aa8d4a719964f8223cd43f034e1a2460a864529d2193c33885ed0aea10f425d9575106651041c184790e5255ccab24479897610f460a864f287e19c43228575034e1a244199441070650dca0194e92aea4c942f684e30e66005c17e82f5207211e4242881503e209ac09b9550aaeb1184440937f85fa4dfaab9d35506c155960018b4516822d2c3b39434a87f50fcaad8464a9ef068c0cc812f151d53d62ba906b2aca138aa1fc09113aa5594a1f548190ee40e2a1fcc150c8a0244a7489d5011a15d456b86512ade4c9432785ed087a12ec2718527287e1c943958713107e190c0ab927714e604cca408bb1172e19cca7a543f85fa023422e943f28061c3c38b94f700064d54ab8d43d151d50fe5ec9039287e12148e38a8eaadf55b430889d503465362ab6c61124ee190aab5c01b096a558a5ecd4a71a862f643668c271402211ca18555da94e5572aadc08f033e27543214d4397722f3c6be8bca982b15d425d843529862b3c00d955b182a192432181a71a8655a641895618d1e536604884649a87069c6a18464a9430c9ca6c4d43834e192460f809105fa0bbc34788331a861cbc33881a701221a3c419940305de0bd421e845d19360b4c0f882132942218c5068cf30da22ee4a03d3571651350ea6c845c982b15d42748527159e530c21e84bb2ace069c60a801727d21a0434487250e26501ca539434982b19c421e94870e4a1c4ca019561179a30546a18bc2aac3529cab05111962244445d954878ce210f4ab48bbb17924f84359870f0e522f0c58c934328820924a43556985de0bf404881a70ce210f4ab4868f0d3e2084a538ccaaad319c421e867f106619bc0be8179286a50dca208ea507061ca409b8f38aacf10d456795658036558eaad8642aac310f4a1ad4032869557e5c38b970c2e2f3aa1ac84713fe27e46798c910d9a50d2aaeccf71962211c60a555b82e6067c0ab5559a3560d92aabcb1516ba3fc459755558e4a1c4c3f2554b8026552aa67cbb9179e533c5e05551aaa2554e5068862aaa333cc67586d11072553e1cb8af2aa9b0bf43a8554b81162784310863326ea19fc563554993be007c4c189a32a8f5384aa2cddd143154bea9789f6a6a700849a954b196922f1c5e78bcb2962) (q (ReplayFast.packedGroup 6 0x358cac9801722b6221424182d307be3c2c321515b8692118460a955b13aa1b6c8318c1f083e564c00b864909a212cc25a8f0b2871418e1a489d509ae134436d8461182a556c25a857522b6418c325807127fe564441a801b0212192c038843d0e160144abf9593002e118c340864307be0b4ca15847b28ca5542ac9c2f505de0b4aabfc43d07b646ac3218f4f0ce23352aa8cf4f13ce324443094c52aaa564a9ffc67f0c860f7c1ed82d305de20cc9ff8462a95b1d845ae5063887a19bc0a6817d0c86556433890632b02218c5068ceb26ad456e4ea86db08c20d2460a955b096612d42ba915b0c9601c4ad094398c860f7c1ed82d3102e50e28adc9d50aea11841a484b5182a556c26b84d10cde0534321915b08b2005c785c68928d527562308349182a27547858645099e4fbeacd872c982b12d43ac948b17ce0f7c32181a718293c2ea6189d5069212cc25a84612ab63c2c3248c6b0cd22f449f78459002e1a242d153ef983e107c324888510b53c2e23083492ab615d427485272986275425984b5087a12eca538f0b24da192c03893ef0c860f6c1ef801d0e2e20cca568459002e1bec2d154ad9a8610f443f84630d5e0bbc0e782d303e252b410f4d4397722f1c3598d42a95b529ca5690110daa309c4f78a01292a211c30b8b86a95b21845068cf31bbe33ac36a94bea8f32df45c6861717714fb63668c2719ee28044e887ef179a2adc5e249d5869212d423089d5264a50fc1a489d5099e4c942f684b3096a007400d84610aea12ecaad94ad0e660c94aa88835264a104c22c843d0c9e50dca01947927da190c1ef82d303e255fc506886128664b4c3688c2713de4d5aabfccf319d61b44a03557187162ca2aa8c9d50c8a193caad915aa95b27541a48645099e566a8adc8812b3e118a4eac349096a11848ad8c1f13aa50fe14b875893ab456c2308c1f0c9215d427487290e1e0d2425984bb1ac2107ca1f89d517a150fe21e82f505de0b4c0f8943f290f2ee45e38b1717824a3c5af543fa806527436889a5184e32444f7956f29fe484492cc6291619456e2ba84e90e1e11841a484b50966530c39484bb22b649b4321864b07be01c46049258a8732054169937f10024fa62d18016a4b30f6c1ef9259259250fc41a5259887a50dc41a9403087a2754a4e82ef05a607c436889a5184e324463489ef140253fca9d9211156e2c4a8adc349298615d427485270976069c785948b17ce1f5400b4f0b834e4fa4a438016869311842ba83490c8a17b432793251e1647ec43e94390db61374385898728d618348ad845b08260c8c16983df0526090c92c83b91889496624f827320ea047c92c803c8c1b11842ba8091295a02240aa80bd0c1a390aa1cc3490aea3c2c8fd84610976138c38b93250c9e10f44c394a727df500caae9435141650e28fdc71d0e52138a785c3490c8a47ec78584dd2b361cd29e4cb910ce62eaa785c46127920d24992841308b611648fd864f0c8a10f425d872f10664fbc78589fb2afd4fbea53955117b24fbcab890ab2b733d347a793dda7ba27a43398cf727b14f268fd8349264a191423085752792137439a88332b7256c4addc4632ab7069caad55b181220234a56868f1c8602229e4c57508c20d242f693250c8a193c8fd95b1087a12ec3978833279256e614b86fb0ea54f26a5393c92aa22f649f794df27ba19cc80fd01f171956c68d59559058208341f3815302aa022423151fb8692193c3229325055217b42308575087a47ec36d87052ab256c4209832705a60a5cada8bc7162e526c5e055b59e9a3d3c4f489ef13ce32c461a8c912a7621844318cd9108e212c969840b2b6e2864ada8677175156de5de93cd162556d650c876d0f963ef2ad9d2070c12190aad8c3490c9e47ec38284dd0c8a2204acf946b22b727548ad8462ab3f0244a74937ea3f70d243278645264a17b42308575087a12ec56b84e30e1e47ec22c845b08260c9cacf94792ae1567e1e594212b3e0a5c4fd94e6ab3f50dc7a7949d291b27a467b9448a8f34c942099559287a0b041f3863d287f43cc30851fb8aea138c387852315ae0d24327864511024dfc41a89d588c6068c0d38610869311842ba84bb159e314436d85270a42148c38487230e36275432580710692261ea4582970ea61d6423bc54d0fc90d26324864b087a11dcaa3945d1e9a3d3ca1f89e913ce261c6588c912b32212cab788630ce211f41a481cd23f50d261a485eb0c6220aca3c434986920324a3cd48d15e911de32491ab235a567c1b2847d10fe11dc1e449d593aa51e2ad7c08b0fc951e6a3c948b2b0e56bc2a68c3198621d62ad7d48b106a1844ad6c1a321a151e621e94792a8f2f1c58b8bc12a8e2f2aa3ccf4f13de279c61a8c912a5218a4ab7543f80ce3d3c4f489e719623244acc8d8329fd27562ba9541235a19bc006847f110911e660f841f1ac5019e5e38b1717822f2c5af8b310ec21ecc0334477824e1aba230c57508f21b6c230948b13aa50fc390871f201e19142f6845d106211dca3c55ab966e524e30d8b3a93ab00744ea8f2b034e005aa1fc461291656ac322943f292556ae23084792916314429087090e36561c23281a32b53184441a55a3aaca54acacec6172a41561e31d87510b421f92a49c46108f2522ca4984dd0bda536423281a30332561c385850b0c22) (ReplayFast.packedGroup 6 0x4fc454595dd13d24d5a959d56d0c221534af295c321a20a443a982fb2bce022407e92b32899579e10381eea5674acc73f55c3811a04043f295c2a56743440e8831705221d4c95995dd13d220e4a51838309395796109836506c6549c1f582c30766528c3a989e913ce1ec46588c911096578e5fb8b4aabc304bc09983b903a5577e04687e4abbb33dc65895d91c5e1dc493a8b42abb7084c1b183b3151d57665a38e2f165d3c1e38b860c8df71bf462e84bb159e17b4992872f2bb21bec3a982c31e0d5766a9180032a562d04580927d163649e436a83a11aa9456e5f4923e8dfb3174a5384bb0dfa15d4567865123322b5c271871728063e7c5ec955d1416217c338956d0a6a56848ad8846abaf084c1af5439a87255429eec8a516b929ce5c188a516fd1bf662e84bb159e17b499291990dfa000ca918b41168a2d1c3598d7c8dfb1cbc37e88331a8645c4539838327b91bf637e820d05860d929eecf1f10724f74a0a4c5da8563172ae8c4491669519e85d8a0c98bb31741a484bb28ce15d456785ed264a466456b84e323f60c9c38795c926aa575cae887fd093635740cd95a8aba357249aa95d107ea021c05e943d02022a3aaebc57526aa2b3c9928327233231741a495d70ffa126c24b83af20e9575e2ba8acf264a17b43a982c12a4d57260018b4916822c0493e8b1b16860e84ae44fdb9fb60f3aae9c3f907a9572e2278c02ab8f0a6c3a9546798ba12ec2ba8acf0bda4c948cc84e323f6148c38795c7011a574caeb863f0e9e572ca338087017a29bc07d83c8a8cf0834a3355d7abaa021c0a88643034a02f2aeac2950eb1574e44095d2ab8f2204ae987d723761f5400a89e513da260c4c089e113c6571c1f983a70886463aae9ca9f104157460a381512b8601c2ae7c4350ea157365a88dbb16a9572e0018b49168249f45a18f532b9320e4620cc41190d571e3eb91bb20e64b9c4648fb924b5571683587330fa61d42ae1c3f5010d56f6a6b8364a50b0ccc942549197222eaca548d0ca8830ebc09a4c5da856466462e5439a88220e4a54846113d2279c67b8c911e4253bc42f507b95da18845744d2396922ee45e38bcf0ece3c3c6918f189e3f510441c943b13d233dc78f4c5da0f619c425d860d0e1e1ca4ae18acf09b250e4ade9491107203841c18c5cab8750e4ade95c19e7220e2adfcbaf15f618ac5c255bd93d2279c67b8c912b423c7c43155b1966e18cc59f543b889e2d2a78fc44f1e3d41ee83d860d0e1e1ca48cc94030c1a149c25d926d0bda50e4ad8943b151e0ebc4a8c13714e6254409955b18bda1364290861101da56c41c18f3918ba3d32ad8c83913de279c61a8bff1f0e46d2ad0cb4b17862f24acfc7c317ed3c7e78f8b40aaff0cec2278e8f17ee3e1c8bb909719b20ff4778803712253c7e78f8b44a8772a2c001943b169141ee8cc907a88c311845a0507ba4da183438787291f2e500c25d85ed07b627fc4fc8cf31bb633ac64891b520f650cc5fb555b9696110c5b0555196922d7c2219436a9532d142218b5aa8732d242279436a86b07f4599542b8c9e2b3a996c16d093546663228ace9f2f2d2c5e78b1916c20e5421f8f96a0f73c843688bc703e24cb441c4f0b97023bd63148baa8c1b15d42714461887e2d5a1edd57710962adc7314349887a15d423083490c1a006c25a84b3182a556c77a86db09a2135c38c87070e4219a4785806b07b6005c2318c75082619bc34086430b460f7c2d282d3060220c483d50b796e22e4c3118af8a0f73e7c4308ddd20f53e7e7cf87b90f6a2ef283dc861141e39643f88bbf16e22e4c6998bc49f3f2efc3e18bc487b7014421e84592b260fac1ed91ab083e190c1b78831107e19c43508109026a503483d884a9e17014400d843d183e01c40a6817d02f2192c32195590ce2218c5068a0b1bb632c4a94953b2b32360c85b8459002e1a24084919927a93bd6230860d182a0d2421e84bb1e16191432784cf1dea529c41794351062504277ac4610692183478593250bda191460a955b003a1c9c7cf846308263bd410f906387620d8277acf0b264a11841a4860d182a556c25a84b30c8a3e7c23188310c9e194400e801b1dea50e27cfc83b2b3d3c2e230860d182a12d41a48575097613a4392872b0e263c2c21e8f9f20c54ffe34085a2a0c7529ca0194352aba26c4a9d4f9f883e20ec42d4f0b887a307c038814d2952190a306c34908c215d44ea860d1e161b6c383900f130e4c92785c60d0aea0d244ea846109ce138c9928713130d18362ba834913aa118421e8f0b0db61c1c390871f201e19142f693252ab65564306846308263e7c418863f28e20f9c149948f2a92283405e8ddf1bb603b4a94833306f60e1c584861b16093e7e21e87070e42193c41f883b264a118c20986450e3e174c8318831282251c49ff86710c7a0f9c14982bf2a92127c05e81ab01da523c6688a0d13f2266c6ef8ddb2a520ccc34d83811f3e2afc1178e4516294ffe33485a31c860054aa4460d88c20d242ba8f0b0db6403c2f686450c1a56c2831c8310a193c2e2ba834913aa118425d84e709c617b4327872b0e26418c785515ba80627fc5008cf3137e1b345da8bb71e462eca831d1ab107e0d82785d4a7079610f4a1a942093ab1c6439284e2869311841a484b5182a556c4ea86db09a2418c60f8649083e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5886b10956929223c743e19416a84b51ccb31860ca833504494c941928495996044808b010e288ab31c0b70e565994a399483016e598c2f6966facd24c92b36cbc317762f3458c8b612cd71ee49065669907e59441668360accf22945a05621ac5228345098cf31bb6228c8da96211e425982b32d4732331597604f8b28a4ff4a14b2e965b24fd598ea398aceacc3113ca4e564d93fe27e46ed8c9117ee46d2a39c0b70e3e1c8438c86db2c9a17b43229651106251cab2fce231c8959769428b4b17862f3458c8b33287608bc3dc8bf7070e378ab2dc09f165e2cac57f8ae3045e1ee41c99659889e378c5fb5473aa42000ca398b36acaf1ee437b565588923a12b29d4111f3e55a45058cb11cc5594641f8362ac9f37841c04a1b96562bfc50d8b1cac9b02dc38f8c50ac972ec45cb861f15f949fe93f8b1aac932ecc5888b5914d62caa7f2cfe51985591e88f8b56ac8b2dc4b21cbad0c362e4ab20c61b171d58fe31a8aecac7b2c7c591862315c558165a68b510c462b9ab01cb3f29c72ce47bec61316751bee7be8b6529c62dda090c36506be0edc07340b78df61b6c090864f18a2148438487230e3602dca958bcb17821ee458b8b490c92307c006842d110a5854117844f06762fdcb008a0d2b0e377c6ed83810dee03b42fe8611172902de324864f016e536ea6d9564816f192432a8c1f0c9e15d4006842d110a2f44a93835f07060ebc07380b70c221a24345863b002631743389610abc73954583558d91463e4a090c6fb02421c24ac68c50ab37278c31989daab1b19146aec7092b3504862ba86fb0db6048438d871d18a217b43228d5d169256345e055b39b5e2f1aac6cb17179e000ca938b5f293f330c948c9ff2177377c72a4f33a522330a6aec6451aba549cb024d5d9aba000caed8b4b13d232c4b194d5d86ca0d8c1f58383107227a4658884b1f2d04862ba86fb069204847998c510ca24c94322946b10fa1cd45e08bcb0f722f3c5a48e7716be0c8c6ae83eb1ae93cce5e08bcb0f722f3c5a486db0e4654ac73b8b5f26aa113c5fb8a0d293e42ea73bccc319563942090c6fb0db60d240908c510e6a19442f693250c8a21f4a358e77064635741f595a70e6a0c8c42589ff13f2377c6758c91126a20e46228383093a56c479986712c113cce79986112b6604e47474f3381da047c139822525753576b01849707720744799808f1aba142c3084e779cee576c4f489e719623244b19956b96962f0c5e68b611d871ee47284e7786ca490416194a319d639dc4ff8a0d0ea637546f8c7b12bc504862ba86db0a4213743918ec3024237c4ab593552b1a18440be80b706be04740734df1aa4637c4338867f00062c045a18b4716361ee4aecc3a119f937c630880ed250a3d347a789e913ce32c46488bff2bb258f45808df1168558f67178fcf165556362ba95268243148c290857510fe5634ab581210c2205f405b866f01ce0464357558d9ea620e44f48cb12c66548a090c5230a4215d4ab586112a820d8c33783c902421aba761d4c92b3a58ac96390c326aa5634761563b875e53d2963d2c72c7158aeb158b38ac7320e41d380a2ac6f185c5a8559dab3a5592b1accb12ac539561178e54ac67212cabe8b1b1b062cd2afad57d2bea2c6ab18ce632af558be4ff8f5319b9398e42588471cc61d845a38cc316b9028e0518b08ac5b41dc812885eac57185c59d5629aa763774ad04c8f8006323c7a7562781e63e1ab12cb49178e2c5c5e087c32c47373ca33cddd17ed3a867508b4316225774227839528cd3a86ae5934328ae18a475055cb968a572c5895621968a2f245d58b5b16260e9457b561f902e127283dd07b211a18945b2561d96fe586e3148ba8aa5f004ca9754a990c652a43e1960a9cef3e7c4f789e71cb23244ad08861089e2d1459b8e77167d58663b087eea4774d5491d561787060d9ab03cf0f2c0e2d12b0acb49089e551ab09c1cd288158467cf8cfca187430c5a8560f968e027c597560d968a027c5964c8f991e46d2b05cb4308862d62b04d5e510bd536e00194daac0f371c5a355cd8fae46ec00a925d25ce41ccae589e0aa97004caa589daaad357347289569167d581600195b0ac07287c137849aac030a44affc31905a5572e19d83952b950a6e14d81ee835f15340d75025a04a2d72afed25b20ee4b9aafdc0032b6254aaabfd57f167d57e65d48d3116d10f1602783c504e557de8c48ae0856f1fc415b87eca9eb53d4761d5551d850f561ea83d105c20a2aafac403166957ce6408a24a62b4c545f64e77968639dc5a355f189e2368aaf7cb3b16a210fc6324ed796ee3b5c5bd55ed96922c5c5e08bcb223e2d7aaf5c49709360ee40b655e99bbe24e2ae1c43f16b91beea1586faa56703d489a4f15816e00fa783c43f169d29be1e48a6e9837306c5d546fba3321bea539cb7d14e62e1a62ec75105ee1d6237ecbf716811bee37e8c5d0df63c1c9598f15011a561a78acc5d0dfa1bec78392b32b863c3478a868eab87317437e86fb2b864acaaf2d5dd0f723c3c5a355dd9e1e2d0aaedcbdb1071570e783868914462b3c992863b05221d62511c01324d2497400a8a22a7e30a44044823703dd0216009926924ba00544cb8085003d4ace62e86fd0df63c1ca67887d0e5a49b426c8521069212ec32885ed264a4accaed94cf2862) (ReplayFast.packedGroup 6 0x2f44b8f826127be529c6a193e1108e27e464886291f1a217a130c01d0db613441f182a504c21c2cafd83672c0e0e0c5068a0b19d632c441c8bcf178e39145e542618cd2545439a96c904c2282c6588e6329994dbe2ba8d231e3e19bc0bf817902fa01acb929723003a18f4338834909764dbc345950309d21c3c394821d234a5be4ae496172871540e78f936f0d1253a4b9297232e3e15d4691866f02fe05e40be806b003a18f433883490db6134438e87052a060a94b7996f4aa0719c41f282eb05ee208444084950706540caa1cbc7178250a458b55038ce2531467e87c327df2db43168b7ea6df348c5e88f1f9a465c9433884bb0cfe3c7c9b793df1a86185c5c88b9315b62e329b7c67f1a463c7caaf85750c9601c4350869f2e465c74b92867106921344ac8936f2c564fbc3859597258e430c18c935509354fbeb1587351f3e33f47998317070612748614f1f8aea192c03886a10d3a1a7cb91971d1a465c941a4831b10421ec478f936f0cfe1a0c338955f10be282c65883db10960facb7d536f8aea192cb9580709e3f5c8cb8e869f0d3a15d43258071063620843ed82f72e4a19fc3508d230ce20d2436d84d105a63c7ca81955f2a8627e46ea4f1f8aea192c03897232e3a0c6c34f869d10420bdc36d82d30e3a13443ed87b12e4a19fc338970708325b6a691d72309ae133c32293ef2e5a191432793250bda5c8c26784d72e4a19c42ba84bb2e525cc46918f1f07064dbc38895a5872a3cda9b7c73304260d9c1f593552952282c65883db2b4a4dbab98c6710976348c78f88332ae2569c1c592d3253e2cb2b97cb31179e2d241fc96c4ae5b4c94b95c63d06924482b94d7232e4f1914a7d5113a22627fab92d7230c763174b8e971f17a25c8c31d8c5d2e3e5c74a7d57238c7a15d41a491a5016d5c8614983e8ae3f1a243458016ae3b1a043418016aa0f541c5ad571b8e561beab8cd707003a087c39884cd2bfd5c5e41796c9141a282c6ed8cb12a765c5ca538846ae2f134437d571597062e4c30c8af8ae2710441d8970aae23007438384d50cd208fc038970f851e0bfcb86c2c907c15c2e1f082eb092d5c265c896fd17015c1e36d84d52bff4cdcaff8070ae0b0c8424d521da43a512c50694a8ae072d14b4e8b40adbb20c437d54efa93a5084a258a0d10be5b74b7294eea43b2f245ba8bc3172e556c3e1921d1a655c06b7e8b652dff18bc57656fd8c2a18645745681a66e0f8289cc85f0f865b720a3d35522720d941af8147075e039aadeccff06a144e689c95bc9dbb5b9c76e5543992252a2a81c87b2a861a0c00b83210cfe19c4b7d849d26aa0e0ca818cfd298a1f0cb4055039692113ca8156f98ce25becb7c8a1eadf721ec340849b0642005ab7cc3831e3e348a130c31d092a098417f56f5adea2d24b7bcbcf1e662d7ab7ad4a9141a33ac1b283eea95352a442f56f38e3a1c14190849b0ffa08fc17f56f1964207f45834ad3978e2ee45e5875f15a55bbe2018dd895a72f1c5dc8bcb15a63c62b76c4132bfd5bae43196dd1b8e4c32affc28f2bfd5ba62248b5eadcf18a43168b68adcb4b4c3e18bc308062d62a77d69d29dd0976147825d05a55b8e1c8839516055b8614783e0adbf164c2d08820adbb319c5ad56dbad7a217c5e38b7317822e54b6cca0d0d72376c69856d7971a2dac30d8ba6adab2dbc5c8861b17555a165c8861915ed503ea078f9f206e5a14b2a56d389e21ec46e856d18c36276ab3fc17b017931064f089cb132e268c4c183ef03fa3102a21c3ef13d233dca01967f28865b3ea1a86d0ad9b5274a10969d2d755b2e2ea8f84ad933e7c42f56c797fe4892b62cbc7179e5a745dc56c3972218845b7569ba9d25a6ab60c2932d6a0f8411283eb082659c6b388bdb107227bc4f38c3519223e7c43096af28c65afe2248b5aad7b3d4c67e5671978e2f2cb388bceab8b1c3c38895c4aa871a24aa156bb978e2ed45968b1303fa30fab5cc387008a03cc6524d559aaa1b42b5bcdc70f6a3b3ab5ac29303dd5ace2d8911c9c2b3e7c70a5413977e5abca094c4b8ec2312c774425d84ba0bfaa1ad43516315ac69a88b5cad5f11245ac56ad96da363c5a656ab839a53d2b54c4031dd15a9e14f83e8a8b702dc1a4945b0aea17b49928ebda3563af4aac549d96ae1124a4e56a5882250f2b51cb570ece2d6ab50c7b10ea1516e05b83490aea2b3c62891ab0e121c7c38d83e302aa516ab4fd4c116f95a767908be91b393c2e7858bc6acff2ee45878b57286659fab4dc01529563cc41768820ad332f1c5ad921116255a5e9108912ad2b2e3c5848b51251e2e42b49cb5f089250dab48d4ab046e288ab47cb7f2d1b185c5c7568b96fa5a2630b8b8cad0f376c6075685941a282c6ed8cb12af636bc7748bbeacab2d6c5b78bbd172213c4b2a54aba9560052b41cc351b9d5a065b68621171d59fe1d38cfca3d3104487a91e8acfb46bc045967b8ea231743f25679979e59de5c396758c5a2dd2b39cb71179618845c956719dd227fc6ed8ceb181e2f049878b58a8b71b6c39184db235655641f083e30fc20a5c14989e11306277c4d1945b003d02dea39942b016d1186230949ca84b184c5c740b7a8e602dcb389424a717000cb06960f16822c0458d8b350f6a4e2ab38c7130c19509605b94250aea2752b31ca0d1bb646d2784c0911e11)) (q (ReplayFast.packedGroup 6 0x4cdcb838323002e168c3538c418d52126a4ccc7352cf23e7c3348815140227e472c8c912dd621849868999002e0a3c18b82ff04ba08941f596709333408443081930af6168c2d287f10fda19f465e876113322a4446248159096211cacc93e9080652b2409c7190db6275413085750e3654b4270801b0966190c0b9815300e25074620841f1ac6204c3fe94fb1029507636d9559235a039c08e95a8988327542ba871b2a5a0984270864302e619bc038943f02a612cc00e871d0db60d2462085f1047e427c5fd87b110025074a9d8ddd2bd55076a43884b07d60b4ca0e8b591b062caaa43c9ff13f233ac64883ef2dd22182a0ed485094209fc147941d0af6005aa42c9b1186a32c44f783ef1662360c5af541da83a2c5c6e78bc6a83b3d3c4f48cb1117a4fa435c94630aba1bc43a3853b12d6257ca09862d09ed504e1178b06a7d32cb46c18b5a97f7190c0a993e9281e2fec00b509f90f60c9c99b849b092e07341e34c4193aa1c6ca96857504c21384321817300e250fc38e86db0692557c62094130f62507484f8bc10c2e2dfa84fd09f186a27bc1f7958f170950765ca948516ed427ea0c8d33213e2dcaa0cd4bd178d504e4ea857504c2190c0b9866f00e2054c259834927d2503c00b828f05fe0b4c11283eb109627fc6ed8ceb07de56cc5e0540f8b864ffa9f4c81706364fa2620c5750cde01c443d8327266e5aac24d4bd984260d8a4eacbd904c23104418864513aa193c32884bb281e02dc00d84b5099e190c0ab808f2cf65062a07cbd9188220c432289d50c9e0d2425d948728065574505941d2d9131065ec864513aa193c99285ed0ca209842ba83490db61c8438f84d700a2174c05b91710cd244840aa863f02a620c42869411017631042d180892bfe0a3ca5581d307c2089409783eb2826503c4258f9f282a27fcb439654988319a428685a3002a2b1cb68937493ab2f6413085750e3220c44ea801b0e4a1c9c028906b0c8a193c99285ed0ca20d2425d8643188253bc93b8157011e02340ca94e90fce04bca409620a9df0f2cac18ebd293a5a54a10944b29de27fc3398ab71755560e43b8327266e126c24b83bd02d931065ec87190e4a41ac13086430aea20c439389d50c8a193c99285ed06922f9c6048c5d287e1ec43ea880105860b0400b8195284e0d9462051fb96225abc8b54c41a8da58cc655956897b31914327932504c215d41a484bb188247ec56b872d0e5e148c26780b7290e19a4a01912117b2055431f81530c2259942d190d1052608dcaf351fb98821914327932504c20d2436d84dd09ae02dca2d91712d8244840aa944328d545c6a2a943e9883191432793250bda19441308575069212ec620917115ae47ec25a84cf0c8655b4a1f873302a6560cb0b82132ab1585eb4995db13d2279c6588c912bd6211cafd876729e65ab2afdcb6f0c662eaaaf5cb611786363c5e455c98ece2d5aac1c325266e57ac1f088130ffa53ee14793e8a3f73104130857522e2193c9928349097602dca2d91fb079646940aa863f288650fc14983e107d64cdcb66517198821914327932504c215d41a486db0e3a135c05b91710c8605540a99443052607bc9ef824111020244b4d5443808600fc30851718c7e4692620c64529f645c432795830c8a4c942ba8349097602dca2d91fb290e500c890815518820a4c1f083eb2d8a510c1f793eb13d233dca2496cea90f4c9414b9486a2e31914a7d8645264a15d41a480b7266e0f8c1f08155052645c2a81d337052e3a9c10f93dea90f4c943ac94558c7e44829efc327266e0b4a691c7190e4a13a2153c2c30eb109861308831054d1c4e99b83e4854f0a9c130863d0aea0d246918c1f0c92193c78493df09d21cac38995872242357ca1cd38b107600326afc86d1abd4f7e69186490c9e098490ec71f0df5348e15382610ce215d469193df1e12487427384e90e561c4cac39716a43b0984417921ca84f126c4208494a43b4f7c992921d099e348c153867109763c34a1c9426a43b18f41a4921ca87318ec5f38757052e02da9efcd23054e098431d86710aea12ec8cc86452e3a13a462e871328065b24aae8a0a9a470a9c130863b0ce215d438387210e3e348c786875127be5c5c27053df8c7a0d2426b9325243b448405b4d2384c21c7c3908707054e18ec33885750692191432586810d061a7c35084e100e259ec00b801d0cd25b245068a0b1bb632c469196310632126c11f82c305fd348e3909710854f098441882610e3215d439284e90c8a193c99285ed13aa0074393870d0c7a19c41a484bb1e12348c8d282a72cd2487410f8003064e0b4ca3683eb2e05348e13087190aea1c942748645264a17b4393805113aa30240d7829705821a3c0d2819b025e5944a2a4c43966e2c145b68e5516992b4e5d88b3f1e662d52130d72504c25c8c62186491a4612eca1c867127be2b4c3388629174e2eb456d8baaa873134478fcedd2b013a865b8862d1705310eb9283490c7a098460f97231e3e5c7c6218d230aea3a84274870f0e523584a43867129522834675936fadc620e2750c2612e46192469184d12b021c14130871d2e461344b9283490c7a307c78f971f1886192469186711d41310e20f8c429e3f09843248d2317a1098669197252e4618f43388575069212ec78f866f00d605f40bc817f26de) (q (ReplayFast.packedGroup 6 0x4f661669324a79f1914130c2610e364f3cac04d41870e0ccc1178dcf268626c44db86750cee32c449989af108e0de43b6876f1a814f3e130871b1db94f362a48016a4f701bc93d52c7961a373c5d551e98dce3d3c52d89e913de32c461a953b1096211c1f582bd07c210f4ada4d2387de279c6758c911a45427e321856b235635761f183e705ea0a8a6a1d03900e1348ea7f886125a62fec50c935117852fee9a88bc895af2f0c58c8bcf16c24f3c59949d597822c5c5e38b5f16623fc450c43db859a10ea130c261106a1c7405b8647266e192c03886e7041e086452d909f07ce10f422c81550c7e27541ed84b893ab272c4d189e11306149e1ca93cc84c302dc38e871b0c8e192c130807087b7141c0a343c3859a0f92130c6e703e2083c10c8a5b059a0f9c1f081550c7e067c4ee843d04c22f0c5e48bcf295a0fba130c43d00a20984a89958507de212c9f489e719225b944304261887a0f0c2319485011212e4275860f026655e413092d3069256dcb728c3e86932f046de8bc684c352144309487141a4fa46758dbd10722f0205bc067105e02da0a3c01702a6190a05bc0b70c9e19246358066816f019c13085750692051c1ed80b7003612d4321817302ae01c40ca88330a4e3024ae282c3057e5c9ca6184e924da1c5c35795a310fe58ec24a45278aea12d4321817324ee006c0ab8833032a5c9c25d94c309d249b4293870f0e2e1abc6a1887f2b3a5104a7a43db86920f6c992945507b6019c2ba8147106619141a493250bda3af425d89d5287e529c6a1946b0e2e4fdc7a795b913d235fc9f049d587b6019c41986450e1e51aa409cff11a790f6e0a3857500ce098425d843509d21c3c419926d2abe192c038943f1a86204ca53884713fe33cc9ec8f1904bb185c5be4147828e19146ae8066828f019c382870b0e121b6c13085752a5a138400d864302e6097441995972b22051c963425d80e2006ca1f88332abe56441ed91e904ba3d3a1edd0c32c7209764f48cb1298a3914b39406787b609746af826113aa15d403384e909ce1cac69184350c86192432a801b15ae055c047967b28712b5e13089d50aea019c274825d10620f6c3248d5f086a190c32a8c1f0a4e107c0a9885b03a602ec420813527a909764ea8067086a15d413083db0c92195456b825d2ada2f4212ec9d500ce10d42ba84e704c20f6c3218c1f29862b5c1a4841f287e054c5fd872f0cd2168c00b831704b92fee4ea8067086a15d4273826107b6190c0a98c1f083e530c56b834917f6216a888ca9915b22f0458b84691771374e5e08b171772374c5984bfb8ffa53ec1f043dba22227542ba806709d22fec3958d2309ce006ca61843504c249b4321864b02ae023c0ca967b0d5e21e4b148f9f2c9a0f6a888c9d50aea019c2748bfb0e56348c27394c3086a2b5c1308349097649b4321864b02a601c4a1f86690b46005c147911110f25c4cb8c51118cd2529ca01955d1f3e44444d889d10de6089417f830127da1fbc5db50f384264f9a5fdc57513aa019c273826124da192c21a8643003613a429394c315ae12ec5fd927702ae55b404781950d5e43cc769967aa1e743cc397887f1ab653d2879c72910f64b1caa84bfb97f620d285bcb5f08062cc25fdc57513aa019c21a84e704c249b43258071287e500c321815309d2530c56b8349097618445fd94cf0e5e19a4aae85a313d2005c41c831704ba106499b8bda97f7190c87983cb003a4b24394823f2d2652745fd87fd272e046475e9421291a3d3a033d4ef0c922754033947309a25b7485b4e239c46518aa77c57504c227540339473096a134485b8d2310621c8400d864302e6055c337808f032a59eca778879260953beb148e631f3e27fc4fc8ddb1922541c72891b4a9d320ec98254d3968a2d0c6c78b34a95b1f0c64a4cb399664c3aa2dcb09171e2e44a0ec22f28c54b1e963955ea16f019ca3984b504c212cc85b539b969239dc5af50b78c8642dc41a52c7ac564b1c86150b782e649dc3084813a8322e42033c8130db6275413085750692019c390871f201e54b400d84b30c8605cc0a98071287e4f4c85b841f1076358a8e5cb7b161a534c5d550b782e6006c074866900e20144337883101764e6c99b95ff002e168c2d286a9025e509c85b8301239650747cf87f0a83b27446588e4516de2e4430a8b80a7a746ac090539b8cd2007411f801b01d24e6c2d1970f002d4e6e02886a9025e26648e5cb872dfa2e5a4ccc8150ba727fc4fc8ddb1922541c291cf9f113d019e40986db13aa09842ba834900ce307c32a8649083e358c44295ff0ba6148429191710cd24e6c2688e4327a61c8c26886db2886472cb5a45d3aa5a13842e9943f096619a432185a302a6005a033c5750692019c038814d2349019e409826106922664290852322e219a4033939ba8aa168a033c34910262664268917128b61c8c03589d50db609842ba8e432736557c03395ff27a74f4c0a99721010d4f4e46480152a61019e033962f10294e6e39184d1288651741498f9f07c20fac99b9487109526664ea857500d619bc4098261069254b42708735287e006c2598669224250740a994ad13325644aaf93d321864e6c40a4999869209844ea857500d619bca9684e110261cd4a1f86692242054ca56801b0966507434985f1133152b6259806b0aea) (ReplayFast.packedGroup 6 0x4da420c82c52ab20ecc1f083e702a6118c04885cf0c7a21fc96c8c4487873e7c430402d900e0984691802d0e460f0c4ea934f88262ff274fc38b19f900b6403826113aa201c39a8d2304c21d740168bc117962f3c5e38b7316620ccc9a786451c8a3a7c5d7534f97822f1c5e58bcf15b2295413886b90f66391470b914913fe28044fc85d70bb2376c72c8c911b5e47944308457186500b613088070eba00b43228f9f269e2dd45998bcd17620e2cb59534f9f3e191442389ff13f2376c6758c911072218462295fb269e0dac6d7402d900e1cd469182712cea09841658d23100e1d7439a8271082601ac0378f9f0cde211c4ff89f919d6324441c886127060e0c21e802c9a8328345058ddb196255eca838bf328d1348e4038d231a822f2c5e78bc7216e3ba26a0cbdb1a8220e464995ea9a832054691c9ff13f233ac6488f9f10c2576cb7449d58af21eaa405c2c505a20f82403c2610db21d743c2871d0f361e643d388071016275499b954102f24a6c24f8383185620e452a8a9915b22f045e78bc7162e2cc46a08bae985727a44f78cb1186a211ca9d49d5aa8230ac21e8ad71a462752615c14d185554be6ef916ea7c3188c551509f96ea13c45cb4261816e098484f86e70ab211e49e39171983e261c8b853c78e3a1ff452d8752a13f098405b86e72a2a4f1c13080b70dce156484f873514b6192460f82cd041e358c8ec888527c227829e3c261016e1b9c9e39515842a307a9e3c261016e1b9c84f8735278e1b9c2ac8a5b1f3e086c1668d6323b2192444293e113be268ca2c8982a7c3296c10d82cd23b22fc4134845b08b2005a84fc261016e1b9c2ac8d610e3a427c5e08bc7162e2d7c59890c1279308bc6e78333186e45b29e3c20f183d33466488cd1282e28649e4509f84c2465c38d8a1f8c9e3b722acc219183d09a610d82cd2499098605b82610ab24f1c134909f143d4f1e8d7829f1132151c2a68753041e01c43f2814d29165a9a50fca07143e2782134c55904c202dc13486e70432084484f8a07143e59f4045808701124a6c9928547278e19ba134c55904c209a484fc1af0c7659ea134c26904c220e42ac80b7140e287cb3e854d0dce427c1058f4ea13f272c043808928860e849e78723130509a62ac8261016e279c64886e7140e287c13489e52cfa2f0c5e6829f041e151c3dc807110c210f48b24269816e09842ac86e713ce32444f48cb1140e287cb3e82690a8e153414f820f0ea601c43f2948b22c9287e0aa8c4b0c86261ca4585470a9a01c49f0801284d302dc50389cb01160224b3e89a3003e1f942a387b90ea6218414b8a5b087a01c494d826902fe05e46c18a1f13d9281e2a784b90ea2167cb3d4899a35e0a7c0f7854d0ea60bec3f24641907201bc1c191ac8ab319041308f9f079602dc3738217213e19c4b648a0d1416283c6ed8cb1117a3964a8a8bc1162e2f2c5e78bc7069242cc3b086b92d6e1d043a187ed140e15f42ac84a91131545605b86e70422086431e9325253635746ea94cca13f190405b86e704c2085c39a8211043254540aa909eaa2b427c31f932525362f44a21951389fa12e2a7dcbcf1c8a2f1a657c21526491906320872304c253ec657929b2a2953ee3208723195e52b2a77cbc91c0a2f32657c641016e08543734c4b82aa44841f18643264a4a6c0bf856b0cdd19061308c4b07873e7c1e186409897537413094ef0436076452d8f9f07960f841f58caf15b22f0458b8bcb179e2f1c77487610d7227fc4fc8ea31896376c6488309060a0a241a496c910c2242c8784caf87d651747a78caf13d153be52d8f9f059a53bc32083e0a9df0f0c1f04bf197e2022aa6ec0b70dcd4b6e2098ee12d69190621e9546878710f47a8886084c30984a438e6107861904a6e88c88c830f0c130871b0e3a02dc32086e704224b6ca6ec68b10694b6ea438e61002e552a53fc3af27411906a438e6114fe30243a987590f62190496d81a707d14b6e338801500262aacaec898287870984a438e610e3a02dc1e188c902a6537437382190422190c96d93250a8e153c8d2866f13c24f860d193e0a9bb3984a4388c90dce054c52d87590a8e296ca6e807102fe0f9aa6ec2cd07cd232600988c887871c6c05b83c30dce0864a56d325290b4a6c76e53e182fa02f21e1c261290e398438d871d016e52b41e153cf802a005ca9743c38dce52141e193ce9e3f1ec41fa43c394b61d4c3ac87b1192a10f42a38a5b1e3e054c1e193e122ca19ba78fca5b002a3c7aa56c71b0e3a02dc53f93a99cc230243a9850b0c2206749d454878fae45d294dc6472a6d3c7e94d821a9cc315343ea87508787054c1e192da84c30984338871b1e3e521c730548d88b25c12a43d4851ddd39865e08b73178e2e543e18e611a6552163228bdca79f028c41c94dd07422c828f4c85f0f86531278fc2610ce21c6c38e80b70cfe47a4a2a871b04c219fc78f51e9a3d2550a130d3cf0e360984a355473adb236eaa1cc2192ab109869e7871b04c202dca1c945597c23112a1cc71b0be24f3c38e943915322b645e08b1716e62f1c5988baf0d720e1c199822f1b9e4d0c4d889b70cea19dc4a78933244a0de40588455117e235431a80f8a8731c6c9e7871d287251065b68633175150e67a789ef186a3cdc6e795faa7ef448499253ed9176245418953e187ca)))) (q (q (ReplayFast.packedGroup 6 0x323e64793c69ae70b343c682112266151c1504d658ca644ca619cb391ca22d3a36cc64f29b5062e4c88f9f04c200b4a9b86d917822f2c5a49615178e113c12287230d722fdc5b98a0d1416283c6ef8ddb126e39641a486f31d72429427684ef03165614abc418b84662d2456c8a9914aa2cc40c58b5f1aca21cc5d785b10fe20adc1878915122e22ec4448c13027a0fdca92418b867654146d2818b015e30ca36cc99104c200b4a9b8d730db21c8c10b95790f421e8c21793251ac6567c4398edcaaf3085c37353c79ac6192444246d99ae62644130802d2a6e4f1c3d086d9085e565c7cf957b2af220e2acbc3832b2e3ce2acfcf9f29a62834675883929460e0cacb559d84321b9aac8cbf7168d35ce016899104c235cc3918a1ea9a72fdca694a1f8c92287a6b9cf9f1e9e35ccabd4261805a0984ac2c6550f4153ee4df8a0e932300b4a9b879713224f1e2ac86e6932300b4324879704c21c74a9b89910f2e1b9c9e38d63191f0b3460f4991991e26429d0c67f0c214de62a78a071507190c0b9914284d70fcc9bc402d84d62f045418bcb0f7200b45a48bcf2a6e2fdc5058cb12742561410b94fb0dce1d748f58b5f22070eb488154fb96922f043dc8bf7141632c4a7d5585aac62f3a9d0c26b17822a0c5e587b9005a2d245fb8a0d1bbe113c5e79615162e027caf6822f16623d1c1c1839315f654dc9d05103842e440c3734ffb9ff62e4aa5ecbd117c22a3a657d4bd172130ae10c929a84d709ac0168a832a6e32bc28987232b0a30acac888391e7254dc41c83832dc64e869d095998db21e3c60b53a18dce4e8410c82110a9a0a82acbc0dd06cd4e86373967b0432151c9d05591ab0a279c648959117863f3c5e6559193ce32446b995e510ba1ec44f48cb10a3a0cec4f38bff13d224dc6758a070dce1d4c3a895470432084413f8f950a8e0fac1eb808900e204e406b80bd06c203b41c18f869f371aec3784c2b96862d1c5808f9b0f72331c41c882913de279c61a8c9117fe30aaac2cf9f2c5255ecabc88392b0a282c6588847072a2c543b08b12ab0b3e7c5fb55838c522652ac0d1e50b12274c6ed8dbcaaf72d0c5809459168932be135802d150654dc39a8217195e3ffc9929677042e1b9c8fa88390706440a8fac75d17d53bae59b862d167132be7758caf1f3e47d45e18bc916ea2f34ad08e89141a376c28c8dbca3eb32bc7cf957910720e0c5fb8a0b196221241f5835e995f2cdc316863916722f84572426b805a2a0c13585130e4632ba6f9c6172ac932beb0792851e9a3d3c4f789e7186a32445ff8c2b013e41045fb4c2b94da2ab45a18b010f72331c11791f122ee217c35d837d0dee18142c48df284d72a0c615802d04d64a14aae844f13ce324443090411fe627a46588ceb07f248fc64ac75d2a8d09ae0169285166e188459d8a83005a1cd4615953704d62ce46578fff264909ae0168b1b071620e45a589e9196230ac28e8a83071620e44f48cff0e6a00b4a9b8a0723ea1b9c0f8820b04d60d546f68981017e2b9407e8132985700b45418c2b0e463254aae95799f3e35caaaec839218a18cc3168ca50c8a55461c58b26a18b0e2c58f4ca587162c8264acf9f14da2ab45a58b37168e2d1458d86210ec20e2c41c911d19fa32542d885a908ae11544494c2ba18a548a601c63115c52a0e61587850e361c74016953715061b9c0f8821904220a842a3854f00e2300c58b8b73169227840a580d7017a03b45e08835067608bc07e8afb008a0e4c6524c03aa6e2a0c61587850dce086438d94ac938727b49d089c2950700b461587850e3a54dc6018bcf1692113c54188612a9758d45055547927228341e788612a8709fc7364c03805a30ac3c2871d2a6e300aa9ec3f9066a0f3aa98c6211645450635e91409c6308b47184c039e9e279c648953118062d0aa98ca8317ed300e9428f4d1e9e27a467f95f313ce2ffc4f78c3514da2ab45808b1b045e300c1be84552a622a0e3d88a82aa6333f437990b30dee43c435d888b014e30be61783549fdb2e5430a8fec985700b438e9629005a1c6c38e8c2aaa0f155c03852d992d24252615d625185620e41ca92d89f370e545804c2b93d227bc4f38ceb196230d464891b52a6254f45de833b089e30ac7cd88489857279c648833b2a620e545ff89e9126e32c4227909707fa541c615553d9b9e572aa9bc6d700cd54c6588959f1625541e5668a8d14922ef43b6833b22ee2fdc36588aea18b3d3c4f489ef13ce33ac6588c35192246d48628b2d165651a66e78afea18b51a48628bbca8d3567cae552d9960a3cdc3168645160d4316227953c93234a145e08bc7162e2cc45a483871b9e08bc227899099271f0c403c3f91ae900b613086d9005a450caa08261005a450c0af8791100e1d746498723218a295454c8ad917822f2c5e78b170f724a6c4238e17175e280433b8e59216a4072862c75d0ca24a6c8625165a2ca0bac19650c59e9e27a465888472999348e2248b6099271d74a568bc117962f3c5b987b92536211c5d78a010b6243122e7c86310be4c343dc96ae805b00b440382610db21b5c2e787231a46324cb7495469a47275420882c5269e476421e845b08b20904b5a954917e2005a649c9d500de4da420c82c507060f8421e887f9072324c1e145cf805a201c13086d90dae1cd44ea8c5b00de) (ReplayFast.packedGroup 6 0x33dc8488d1f0b961ac433896352b3e0e9c1d58b4f25922baaacfc9e7192221843d88cd9157227bc61a963b0b9659345bb867b17da304c0af84912b3e59464f48cb123f959363389620ac6b1ac44f78c352c293dee6588e6892a71ac44f78c352c7627a467b8d1f19821cdc3f4962f12a62ccc5c38f7b148e1ec46c48b6092a71ac44f78c352c7658d44a9563b807600e437a563593ce3244349962910c21ec466c86b113de30d49108bff1b123d4cac6402b8d6227a467b95972122347c4f78c35196207f44d786d1182622bc45984c112ba57647e5802b111d58a635889e7192227bc61a922110ba064c90a86f1007258a2b17caa90742431a4a9c9e7192227bc61a922113d233dc6588ceb0b961ac42898b212de22ae41d08dc51cd21b443ae89530f624d44acfcb4f10f6567a376c02d0e662ecc3768b0ea83339545ab46eda13a279c6488b7d13de279c61a8bff2c5e5304b1c86ed283258d2b1cc7cf23dd50662c694188ddb20a40c9819110c21bb41c056358d262df45448ac9132958be5be94c10ce2172cb1783a707562d5c9648af2ac5f2b245448b7d0d2658bc12e9634a3cf0c1c8f356358ce258845c656318c622bcab17c9ef186a21740c986f30de208b4b14c589132950662c4822f0ded3bd614b929a9b1356844e2c78b2535001e0168733280627140038bb528323bd4b148b132d3220e41c183ab15ee2f846c4913cac5327a467b8df517c22bdc3228637175537d625d8df500cd568e60985b5036a1a6a77acb13177a2ed4a018b812b46192477a5233858248caad1d09d13ce32445c08bc910c610f442f87cf1a4a29345488ad113d233dc65890912b2e06cc5ad8629175621ecad1838307562bdc0e684992b53191c9aa55a395a22a445268d2510c6217c3e78cb119ee4244acb81b316b6568cad441b3a3fa06caa0cc007177a00b45da9403283128268ee8a08ac4b0e9cac65419ac4a279c6489418ac4b42745895419962650641ca86710c8a2eac3398b9113de30d45899615162658864f38bff13de30d411786f506fe585e27580ed0c21585642e8de8a8330e54a0c55a399621474ad15419970227bc61a922113ce2ffc5488ad1283257ce66c958cabb3002411484f70de9565e263877b0d99563611786f506fe18140c8958ca8332e045488ad110ba5064acb4007805a001c5888bb3213a27a46478bc32b97193c5bf95b98c92586a84ec3951071294e2c3919e800f27140038a53213a358458196e32b0b20e49b4c9e71922363a84ecb1920be20e41c18fb11362282c6d7836b1431417e64789e894a70e545294fb199ee32c49094a538f8656122ffc5890bfe12ac27b4007805a2c3c3e189c528061ccc0038a53074e0eac5ab8af3287a2f846c4d3550aee019a529c83913de30d482f40078a262df400383ab15e6294c6e74d73839a4e5a529c9b7186a24cc4f79358800f2df45448ac9148a1f0ca01883919fa27bc4f38c35192236f43e390b3143216240c988bf12be001c89a958c800f2df4003861709ed271601694030fd24da44228d7315a22a445268bb5165a2c4c6e281fd074220e44f48cf719fe1b443278563170213044e282a9183d27161d087811382271445b80cb213a36241aa4a4783fa0e8441c89e919ee1b442608dc50ac627bc61a8cc114a627cc45189e7192233fc7bd87cd148e11347d84a47874222ec4e0878100b24ca419c8a469f6347743c089c1138a22ec45b813f080211ba7bdc1fd074220e44f48cf70da213044f78c351982294c1d0883913de30d485986f10de6279c64889e919fa21842c4819321e23ec481a802a9ae700b49b494031ae62c445958bb31b8a1dac3278b7f1ac22cac58883a1107227a467f8bb303fa59245a18b591072279c64889e919fe33dc5248a8d159a572c3e495b910c611347bd95c5819610041ac55b98f921f2cae286172b71571633b95c4ab972d6441c89e7192233f443081930896572c8cb9416ab9717c4adc86752b8b19245d455b9951a2b34ac64d73a6d235846b955b79b7a16246d7883913d2279c67b8cff19221f8c6cf8a1903260b9487d8bed0196290c81a94698666253a6b9c02d07de27bc61a8daf13ce324450c87c32d7a36f466089e9117a33dc7a99403293a51a46b98449160535ce3f182e50b12431c2278dc503fa35caadad1190e8d4da6016936917862eec58c94f116660e84ac2c22f27654da601693692b09254e41c89e7192227bc61a8cfd0de2218487884a312a61322ad9c8b711662474455831304ae18dc01155a98c2e2e42ad1c5f12b421ec4acb55a190f6172cacfd0392535565e41c89e7192227bc61a8cfd0de221842c481932b1b18a4449558596262cb41d0883913de30d44f48cf7176a500c6e2877d177a29345488ad12d7656dc2058de92af3115c7e2c7cd1f894f1e2e592c8a6d33d3c4f48cf726d22c445958bb3270707f48eb53699e9e27bc61a89e928061f0c647905f9bd22c3a6b9d0f10da21da448589690946446429d8c48991f32c455b499189fa010a36cd38320be2baa130c06f26d1062e5a187c3168900b60169537132209840c5878d0dce1b645e08bcb0f7254545a48b17191e292c2ac8002991f2d245e58b5f278e39442218d731426563459846d9aa6e00b40c5878d0dce5454a9b802d03161e34373899104c2323c2ac8a4b0db1)) (q (ReplayFast.packedGroup 6 0x21849df800328da58bc58d8b3f212226bc33b8fc4a77f27bc61a822d0d6258ec4f48cf71a3e279c5ff8be1264a0aa4ac693bf158a56e631b8aa0ab1b2f84338941b15fa0eacb1053bf99b224dc6588f7b1096563457883ab277d563633b8bed182636dcabfc63715c94efe59f83fd18262fb40c6957ea0e74cdc0c487b11a7e21820c4d337031128264f78c35045a1ac4b1d89e919ee347c65880b7005619145048b6116aa2ac48488f7b0cea19dc5f68c13135e2c745f08a478c6e2b9a504c0b7005619145238449074e27cc4518ceb14124964839800328da4d4458d507397c241ca92cc097013211ca839c9ef186a08b4358963b13d233dc68f944d19623dec6619687167d34fe21e969a948f11244a9c007005621843d892d526490c4e8d58189a64a0a5c92c87568057001c0168733031200ac5888b7f2b722dfc18986472c350c4e5e18b7f06262d64b0d8b7f148e5a3a189d2111f7227a44f38313168500ae0c480070056192469f89529f83004c8394d3f8c9234fa7d3c6b11b8a0e9c90889e919ee33fc1a88fa7190e10042b18fc0a1ef15fc3784d3f8ca643dc69f964ca4b318fc1f34d3fa4223ee44f38b391922218c21e8d3ea1ef589490889e7192257cc4314d3fad364d3487b402b831200b4003873300562df45dd94c1161e191c92c8d3f13ce427269fcb5710f6172c3238c911a7d49661d38fb910722d044f489e7062732c46488863087a3754b4d402b831200b4003873300562c1c58c9259160e0c4c58180a3148f18c433f958c86272a945328a2108ce5b8c41c8cfd13d2279c3e687cf196232448a381b310c500ae52396ab06260624003802b170e2d3c1ca93bead3327a44f38cf719623dec64890911b6e55e66928f7910c54efe67e87b1277e29e451a8cfd0f9a20e44f48cb11ef633dc84889e71922218cb1b8b39087a1bb459089af2af100ae1ca818919fa1ec4003802b277f01b49df54cb81720d92015c02d0e66144c0c48a470626568c41c8cfd0f9a185c00394cb13ce3244431843d0d6227bc61a963b13d233dc68f8cb11ef642440158629164e1bb459f96379b6e3de2ad1c62916a90c4e52386b1031200b400387330a261fa490889e913de279c4f88cf7196230d4648899f1a3e58ec11696ab06262e1c5bd91471ef63494431844d17da22ec4ba95a28627119c4409211074e1fa467e83130f6201bc3c485470b8e50b6a16882105d61d5a523c395148d350e193929a9a7f217c3d8864b0922350a376d3552d322fe2189c4670d6227bc61a963b13d233dc68f89e719221cdc43186ed21220c4a523c02d107227bc66080070e660624b398a472c6e2d3c69f8d88ac6f20e467e87b11b122d84b1b89e71922218c21e8d250d6227bc61a963b0c8e144c2f8802b1e3a2c74b59d1ab2d370f8cb4cc3e1029a58d2523c83913ce324483b89ef186a08b4358963b13d233dc68f8647148e2e1c59c8f7b212233f469288630f6210f42268bed1826057c248807107ea448414b8155181227d2523c4670d6220e44f78c352c7627a467b8d1f0c8e1cdc3f48a4721220c4c5044a479072191c3f486ed88ce27bc61a822d0d6258ec4f48cf71a3e279c64887371a4a218c0d98313ad26291c59941b399623dec0d94189800e1bb40c486492c3a19241898953a4b22c1a189c3951072192418989532c9b35845a74953ac9a10f42218953167159365bd867316ee1ac4b2643138c925a6c18956258c525892af9c6292be50c4e3248629062658966b08b54862718a4af989e71922336418955f3887a110c59f8953a69a307a189c9ef186a08b4358963b13ce2ffcb1241898dda00b4003873303122c445bf8bc3213a586c4a98b59074e0c4a4a9c9e7192227a4658887b1b121ec440087d50fae218492e843d038a375424d431393ce2ffc64889e9196233dc3498b7f14922a3456687370fd2119c8fe91472d1e17c4b57886119b2254c03c8ef10cfa20a4189899292a7279c5ff8c9113d233dc44987d122ee27244148313ab2e304a0c4c6ed005a001c3998313160e2c6492c8b070ce2172c0c4863115c24b24b7141898d262a945328a210fd220e44f38c9103122c0c6c487b1114f58a443041899072279c64889ef186a48844f988a313d23dec65891fd228e58a445b8c1319b224745f68311031211ca189d09d12a61bb40168733072a1fa4b4c94cd2d5627a467b909113de30d411686b12c76330428995f316f619d433b88bb114e245418986370046504c12a55f393de30d411686b12c76279c5ff8c910c5257cab4cd4cd2d325aae55c969b8c522b12b4cc9e919ee42447bd89ef186a08b4358963b1a3e279c5ff8c9119625a1c5bd95f3ac5257cab43c6750cee2fb4b3cd1fd1825254e4a9909cab1b172c43d8d8925921abc3ea87d7038a2a8a4a9c02d0e661bb43588671000e27bc6608c3512a6191cb3c958d2d322d84b4983a72d0d5a666c487b11bd108b611687cf24295a4e21e955b23560f8475383e3052e08743f08364ad0f1ac43389621299128264f988a313d233dc504559f8c622bf2ac6d58d2b3d59e62e59673074e0eac55892c9154159ce04c80952ce308bc12a558d93ce32444f78c3524421a4cb148cd9072a1ac44f78c352c76279c5ff958cacab1e2c81c5635852e01c277acef507c1567e4f48f7b13ce32444f78c352442) (q (ReplayFast.packedGroup 6 0x32c46e98339135e453269fc647266e34fc431509d90f6172c33f95a11ea642726c4c02d000e361e58b8d87177120065c28bcf016e2ee43588b170ce236245d7800327f2297433a867716920c1c7a988011f4e312c4f08fd1a35e3a9c2a3933690032cc40fe8ad9153229545af90b721824d444008cf312463f441ac4d898ce22c5c5dc85cb1b0e21ec6c487d5213b1f5c4648fb9838a1aba6c3cb3103fa2f3c189d0b7062520060fe86b126a2248c6ed910912e60d6411684c10672032c98a431396be38040c4c92326a100ae0038bcf005a02dc5dc8bc1162e1ccc0158be10c8a2bec5d7818916920c4ca578b5f10022a3a4a9c7cd09ea1bc2400c64d26aa0c1c2f7932501b60c9c1ff89e08627191433893f9060e17bc99280db28860a5410683f503de1f5c12041898c9a46acb59843d0312218c50988a306263eec5af43138c8a2ebc5f08afb217e0c0454783070bde4c9406d8297296e27820c4c64d0c8a0c4c7dc87b1241a2d7a015c007179e00b45dc8bc10d622c5c3998b85031200ac4a98b4910022ebc6c386131729361e35885130be2361c3e68d252017482c5064d879f8a1ac452e8ad914aa3c3c5068a0b196236dc02f88af12c2376c54c8a552bb23f2c68fc33b12e520060038bc1005a2ee458b8bcf170a1ccc358818900562ebc7e280b712a62d2452e8ad91532295433893f90cea19dc1838f53089e347c2a3864320161d4476995cd0f6220046ba81951b0d402eaa6819f1191347e68f87cf1d0608b27e2d0910efa35ea4a9c4111f765acc5fc83e10a8e254c0a9829d1cc2005a7ddce611f4d3ee633893f9060e3d4c7d396b317f2151c4a94fa788b2116c4644f538faa17042808f00805700ac5a48d890f62519c6f44189970a2f3c58b8b5f03123d4c7998b489ea72c5c5e78b5f05ce1ac428987e900562ebc52e8f532d6601bc2a385c71f4e1ec43ea87d710be23245058153196246727d3c88128593d4e56c8a9914aa10f44318a0d141628446ed8cb1133e08b48fe805f182625e47a887cd24193d465f685b503621a6a015c64700550f4e8ec89e083132f3c05b86710312151c32393f9060e190c09c89531692110c1f98cc31cee27e43d889350eae09fc1e94953a35e05544f04189979e0b9c5c286b115b22a6452a8953175e19d433b8a5d1ea60624b598f5124a13d4e1738a0d1416376c658822d2d0d3d4656c8a9914aa1f3c68fcbed1826057c3374a5d8ef635ecacb495380560622173d09117d2451a0c4d49f169100ae8d5929b052e30248ec83e713c218fc8d74007800e00ac839802b0c9e00b41738b0f12a62ca41d0883913ce3244003802b0c8a000c5a0864d14ba06243d88861087a3f1252ec02d05ce2c3c4a98b29074220e44f48cb11776360c5ab495385ce00b40158645016e2f8473f43ff852a52da183c54f2a250b9e015864f000e00ac83982e7000e00ac322830716222f0c1ff800316562d0c1d0883913d2279c6588c9110c610f44a943ff975202dc5f083ef8c6e2bd2183c02d0fd21ccc003802b0c9a0b9c05b8645060e0fbc58683ff00062c047a88a4790c610f47a943ff97c218dc57043ef805a1fa439980070056193417380b70c8a0fbc7a780030fd2193418384670a2627bc4f38cc1192258bc431843d14ba3d4c93e8b1b28da0e844f78c35045a1ac4b1d89e919ee347c6608cb11ef6424452389af021622dc1ff88b29ea719343764a5d967e1bb699b969a87df02dc1838be12b821ac44f489ef19ee30d468f963b289a279c6488863087a1bb41f795b9148f5a64abf43ef887a1bb47878b3e860f0c1c58c8b0d160618dc5708be107de2bfc4bdcceb26a1158e4d78912860f1ac42f08513148e000c1f78f532d7a27a44f789e713e61f343e78cf71962330461a8c911146347cb17963b060e2d5458e8b6103fa26bc73490fd2b650ffe48e88ab1f750c1e431843d19fe33dc3588737089a2fb4466897b1f722ec45a58b33286a37146438fa70ac60ce4b4d878107d6016418383ff14ba033a7dcccb119ee3dec8489678948f2f847dc9211148e2d527dcc6b113d227bc4f38cf7196230d46488d1f2c763494431843d2d265acc7bd90911f722ac4b1b8b349f733ee4abf8b3e94132f848054953a64a212c14b8eb285cf001c0159073000e00ac3268a09162242744f38bff192227a46588645175219dc33a8bc314922a3456680b712a64efc5a180031b6e2f846b78af500e20eac15488470ef63ef47bc886105ce3d1a9dfc64d03121ec43ea87d710c2497421e81532349254e015864d14122f0c3228ba916222d641d389531686582c1f9918e92a700ac3268a0917862c4484e89e919622d648a389e7192219145d48a49151a2b344a9844b1cd25a1a504c00700562824839c78b26493f16a819324941302dc0168733000e00ac3228a091f8a2c6458690730cee19d45528a65144227a44f789e719623dec61a8c9124422fb445f895f277e2c046db8c131ade0aa403853bf99221ac428981890f62485443086f10bfe0dc44a65073954a29945108b0320e618dc1f78be115c141ce4f489ef13ce32c47bd8c351922451c9109686941302dc0158a09141a33ac7e2c8391f8a3d3a504ca0921393f165f08f38941302dc358802d000e00ac32289ef186a282483996150d6227bc61a963b13d233dc68f8cc11962) (ReplayFast.packedGroup 6 0x4049d48bcf04de49ea78fd2070c2109be05b80070e5200b45dc8b8517821ac4338826f13fe27e46ed8c91042601ac5a48b7317823fb43178afb277e4afc78f8bf684df084c192806b04de2d229d4c101170a001c3948b730ce2189c5d789c52536001c394829716e618549d48b9480571e2c0154641852e47641e989e084df3754661826f16bd040601680070e521904080919da33a2daa080c641000e1ca40808b750c66158e3228bb08203190408080070ac600b4a0180072b42019c6fa875d1af55686394955d2b371914a2a4ec58832575a2b1c7290ac627a464789e919622d1476294b78efa0fec4244ec593ce32444f78c3513d232c45688a91149a2ef45a28f7b24421914a5b86750cee36dc4894563a64a27a46478ec50552279c64889ef186a27a46588ad1152229345de8b2d1ef6488432294b70cea19dc2b14ec580de27a465882132ab2038455b8ec516dd190601680070e52438c0168101000e1ca432094acaa072d34a65c62d169d52de82f8baa8c831904b3b8edd28061a4ca5b955d13d227bca658cf7196230d4a8186cf22fe48fc424834b168a2ce45368aad2b6e2d0aa5bc32500de52dc41c8eeb0db20e0c987844f2b36282ca7f887b26aa4e12acdcfb1298919063209676ab1b0b942c4954d8326224a320c641296e5572a81c7672989532e4f38c9116562cb45908aa92c522862320c2130c8252de4f4948599622adca62410182021e2c003946d8e5252b2080c101264a51b28ddce61237600529bdc01d26f551b60038729020252128ddc7d72b8d2aee43d8d28820300b4003872902022daca79872916d6191455d426f875a21ec694938506ce46ec0734101800e1ca4080864504de569a9dfc54f0972372c796426f84de040432282a9000e1ca49df946713d227bc4f38cb1186a324442588470ef6527c33a867728da38bc1fe8b2b155228945349696a8db28a4a36549f967e38bc593546d963629b455691471685519e41c90c5285b18ccaa853bf8c8a02dc39494548203001c39481011db9456e1098dd507a602248ad53bb963e18b459043d3840e0a54169410184de001c39481012cee0f4c19287292c66212c43d83eb270a1b628ddc1c50d5246eca4453858772073424f410184de19c40038729042604044fc8c911dde3bac36c8bf70f620fd495f93158a9e297a95fd4432483034c9204101800e1ca4137967704260c9403586711baa0404169854f0522398476986431e5a005c3ff81950d5d040610983250ce2375416982950522456ca6586430a9a481c0098eef02021842928cb4319862d628adc981010e022c01e8041198609cc1d6925a84df001c394826f0f1652b2137c02d000e1ca41378b6b22b6467632294f2a2b700b41378007229b1ca48714fbb8a8e46ba1e2c54702fa01c2137c0070e5209bc3229441264a00ac14b806f078a081c1fa95e727be3eea1e2c671264a00ac192829700de4304acd8155189647643218413059a153444085cd26fe442406a82430789451e4d7969684df001c394826f1db9444621e83e8a213312c95f8012a1ff0c4c2a38758a183153c7309487028d16d6605807086274eec038426f800e1ca4137929b0c8e0a5c1928c09062616d27ddc7b1148f08945ed93b28b6b0a5c60485b486274cdc18982708b6b59dc2da8b4f273a2c822dac31307d6212c1e9c9ff19d65572189c2d323b2081c31689da84df191c189826704de46b2015c419064a00aa189d1ab253600ae14b821305a5001e01580070f3e307a003c007148e001c01587e90f161244992802d0e662f045dc8b17179e0c4c0af875d0d622b6454c8a550a262e1494d8baf108e29747e289ff13f2280c6098ddb1922267c4bb822d1a4a16d2189c15f0eba1ac456c8a9914aa4c945c2929b175e19d433b884714ba3f144ff8c131bb608b45f6402b800e00b401583d3162e2ee41898d6116bd0c4e1898bc09ea325dc7a843d38056193c0158d61000e00b43998bc100563eec58b8b5f07a62d2485fd077217742ec50643d3800e00ac016865307a62cc41e58845162e43045dc81fd16be2e145e096e9222208bc199916f1256427667f87fd8bd20d521e9d13310b6307c3fe829707ea30241e94fbb8c9e2ee45c28d610c924fe405b8307175e19dc33a8673162e2b6454c851316be3eec5a486b1045e3954906833b125624bc3e7894f186a22fc2eb8d1312be13da7ddcc1f083e0a5c8ec89e11d4e0fd41f38153149d00ae003802b148d3e9e5e08bc71ba71f0c94f4a47805a2ee45238bce9b0f456c6fb4a4797822c5c5e38dcf1003323c4d84313a51e2f1a015c007005620041898b490c8a000a189cd87005a1ccc003802b162e2ee459881fd10020c4c2f08bcf17821ac456c8a550a26291c5068a0b19e632c46e99091135e39a402f89590992129c7a9c33312e5361e01680070056361a6c4cf41270a2782189c64d179e02dc338864500064fe45a48f5306264cdc7d38ea721390c4e1898b309003001c015802d016e1ccc6c4880100062d247dd8fd117a2427618389e11a7f05546258cbf07d21a2c14e80128b6b2fb42da813f0d352006015802d0e66001c5e088011b122e145e78bb90d622c5c84e8b950baa34fc5068cf32122565c85f4d3f90c634fc2278b48a17f2cc45dc8bc10d622b6454c8a55141a282c67990ff12e6))))) (q (q (q (ReplayFast.packedGroup 6 0xfd45df8bb327532f0c5ac92bf872238a21fac007005a4ea41fa8bb717762d5c5a08ec38f7239da731cbcd16c23b0c5a543f5800e4fdc01694cf07ea37c630b93be9bab05d40bb836087eb001c9fb93a9005a533c396864b0a4218c494d802d000e1cb432386b1299e1cbc6ea88390706398c50592bf07ea37c2290c521086a55b295fcae515ce3b0c57c4e6390720e0c94d8cf7196237d4a2083f51cc64c3c5b043f584260c1c95f8c17003257541fa93f108ed375694d802d000e1cb4323872f13d2279c67b8cb1192237d4a208dd51be33e7ca694dd58766084c18392bf06be305c6ea8df107e951065728ae719862bf29d4c02d000e533c9d4872ea86f053407353a9a75220e41c18647235a50b6109929aa7ef2e0c4528b86a77f2e4c4528b96a75327a44f38c9119624ea4a5388472bd54ea63258647253646ac109829723b24f9a96cc0ad019d019e97e8066a5531e247dd5289843a07ac87f51e9852e0f9a8cec2eb104140360d3900ca2b70ccc35881fd070e373c7d389b0a29b0bd41f150e3866a2532839c2c31831411e19087d7255126e64dc89a4958f005c5634fd3a66e116424d4fa799ee33fc7e9894e9ba700640734d89875a084c1394a319212446229ec62d1571011e88c8d90800f14f402380070e522dcc3278b850c9255d229ec0470a7a001a50fc3ed073a11b229ec729143d09be59f8335164d04065b2867316d102064b085fe808f00b4023808102022ee47d38bce83c3374c5c841b39ba62dba080c081008e001c394802d020219140d994f316d506ce32294410c8a569c6e995fa8203438cb3b93ef23d252145054081810206cc0038047179e2f040168bb90d6204045a493250c9a1944799878b064a2d7c05b8f0f141a282c6ed8cb1277e558c109953f22b506ce003802d020202045e781b3141632c45e08bb90d6228346ed8cf31bea14f4992884b0f160c941f5864083670204080804710be218c3d8843d036605549fb41b3a0e63622040c101005a001c394919d0202001c39481b3010209bc5068a0b196218cc3228bb117521ac40f0949e84df09bc0408047000e1ca478795b089632c6c83b8b1c810306cc137808109622834675942d107114f632893be896309bc0d98101008e001c394885f10c61ec421e8f410c6651ac69f89e30a9e297c992408182020204003426f8c8a04020d9c101008e001c3948b75036609bc3228b1f166e411ca33426f8e522cdc5b686b103c2283478741e199e637d4acd41b3800e1ca45ba8b6d0202011c0408b1f04de27a44f38cb11ef6324487e89af14622ad44578a751a4a217c43187cf08ae22ea080c737008e00b400387290202295454c8ad917822ee45b98bcf170a1ac44b181b316620784505885f10c61ec42588f0f169112c65c28b732aea2e145b9843d0c5e185457d8b951a7e19fcb748d8910124b220f0c4c50d6233dc6588c632b2e43f44d781f7115e22cc4b38fcb0a7a253c19c888f09da12c20d9cbcf170a06cc5a4872916e618bc3138afb175e3c3c5058cb11e6637545af81cd157506ce015872916e6189c94d8bae8203011c01680070e5204049f781b321c64fbcb3b81e10c5a2ce45909047194a20e21a4c1f707a907865188a75156a2cdc58f81e104df431441c41e193d2279c6588f7b192252dc4d7957883671ca487187292cee1ca476e87290c8e55744f489ef13ce32c461a8c912442349443181b30c5a09c45908d83169d06ce58f843d156a29d45188cb121fa06cc3768b4c820300b40038729229a4fbc00387291dba09bc0808047005a001c394864709d252b4358806b0f160c9410981e1141a376c6758eef0db218b433f93bf257e4c3c1e98423169d0786431843d03c23bac83b94ca83c30c940f0426f8d620404023802d000e1ca41a4826f2959481e19483ad10f64d5424b4349adce2d8a137c06f09d20c943c5806b166e09bc5068ddb19d63bbc36c93bf0cfe084c95f930f07a6108c5a6426f864a41dc4318b4d087a07861d6842310f6125a080c007005651b2023c02d000e1ca40808a9915b22f045dc8b73179e1ac40238bc70ece1f0c0f08b8504de2cc49038b492e5e48fc26184bd13fe28044fc8ddb137e32441a4874110c2162496c853aa40f2f1c91d8bc10f861ac45b98ad9153229541e58c8f1362282c1a48daf10c21624172819300fe22ec4889206a4771f8c5f490fca40f1d9c88c93330e86102c4de88af19e636aa4bbcfb114162fda137cbc10f862f3c6478a0b10c24c94037821324765ba20f0cbc1178e1f0c5dc8bcf0ece2b6454c84c50c4e4a8ca1b8f21251216240c989a5112631a41728dae808f04045e78007008e0784137932516922cc43c5956313f224d41fc844f1aea550ca9e426f96622f3c33893250f160c9405b90c10c820fac209833316be537c9a889231c760d4a0f0c047264a001c02387290f16191405b9454810300ac992404782022f3c0168bb917821ac4003872916e609143f48b85098a4ea41378b31008e43f43be912a808f295454c8ad90c4e2d2419a83f9098a1cdc3588fed13fe27e4679808112e6324449a8dab18c617642ea85d703ee222c44a888f115225dc4c98911116607841ea813b0c5e19f402384ef0a3d3fb67178b4884df04045c280070e522dcc3138baf138a0404003872916e62e143138baf2536) (ReplayFast.packedGroup 6 0x1bf4594940717762edc5d987b915122b245228467048a27a44f789e7196239646488251135e217c8c1867723e201fc559890e8dfb021401683ef174e0fd400394cf0c5239fc12e8b7c87df0214003802d299e0fbc37e88a7114a50bc9df48a7975218745c7406781c22f8403393248dfb2eb430e8b9287df00b4003872d299e0fd404283ef0dfa26545999357005a001c39694cf07ea02141f786fd114e265465b8bc2932b22943b88bea914f144c4538a9d15ba2f0c5d88b330d621ee433a867707160ccc9d98839046627a44f788bf186a257c68b85ff129d229e4528b2b071638a237ecbad165e2efc5e686fd26ae2efc3588bcd152a294456a89e913ce33dc6588f7b192237d487e89af10be5b244318d251ef21ec4183843d132a2d1a37eca9514a22b5433a8677071620e44f489ef13ce32c47bd8c35192243f48a343ef8dfa229c69f83ef175134fe452944c914f2eb431b8af88dfb0974a334521914a2eb212ecbe1273250f2042c085005a001c397872d299e0fd42908b8d0c8a0972290cbb3176e1ee4290885f19fa28346ef8ceb2ae21914a5f963116f914862f88bbb17662edc3dc8a891592291434982450a422ca437e8af3074620e44f489ef13ce32c467f8e59186a324412883331c4a229c3228b7c914f1ee4430819307460ccc75c91f11bda224c10191e511e61ddc45b46fd965217c45448ac90d260ee40e6804b026e04d4ab880bf01fe0ccc41c8c3d13ce0fac6488bff10c247c48bb843d112612542bd831d21a114863228b7d0a4228346ef8ceb26b258c2290cbb3176e1ee4430843d0a421bf41d6867f082250b41f18c4b286e0d9a290c861032610f41d685f115122b2434981cd009604d437e80ff23e210441f18893114e15ec8684085805a001c39783f5010a1cb4a678bc3177e1dc469f8da10a422fae595935717d62f0a290c67f17860eb43228b7f0c622bd42908e169a7f34fc6d0c6452d1d34fe5e18bbf0ee234fc41c83831b420e2c5954da18be219c45e18bbf0c8a2dfc3188af5039a012c09a80ff0a4232e45468acd0d2647c44308bf7087a064c5a18893082215ec5fc88a724b9148602581cd026a03fc3d88f9f0c8a07340258137026a034c06e85211e2a0824a4f9277197e49749f8929a9a7f2f0c7138bbe914f0c740e6804b026e125422c94d6810b0fd4003802d299e1cb439780851a7e368441c88a715fa18c482248a7979a1ee435888a69b432f3465bc7b9196e279a69fc645000e02145e687b90d620fd401694cf0e5a1cbc9fb8da1107218c457e88a787162ccc4538a0d141e33cc6ed8e591bea345c68884eb044a34fa6f8c237270d368600393f7010a2f341fa802d299e1cbc4f789e7186a32445ff8d171a2213ac2c48da1166637c456e8a9d0d2617c49d080ed28fa08ccaa64da1979a1ee44534d3f875a073402581370a5603742d285c50fe201c41808d88914f0eb45fb8b4b285a33ea042c64501090a6e0508272810b229435883f5000e00b4a67872d0e5e4fdc4538d3f10723fec318838315f207340258137026a03b407f838b165e0a6c6d0885f134a28345058df501090a6e06e867f01fe03b43d88f9f0a423c5414d82091bbe527c50695e49a7f1ac44f489e719ee32446fa885f2d92218c21e94410f620c1caf289959e8234fcb3248a7800e4fdc45286b107ea00b4a67872d0e5e229c41c8ffb0c620e0c57c81cd0096356c09b80ed01fe0e2c59789951b4226946fa905f141a282c042cddf1bb63ec490a86f1178a0da4275830712e614ac78a829b0bc616fc1048f310109417e4309591087a104424a8323253536866488c6910c20dac90a4995914a4fdc3188af910720e0c02581cd026e3fec1c58b2f01ba19c46ad80ff01da2a545288ad50d621ec47cf87cd0f9e560c0c685211e2a0a6c0ec82091256527c65889371ef62d1ca5b8e8f06760ff46d0894e8a430c1c2a7852127861d6a453c00727ee229454a8ad50d621a4c1fa802d299e1cb439789e913de279c82f8cf7186a32445ff8bc51bea488445387cd10ba47dc5978995032251f61c58d92914f279c64888a6a3ef22943d887cd10ba37c454a8ad50d2617c41838893030206448fb829b072e2be214dc3ad039a012c6ad813701fa3c54104949f168e51f495d8cbf044a0a6aa4fcc550a9a5a428fbc19123ee4ea63188af8a3ef0eb40e6804b1ab604dc78a8f8706fe08245a3822514130a7c0f743f5800e00b4a6783f5293e28245db8bb316ae1ee48fb939d872233f28fbc7b9174e2eec5448ac9148a4c3c4f489ef13ce32c472c8c9123ee218422590432d0d282650493a9177d28269ce8bcd16c21ee45048b331c5a279ca56cc91113d28269ce8b61261e4e745d886b113d233dc6fa8a08a73b22945ae8bad273a4c3c45286b113d233dc31b8df517c22be2a4fc3f5000e00b4a4294cea8cf519cb0e5485ac3a519cb4f546d8c522df2a33d3f7299a22943148bac87eb19141fa539da73a2cba1fac007005a533c1fa867f2d1e5a2ca20cdf127ed0fd6003802d299e0fd4a208bbf17662f0c5958e0f16b151061fa8007005a533ca20945597762d5c9ce8b28a8834fdc0168007299e37c4a6795db0be21ac434989e913de279c6588c35192258eca208bcd15ba1ee468b8d1110c2563442f5441914a212c5ae8403165d0fd6003802d299e)) (q (ReplayFast.packedGroup 6 0x57ce3e18b80abb3377c6ed95d8a85f2d2c5ba8b19285e2d82af5c7250df5579e9ba80150026005c4ed861513e9576e0cc86aeabb334c462155cd969e2d8ca178b06ab970e1c598504fa09e368a680cd010c85571e10a82d2ab831d8c457402d819600b2892c0f5018a449280cd019172956e66e68b1cab6f166c2a955b3977e569e5ae8e551629568e5de8b5b1caa2c4aad0c39116b5566e5c68b93236e2e3c3d98b928a93023c00d854902ae190aacbc2cd2b1b05c40384c6f88da11bc16b818318dd561659486b11655543e658950eab07167c2cd84b9011555ee325914289971aec2654a83a4f6153c541937aaaf308547ff5577aaf62d0c5a387b316893c8e35c8f22aaeb153452f555d96662f8457e55518a9a2a1aaa6d30f2185550e987925a886f30641618436aa7f06640d18134a9e755dc423884b24f21dc41f98b5c9a0b341418754d3875a08241b354cb875a55caa5fcbbf1766527e3b88846a8db51849ab546786461252a20cb4b170e2e5c2ea833b129950de72a8bc0a85f13c4a0cce55186e368aa03cb3928263d1a9e1c7531f2a1b9a9d4cc1f0f3e46429ccc4911cc14e1e4b989ff19854d661f98cb1126e47ac1e7875d00c14d5e19d894ea4ef4eac60f526f802a005c4cb43758dea0dd44a650e396c62d9458f85d521c547dea0c8b0ea1170ee424e4f83aafa212276ac06b264939fe6618b3a94af03f401f47bd96aa330c59f4085986a39643de921505b21fba016c0c514ad001e0168085000e2ee43248ba70c9e51b269fd1f705e534164b7891c97d71ac45f54007810a193c0034beb98c2295c3664007800e341457d8beb1a7d38f632f87929b43229c57a4d05800e0214327864913c327844878aea93c318c43148af0921f18dc3188b7a914f18c45bf4581a4de17442ca87508abf422c5934307852e4762179c653266a216a003c085005a001c396872f0096157c1dc858117822f2c3dc8307178e1d7c1798da114322fdc21e8b49082e1a6660f88530646125a032c75f2d924d0cb5b8a0d044a0c0403242f3800e16045e58307178e2f04016872f0e5a02142af83b90ca6307c64d832305e50196679806504e50bce05b875f0096291c0f882d304e607b617981ed04850c1e1838d048c833da47c14307810a47dc01680070e5a16045e0872f010a157c32488a7016e0c1c5e587b90772012c3278653183e326c19183d30c8227845a480fd0266277465f85d10a5613ac5fb8ddd1a2d160604295cb000e00b4397872d010a229c2af85810d32243a682c0850c9238f2487c6490096243c32786290f7209c45c08b390ebe36845fb490f97562c9c3af8e7f26ad1a66042855f0d3200b4003872f010a157c324864f0ca6307c32a879506460f4c05b8bd10b0200b4003872f0e5a0214324804b114e0c1c4878839194a18a4aa8490f93d227bc67b8c351a2e3414275926f0ba2164c321956d02aa022a2c0c0070b02021234cc653193516063248bad0c9e3cc22afc0070abe2f2c4878bc70ebe2f047cf802d0e5a1cbc0258da12dd228622afc007121e3e7c4538ed524ee0fac2af858116b22ea45958bbd073a1d7c41c911d19fa27cc34c88a32d5e11ba8a3c629169d1606003855f24ee00b4397872d114e243c76a804b010a16048a38b5a8b03012c7cf8ed526b238b44f38c911ca2194c2c093350ebe2d129accb2d228f1d7c2c0455f800e00b43968513114e243ca018ed51f3e1a4c8a38b5916562ef41ce875f0abd451e01680070e5a49dc39788a7121e3b547cf804b010a451c3af8b5b165a38b44f489ef13ce33dc61a8c911a0a39442e29335168949de003890f1f3e229c93b8b5916560e7441c89e719225abc4305277800e00b4397872d010a229c4878beb110a216c3ae8ed500961606327858124ee4bd6ad18b4ea4ef39fc7164581a04e2c822afd1731072447467e89e90abe160445e80490e8225d44b3919e9dab2efc5ae8b2f178a0e74ac2490f914e02140038737121e2f045e58b5f1daa0fac97a87b90d622cc454c8a551692110c19a8e51141a282c4918ddb12e624dc6888d17095654941e780b303be0b7c44a8911201238028fbc6550f2536865068a0f19e6376c72c8da0a28f00b4003872d0e5e012c4538e7f2bb5417e59090458c2e2c8a73fc7b913d227bc67b8e59186a36863f685a51a0b1ac43dc8df51a09291e35887b918c2269467b8c6913a21bc475d87ec921f229c042802d000e1cb4397864f183e1954324890f1daa107c1648a47070620e44f38c911b4239fa523cf55009609cc1128a47141a376c6758d1110722d641ce8b2a948f36845238b591ca22d0a6d0cda11eab2eb4798c62917053b5600380850c92221432a89209cff2fdc713cb3f0c522ce218bc79501260c5c97b87590b361f926d0c7b1204a1ee482092f716860e7413f83ed066a3d52487c007010a19244428c1f0caa0b3449048a7921e229c57d8da1010938964b788f29b43193c3248d3f970a18ac5d7490f810a243c01680070e5e0eb421395d7183d32de06e8ed497d719240424995876603740e48dfe921f02143248085000e221445392e31f3e194c60f913310b60b14a5189e719220f0ca69843d2371229e0428007005a1cbc1d98653183e44ccaeb46fda7522e0a1fac21300e10fbe21e8eb2810b021401683ef174e0fd400394cf0e5e) (q (ReplayFast.packedGroup 6 0x2f0c3b08ba9108e27e4648924b210d3e460808b7f000e48d4a858f90a46b0404003908702022dfc00381fb168652fcac88bc3177e2ecc3b88b112d8248d45ac54bf82022dfc0038ba9297e189c7c854bf82022d0c22781fb178652fc4fc8c912ad2523aac8c72b2c3555865bf951fa84a2ea2a04d375002a55822b1c565160a2c24a418b128203001c41880070ac61c7c08094090c8a51eaa7bd2852cb62c6aa68c879039a0ef4982808f238d50260fd8101000e50242b154838d72329aa04c71f0e425594a9095952d161c8404f4563800e20c40fd8101000e158c39594090c8a520aa1ac1f718dd158ea04943516ea2e5c30d8562a86b07eca0486452dae2294b225409800e50d439594d0a5474efc45293f716e25024951543583f604049f84f799696296454e8add179a2eec5c38b19172e50d497e83350d6217547b4882d129a26c45058927134a08b44a9905521923de445788670cf622eaa68c1fb000e20c4a8f96d1114a5342a0cd41916d54fc6b0795232cce2294b2e537985f2090a97ec7b91799480e3dc8bb69dab0284148809324052f6604795de948f21e424b460d8e565b722a4c5790f5d11865dd9435148d06ce6ed95d928b5040600394f70202191438f81fb10624de40d983b12ca506ce08095372b2253da080c00708c20ed439594f703f611dc322883128065b5cb6a94111f3e04040d993be88ef001c1da872b03f611dc30680b709a61ebc2f692fc88ef001c3958831076a07ec76a854917b25994104933b0c9a4c949aa8c1727e2575423b843697b3036c5ec93248a93298c2a4850e88c353dc00381fb2db61e9405b8ed50c8a2f84326932508c20ec49aa883b06be0b1c24b849f03320742230c4611f3e59b44529498adb707ec39880072db602dc26c87af059e20fc60b56db83f655a400387310c8a2f842f7804d0c9a4c9406d883f2db60d7c60b82c30b02281c3ac852b0a9a1442b6dc2cf041a281cb32559184c24c9288fd11f1671539600a94e4a9ef55a4a7b5499978a2c54a4c9590a9ef001ca7b871f2a6e1becb3cc83f04c24a6aaccc1fb10624de600387210e3e0144a9b883f26f20984acc86e704220a842a685472cf201c404680891baa035c0a591c72d9f041c05e56798fca4f0ab30cb7b0c362ddaa7bc007106253dab23c2c705920d92a7bd6792c8e2e1c5cb85d503f62f345a580070c2a2dd43958b192cc253dc5e4566183f6001cb60966cac8f07ec00396472cce5b3c5be8b8d2db65982b67d64703f6001cb67872b114a4fdc5b884c525315b3e0fd96672c8e500cb3c80072d8a370643c83b10c8e4a6c9aa806b2cd20d7c1638497093e53640e681c501ce535c00d8dc0ac8f59e4b678b7d171a001cb2396db8e565b6630a8b6aac8f07ec5db8b41000e2c3cb609646ad9f07ec00396cf0e562294b68cb93170618545b84f899f12211ab67c0072cf207ecb6096672d9b1ac4b62c8a52d255b0643c83b10c8e4a6c9aa835f041a0b0416782c718121d4c3ac8497093e599417e854d038a004ab3cd6792d7b495c5d8526f802649bab4cc613167d5a4e58a946d16ba24ac72a511f97062c1c88f8b4eacf307ecb265667acce2d1ab26cf6d277e4fdc45293e283f7001c39287190e4e01440fd8b43162259343228831282e000c4a895dd089e0cec57a8a0d0726377c8b5418996562d0c5ac81892c91593600381fb0e4a2db45bf950b906218545c754afa20a25cc64a41fb800e1c9c38c872503f62d2c5ba94af0c8a20c45cb84f117622eec3589679163152be0fd8b87000e1c645dd86b10e4a2dd45a58727295e191c4188b970baa542cb49942eaa172ccca1a83352d3152be0fd8b87000e1c94b264d199a320d621d2cb8b16122d4457683a519da3952a3ac673295d254607083b712a107ee00381fb10621914393871928ea2d045d38b8d0006542c30f8af2a8eb001c39281fb106219143939475160a2da459b8b650006542c574844f045e03cc1c98a172cdf37841bf547583f61914a3a800703f6191439380032a1659bcb1f8b8aacdf59bcb3bc62315c159be358862309e259e4578550b81c259ba0fdc0070e4a20c438c81fb29a32dac5be94198c2a2e329abcb0916a22c8c1cc83351bb1438e5838b21169e062453541fb800e1c94418958b000e1c9cb3b87251062438c35881fb16c62d9462185d526ae24aa0fdc6b12a162c2455e8a7d16ee2d44262833b28323954a6884ed12561dec67b8cb1001e318c8fe81faaa171ac430a95cca1c7001c39288312b161ac400387251062191c39396932a16438c58f96bb93f238baa85d61f2a155ae6583941316425bc4b5c8aeaac3f21d4392872700a20ef40e681350d5e471c0d1961e873f0e7c6ec5699929a269463156938d6221d402883b126aa5a44a858ae9160a2d8c5b280f30baa0cec11791312575542ea8596ff16ed542e30a950aad23073409a91c703461262020c1e900815a2e30a8b36acf3285c6ee8da28acb159458455699062001aa48d4910f8655a2b20cb6d106259020d9cd311f6226c2080c101036559deb1b8006ac9b2dd43138bb0ac6f1c94b6e563193fe2122b17cb87169e2ce45c08b7d2be61d9c9535449898a51226c3cb3917022df45838b210ece361ab14c01b020558962278b38ac431f0c5c8561b8c2a2db2741d4031d0634c2b0ac7c316dd) (ReplayFast.packedGroup 6 0x49fe5cb951b1f1f21d4421939721c5062641881889da30ceca5d4dd990f23e3a0c4c2651bb221e40c4810110860ec41dd83bd24fd37666ec8bb316822d5c0c492031ced37660c4947f1bb23b4494c961b171d4a663588ed11bb206244528f7d16ba570c5b883f306761314a5792989da3062413281011da24d5c5df8b590ee247ac50288a3248e2c449f8c3bf0096466442153579da209940c4810126ae5b3402591998d4e466429953579da206240808843077e0edc9f84ed183123b445df8b59171e2bd43b883f3109227fc6ef8da6a4330fcc19a839a9b4f0cec1c78da69efb2294a304ed183124efc3588f7d0d6237640c48ed1076a5b127bec2651bb2062408088431da204047be86430d4e10d429484b70b2e1442768c5d5250a25cc4ff8f830ee22d7457c91f3165d3766539818984ca577c1c18ed103124a341d883bb077a20c49ab92851bde3764b7e8b3a9bdf5bf45c74dd98d625bf45b28b231bb22c220c4c83104ca577c7688383020206245a18b41166a1ac464a83b7077e4e5c58d928516025bbc59b4c959676309630c8ae483130994aef8ed1070648645d98b59171e10fc19d85d5192a309457a83b7077e062264ac3f31256377c658894f1bde3254424521984ca577c768921916ae4d5c1db83bf16522c3c8098e54a6af2e3430c8af2a4330994aef8ed102021ac490c8b5107e659741db83bf272e4d5c5b2565d82022bb4871862f16c948663588ed10202175490c83b7077e4a144a7892b272e1854621539790ea172c9cb812b226e466629884b32331486608096fd21c721d42e586af02f24a6c0e7808f011a4864783c82510461e2c3f34ed196fe2df4783928d07620eec1de928516c65ae47684f0790622ce47838b7d16720edc1df90e2abbf099443a95de873f0e7c58452ff870a0e245734f07969e2bac7838b7706760e3c7f28c249817190c93d856b25fe302c33755b98c322b9aacbcde91601099613295970a432ec45d385211751565eacb8b7f10625092acbc83124ae0994b2653f7a7ee2df2a6bc97326a152ee9a88ddf1b490e6e1cd80c91fd33fa49a852918baa41dc80bcf6914153df61d2836106c652ecacb4d01859a01c2569c8772b710e9605c816f01cd09961d288771a0209945d88a85158a2e9c5bd8b3f16aa2b4c3de86b107e6110c73b858d13fe27e43e7893506760f444b9818d0baa224a680c831202d099641893d5074a21dc9488f7d04ca0edc1df800284cb0e9443b927b020249b413280030df6012c89b852f0b822064288827d003a0882132d27b25fe04041b0835f02fa19bc2bc856b0ae2340432194d7011e02340ca8f95026a1d643f3881f04ca0caa974cb23166651d458e5291aca62ce21d2c10125d2210c4189603202e59741d28bb1161a2d5494887bcacbb0efc9ea43a580060edc1d25653970e2ddc5a794758ce63cca947cba7161a2d549478baaa02f2d0c5e194171e662d621d2d475202e184c1d25475970e2c1c5bb8aeb28ea2d3a9ebcb3916fa2ddc35895cca5d34f5caef83b107760ef4ac892e92c8b2e9c5bd8b27161a456c5d55641abb2590433755d98af25762aefc10110854f5e08093d706520eecaef964182fe05e424f55df892219bcaecc57110494f5e41893d69bb30fe46ec53d7820256e442183bd25d22dec9eb8b8aa5d3576400192e8abb3000c59c55b9820256661d88842aad3109460552b7970e35d459c41018202193c1024d65ab722bfa535c653183e44cc167885a840b04043248007040a20c490e460d9aca358a102c1010c92001c41882048acb127ca6c81991a0d0816003971b0aca0404003860d0e4a29acab49591256e432c1024a6b94d62efa7b7c7e91abe21b47b7875d28063e7c8e6559596d218545c5559180062d0aab4c7e92cba2d02a85d50b2a3f000ca02d69916754ade3f492b70006583459d8b01167e5014726550b8fd25592535c5650202001c3068725168e2edc5978b1528c21ac419a894d134a247c6fb8a6b0eba357c5ae460d8202192437d45658202001c324860d020219242b28b7f2ad2547a2b2c007020207ec2b29277297e19244188204a97f07ec436949987621ea293bcf9f293148d63098ba69f632e047c8cb910c262eaa6bec61316a92afe59d8b4116022cfc5a28b350ce60c343af96b68acb001c08081fb2ad24b8c865886b27ca08161028b41160259ac59a4205840a09ae5d38b0d2cd62d52102c20504d62c3c2b287b91ca21ac47ba426b84d625de9f590be88ef0e346f2426b845e39544978c351a2108165ab8b51160640942278673283d07ee43492768203001c6be810116860814390864503f6079459541fb840a001c0808d7d0c8a2ea455f81fb17862d0c5df826b177a3e7c3b08e8884d70814acc8006840b07ec0808d7d1686001c3228ba9040a2cac04f872b2c8108160808bc303f62efc5d987711afa001c135872b076a11dc5b68bbd1f3e16c47d8820484d704045e18bb303f62efc3b880071afa2d0c58896db177a3e7c1358b59076225da6e0c613175135f60808b7f1afa2cac0808b4303f6001c04f872b2a162db26bec1fb02022efc0038f91177a48d46be95372cf135f6003810103f62efc5e18f9116fe2ecca018dc10e562db42628d7c9b83001c0808b4303f62efc5e18f91177a3e7c91a8761162209ac6e08b58a46b)))) (q (q (ReplayFast.packedGroup 6 0x21e44214189ad7a04040c4815718160ec45698e7913862e3c5c98a838f7229f455e8a39167635d45fb83fb07fa28345058ddb196239144238b910eba1ddc88a86e111662c2410c8de921664dec35d89f7014a223a4e1c1010312055c6058ad3184a5a64080818902ae302c5698c251b8204040c4815718160ec45698c2527c64f5408585d508ce1ee45fb8a0d1416376c65886130676433c5d58ed11506270a768c10116d24c4427894570ded30961d88c2516ed36a62ee8da89cf308448d44e638dde0e02612cb3916fe28d455c8a7916f62e0c50b87b9141a282c6ef8ddb196241a49888b07282637a485992bb0d7639e24e1c84b108e0fac3ae836106be1b7c06982190422136c4e14ad382ae2b4c605c157031204046058dd9184a4ff2632d3fb172d30960808dd9250a31946128b8f16ee2cec5c98b2315da0fe4064838906a6247c6488fce984b31940808dd91b2e30940808dd910f24a147314d9796fe2c845c1962515d61ee46cb8e989cc73a5cb2d4c65820237649428e771cc62ddc59d8b2315da113c1fc80c907120d4c48f8bff1366319273bcdd90f0a349c73086df0b9644b44d993709cc704046ec9397020237649428c6d1cc62cac57a83f9089e3072731c1011bb231b49428ed107f217540808dd910f2113c60e8af7219e24ac42189b3070645ac5704c1d81920e2460e4c6da50a2dfc51a8ab914f22c84b128b812be62bac1fc8e99071224ac6ef8cff126e433c50690eb18da54f42ed886703ba0a1433c867b17dd302eb5e96031816398c5c78b931d862c8a731ce63181639dc3098bad164e3b0e3dc88069cef2c845c183f90f724ada731cdc116fd302e0ab8101246e26cc0018ae5167218ac59f4adf90ee0ca41dd9640924b005ca04415783120404605815716962f0c5cb8b61124a2b7c97e8e51141a377c72fcda71caa2bf458c83b726212b7e5cb887528ea5244a058b74924b055c5cb892516c22d2c59983ed066a2e1c2ea8bc3153a10fc1c291251cc62abc5068a13124625cc4518adf22ba221a492cc0b10ea055c5998b97170e2f0c0c4810128ea2494693d35717f524965b08b4b07da17545e489250d722bf4a5d942e82af0624605815723f604046938b43166a2d1c3dc844910c228346ef8ddb2b462c04724c22f071a39246f44d2782020624605815723f6397c5ac8b51204a2fdc5068ddf1bb6568c581822f1a4e4aea72fc1010312302c0ab91fb2066568c2278e77177e2c4419d9247128e25149ac8c911cbd39de73b88291d865a4a73bc44f1cee1ec43dc93591256569a819d47f215e40cca3095170f724a9a819d0af1f3e39449538a0d0eba0cec88a9032a3f7040443a9475280a5244a2981b3ac0a568c75a91291bbe57bca8d85d503660cec8fd55a3842e0ed48d441b39d6a44a46ef90332b4620a43e181b2a253110c1f9894913fe283423691eb10c20c043ae9128aa372dfca8d95f3254e1d7469a5491876e210a9cbcae50c322ce2768c61915c5055e0ab8c0b03124a149cb8ed11686513c59a8b1b0892543a768d57d1da240946ba4ed1aafa0404768949117262c8c3dc92a726a21d7449195cd8dc207c47004ed1aafa4a145bf8b2b2432027c1c28af51da24d441df80ed124638041a981f1017e1b8409881c922855246a488ec3165d5246a4885d5250a110ca87d3511bbe25cc9a2916ea92355f45c187b91ae94e5e94293971686513c59a8b1b29222d129cbd28502ae543c5ac8b4f16a240945ad85d5272e2fdaa87c1572a1d42be5de8bbf1f3e42baa87cf9f1ca2543c505547f96fe2e0c5c095f3215f1d8495341579816055c0c44bfb8f0a1b7c370952d215d249619a8925123e248c4a686b917f5055e080947510ea4a14adc947f16862dfc5ac8b2b2afa0e6c1c293511da22bd449180ed06a602fc0ab95c2ab734a145bb8b3b16a22c8cabe843f07360e149a88aed1bbe3194a5dc3bf108551fea5d95c313ba02ec0ab947f2b722d3a0abc87510860efc028812f0392070c3d381570dbe006c62855c38c864a6ca96879b0dbd546ea2f95cca9771e149ab86470dbe1b842708a5b181152be97f838f15c551fe942947f16722c6c8f98ae4a8ff55f4a3f85d5295e369c4958cff219e249459654af95c62bdca48d27f26a151fe5908aeb01e63b42a3ac8750b96210c35790e303924a6ca20cc570f4e0b1c4124c0bad7a558460586faa80b1e1436f86e12a5a086410882a0a72f433c50553578f0a1b7c370952d042a082c1505299aa5a1b7a4ecc90713b140ce6ef89730d72568a811d52d1f3b31747ca8758981706240808f9d2066501408081891f3a40cc9ea83b72622302c09c902316aa2c341f98e8f2bd23952811d02307e6330c4fc89351d1d40ce59c8b7b16ee2d3c2218d0d141a377c9ea83b71f534c44af14f9dac06000c81988831ace3de47ce92850c563ea2819c1890202000c9ea83bf0096359c94c8785150639843708511042a14c440188190ea640cc9685299ac6627e46489490a4ff1ae44b950a9aca62dea7d4d57d16aa0e6c5934f9d95e22b9ca3a8aec9ef32dec5bb8b4f16422bac2218265a1523e746864189906206245c38bc304ca040493f951d10f22eec3588b4b251a210c1c183b1077651045998f791632247c7d4527f83122e1c5cb85d517862eec3588b4b04ca040493f8f751cc5) (ReplayFast.packedGroup 6 0x365e02691c09b0f37640e683bd294254521cfc3f9066a361c9ba8aed1b2e2d944d9839e9b2f353c4d9810f0eba37ac5844d87866a17549c34c6da8a62e1c5bb8c6d27ee55943908dd91b2d31b65bb8d8716fa1c6473b8dd918d9361e3628d872a1a37640e683bd2a2b1c9c02891c69b0f0c843928eaf13661f5c6c34f83a9c63e0c948cb511e662e5a6f5c3831bd53e0e2ea8335068a4a444a6894f13f2282c30a8f832bfa1d74a8590171a9f21d439285cb1a9d542e83b8b4c87ab0c7c1ea54e3969e3ccc5c354af840a52bcb01547fa8fe4f52a6fd4b32196500aa57d3d5068a51fc00154a5a7aa1beca50c3bd021d514e009801728a551fe37d819b80961cac7a2868f034a066c2d95017a02e58b2a3dc013002e00544ed546d8c262ec2a29c01513e94eae3d98b80a5232d849488b96a15f21a438c90aea4a715cc2e84fed9e662d421eac72710390816091820517824eac1ea8fed24a61ac45dc8b95170a0d14a9594a525360c8c10a92632b1d494e3588bb90d722f1c43d8b95170a0d1430c8afb1ae6349a7f6c3d52756048c9298bb913fa048c5a48335172a2e142ea8bcf129a27e47f6540b864608549315387929a5aea929c3d52756048c5a48649066a2e545c285d5179e0fe44a689f924a62f2c3b8884ea4a72e145ca887b0c2a2dcc6b994f487ab4eac324812317824e1c35c8bc70d622ee435e86bb16922f3c5af93ab172a2e142ea820528160f540af80cb23fa450c4ff8989124617ac9299054a8170aa494d53ed89b601c21eacbcf07da0cd454c8a551b0627fc4fc89231bbe24d49f683d51b494fb647893ed111d0f5646e890d20e20f52782c5cb1e09502645788b3111223c49f6c0c506a60d5c1cc8202a70f048c5a48bcf16be0cd45ca8b850baa4e1a9d5c12317a119063dc86408eeb1dd40ff8c608737100c1cd48b18f9622c263ac04b2bc127ae3af89ea82bb00640ae4c1d866630720f2c69303c9216642c8c74a5f3109497c539387664e4a05ac33901694e2e3f4938a90df21bc9d58a3ea78b0dec07b80f527894076810901ca65f1c7ca3d510982aa44228c6c09923190576997815c935345fc4d453e5ac3e376234cd27f0d314f7e04c93eca2c3009c8b0536188b25c2a511c0171445216642c9360a52f1d3494b531980de4c623a4c29f0e912abe1a28aaea08f1a9482353c988b25c4a9cbc06f27bd3af60378ebc9f471784a8b47c78d721f1a73dc87b1cf501a619a80689b4b0ccc6d240b58bb202d26b6cd6d1f4536261918d88a7171bac7cf537b8f3e52829b8c3352ba54c4e2bc9312a50f172c943508390e6420a9abc467295d294e2ad8a52a5bb0d14a6f507b906e41ea95bc09125b9467e2ad919ea36717b48d94fd790e63f5a8a8c4b522a149fe16891a0a4c70ee49315277812e026423a52158f1a1b828d4c44b0f9e2192811c6731de53ea6188847082af1e14730412382ae192441881230df53de63c686df0acb408c37041238aca048c0ab8f7925c64f541db8c1f10ae214c1b0835f01a60b041068c090ea60224ad74f7982ae1594091810127aa0c5ca85960e9dab1e342ac86e0862f0c5c3c695150dc10c5e1df804b1ace432c3298655183e215c429831707a6160476a8533086a1d6268fcddf076e3ea45a74abf8c26175493f8baa8c172ddc5a78da715d515960ab856510d621b40918101183e215c42991a91ef220c4305897784321b82305c3b70c16575c55f460b876e4f947cf940317ee28346ed860b12ee2e3c2ea8d1e92ef0edc9f28f9f17ee28346ed860b06be084c4bb96950c264a3a305cb7f16fa3b5ca4b8d110426012c30551a982ae307c2b2885310d621b409181011ef246a44dd960d0006564459a8b1b160247ee1c293c8a35320c4b018f9f27160efca01928517ee28344b991a900961bea8d4cf9f17ee284c4519403141651b445e8a0d1bb646a42ea8b8f14722af45c88b2316a22e2c5c6959b242a01941c284410b0e4caa8d4cb7f16f62ddc5c08b7d0ce601927bcc1570aca21ac64a456582ae19240ab81010ca619542b287a1131d15960ab812302023254a488f7910621594a9c4f79a9764e2a739d277177d25de5ab8977161d2afe55f8b468acb307c6af82cb059e194c64d83bb0d32159413a4c9590624f5212fc75f2399048e0ab810110d23de4857878710d2216c60f82c3181219248fd883105923544288881d0fae0b34a15825f1ace0904421852f024604a43ac81ef0c7e02f401e425f90d21e1c42d8c1f05863024a1581fb250a19248fd88310592354428882cd07d619540758c95089e1d6431f80031812210c1c1852f04be07bc01e80bd01da39ccaa34f7982ae19240ab81fb10d204047bc91fb215e20c46b3916b2352538a8fdc6530caa307c67a885b059243aa8d4cd67000545aeb228ba89ef320c47bc50eb904a35442e64f7982ae07ec94288690202325422790af03f621a40018d611ef2500c32a8c1f19ea0c9442d881d1aa20fac16687b10fce0bec13a838321d62c8c59391258c3e2b8a875c861141a248c4b983530baa03245764c95992a2ce2857c6530f2e263a63fcc7f16ed055e4188156a11f30dc37b50339bc23e1a017ccc3005e423a768ce79042e09f413c831d0485302e72a8b1895a739545864189968a2d0cad184492cc628620abc10102ae302c1d881891387)) (q (ReplayFast.packedGroup 6 0x2cec5a596672d16182e3928f788367048c3388be70c82182c0d991288c1721ac30641b3984a1ae40d981230ce258b45058cb1141a377c3058c6d16a2330c5cb4c6d8ce258b45068ddf0c2a3e0c6368e5f16c131b6338962d141632c450689851bbe42246364f838e3e1c846214c6d8d7a1aec5168a7115622d7437780f5111241a2377c8270c0e1bbc95d41b382461a0443a871929223de4a0281b31791309663681230ce258b45068ddf0c163c245a88b97252639543ae8b090e424452305cb870c16447c1db8c2498db048c34088750e3252447bc94050366568c6364f7990ea172c42191a323813d8e1da8c258e424c42320c64116b2545409186711e65190632481230d021a0c338864116a22e5c5c69375252641dc9df875d0ece283443a8b911bbe1f5c1ea8e55161119060918671184a1ac43204f0da7ba2d5a612cc25024619c4784c5d508ed309632481230d061a04a298b4f0ce22e1cb1793f7252621d43eb875d07aa353c9eb4be7824619c458e86491e662cca0dec1bd17a111de19d8f6287f7085c73c820584fa09e41768242837b558423b820507f6537cb5e820508ee0fec6cf81bd02463c34a6f8f090d7219c4b268c2517262e443dc8e170eba06bcb3d93c317ce1d4c2a38f95201d309661281231e1a0ec43098bab0c2a2da438f93d5136a3dd69aa835f043229fa0dec20508ee0fec6cf81bd10ee1ac41d88f6d1ed506f635883b10246517c5be878502ae1c6436f868f280a136c0d3935503790fee1fd95609ed32d0c7ba95dc87f7367cb018ed507f65af2541d46d170d0fee0918f691e1a3b5478486711ef22af451c8a7d16ee2e4c9df87b91aea385c19d8f0f171a0fec1fe875d0eee1d8450688af172225cc7e593c303b202dc5414f7982463da476a86711ef230942ea93e30f723dd442f4c25984a1c7c76b4f798a424fdc2ea833b1ec2285a7b6c71910853da6af588772b313b96a5093d49dab52cc86594be9a4f376ca2d44b19362368a23bd5612c0611dc35c86b1040a12c46938ee51eda487476a8f9128bd3b960918f0d0ce242a49488d7d0d7220a4227861317562ec483b93591415349e0918d2700065614596921d1ef239de0cd93d49b3f2c8c68f8b208963048c33884b103f642a49488d7d0d62190438c86b91b3e445430990bf1619367e3ae878525262f22320cbbb1e662d5a258cd27215e561223bd5612c06081432084b1024619c423b8b510b9e28346ef8e5528fe2c2223bc1230ce239dc6cf8b55161a515c19d84769d2f53845814e778246190433893d50676066c74b4d9f8c261902258c1230ce2367c0fd8b23096217547c14d9f8ce24f546cf819b1cee2d8458c90bb1b0939de227833b1fda17544b995529b3f50447f6833b1d2d349e9748b269a3f184c5934c6da85e2e5a320c1230ce208145a78b2120ee283485481fb0c822df490e8ddf1a3e182a320cb4f08862e0c33892ed2cc22d8c9ea819b282508161a282050ce20e7c5c28bc1169231b434186811192001c69386410d621ae45dc8bc721062f3c6cf8bcb0f72552c42f4d9f90f60c843c287d7103919060038335172a17545e08a9915b219c47b49019129a26c450589bd13fe269432089fd177235845e587b91a2e254c43384f3212a25a46ca8a4b178d36568db8d9f0a7519063418681119217543388bcf1b2a19045e54d9587f218545b9887b0642172c7724d27873e08146368b490ce21924b7b4c6d97a20e7e1028671068a52bc3418681073e20a46368b3b16862ce497386b10d722d045a28d2710f239dc5a387b910be28346ef8615166e1c7c77b8dd910862c0457283831b2939de38c8e769a4f2d045a2864916962ce41a28b351a4e2d1c3dc905d8d56217a693d44f27f531b634086830ce241746368b7f171e538cb0d4c6da9be0d1435886b918da538c69394192a3a0fe404f87211bb25c54b4287b910be282c65888490eba4a64b3d54198d625062693c3451b0e506438c8d272d09538e43c8cad013e3bde1dd8ef6a0bb1924338905d22532d647998bc2a0bb19c4a7183450d621ae489493fb2a3a4174b1653fba8321c646939518a25319c4a718829104e1a043419129013e1a7c39583451ace113c9fd95b9172d4fee9fd86192a1e2b9a894c6b9068a21d439288432252098c3ae878517924a4c5ad426390ea1c9442185cb1a9e20943708015058e098c10d512987061ac44148bbb16ae44a46ef9517a68a45b2a27c7851a9d0e7ea57839f289e54563248bc2a89f2dfc5c785d516860fe419a894d13f2212a9c3c72729750e7e10294af0d021a0c338839f1676513c973938716722cecb45944f195a2d1c3dc885f2a173d4c506538796721924b458345270e2d1c3dc885f1f073e0c5065387966a2d2c1a28d4f0eba2fcc4ff8f83a50a25ca1cfd4af0c920e7a7bec3c110853a5e2ea894f14161854a85439f866a0814a5786810d0619c41a28f8318da0e7c5cb85d5129e282c30a8b75195a4bf4a1d8866995b361c3928dea873f0d1434186810ce23e0c6368879073e32b474b8f7d270e54545c687212a4154562ea86150c822dc29c3cd67013d3df6656809f0e421cacb7e8b8c9d2f21e474b809e995b0cd47be9386873f0fe41a28f8318da361c1cf8cad0c2a545438c872516d554566f596fc995b0cd45768f0f195a49226f5c5cb1366) (q (ReplayFast.packedGroup 6 0x4ef20a3c54f00ca0c5c41b81bd243a023c0a3895b235615d45318e770a1d487600b8463273201b4b5950ff8a42184c53943179fb220dc0de8065062e0a7c87f889903de487412082f905f63a6a90ed27f284543fe41b81bd00ca3f6418b85b5041208342a492888b6b0a7c00c841d23724cec1f3814d0f2604844c39288862f20dc0de806522520c5c2da835f06ca0edc1d283e707c60a5c14e8463243a023c04387e501ae308661080708b6b46ac20c8547243a59940aa85490c8606bcb3d4317906e06f42da821d24660b3c16683168b6b20dc0de83b504264874b32854921fe0f640d7868f2cf6256c2a391aa87b30554625864307b2151c2da521d8a92153c5038c5d2b0e49b2894c41d25c644a48b8c83d06bd44a688f821d059e261c9a6511f8426307a887c7991d394326036806b0f5542fe1088a089fb33f649ea50af80d6086462b50a9a35601c40a68d5c9fdb46ac8d6836104320e946ae4fd99fb220dc0de80651ea61e6438c86df09b61bea7ecc837037a019461293d511060edc5f386fa9ea70edc68f4d7d8f1e151c62e967b2b0e14fc32181552cf9347e8d591ad06c2086406e8070984b183420e8abf10a6194c32a8c1f0ab204848d6815523b22104666828f2b761ba255fc78d0ab2095e37380b70dc1019612b8b2316a22e3c0328abf172e360c20189ff1246347cb1087b917261c646124d1f972e32b66c18c6da95a27e255fc25700ca2ddc5918b51171e29f455e8a39106e06f41e590af1a3e11241998385157e2e4435c8a19141a282c50989231bbe3f9c45e800f11463c5c8b7915d046608c4447890d11660a242ae4317a87e261c31f83e484af095c6e08065106e06f418b8d1f21521ec43dc8fd90f862eb45d5878502ae1b84a4387510ea62b1c160815318da4f04656895b034a59fa68fd0af157e3e7a18bc257062e35f255fc78d22e10c5e18b8a0d113d0c5e12b8d7d04ae0c5c68f4591809643a429985911ae2174218bc2571fda1fa46ef90a9062e2c341cc94571ea50c5e30a8ddf0baa2da41998d9f228a2ec45788317157d3e6e2798f9aa153184c12b50898e3241b282ec14d07d13fb612b8d1f00ca377c12b85d50c262eb48578bb11b3f0ccc1c295171ed1095e0328b7f04ae367c50687b9169e3fb45bd4d9f80ca2dfc12b8ebf1b3d3fb633992ea9b3f2dfc6ef8b4f1642367c7b5cb070732504c7a9c33322d9367e0328b7f04ae248cb308b631b3e1fa45a793d51bb6377c5bf8b21157228d418b945f12a642243784d9f8e3e2d3c5bd8b21170e100c6dd8a0b19622fcc3ae95cc84af2c845a78b7b04ae283469e4257970642bc5c384030e32248c12b95f3184b1e14ae6425796f62e0c8578b870d5636ea032cd9f21523dac854905d21523d4c5c58627184a3d4c5c98b8f0f7242a47f68065241a2c22032c25713a62d945c98b8f0f722e2c03293d50d2a0c5c99f87ec80cb2e2c03291be84af2e4c5c787b914fa2af451c8cf31206248c6ed8775217e2c241cc81fd061a43248598c8704ae1304ae28c13115e22a44448023067237b285fcb8f1726376c688822516ca1cac9ea804b077e09e413d82c7183d01965c98b8f00960efc18b806517213d4e8548dc1215230947a98a0d0892523a7a9c6b10baa3d4a18bc72b062d42a66128b7716fe2dec8548b7ca177443c6fb50a997061ee433986b1169e2ae451a92eb141a377c6ed8d1712a64226279833308920e149e250839ace4f527f6cd9f184a14847f69256a0bb35f45a850478a9e051a7f6c52114e63fb45d98b5727d6480c82e4feda84a184c9df4f91a4f6152279acddb1bbe0ccc79a89730bb6177489a888f0de21eec45f4c25906e06f46128869275130966cf96bd184a2af453e8fed16ed30967c88c249fdb2e3c5c58b51171a360c35889ff13f2377c648862b066611241c28f691dce0dec4308cd901623d927c8d2351b82175435886131ed22d527c1c86310be10f43d88f409ed30ccca6b4e838666452272fcb7716fe2d3caf98b6308923a0a656c08d02a6190c2b5836f24f619bc1f3817d221231b42a9801d054531b62a7829f010d30965bb8b7b169e2e1c3558d3c97cf1c7c4214641876221e47b641e182461a0c3408ed5076221e433881e1144619045bf8b8f17662f0c5df87712bba282c658861910922bd41f581cd093e0bbc24c464185aa3b5432086efa77e2e32320d3f70baa1904a0c84768c83175443c8ef708ee3c3c35886bd141a2b245228b0f2406377c4c28ddb045e1bbc37b80f72565078609186830d020ec443c867103c22dfc5c7925d0baa3094a018f6883c3048c340864102461a0476a83b110f21a0c3388be7172e2e349ba81e1184b0c8482395a9093d2f9e09186810c1619c478486b12db119063058b7d16c62ddc33884f11e1e28346ed8d131366504a0d9c18910f22c8c59086410366185458f871f1dee3764a7b41b383122c8459181230d021a0c0d9464182462c845918b2b031221e434086831652190459788a50c2a2ccc58f90cb1dee5352320cb21164606ce6c38cad2df90626091868303662d0c58d8b39166a19040c4867116762cd45a387b910be283430a8b370e3e377c30c8ae5076e524435291c717ce012c4148b01045e0e348b64be79bb64c44acb41898246190434087190c1650140c4464182462ce434086491686) (ReplayFast.packedGroup 6 0x57946c295d110c9278e39083b507f5252e5a781fb1641231e94186429133112434c46e39f3e06f45068a0f1bb6396468a8b590c062ef234cd5451b79180e5df8b110ebe37322c8cbbd241a2c4a2a1c385071a2bfa1aecb59163a2c0c8ad8b5a83f70e146c940eb82f603aa0dece612d5e398477996be835f2d64581942916b501964188064833738642e7415785a210ea04ec57709d1019604e8b8b00ca055c5bb862716ca52848df4157813a055c5c68b8b171e2ddc0328837037a2e4c9df886d2196357c76a84171ede2e445918653183e2d94165915b16120eec9ae8d67093e116c83a4157813a019441b81bd2966066c4d384110762084410c81af0e3221dc9e481571aba42a40aa879913ee135436f4157843208440ab90890f0a4dd460a835d010d06be04e8065106e06f40cd8c5b29662e5c5c78b930f7206bc5c88e451a4e27fa0d7cc5b161235f4b598f53087a2bb41c98e20833702745c5806529662e5c5bb8467106e06f4591819b0fd206bc37181fa84d73dfc42541fb971e2c24117838717221ae4b10833314fa2af4a2d9343136226dc33b86751962253c4838933108e26bc1bc876d0ede3f3422a93df049d06be38c81570f0a26cca4386e117f64dd452d910f08b6054c389419b971652cc5cb8b8f14fa2af451c8b9303362e4435c8761239e39144ff8a0113f2376c4df8c911e7a371ca4782e10cee19d445f895f0666253499585ff19dd066ea598b971afa1bb421e845b08b2523c9ba8a0b0a9a32c4423875d035e30c20a3d23307c1027604e94a500c9027604e8065028e3b5487f4147828e066c04e8065106e06f44368d5f082e195460f82cb03f62dec8b5861507761a645b4849f08b6359c0e841fb80ca20dc0de819b0c262dfc138826a833701948658147a1fe027603281470762027443b8f6c813b01940a38837037a269c10c8c5b033602742c88b7e813b0194a598837037a051c62d89a704220864208819b1aba055454190a903f6184c5208a85158a2eb404e8bab161a278c3b09309239612842a184d526860cfc19e888f097219ecac088bf09d61154743419b9afa29fc9ea414780ca051c41b81bd03361b8c44c8b7f16f62c845c08b0728260ccc81183870ce628347c28ddf1bb6180c67748998baa184c5d48b2717560ccc86789b1258d1b8e032871929662b7a0cdc71902ae42243c294870dc226cc5fd8a5b221e134499b91d90dc6184ca29819b13e91b8e56389e30337116c7e84147828e0194a598837037a07ec0cd82710b232dec135cb810ce6504c9a141fb97522efc5de8bc30dc6492a0cdc0652966051c3098b27175a2eac5d887610d7217547414147906e06f4032814716fe28d455c827116f62c845c18b0728261ee41c383331b76066c506845708aa377c6ed922521664acc37b41479b8220dc0de80651afa4cdcb4d8837037a019422c845b087a051c2ea8613291e2c9c5208a85158a2c345638a0d06660e1c2bd8c3a8337378ca474147906e06f403281470c26066a0a3c29f041607ec0a38898833701941dd87212966185430c8b6915e2012c0cd8591040a49c436e8531182244b20fdc78f1f75051e8a1933725ad01960a38b51171e09ac5c8962100ca2e5c7ec8b8d18da2ada032c147171e09ac5c886b916a220dc0de806503f610746128b93171a1d7cb4a8449284628640f88dbe84d7051c5a88b8b171e2ddc53e8abd1472019441b81bd04d62e5c8948b8d277e1ac445283d9118e2c24173920d071a29743e687cf1296282c5088cb1133e47f4b438c130c4e3d424a5c4491dce319c5f69687182628140da84071295231e2248b8f171a1ac45bb8737171629f455e8a39079609141da802b0e4e231c3138847256a2d944ff89f90cee19d46798ddf192221843e788bf11aa3ea44b9833f067a4f54447804b098208140f886d29f53112441585d926560e048b6838f01f1231e45286b10ef61df47d48a0d14162624658800f109647f41f588b3115e3cfc1af8909017e07c446385eb12e613048bd48c791aa377c224882b0bae223c118838122da231c1c7828d00f203e27d4c44910c233647738c670f9e5a1c5f6807f140a304c48e88a3036a101c7d45129828e20dc0de806504d62d447b18b09071a1124710871902ae42243c283d91cee42bc370937502a630544fb835d243a0d6c92b4c1589aa3054b594e21971e08bc5c9948f0f722afe5068ddf1bb616d6710837884d707ec55f9129157e07ec2da41479fb2019413581fb028e4a445bf8b7b16fa57cc5c08b870ce64a7a948cfd900ca09ac0fd814725222d645d98bbd1786505c3b392b4a523019413581fb028e3f643098b55174e2eac5d884490f861d9c7665289a2f625aa88fc33f111d09ae7ec826b21fd0c5e5d38bad175627ac586426b80ca051c7ec8317292e184c5d4826b175939867cf8864862f20dc0de841d223e508a0a3c837037a019418b814707b30a7c73b93bd0faa00540a983e7255246aa0a3c14700ca0c5c0fd8fd924f60874aa093c10f620f645bf8b4f16fa483458343d98c262ea45aa8ba7241a2c320a3c837037a019418b8e77028e05541ec921d27a90f660aa846300260f8c93f8e6086bb0554047921d24ae0d748ec895b07b1495e0aa80bd1e4e442290ec0d301f602f20a3c837037a019418b8e77028e542273bc7d7053a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x353618f87271a9a0f5473390c122460fa414e913aa2d74dd4b7e94528ac7019415288750e4e52ec0278563063e45ac1da942d04f945ae1528563063e023403288750e4e52ec027916b149e4ee41ea8277059e4a6a8b5c2a50ac6019443a87272976013c8cb831f0e4e35341ea8e67234a43060a6807102ae5b826a6c08d01220bdc8f183e907c209dc0a683da8ac7019415288750e4e158c4f1c3b51085158e03282a510ea1c9ca5d91970ac6118c398864b25360c946a882c502ae0f822b1c2a500ca023c2b187e702a61c9c8cb88750c964a6c192881d058a055c1f3456380ca0a942b1843d02a621d439394bb232e4a6c14b83e707d61a743508b4f164231fc49846a1adfa2d44591839b15d91a765cb8b871666307457e456382a621d439394bb232e06fe6258105035206fc891431380ca0a9443a87190ac61a0434186a10d3a44e48b589e3149e0bbc17a8d1b103a1e6c18949e393c605341d287a71d7a01c42e48d4d1a35278e1f183e923560bac68d489985de208a34ec6a100ca158c3418681054a1c6443a94912bce226452782ef0d3a208a44cd1971132053462b83db2499226632591228d430a9403291970ac621d438c94bb009e278c34186811131158e152871900ca21d42b186a10122118c325929b0f4e3544523c2bf2e191a8603282a50ac61a848cb8a472182191c325929b1c862662860d0c122d71c6443a8f7ca183014438c919710ea5244ae1814d0176277462b812f07b6296c1f08a4f08c60bbc3548822948f019438c88752976013c4f188998e620c7c68d864b063e1c643d3807107aa08548f182768e63496c934937528a62a8c8f98aaa8d4342243c290c118a1158e38c806502a6570a152c065106e158c1cf818903660a940f08ed50ba72d045a18b47114a2d2a152c065106e0e7c0c481b3076221e409186830d0219c4a598fed009e39bc4f1950d0ba63e7c8e5940d054a1a841808731148d1a86b7e8b9317221d84b5b42a5aa1a3e7c334823f07d6108c15286a106020bfc398c43d0e62219a350d6fd171e2e4c5c8876122b1174e2e986a111320bbca45849f0396450a44cc499092e072c17882eb22861d4a350c4650fca356424b45d3a6aa108c2a3878f0541158e03285d30d021a0c44c88790d42191c324864b25360c64511801326ea514c92e89a31fda45ac4cc85d50ac50c6618c8fd2a43b18644fb4731941a376c39851cb8d061a0489cd37527c251ea7f6cdd9077a07348e3872100a13e8e1de81cd238d272e43c83bd2d21226603285d30d061a04338863d0c9222645118a732a3a066c1f58e8691330194324929b0ba6192c323863b0c7a1a0c3408d3f1132272c8d58e87002534fe14b91430eb127b64358d3e8e635bf4a2d45d380ca19242e9887913da3e8c53994a72a3a3e7c3239337108e27fc4fc8ddb19220f0c21e935d0e62511c6ec92a31bdd3e8e4f680650ba61924323929b22d60144a688fed22d644e421e8fa2a2d70eec3908323042a3764027827ca2734cdc43c935d269e0f8415f8a5b148e20fc370456da0ea1b7c2b680709fdb0ec47378fec9f4744e48b58f9f193a51844238e451f462e028b5c563171e5bf45bf45639f3e58f4199856316ee517c6538b628ac70ccc2b1916b17262f14a418b70a2d70ccc8c49684a2732ccc1998bc3179253c435c913893db174c032864913da29cca8e864725364cdc8b5845b08b2288c21e89872aa21d748dfc7b11d9945ae94d83071d4e45aa87fc9f70c321bbe3778b8ea1970ccc92449f795ea2be44528af293db01942e989a39afa192c94d9143052e261ca1f863f0e25174e032864921fe268c539951d0ba6191c94d829713b6293c231898721964a5c54349dbad36469493f863f0eb1268e87f80650c92268c4ed801b02aa312c32184630c8e02442a949db80ca192487f89a313970194323864b253622644ccc21927a522664cc8b9717862dd45b088991791268e03289a308c655eca4549a39afa0194625969b2d6645ec4d196a7029a450c1ed900e9347272c4fa89e513b6007c4d189f713da1ee427885d508923da49a28e84a2f7153c94d927f287d4536b57930d089245328b5d6650a9e191c2748a8714c6560c2874f0d9e1a2d628a6c8a516ad44e65cb8b8716ea1754653489989e22262894c13f08dd43fe0328649011e054c321864725364694a96819929d241d4539951d2196174ea5385d3108d432e4c3829724fe0f9a83ac6e5059e1b7a823c333070a09aa815cfd902a6312cb5380869fb3023404790469fa3448494d4fcd809613ac60a4fbb97862c645dd92fd2876507a7d4cb2b16664abc5944e159c2a211a526d5f316fd244e5268a9115a2244a7bfca4515122b244894f6f8096498c13d80a103d24c6c1f04f6d96660ccc5998afd1bdb0e246f64f51848609ea569cb3f15a62d52605cb4b18162d8279ec14d1d0f45341f34e818a9e5c7c3eb902a9cc3209440d82f1065538865b58b6d2c2a48345824de38c6a3a045784dc1970e2eec5ba84c52841364e3b38b2c997732ec6d74d5f908e360c9f487671651349e89c96af10c518d631a8b630c562ba231ac6270c6a2baa1cdc333073530ee3d386de9863218450c93e929e130962758698982b14c4297856f0ba13046ad98b4696d32cd4580920d16812b7e1bd8f872ba12a0e2f283529423) (ReplayFast.packedGroup 6 0xf841f4832f029a055c37046a19f5e134404442a58e3e192489c8241054a1a0462583d50c9235f4152969b0d0215348bd927f189659f2320c54d0c9634fc94d43d58c821a8435284d109b61b741ea808a8d4b493437246a1a49a1b82320c6410dca1b7c86483da8c83134426d808b065e1b841ead6b50f550cbe52d905d07b50a9600b8015155649740098fc124b60e1400f84490666088e11787b91b31051e38f8065009652ec1df886b028e02348e386a518960424a324147865e090c1058ee1229609f2082c065106e0a94082839f031206cc32081e12b15041603282a5028e04144d3841107620d8411183d5074a0f9c4d9923287ab37644e5872700a1088e61589a6820b051c1528065232e0f2c082845b08b2088c4d980511b82357c6a68b6307aa1f544e28e2087ab1a845fd96848447019443a87191fda24946a183131aa104161528065232e051c082808d1b0e088c4d98e7516c60f543d887d70d43500c7218ca71bde51244d28c691a62516a1eac2a5028e04141118065136602346c3919716c639d4190887510120f543ae970917f61a8473b822504fe0bfa5fdc7c31bdd1a8672194030d42329c6f78cbb28911a865de8b9125162ed21eac321291217243548fd284470c8403288750e32088c68d82f72d0104161528065232e051c1e581050f622fec4d980511b82357c1ea86a11a9a1f5432393372e120f8413f8e7716c72c841998b629cef500c73b8e43137a1d0ca018767194f2e345d98b290baa0ccc6534e77a3e6390a72fcb8d16d62eccaf88b0e9c87390c58f4bfb80ca21d438c89b317f61f9c6a18d1b1aa24cdc286ceed0f4d04161528065232e051c11189b300a230c46af83d5189604147658d4d1c4244ec28686472d012d8e5bb8b7f16c65ae45be4e4396da2dbc5b5915b160938862e194812535357e9f286831f4530c632386ec87ab1a043418d4c8447019443a87191366088c2e49337062649346a443138f364a6a111cd431045051e152831307aa088c0a38e77293a388472f86152d290d761f183e1029a055491981208447051c1ea82a500ca465c18983cb04461ec43eb916b1b81088e0a383d5054a01948cb831307960d743388c31087a0be417a8dc110c628345058cf31bbe32c41118d5f0ea647cc7104d5f96fe2d3c7b58b2084470244287875d10920faca5c91d904463884a248e5e8447191c274822298ff218c6558848988f0a7474d4c3186ba19c40a383d5054a01948cb8313079620246e08e211cbe349c8f98a0c90130a743a9905d09210d760a383d5054a01948cb8313079621d46188c47087a0bd46e08d5f10121d4c7108e5f293a47cc63f835d0ece4d445964d5f887a390c9bf4c479862051c048850f07aa0a94032919706260f2c62591232986311c6e08e211cbe52748f989ff1abe0d728f9ccf31bb65124a23512390ea4a6c147831b104249fc1f04c31828e0f5402882a500ca465c18983cb10ea3704618843d05de2074721c75d138a388472f8c7fa80631fc262944b06ba28344ff8bf325a62182111c08d0122298c3c58089044652aa618c065186202348cb88751896042432586a901d204bc7be4c479e82298c0444c3190ea208c18d929a8ac705340ab414787aa0c4c1528065232e448c2b18c31188e390c2318c4b0c8e192c8d5814727a5390e3fa80b7011e143c3f383d90c8e298c8d58087060e4a6a623c065054a0c4c1ea8c312246311c2e485c31c86118c009925b002e00549ba947b24ba5acc224951113bd390e8d5815307ce192c94d9233052e390c0904c47a32e21d462384631896202c41086470c964a6c8e5c2cf27a5311e43a95db227130c603282a52246158c43a8c4718621ffcaed84629863311c03282a5224621d423181990d5e0f2c1ea8313054a01948cb91230ac6370462384630332068c047843d00a21724404864b25364b547218e211cbe527407484c5025e512c6f789ff141a30c263fcb8d16ae2ca42ea8f68988f0194152919706260f5489183cb188e1ec43508dc118fe1f548b5ce211cbe5274a2489a518d21854a2d4c4780ca0a948cb831307aa45ac4058c469e075afc22495c8988f019462385c32bcd311e03288751042271489d815707c214367818c47003a0054286940ea2d7019489cc1531fa138867108b4ca2471a0434195e68ac70f54152806510ea158c8918463011e054c89c87e71fb20f640438647253646ac1835139a6fa17248d583e7255a0b1494d512380ca0a9443a856329220f5418991971896202c89186a1227235443ea913b2536039c75e51239cce20748d596b30f5a44ec16781208ac70f54152806510ea158c7be4e75970e2dd43178afc9a9b2a8ca3d862f28a5158e1ea8051054a01948cb8313079621d46e08563087a118c04781c3034604bc323864b253603a4721830709220fac164881d148f1ec490d45638ac6202e523832a8ac7312c2b187b10d4231fc6a8880b253531fe7e0925b24de483492e46a1811e40ac3f34563a6fa399c40e85c3234a054c0a68fc124b6005c00a925d155612448fd89de87ab0a9403288750e4e278c1528065232e21d439394bb0ac61a04341916b063e013c1898d4d087a293c9dc82f507aa399c13b875d059e01c40a683e707d61a845a78b87164231fc73a46a18d421a726a6d19710ea3532860c2cf0441)) (q (ReplayFast.packedGroup 6 0x2ee43b38bce97f7100c61e4bf189fe14a25b1c1b508dd27deaac841905820f9a4d1c9a3238d27b68968c1493b7100c82349cb8c3e2e4a4e2c013002e00f24d1c17903a52666574861f16c9261e3118b70924b187c573489981aa17ba42cc61b1885205630f8ae484cb2d2c5b08bb115fa2ccc1328b9690132b9c5aa861f16a11bfea3d861b158d1a961da8ec48d470dec67693808d4359245a1469d89e208bc1c980f32336368a320cf47168d097e359825e8c1715c42e846039bbe07ea2c8ce1910bd13a62ba84e88ac720bc082452396522e3474c8af288c304ac026418983122e0a1eac2970f161d4a1cfc47b10850d7637f881e86633fc4430431385260f9a152ce872211087e3da875f0d6607863a094fb10c106fe3098b9083670ccc59441898f6a2e020abc72b077e49820a3d61516d9048e43a9386820b20c4075c065106e0414075839f024606240d9868110f20ec476a860b17ce07842e940eb80ca04140758157021e528439285cb076237ac340928d08fa051a0abc06501d621e40828ef702ae269c20883b127924db45f3849f06c248cc0e683a507cd055e03280eb10f219240828ef70796055c22d8459043e288c34085bf0d5e4a6c0e681bf0eba261ca53421f88b2116c21e88791dee2f9c1c1821f0d024a54b8e801500263f0492e83330446007a10fc45908b610f423e85bf1346005c00a80132a91055e03280eb10f2041442c8157043e1a043418a23054a0c1c41f93610c8e4cda183c8791dee37646cb42a58b8a1a8c99b83191e7a01c210fc0eb00ca041442c8157043e1e943348c4b0c8e4cdc8d283e102a60534050807125b65bb4b3282a51445098e4fb8afc843f019461880ea837f29cc02690ff17862f34a1084bb08c1055e03280eb020a051e43c871f1dee191c99b91a50d4a0f840a684d114b601c49a7900e81d7019408280eb10ea1c942e5884302ae051c7bc94910d02438a0abc1570d06576a0a3c065020a03ac39281470e4a51d434086830626098a0abca4f1132118a0a3cf8f0c8e18f48d240eb80ca03ac0a381bf087a0c1c1988649043e52747cf83c302ae283c2c88e590c0622949068b14866303ac0df8307020a0194324833121920d748d587ab13320b148ec435d8c8e0192198c71f0a450c1e03289ed0c820cc432391ab0f5e01ac18391ca837f051c0758065037e0d7432391aa837f051c0758065020a1c7c32481bf0a46158c2e284db0a660f540264563a3562ff43d545238dc21b7c108821909b642a21eac0650c8e3d4a197c6b90e85087e5e18bcd16c22c645e485231bba53820dfcd7d2d65051e0758065020a1cac1da88431ec621ac5398147037e43fc632414781d601940828f630e560ed4421886b14e6087c0a3872b076a210c4358f63294e453465c83c2828f051c032421f9ec61cac1da884310d62e5c5e18a59153a2eec5e68b610baa4bf43588449028e2f241e18699141a282c27984f519e625cc45e92891b29051e32396b281d7041403280eb087a1a7410f81bf065e19240a3432f80ca0414075821f037e1a7421e89ed14e61cc437785d50ac61a84404832f208240945f98333080627fc4918ddf12e638041ea86b103fa2c42404c75d29151a8621e8463011e1f9494d82970d420cbc82090250bf624c2350c75d0ea5087e34e80650c924ff410f94b902ae100c958469d81d610f403286490d3a1cc432086a08e632f0c5b08b3316324bf42a183330d5b08bc6cc469d80ca192408280eb087a06fc9fe869d0d430f0c5058cb110291a7603280eb0c8355ec198c987253506fe02583bf2a7e118c04881be828f529c7cf8147065f21845058a0f1962396442494b902ae100c6b28b2e82af4f745ac414797862eec5e68b61166642ec58c40eb81d601940ab864914e61bbc2ea8147280648745b08b332a16148a0a3c06502ae19240a3829d01d63acc10fc6ef14e60cbc4fb914d183a2cbca008b2a82af051c046809101d60414032815714e606fcb36914d0dde1754198821e8ac759b48a685cf141a555c6ef83d50ee2229463f8b5908062caa1eacb571766367c5944331853a191c4ed41bf8e56012ca5d83bf23821ab48e341578c9201920a3c065020a051c32480eb02ae19a40df8a230d02312c152966506620f84149929a86630fac7cf832f229a486a197cb6108921a72152c5bf09f64f349ff415780ca192407582a514461a042a68c4b02ae599475396a70ac646ba0abc06522f63bd20a3c0eb020a01943248a73028e0904b36914d0dde17540ab821fa806529c7cf83c3141a283caab89731cb20ccc6b2415786620a9451186811896055c753829f065e07ba0abc5bf0d02599410f84fb1e0245ec94d87b1052e0b4c430875d1971051e032872b27e103ae03281050e3e051c075804d1efa055c04886a72381055e075814700ca1924082871f02ae09040df87310d02312c1ea4157828e0194324864081d7051c03281050e3e055c04681070d42055405e80eb1d0d1a8604680910d42022411b820b29551a8626890752535055e0828065028e192438f8641037e1cc43408c4b0d42202410590c902ae1b9477084db2d6a01c2404ce330d41055e86481568d432fc4268808a837f19243418153037d190615286410e610a96341902a828f019432481050e3e051c15286a102aa3f42350c6a10532) (q (ReplayFast.packedGroup 6 0x244046831d04f6341c24a47018772012c6ff85310a5e071c2b7860fa6aa4e4403844898772012c1b0860f04f612246ff460f877237fc1dc836304b208241b094cb009607340e0848d0266012c307823b0e02401c2dc85308c1f090c04882fb1cce305430785111957006c0844c0781f607046964a678e121b7a2d0c5950b421aba4d4c0ab02d6301a487c4dd1add23de1d88f3a91eb1c7c970469f81c60edc99081368c1b0cac17582ef07c1179e435885b0cba44ca2bec361235a038c16780708ab73c7465596328a37041459e44a588060c34818846c88f3100c2248d8326a23f0c50242f3a0264512034cb4900d22cc2150d1430dce086410882a1049b15ac03842018c9e2cf20c3c11b0c2100b60168201030e2f3c1268b85179619c45e38dc7141a376c4fe8baf17a218ac313868915f62dcc4198007178253846de8fcd162d09363278bce830f08040168187179a27f45d68f3123f6061e100802d030e19fc32289fd2991061e12682010ce2061c5e88833000e58444878edd07060e54179862915d60fec58342f395e20fec58641878ce2061c3148ca5031233f20c3cf8d1d3e2c9a0c2c187030a0dea126c2010ce2193c5e48bb10f6a18cc67e8b7507160e5c26e955c840308045e78649178e2f2c5dc86711b8e282c3598a9914aa2ebc1268b85001e1ed46e38a0b117a314c8db8a0f1cb22834679875f0d661fb456d86cf0b5613048cf81dd1eb109365dc8bc7179619c42f08baf0f6a371c50588bd236e283c72c875f0fda16ac2d88c5915b5080601684670ce209345e48bcd04022eea126c02d0c92193c7aa969f08ce19c478582018f6a371c56d86b30ebe33f45068a0b141e5adc67988bd1cb21b3c8db8c530fda0934159857d233e0b5c68241bd90662e4a016c201005a0bcc5e78671037a28344918bc717821ae432488850c9e11e46b1860d170a2d241f592851662405c96e8a8285e700b4100867105e62d847cf939c85e70bcc33f8671037a283467586452a990bce338888508f218342f3420185e62f2c5e6864f04010bce33882f3179e2d84a5a96ea85e700b4179864f0dd619c42528a5515322b645c28bc72dd22d7c5a49607141a282c5078a131246377c49b8e591146146c442867f0d021a0c5ca88c905aa1a7c2ad48958e1630c22adc5d51bbe0cec23b8fe70d82156a34fcb5f07064b741c68b31162e18f638593108ab71ed485d916d06f603d444a888911fa08d41868dcd02d2570228dc33b16be5ba43628d630c1a0fac59883cf14ce4b741a888f722dd129632786710bce1834442867f2c0e2834675954c86170e4486142f3805a11e434f8884805b47cc0168bcb04032e0c3148617175a19fc5c9402d8ce2472c33891f3005a19fca3c869305e608045c28bc716922e543598f08840332bc33886b30ebe581c3da8adb2d6e28345058a0f19fa33cc45e8e5925ba1b3c3a087430fda0934159855b03ba146c2be8049040223d44bc42f38ce212948f9802d0cfe19c41798a5515322e145e396e916be2e54359875f1b8e2b6c4f585d52d6e2834505800f129e13041858cf313510bce8f9802d0cfe32bc33886b30ebe371c3da8a0d19fa33cc1c18bdb24621b3a016c2f30ce200b4252cbb920224e745ab402d8ce200b41a28f0b0d6612945c28b4915b6178c23b44a58ebe1acc33896070f6a2b6cb5b8a0d1416283c67e8cf3117a396436787410e861fb4159824d1c4e156c25282870afa0804712853a805b3c2c89385e716be2cc45a48adb07da00b22f3cbdb1072279c648960685e7221431e82f2805b179c5c08a9115a22f1cad08bb5165a30fc199802c8bcf179c893cbb9202255c467e45e78d66449c5c28b311b8e0ccc96e8a0d1416253c49185e706a5449e5ed883913ce32446e3463d8c7a307c93f9126a43b411c5c251f3a3e647ee3278bcca3e719c432791cb979e2f245b094b51b8d0e3e1c78afa953f1e2c54f881ca3370b2c168849aa2f7005ca72516b8e1644521b9c18302c20dca8a6c76d0ede22ca4efc017002600544ef4047921a25ac02349a993520cf4965402d805a30f2845c1c12115452e11283808243550409051398f36207a569cad31751448e931910983d2090a883c38b164543fe1c58b2ea1c70b0415150c9842e0ecc1af50bb86161d943f743098eca0c243f7505d8c2e29f2823cb73098a2ee2807d30f169d0fee02583fa9fff315c10a80709fe31e34a6e921482ef125c24e933726aa0b440bb84389fdb3a5427b4fd397562e9c5938e4d16193f46aca8b7a9f1f0c9c40e4f79901e0bac3a94f6b86a62bfa093c49b024e125a79ec92b24493c06025812e9b8337043214ef5809609da770c70f000d3b563d393b09d971c6c9704ec59552431c5524ec1a3ee2d02759c04b238139de93f93169ceb2eec68a8bc29cd714442944e43a5ba2f6c5984e2187160e5c5714e1997922f347918bc29bdf090c13a4deb842a09d26e0c597096e231a6cbc3b91d81365610886e69b0f2f3459783f9168d31668838c59233d35f627f84b89acb121c24691c69abf01bc9924d4d87aa4c926a1c2191ffd33b6319947a99770c94109827c994f013c13b4c65841e1b821b3c0e106cd312e5de8b9116de57c45894c3187664c420a8c151118d096e191849504b60b4a36bc6d7016d30ae8ab80b6983b07047354bfd978e) (ReplayFast.packedGroup 6 0x510c41989f524ba13742445265802a005c0098043007a4f3c54b85cb0e1e14c2676c6451c1527160038e0a8ddb01ac14b92f68d1f1e4496a4489958e2324346868f19da232400b80150026010c37688392a860e541c5839713062aac2448aa28ddb005c00a80130086271433889e719223bcc78789df1302319c431925b087a499426c86eca21313ac30848198096359c1df89a3011e02348e0881925a2442413e4d638a0a1842139c17f0cd9024e050809304e503f602583b301fe03f46b180429e874bec7a15267875a4c42930c57506ca55042f68666a4af20c46ec81cd27ca3e8c04794e8a49b28344334fe18676493492b8619160e3f845bf525795ea3f84570524d96123f845c741cfa382023c7a286af02f2073a924c59f0a613bde43c8ef6854f49fc0bf86e70aea12d41538070a3a7069409a4d31a3a634c2918c5750cd5489e8859630a41f01ac33551fb9922319a8f9c61f15ed472e5aa8af11b4e2cfa893cb892247187c5774de39bc62dea879c5631731293e1f383e1033e293a85dc43d07c23fa622795d09f9b2e6c5d28767173d3d4671c8b889e133c2c5bc4ef997123b465b38e9f8c462bba74ec091065514de19985369be3448493583e28c07319c2248603141914de1f685371b1935965a38b411a2e2d0a616cbf72ba22182603cb2716aa11240fd49d790c226462248b5292ff575c03847738ee6483a44ac22f244920360fe8771221513b627684ef17dd128e25184f68b731a149b3441f90b6107c51f456f88063fa2296d13d24fe4d22272d40b27d90d7602583b9047614c4a9f84ff26ed088613d82790646088212dc0710f423a72020c04b077208ec19493ad24c6401c0e08041059e0b04166953f04b50106025803f06520ee49d6926304720d740e080710442139402084ff09a214b42b7908b093e068c0bd812c8adf203453344e587720344603435d80da01bc2e3822109b61e9c1ae852c84cf0ca496841578772012c891827a807f00fc1dc804b0266356c7848d9701c2034c0e082670b7213944bf81570ade055c2dc803f1b2e070402583b90266038438b88950476005c932456f985a47042978c150ade32ec0384157807e012c1dc813301a6099c6cb81c10b7213944bf80e11ab630b401f8d9700960ee409980d31ab63c24070815704ce16e40e084e512fe010c27f91c1040a3b4410980710b8e1c024bfc61109fa510a2dcc267007e4d9c4bf8f0900961c5c28185310b7201c4109832324c525fe048803f1b2e07041dc804b12fe1cac6b38d6509264cec7a8497f807e012c1dc813301c2356c5e8426782ae012c1338f450e461ca438b872b000e25f65d28b9d173615564528ba084cf00fc6cb81c100960ee409980d31ab61a3c272899100960ee401f8d97038213946ad868f1e12099c24444e5841237c400a448980960ee401f813301a6038441984890e56001c4bf44899da24992133c68f003a20cc418868d000e08149d283f482af00fc6cb81c100960ee409980d301c23c246ad84271d3e25f40ab848904ce43cc038448989fa13ec3474157891200fc02583b90266034c0708f091d3e25f46cb81c109f6005c18e84fd1ab61394683815717a1139602583b9007e04cc06980e11e123a7c4be84fd1ab6365c0e084fb002e0c74213812710da2f42244c04b077200fc09980d301c23c2474f897d1ab61844133807104260c8c616926284cf133407dc5710a5500fe1dc804b01f61224391872b000e3be412e80fd1e1213942138e9f007e13f46ab835f0232084c1338071092a13344eb85550a55399e2bc866689cb399c27289d79df203fc07e80fb09121cac0038f0902b20ee402589d7063a0be41398d89041201c401f84cd0a8a544a4ebd0d108ca140420883e7052e0a7c038803f099a275a272ce6709121cac07d8ef90e46097407f80fd0e520ee402587a5217600fc7e682092986139421a8df121a229cca6786690b461a147e150bb9e123be412e80fb09121cac00387230096007427e85550a5613349aa807104263624ac982429e130ee406e8567838e37fa2aad4c30972159c2c785549ccf3be407f80fd0772012c7848fcd09fa14ac9d18e66a02f2f2c5e08c0f178d399e1dc8e671bfe071c3074e678772037408c8e669f9b00fc1048df121a2140429585b92acd3c2677c80ff01fa03ec1dc804b1e1204640e38fcd21a2183c266803f041237c27e6c0912646007426682431b1201c2784c25d09121c8c272872b01f61ca41dc804b1bfe037473384cd14e6533c7848fc38c52148277ccef91eb303842f7857529953be6244872b0772012c7ac8ef9238d3d66244872b0e461ca407d83b9034607046ff80dd1cce01bc5e88a3f14e6533c30b86ee9e1717545c44f098b8a2b3c2954e9f8412109c9f3448981f60ee40258489011e03fc0e08ed1244e3a7c00e92669d3f0ee424481c11bfe037407f80fb0096023c8e08205042615c4038470194e6148430986ee8913122407d83b90096038406980dd0232358c78a87010a5e13f40844d63803a082473c8d47002a042428092648e033c54266935500e20c8c6b140fb8772012c38b823b01f64344281870101a620cc08440fb8e2e0ee4025939f01f6068c0e080871bfe13fc06e85310a5e15bc733d35528ce01c211dc23b063a09ea712c5030b7214b26b1cf511a5b)))) (q (q (ReplayFast.packedGroup 6 0x35bc5c34df797862eec495892f19ee30d493a8e750c7212ec275852916e9337e1998df719be308a946c6b107ce11745a58d29163237a461a849f076224bc29b8bcea5170cec8988f46a5130f9c22e52838f621d74937c43d1d9949ae3a9859b0eb130562ba85ee8b67198499a41d580961caca3285b3003607540478511182949a65b88b7516d622945b6526587ce0f840cf84628c17182c8e0445f88be216a92ec56316f1496e3288104a4170f8c9a7817300e1036606c8086a3ab4cdc1f1517b820a2e726f6c3331bd945c614f83e688a31f3c2288860a25f4e6c5e74be589c62f94043507ba0f654d2846d12f15f63dcc9c78b7310664232897cf73271e20cc83d50a78dc21b7c10c84df00e127864f095be843b0b3c10e46d98db22bec8538b84a1e718b45b350d788b60f82868c7dd0fbe004a803d2e505ea401622d80129f8301c4333832327093dce41994f49ebb1ed45e54f5b8af23cfe1d68f3b26aa25fa760c3eb12b53aee99b845b09351f6e3ed87d900253a161178dd69ce721cc64d84989c632d0c5ac8da715e916462c88bce9c170afc1964dfd86762cea6adcc9117fe3c3c3008f868087012c021423d83d208f207ec4fd01f930de6e78c370a6d33b60fb800514860d440b58f7299af1c8c6184ccf806e00e491242e990be0ba44314b698772333a555c7231a392a6e32f87a093870ec44e14a23a9220384b3492f294231e344f6c6df0aea263a4f5cb7115f2359c58a47eb8fd611d2317c62f16cd265e32f89209083377c4b986b11d811b8e9d58b82862f0c5c3758e7d00de44fc2e886e306be575c167804d10b620ec8e046e38dd639f403785d1234620fc8e043178dd60c5c73e80db227e022c420808726760134106835f0762193c2f68f4b0dc620f442d46e38dd61d743ca949d0dc63aec3758a111f3e28345078b691bbe39643f695a690831bac18b80e3227e133c27d8e7d10820d7caeb82cf009a216c41d852e9083133c375808b07620ed48d1852f153621042d2885b12421d74739938b1c3e30b218bd13f01160d841b2864f0bde468c73e8663099e4c641068841010e27b4047815b2d9d039e0488462811720c45518b8901160c5c073841d1bfa086473e4317944621ac5518aaa8117288c4358aa301ce21a4436808b083a265c4f5843d062d27ae0738019083a333405c8ebd1e7d0c5e555801b0032036c6fe83611e7e0ed403782cf058227dc527814f08c602442a88757062e2e7c5d0924b1426228c58589eb267a2bca563c56310623d72555cb99152f184c5bc486590ca04863dc8ba081cf288c045841d10a62a8c80280e71cfa0b048b840e7824207ac16080e702fa20f41b040e781ce01c41b08f3f0aea210436f4a23952e288c551c64f0ac52a5e20e885b0af2260c00c8a2b124201c488b80b9263128ae035817d1e7d288e20e885b0af2260c80282c51cfa01c4090817d03d63cfa045c41d076e44f41af83610ac6037406989df058201c4045857910b5022e20e83b7227a21ac879841d076e44f4044c563106227d2043c08b0112021c00949df883a277a4facf5b16f127967158b8e932f21b44cb8b5293bf4ce48dc499790da193c4cb49c59e8a30524cbc56316a5260e20e885b18f21e843d181732a8208446ae49818ede102442449438eda211a409d04318251bfe1aa835102d60af45154537872a08bc92743319a4a1f342c486f685e720ac4138de910ba4eba049c9e717fe08bc1ca89ef186a1bcc414837d06f2063c35d86f72166330431080f301ea44d444490d71c61010e2e587290a6100f619487291d5d00ce11788611b322834414920a802f1c944178818802b0ccc179401380660cc4551809322f6004c00a8017003e20c49ba803d29423e8c37f40338026005400b801f138a20c49ba83311546024c8bd8043007a496c29b83b7077e2aac7e08981158e186c339947b0e4a14bc25d84dd132e335c409801f002e00540098943006611a4417925c9303007c29b833115460edc5558333077e3f041c1925b0892004c00a8017138a20bc92e822f06f2377c9a88d5a8a6f496c1988aa3138a005c00a8013007a434409a81330a6e05d44f2865903a50cc6049917b0026005400b801f10624dd4021803d0c46187ca3d88c9158d024e00f883126ea27d4a3d83310126186c3118ac7154621ac43c926924b614de4e28017002a004c01e90d10266038405f89db1555024e19889f528f61fa400f89c5002e0054009803d21a2401c421882f106249743f2937509e21ee430d8623158e2a8c09a81331f4603840d580bf24b6118c5558449070a3a1434c822f13be14dc4c189810e42024c74d433193ea51ec00f89c5002e0054009803d105e20c492e93750f72186c3118ac715463e8c1db83bf0cb2496c5558fc124d2112419849f58fd2007c4e2882f11ea288c3278e0a938b007c41781051c152326392912e8913037c0e4812e803f23244e280150026005c244801f13ea510c419867124ba1ee467e49f591924dd400a80170026185c4fa8ced152d356e32c89e4938b27141c8925a938b0e0c00a8017002600f4868839513060e5c1c58aa3155604cc6ad803f01c23b72244c8c9091220cc9324489938a23242448017002a004ca3d8633158e4f3c8ea94428913232400a80170026010c01e852f0a62172c5638a970c52) (ReplayFast.packedGroup 6 0x19c47a9086a027404c8b74067a5ae2c544178b5d176e43dc59783b700ce4b5c422882f1086220c5d092db8c8a041287bc38d066643da033cba100ce041296bcbcd23e720bc7d690868b6716cc3318920a32317ec431510d99da36a203dc07900f61f4287bc1fd18bd3486690835098bf4d442018c5ea10f04145d04fb181c245527b5c8312c4238644d98f6b002e3ec27b5c8312c423dac8f95083a07a2ea27b5c82f0ac61f0c7b5864517513dae41787c31c3226cc5ac9087105e1f0c70c8f6b08ce17c434987271032187c57a4fb1905e3dae30d81469e1b0ed407094eb27b20d8a400cb8b100257e270cc563105e394c56dcaa315b620c43778521294e211c4fc8c911c312b6e5518521294e500c56d4ee58c3e098a729c6450ac5386633996c895b72eec55185e115b620c4a0d4adb979a2f0ca788bc9206e2b6c5068a0b141e376c45e8e590f7638643f685b118b136d66da86d49bc71f6c381415188922c72072c1510c8653e407241518036023c0a84be3876a2f8a6cdc6191711329e73e87a323210be617c824095bf1ee46cd40338dd62c7457f9041089200ca563c33308f30e6423c480d87322fd4201880d13fd28ae88686ce93db3c345b04869828a0fa23cecba717561d7c5d6470d9bd22c2a34ec09f167d18d657b95f715e9149631a8de28a2f4d5c97f8b1c801b145c00685251af22de204ec69d16450036292800d0e4a178404e870d0a2e21a40e683bd255d1c3600685e12c6d18be21f928a8a2f1494006872516ce149428b883110de2e2430d8b988a2f1494006870d0e4e27b45cd8b0b173a2d4c5928333045e0e3428b916c8c1b20ac4138b6716162bbc34e8b9c8a5f500c4a74517925e30d4660892b19ee1ac41178da303fa4ed428b8c868a4b0034386864f02090f060018b3c873f023c04687e685db2d4c2218b3c817b2c4c58294451611019605e8086801b00343cf8e7d13da1e1c6b588310a5e27b400687870f3e35ac60f88311cfa01944088cf502fa05cc93f879d10d220bc176836123460ec4195809123821bea176cf4b1e120e7c17686fa873f46941cf860c813b2de43178aee80cb003467a817d0f3e39f44f687871ad649fc3ce883100ca0f0451590f7013a1bec00e804d09ce44da1e0c86900ca208c006879f1cfa307c41889ed0f0e35ac67a817902e649fc3ce875d0a5e2b1c4188f09105e500c1e087e705fa0bdc743849b21764a14292452f90d2420c37d4065801a1e7c73e8c1f106227b43c38d6b19ea1e7443480650a5e1bea1e0c8311e1220bca0183c1093e2b7a1e0c82f10623c247a5940307820ef456fc0e7234a4a147f485259ec214921e0c831105e0f04b84849b087a53641f3827f22f61f0c43394fb065d14be006879f1cfa307c41889ed0f0e35ac4178cf502e649fc3ae88690b82420c5638a2b21ee007402685110a5d2b1e4188f091e9620bc17683e307ce10f413f882f280614945068a0b12e622f41998b2d25a61d0a292c8311e9620bc43384e9973e1f0c5ce42eda8064a144b98a0d27aa528478e4109889e53f204ec3b506c101964188f091ad63d2c417817d02f205cc93f809d159e149400d801d108628ac7728065270e4f52032d403078204bc08481a3234a4a147f48841129a283448f88671f621f0c350400d93da21a442d817f105e20c4032800d0aea01c464d933505860b3416492851fd2209440e8d510f6213a432786590bda3d2c8a882ed108643ac3ac83830a4a1f9c4338277011a28341e081d31bbe04bc0768ade89d315d427480eb0b96199a032c0650cba19845634065906220bc434885b02fe0fac4f680712266326c99a82c3059a0b249428825103a35443d880650cb219242e58f0910860e0c1768ca717362e74358882d129e24cc4d88c431c9e57ba420d285124621043504ca78246329a176c2ed04861f9c00e8e5280cb21a440e87b1250a3fa4418882f13da43ac03286671e96210c2f78383017e219c50689231bbe3dac00b835315c62c748a28b229ed74a143508c231ed50196417864f00c927b63cb871910d227b2176c2fb05da207205cc41d02220f9c05c816f13bd25be144891112de294a96ac17926094b2e0e6887b093d443e38d910ea58715e416784910f4e1eb2959cb130ece2c3a958c4d70dcd482e2bc927f24154abe51f842925853fc684d8ff124c13a263da8e88a55b0e4c3564e67a87e1bb42cd915088bf399c42d442f885e117a69bc86d084e34dc49045e7932e49fc2f352a98ce62c8a83ec0dd20f94a8e5aa8e51167d4a6636f84d500e14a5e38f928904b610bc87b4fe19d6a3f8294ac86b0bce4a4421787a09f433e8442d42a193061e3463c800d02fe0a82948ca9b10b54a3606b8086a5131e8c4bb4d719ae23982941c3a506c143de1db935a9a931e146a44df78932127c177832c9a6f0ec4ab4425b8e3e096a66fc6df0dc23e7452d91510b361d4a5f5c7d50fae004a3ddc7bb21ee1fb2409c6b10d6e08d2202c94913fe10148fe881281cf023c07347f5870e337a25fc88b097e304a3a5c78509221e1c3ae87b10fae1d2c3ea87d30fea1fdc3fd87f90026067c0cc927f25062eec5e1928d25122ccc5e18bbb033210f424f838319be2c645f583bb179d2fae21e8bbb17862ccc1c18cdf16320ee457e8df728fa03bc69b8a9d15ba057c93a8beb0976)) (q (ReplayFast.packedGroup 6 0x4042928721054a1e443c68785111a0efc97988431e96220ca08875d108e27e46489609291e10f4905488da286196c1528b99054a449a292c72125c10f060338af882ef2e845ce81771731088e19981219616088c5ce410182021e3415280d70f0a1d745ce83c102423b321e0cb3317862c6497e8c0a82ef414c5b34101981a04040bb8525078205dc0808c0d087a223406b82a522861e1443c81cb18221e443c78785266e3a9c24d8faf065a406c175952d0eb50f060bb8101181a10f444680d7054a1e448a1878f0f1a1e143ae83c1266e14940e59165284d0f0621e8c6b04e60f040e59427065a024496a867117c632e4b0441778f0a0404028843d111a035c152879122861e3c3c6875d00ce071c1de8c2b186231ac0bb849906020fac0bd90cd2b224564a914c6b90f20f02618c3bd266e20ec6fb4c2b911a04046068dd92db90406606843d111a035c38f81012c4a30ac6ec88312a3d30ae38f843d111a035c152878502023046942965b167904068a1878f266e3a9c1f18faf02920402606c8f52286196c1528b9916ce186c83f488d8f1a1d743c282a501ae2644398888d204a2d6458e8b0318170ccc1c386ac911b22345df8b2f162a08bc809488d8a8622340198b2a911b2fcc44689f887372f340338b2f15f22d741cd8b8293bf0a7417f48f79d6a2b9c1c98b0289f708440f740d781ae3d8c15287850eba264427d47e188922d4227dcba1173a1ee44308a0f1cb22c2c6e68b5281af277c7b1878f1ea646ac3c891430f0a23dc1d889a71baa39bc1b086dd016e035c3f08879010e0f9c1f1874d200e20c425c84fb0df52f8e5a58bc316322bf4a1d833b25fa4ab24efc78d054a450c3c2875d1ec649fc0be836107623fa45d089df1d9a2f163dc8b9c816f127c05b849893bf2f0c6058de12ad50a968a182a524b620bc152cbc50f0a55ec15287910f1e1d744ef8be3000e303442389ff13f2377c648932513c230c453f8c1115a630b43148ebe981b2f045e58b490f722f9665c8bf697c72f14abd883317a251ac26e94bc93bf1e34abd89de978b1e449928be3178a1e345f2882f179d2f963ae82a52af6211c4fc8c91105e2d24787883327f12f8e5e288372af631aa5e2c78d0f0a55ec152879122861e3c5e293251eaa20dc4f0961d299a20dc43e875d17ca2fc421e8be30772536a5f8c7b91d992f963dc95f5109231c44fc8c9110be1a549514be38eba071c0bb849906020fac8ac4bc58f1a1e14abd82a50eba2f145e68bcb168e2cbc91f89f910623244a0a9608978b1e44992878d054a04145e78b4917823b0c5984a93889e4e22543d0df060a3b3a0a5c14b010d29ae73c928d06c127ae59c8b212c4a0fe463f42a5854a29ac2b142a5aaf60a948a1878f0eba27ac42389f9192219c4431843d02fe5a6a53bc449169d29ae3c8932493d71e344efc79117622f3c3149325170d0a968a1814d054a05fc8b842a5a286053464f87910f1a277c043927f02fa0a924efc54d0c8605cc0aa80710a7e021a44cc4d117e11a7e0be8e7d0c9e036c16089de8443109c42d817d14d61e8416787930af235ac9898666840b15e424c849702f20b2c038410189a2021a05bc2ef26d9019e4179087105e2efc1028b2f04b2019c5ae8ba10ca2040405b9537176e38643588df50f2633cc9a88bcc820320bc5df8205165e019c5ae8ba10c8a4c348f98bcd1106404c421822f077e2c52033cba104b2088408084d709be20c46ec8bad00ce2dc44178bbf1726081432880710d3e450c5e28f9f28e51a7e12b8c65059a0854160808723b2583a110c83117263eb412c84bb00ce2dc44178bbf174202dca9b875d176e1e94b69822089a720c41de84d284b31a7c71d825889a707347d191d324ad09661028b2f13b62d744188259162a0e1c033805106662dc4b07964304d63e8c760925684b335bc26985ef017e096434fcfad1799134e390907526e61b7a12cc205165e04044ed8b5c840b03842f7806703b2081407083b7248644f45f18213010e134c0bf8070840b006400d88992482085c2ba8be483b303841db80510d3e2f84418895109be44f4680836282033eb4080806716e237644189642820320c45c98101181a2eb2080c82f177e2edc358806716e2076469887b117420814326932514ee2a1c98a81010c7e021c99b8312844302dc5499156840b006c615889883b338645d0406780ce2e8441781050ca20ef447a8bb721b22cbc5df86b10bc2144c0858ad5152a29441998d37196233fc4a78fb7162a27ac395883110da2e4c5e689af0bb6177487e92e503b239a445941d980962cbc0858a9514a2233c44780cf03b20d5c110820526f2361c12c8f6ea5cb07c40fb9263111e0c8ca8388b29f6f0ccc35883871f6d34de0338ba1105e041486c8b2f066634da86cc3bd264a038421183609a6f282c03383bd105e2e8408288f5176e144c5df810b15aa2a541a28d37162a3bdc025872b106238645d69415291e2e4c6dd9609087a1ec47c18c470486088269bca0b136224ac480822f070e34dc116833122ee4362872c22f120224ac4d88a0b049e45dc116833127bd34de117838721c91ea669b87a8a5af07a411f40679742019c6b392d7108a20bc08286451105340e358822f071a212c4ff8a0519e6376c45190911bd2344c237846d0b1606d46814067905e) (q (ReplayFast.packedGroup 6 0x433691b872703b113ce4228e5f17fa421c71d4303908a397c5fe90871c7621147528e5f17fa119c6b987e9219a3ad418187670efa20544d98a911c324acc70e84f3066607f47db90e4a19b211472f8bfd0ce63de64188e6e9cbf397c24490cd1d693b3e27e84cf21b9397e2448eb51cbe20e431486371d82386412e91129cbf144c2448eb51ae6421ca0189e913de279c61a8c912c76491472f8bb515923bcc6d78a191b7a19dc17288c512c217fc1b8c371129d397e2448eb51ae649146589087135618dc3148e191d8209746c989af1dce3b3a5b4c87b06523de2244cea510f620dc843875d108a397c75f85cb09120c9c5b444898912386497986311d8143e63b78ef3143243ec6de47c7a10e500c6b9963b135641fc7b38ecf0f8e2ed27bcc5cb2589397e2448f789ae7421c72f4b699d162092244cea510f6073487c8ec1091235cc979806f064e2da49c283eb26aa444c7084b69a10e20dc752875d108a38743998e11103a3c0c1f582fd093512263ae8ea5210e21ec33890f91d8220dc4228b691c3a33f43d8848920724bca244c87b0b92172c2e1873300a22074193832100e2004c0d2848896d31d74752887b039a19c41948b692dbe4e1421e81a710c6004c506937f19d6172441c935522270e2c6c950f9a1f221147e6867f0c2e39ba87ccea510f635cc3168ebe89e713cc6c95087908a421c4178bfca1b70c442395087908a421c75a88331cde185c76090d98c8a3f32402c1c510f620142e48ebaa10f187484350cd8c663afa843c8331cdd41fe3bd876d1769414e342868700251c0e3ed8d070e05409630f8eb4a00f17042984fad8d161a240094f03903a35443f34e5f97661d9c5de4de1ac4e13d66f08a16860720bc18144f390620ec4737810f0c463afa181c1691d4a26cc0268e1910ee1d744188e6f0c463afc39285cb11920c1c2cf881a82d320dc18183bf02d10c0e959884517fa2ecc181822f077a0edc6c98b571e06404a181c84517fa05a6752882f02d2048c40a949c82d320c47378ea5105e50cc75a8dbb141a284c6ef8ddb114605a44d980170c363afa0b4ce6f108a2ecca018ac9148a2a245da8ea51c3a4acc72f822f021e33bc5ab8f0309ea13cc8b6933106fe0cfc44580f7111e2fb48a6830302d13e8e001851a9edf0ebc9aa80dd22ce12622dbc87b0fb616dc7b74f798c7238627b7c7db00260c8440e4f6d8fb6207a141c2831b213ad675a8ba69ecf3d9c5da877d12253d9e3b787671efd3ad63b38baa9c3b3ad470e8bfd072a4aca767c7670efa2b446368bbc9cdf2e443b38b8c9c3b3b3c7378e1d294e528441781d91c753b3e75a92b3070e364a760cb810ece2df275fcb6f0ece2daa75acb191d6a0e1c5994eb5963239bc70e94a7072a2ff4a5081d916ea2e1c41895889d17001c7e64e6f9cde2c641c68b609cdf4acc737838d16ad34c66988b8c9cdf4acc3b3838d16b538ee0828fcc9b27364c5944e1d9c3a2c641c98afc9c3b4acc1c98e1995ee1d9c5794df590f64d5424c84970396375619380708ee722bc3b981ff0da9349669287cd21b5373638b80069b930e2c19991769b0f0e2c669c40b1c2131c60e6887b16d117f633886ae8a3720bc28d455b8cf2334a28dc55b0a3517d661188291bd1156e2ad85fd1b9a17d22fecb430ab62c046e48b4716361ab459a85fd15ca17d447a8b370c4631c22fec55b0bea361c47a85fd167d1ab63dc86ac9b93372458d85f50ab6373641888f516762cdc0ec94509b9300345a585f50e322d0c2ad8b01045e37244188b3b246e2b9431188f5166d372659a8fe9202531c64188b3a8ab717d44188b3b11ea2cdc2ad9450902b26cca5085fd80a2134a2fac5f5167e31c428d45f590622cec5a08dcd168619cc6fa8b37102a2c041178e191bb6344c30f85f50bfa2b946e48dd49c33146c6e688311bea2cdc40a8b01167619cc0068b4b0fd22d0c5a08a6d13fe283469e8f1d021e0e0c1d88b1b250a49f47db90fd21c9205639286931676206440a4df59062524a6eacb43045e2cd47f48f1d071a59ba6e6cb432cce2d2c59e864f0a3537265a086b1077a52845a396670f722d2c43687a91ace4a146f38b009b0f146c47a88312b55156e59e8b43020a35ac6c38aa30c8a2d2c59f8831167619cc2ad4d87954626cc5a596670e4223d44188dd928ed35ae78681048d5b0e6419984490d5934de8898bf2981b07dc60690f8913f1ee444f4d018b1a0b7445d4c718c8a2cf2615c7cf185531b67bd969698d711347454c318f8230ae225886098230ce40628354981b209c4158fa6897f2b2c36786cd03ee12fa605d143214d27ae91f89a99b9254f240cd4a110311ea600687a88d470ccc35147bb90524502252c6b10f75056601289a8802f048c00b41558732129206dc2f11ef1021e06d808682930524043414f829e021a068c0d1010d035606a808681a7034c04340e982aa021a052c0a5010d006e00d80e8803300640ac41038032040a4f2c5bf0a0214a2292ce1d1b650e6e3c682a51749035e152878d0f0a1d7406b81010a4a20c44f28ba50e420e6c0338dd918150e6e4f58ef70736302e5928b9d0f722d4c6368bf297c72de46cd8aee93d75c045bc49e593ca3d2cb5e884713f232442e749e59e965af442389f9192227947b3827113d527964f28b92911b3db45c345259062) (ReplayFast.packedGroup 6 0x2c340908b268b33158c4fa412b8e3e21ac72b812a8b2f4a5c94a8c948aa348543c68f9d0dbe454426d84d101223e540aa4461876e041499280e11a7644f21ccc0e115cd09ce7db89b08437469c3f241cf8dce135c043419f838a3aea0cdc19f003105563a987590b361542095c82f25b6039c5d0882f178a04ac2d28b53161626441868e5a8257327441780e700ce52440cd812b0e62073c06b8fa913da20342248155161d073e0df87a48257210c418819b070649fc51f86490cb2197c4909291058a3c2485d81cf24ca024404681c90d2204ac35741cfa806146c9458b0b045e2e720cdc84301ce066c10d86af08c214cc29884b3105e072441885970b3e073ca48806704e619644c78ace84e70e64398421b908609cc02691a3025620bc073821b083e146c04f80328437039c0338731043616642d083998ea235ca10dc7310ce2173c5058cb12c66212c6b983eb234e256c009419b9086039c2ba8533009a468c09580670d5e19742b58671105e286c398806f033635cc0198403235e27b410d892c84e73d140e4c82f10624702073c72510ea172c1cc80e700de15dc73040e787321fec39288751a9e52442e5800d105e20c408282730cda01ac0e48e610d5e039c3c28e1526fa16843f340e780d63984273913b1082007479580911e22039c40548418ce23c24348808d12b64df43d888409b2701bc2bc8e6087334a1c43a85cb0e4a210c6a7913702561abc2ce86710ff652444178831020a3c947848691003a02340d381a11f5e4df43d887e710820e643c491a490833fa4420924c8ff7353c39288751086172c3fd85ef025244da3fdc8750e4a20c44178d4f1086172c26784d91b262324095864525e61abc3fd8e158122023434847fba6fa16842a88f070fce1fec15f87589b2744b4048859f26f9353e2e588750e4a3276026882f1062073a1ccc5cb10ea353c4058824837f0e642f08e15073232742f0871f105e3764082883117323d240df4c9d80ce0e642f08e6f193a20bc0828d92993b20bc7b18105164a2e7c64e8b529c2b158c5d24c9d88923274b54439991ea49720dfc0671c2a20c43b081be824309145518ea510da2d4c1cc8991066620bc0904ea5954609145b38be7105e0ccc1c383bd1322048274bc0d300c93a2e5d087b5173d39be4178f9e9acb27bc4f38c3519222fdc6b24e49a1ee2d62262c4c51e3138ee3e987529c5f4a340324e1d8f6a46da704c427016e0d7a4e5c5630c8a0f045d68831139533163108b4c95cf0d8c10c8cc506c124965738a0d124a40a2573ce09020924960828ae70c8a2d545f0892495cf33cc5ac8105097617b4322864f16aa2d843398ae709ba2d5c7048a0b1962212c1f5836503e2321a573c105169a188c5738d6b03b138662788b4c9c13349c78e8863087a1934b594da39cfa10b473e821906ca39f410c86630f4217b43734ca7994e39f4327885304324984373480d914a20345884d939f3e2c2c5a98b9d061a2e7cb0c8e091b9d35ce6b996af08925afcb2f8e969ae73e7c1e18ecd141a1d846ef8ddb16b62ef47248b128a8722945ce4033963a2cac2a180328e63348c3984a1b8a36548c04f957d143535a61f583f907c2146a698c2fd2b5918be35886eb0c5e18345c44ae38ee247aa04ecb1f15c6027457f4d03838a004a50acbb51ad22eda4d5c38707262b8a317c22f0c5d26a63168b1e89e726a4717426d93fe283477388b082d3500c5d9943316d634c45d340fd90ea210a00bc84501fa2ff4843826d1c3205a46d18ebf09e65a8c75289ab1b2643dc9598831002d26ae27996a3108a112407e8bfd142a35cc843826d1c3205a43b38ad11522368c75f8ea50e4a26ac83f80e1076e20c4421801706c221d495983eb1a063ad250ac845210e03f471d8bfc84db211407e8bfd1d4a09b443a8eb50c3e3de2136c84501fa2ff47528da31d7e042c27990870eba20c413690251cdd09b639285cb104a210c13681ce88eb11d418088208f8f0ecc7d840fd906e421c4228e8b1b463afc7528fcd1d6a172c07e89f31146279c64889ef186a27a427996a31ae6421ca01875d108a3b049598e1d1ece34943e3844d027e218423987b114293d9e07e89e9196213cc8fe96a29d833b047b34fcd9ae613ccb5180fd13ce324461589e9196241fc9228fcd1db7113476d50cdab6a33ba7b3c2451ae603f44f38c9113de30d484394031a4a43346b984f32d4603f44f38c91185627cc45189ab20fe3a943f492592ca247746098f67122e04fc86d50cd81fa279c64884f32d4627bc61a9087280635cc6928c2b20fe11347b38d47880e384207ecec11071007e27e8501009603f4099813501a6070c1048d47003d3b0627983912d45368e4228da317fa18b4760863321b23ad27e6d1fd1ecd397e22691289ca747444254da39ef235cc8439403108a13c47e68e5f141a376c6d192b31ca63ad430f8f6b1c32393c0b44e5f89e65a8c84381051a7a191475a44f3908a397c5fe8f79108a397c5fe84f31d4a26cc95991131d7e43346c98d73210e500c27886231b4638644d88fb702d1444e8668d93108a397c5fe84f306063a946b99087294220c470c89b31cde4acc70e80f3045e48944958ddf1f6e2834a19885ea19b211472f8bfd1d4a0ec4866810f1d7d433675288451cbe2ff427988311cde144c86686231c31))))) (q (q (q (ReplayFast.packedGroup 6 0x37d620b920b10b5338655a860f00ee01d4039805700a601543108639157a2a844198fbd0e0e2ac4646d30f19c24962383c60f012a2a946388cf115a9099e3078095154a026403b807500e6015c029809b00aa11245588c8d04ce2ad431986210c721c1a646c4491562183c04a8aa5013201dc03a807300ae014c04d8055157218a430b86310e0f2b1455e8aa1106631c47de8ad50f72323441c426788922ac4307807700ea01cc02b805300aa099c56e841f1af22b1456a861d10722af44f788331cb21c1a133c05500ae01cc03a807700a602545528d2b1efe11245588df5158a18dc30e8aa1157a0ee44198fbd114a099c56a4df580aa015c039807500ee014c04a8aa51a563dfc2248ab10cae4cdc1f18df5157a20cc7de88a515aa482c5b44df5812a2a942f8862501763b1c5504d2b8e464b82481c14900e1107e439920b083d183e86c89030c1e436a4d0c5791342486a181c87b065227a44f38cb11922218442f843d1a5637d424b81c507d62fac42483031a371c7468d460f8c1e43661c88ab0a18f490c10992f28c1f0e0c04a8aa5218e2ad43168ab907162aa4819865b0cae183a863c095154a0e2c1cb8aa9007e2a8283fc6571e7d240e1c58aa8812b240c56c839501291c1e7de809901361ee43f8409580e601d402a807700a6015c3838fbd013202544818ad9107227bc6609670a0df1ee4762d11b2041240e4818add1caf2a8c56049038e0e240c72b8ad500e601d402a807700a6015c7de8ac1020a229447a8ac89caf20c455e8707156a395c96d8ac09caf186c562490392062ac472b8aa900e601d402a807700a6015c3838fbd070e08bc76294a110622a8455e861901e62ae491288f512563edc7bf4ec5956a41bc311861b154220545624e5792062ac41228fc7156a0144762883109a6395a7e3c3b1021d240e1c6890299f30414560490392063216224925892072524481807300ea015403b805300ae1c1cb398fbc8fd718cc5624707a1361c1c0f8839519091c1e02a807700ae01d402980730e0e244c3f58aa9105e2b6467c8add1f8e41fc5644fc7874207f49c18d0b1f8d41fe02a807700ae01d402980730e0e244c4178ad90fd62aa41d08cf915ba41fc56a8ffd0eba20bc56c87eb15520e8467c8e1315b941fe04c809b0ec2256a67cc82f15b21fac55483a119f2431c56a805500ee015c03a805300e61c1c489907f0e12385267cccf915aa431e1d0805500ee015c03a805300e642b47bf81fd190933e61d0805500ee015c03a805300e61c1c4898cf920ff01dc03a807300ae014c02a8f7f218e342c7264031806249da3f5d09b072a1fac83f90d8a06718b431c90328fd71c1c8898add06ca0fac21387eb1561444e02a807700ae01d40298073122620e44f48cb106ca0fac6ce88491dd22b243ae8ffd15a9421e00b8e128e0f1c1c843882f15b220cc55e8395190a07c430e861720fe2b1455c86572a4d43e632b9354a1b72b143148637157209745504cf98132026c642883903e227bc3708e5919f1421e558882f210e2b62383caa900aa015c039807500ee014c3838f7f03fa436a4adc95b10711c1e87c87070dc20a9456050f9955207c486dd09b0742321641c8c851f8d43664198abc8aa348542ac92890f1a1b7c7ce85511cfa54b284dc82f15b1423e2b58758a10f0e9c04c8097107227cc451844908e53b16562861b20dd1fae41c8ce124ed1c1e02a805700e601d403b80530e0e3dfc1228099013620bc4198ad9157a0e543108ab50e1e2b5441c89ef13e6396466088a320421fcc7628fc70ee207c456e87eb06ca41fe30b862520672ae40708aa08fd7025c1f584270fd62ac2383c7070e122b6470acab510663852814c86110be064c8148a8115822fb2814c6791711409665e830e9f9b53c473a4def84260f4cb008dee9f6307143548beb29113e561d792ca9ef3153ca1f929a931f0a944c74f67864601c27a9c6df0dc2137c10a865b00e13c361df80e1227a3c342f7817f246110ce4d9800d1e1a194406a8433092201c419283d29e931e6c9794f2ba59649fc6a84f258c2e2e22788cb830ee22df2783c6b117192fbe54c8a5517dd3b063108b889d7f137c8754ebb984608bc8474ea583e21c6432d8c5693570d144d5838915c1396e1c490331e1d395e55e8623154138563108abc9b4f21cc7b84d73864221ec0e692cb093a49fc9bf466d80de01ac3364d4f8e56182e02581570122182a69dc4cf243e17ba64ec7271e1a013c65d4c959466004a645c2c117c703a41f34a1b82a630a2503c54f1afa281a508c52b0a66141400348518816214207dcbe10bde35bc026808700e213f407d49f594ae01924c7c8411a39256e64587f2925b100c70848418e12001a1a0c6b706822532153cc791422426c153872318a1202e06a85ee8ff700740aa47e58eda43e23d4c2cd02f601c2380c82f12f9171641781050a872e8409081050a85166609083b10b3221e441781050f5225f22a1cb9b0a862e922ccc1210b3220c441787008b330ec443687a8824320c4090856317c5165e57c8b5d1b4e2e4a0dfce45172104ae2e284db0a650486090871f037e04ac4178101020a1b8436f84db09a23d4c0aa8f9d1f2a02448a8412b905e04840df871f0202041437086df14b6136c2688154824320c409593d50256165c03385130b32) (ReplayFast.packedGroup 6 0xe401d87b9210220e22dcc53d0ac720e454c4545873a333c49989f3261d14f6082883114f904160828a808917333c53443efa0c2085473e416f90ea035c844881b0b8645443a84105820a2a640b7861d150905be0828a990c8a380a082c6eb020a19140b78a850ce60fbc4c28a0d1c562a54245861f14c1122e91b8d3d14e10fbe54286730dd6041401b803b0c0e20ac30d861f14ea29841f794a115462a5447a8a9d114a2a221f7c039006e29c463384492c9d05be0b78a9907de2a543928a750c2a29e4540864509150fbe1f78a8902de2a644528a9d15462a021f7c16f15321c7c53a83ef0917186c54243ef82de2a6438f8a750c2a29e4133c645150105be3758837000e2a0208bc33d223d02863e186990952078204dd2a9164d026614f8297029e05142a28070812f023493240958fd2358403a40778e5246f203acba1001a2e8a039c1c12572365a02bc48b04f609f411c931a80ab158c4eb4053814243043a9403180622b6404c8ac1020a1914029809b02de2af2029c09900622b645508cf900622b6404a8aa5077e099c56e807300ea015403b805300ae02647de809710864e1c3908116812f00c456c8095154a099c56e809b157a01cc03a805500ee014c02b80991f7a025c4d9887915aa2b14452861b159223d455a4097813200c456c8095154a2b046b58aa91562099c56e8403012e0e142248e5284cf00c472b8ad882df187c56241179efe229456a409b806220c456c4099a13600c61338095154a0894307805500ae01cc03a807700a620e44f78c350062244c6d78acd01322b544f988a3190a2ac419489e717fe026c08b843d06f20dfc1998aa9082220cc55e861d01e62b147ca8aa0822f099c112860f00aa015c039807500ee014c41c89ef186a00c44898daf159a27cc4518c851562026456a8095154a20cc55e86250c3a2a846388ac48137099c112860f013500c6307883913ce2ffc13382250062026e9278aac8063045c558805500ae01cc03a807700a600c47bf860f04ce089404d8fbd27661ec40f6809915aa20e44f38bff012a2a941f7843d26f20de47978333082a2aa41f3816f29a50fbe02a805700e601d403b805300623dfc3078267044a026c7de93b30f623d046238242822f183c1338225013607b441c89f31146279c5ff8e4124ee16e41f78aac8137026456a860f107227cc45187d3012a2a944198abd190a18745588ac5007a338204cc60f00aa015c039807500ee014c0188f7f107227cc45189e717fe27bc72c809901361c1c3f9875d0ebe1dc45688add190a2ac43078267044a493c55687b10ea60a5c525853c8063099c307803115aa256c3f5811715a220e44f78e5920421ec40f68752822f00c456a807300ea015403b805300ae1fac7de8267044a026404d87b3022e303a3f5ce1510661fac55e495b8eba00c456a860f0132026c4ad40318c1e025455280991ac62ae46468ab11d561d743cb87990f4e2b740188f4308062ab4554821701c65562755cc8d15620254552871d1d5644545544c8d991a358c55c8095154a1c747a4887b012a2a941948267044a183c8de8d51104a1ec48f18805155a0cecb2c4d63991a0254552871d04ce185c55e862d0c622ad45508f050a0a358c5588cd715523aae1338225190a1124a9789489ac70ca401e82fb02ad32365628095154a1c743148ab90c664b8455a4c858c1e32123f5c617271e2ae2383c60f1d891a8e3af911c8ad303b46b1453d9cfa5aaa23ec3290d45099e1338aad089e32341338aad00e601d402a807700a6015c23e8fbd0a7a2ad42b48ab90fd62b5404a8aa5065218c43834569812a2a9422787eb15aa1ca430785b910722ac44f489e7065235e46488add11222fdc50c8aa90f622b4479f87891d5514f6039807500aa01dc02980571f7a113c29e8c8d21b22aa422787eb15aa183c04a8aa5075a3cfc79d883913ce32445fb8a190f622b447968569206617ba86cc44f0fd62b5430785b910722ac44f4889115ba35e429e506f80960ee40e68ec7238e068c9798323211511f64198abd08fa33863108ab488fb099c556844f10662af4307847d156249644a489451bbe32447c385fb20ed11f604a8aa50e2e20cc55e862519c22a8456a93270081099e133843d012a2a9403b807500e6015c029805508fa2ae431486170c5a18c45628abd156a2a844198fbd0fd62b5439485cb1e0a18249648c8c88fb099c21e8095154a11f44198abd0c42189455a8aa10e2e338456a93270082323223ec267087a11f4646cab10b73183c646447d80e601d402a807700a6015c7de8267106e0254552845908b6004c41a87eb15aa0ca48378ac50d0a170c23e92c90cae2a8479f8639156a34ac2dc872916d2040c8608274a0df025455283290c6618dc55a870795421a8e1dc92d084cf01dc03a807300ae014c02a82670d463ef43f58ad520de283450c8ad10e0e2ae443087b11a9a2b02383c0970132183c837894908e62ac43148631158a1c1c550506f8c1e33723f5c60f20dd1a8e13387eb10662af43518ad519c3183c04a8aa5013201dc03a807300ae014c04d80550c3a185c5628ab91a563dfc41c89ef1cb21fcc3b88fee8d4720cc55e82670c1e025455280970c3a189430b8ac515422ae48cb8c71218e2b745588aa927021a8c4a285fb23f51fae55a8ce10fd5)) (q (ReplayFast.packedGroup 6 0x14a2092c031006a20e44f489e719222ffc092833b17ee3c3c227811f22ee16340028f64824b2d0c5a08e851601047e0188035126e0cec5fb8f0f089e3e1c8bc91770b1a3d9403f80b1015e24444a78e8f07ae0abc82b4039844220dc0168037007e0ebc0e381c105fe3b8414c811f0a0a13f428080130642123409280d3107227bc4f38c35192213342e38a110aee46ec40f8039236913369aa8071041a0d7a246c3af2ae6070401688371dc20ebc280801306420d8424695d8823f3b840e083af023e0c8426685c70a6214a40928577104a12341b044cd838e097433742998382124c14c811f9f5a004c2e0811e853310441d784591d0e0f84147829d053242a41b080e9024a4e92249c41109fa140400984591d0e0f8414c80e885ff00b4110825d106e117c93882ff023f20cc3088007023e14c217fc3af005a088441b82ff04ba1414003948506c24d5426d85790dbd117e0168fad0ce2088441b887d006e0ebc22f883319ca582217fc83704ba0ebc09281191066001c17f89c509fa034c73c948488bf10449b042ff9066001c308927109fa28440698e7924d908860168037007e0ebc41b842708be358426681c11aae049408c8833000e158c9b3861106be004c27582210ab24b5c242849324660f8417f45638c122712266c3af1aae00b401b8427075e0d7c01f8559246635847048c1f10a60b1c106849501a610f4604883310fd117e213825d0ac61334213802d007e0ebc41b8d5706be049408c845f0a024d9c7a285930a561b6c34c445f899a0ebc6ab8119084e0d7c0e081c7007e00b412e80370d1a004c308845f09d6141427e848509264b5c069821103d646e417fc2ff10721ec46b244cd899a00fc1d788531c11133601f802d04ba109c1d788371aae0d7c06e86670ae215d42b5860f106659ec2668b0d17522eac7c69458899b109c01b83af2cf620e44f789e71cb232445d096c907861a54266460f8a0214a4295811b26ce183c34cc8330e5d183e1088f2901a516e611582331621147e1758e0a805b147c0169325084650f2016c02d17ad147e0168f4b0a3e2f5a2b1c87125f2117a28fc0372d4a33947878b3c805b00b401d8b890913185c5bc402d839a191c3228693006e20e44f38c9117fe00b42b18e8d1bfa45da016c1cd005a147c01b86930c8a191c32485b9107227a465883af1a3e532494d8013108e1d74244854d13f63de407486428b734d540c08a1b0ac720e44f389e92c5600c401a8bff192224dc1d7833b1f0e45e4227924f0ac62fda28fc037039a191c3228693006200d41d793550a3e0b5441c89e717fe32444f489372c560cec7c3924f089e2fdc8bb856381da336449e8131116a01fc6ad80dd11be24444a6807103c60aa482b8545879e0f5c0b29070899b10f442e8fa5092900b632283af106e1a043418013099a15140168a4b299115161d786810d06004c26681cd0ce2191401b8837107227a44f38cb119223c3c42f87b10a8a0fac9aa8411109249e4b03884113691516b15851f88b20f841758494899b172c6b94037872a00da245c3af06be0d8410c821101a629fc26684fd0ad612e201dd0f9287900de01f83af006e2c1c30b8b090c522c341338b15020a2c6401d88330c8e4a6c5889355114a2c3c10c835e84cf172c9648d7320a504160e6803f075e21cc9578e08807700fc58540398f622fda01bc03f075e0384a1e8363059a4c945854035807200ec54c8035071629a201ac03b1532041453e862514c200e401b803514e200fc1ca8a64807300ec54c803514e2147c01c89e717fe099c542863714c20974245426784ce147a29ed00d0d5d00e601d8562806f29d401d8a99020a14f201ac03b153200d401c8037089247e201ac03b153200d449989f3242100d6532854514c200ec54c8035151a18942dc45458a8a2a1401d8a99007200dc22491f91bbe283401a8a8d1a7a16e64198a7c8a8b147c2a290c714d1151601d8545153114f63108a7c8a3f29e401d8a9920ba041601a8833151900ee01a882f151900d60828a7d10622a6401c8037006a2a543e1860f136e0e2c1c88395072e24cc5348a7114ca298495d803f14da29d4b52862d14f100d601a8a61072e1faa01ac035150a00ec1c58391072a29a45388a65007e2a7201dc0390076375c54486290c6629e47658a74806b147c29e8039006e00d449789ef257629b441c838307160e441ca8a6914e229942088ca0806b14f401c80350076330461a8cef1a261bdc5488a890f621e14410881b06021c74532839504a9147e29e8039006a00ec2d285c90b9629d42dc8cc112ca30d428f8cef1a2618b425d8a91151229e43c28be125e61b9c534957903e20e2c1298a648b7300e401b892f13de4aec536930f107229c41c58395039a4cdc5348d2914c914f601c80370a7a2a643838a690b72256c4898a890f861a644db8933072a299462d92bb14d9244e2dc870714d214f454c8a8112252a763198a749503256c2dc8873114a2a724adc5b90e0e29a429e8a99152a21ec489ca850c5218dc53c825d14c110961d68ca30e3a085c2128c568fd700e401b883913de279c61a8bff261658ea2dcc53d007200dc01d87eb0b7227bc4f38c3517fe2f7c1be47eb94e20e4454c47078a7a2a641c587068f8700e401d96568e0f16e44f38bff199d1a6629e8a990c1f) (q (ReplayFast.packedGroup 6 0x4c2a6843d24b64c949cc9575287e3ea43d8875d1d9a2f0c5dd87f5163104e60838aa3106220bc075809f1abe039447a89b320921bbc2908673264a0c8c6a7826301e6396c28d933714365a6c21e84591d32004c6ef9575141a4602083c831105e03ac6af8f3f154620bc41880eb013e23d41d8810f0dde1484339846104c6039409c851b1f7620bc0838a0d1bbe589c1c98b11161e229458a4139906220bc07583b1021e23d420889a720c648cc99285ed07ce0b3c1068a0701d1041e3398831105e523cb048dbb087a269c3d892331d35039604f80e502723f1c04f882f027220c407588f5020e005c99281d1076a1a94aeb83eb109a27e46488d27185a07bca0b41d1802e32e4693941727d605a49478d3d2d2904e6418882f01d6027c47a810701ca1c9455181391032528400b8847099a27e46488d27282e19cc9474139813e03943928831105e03ac992806b00de04e4193887713660134001851b266e286c0e88319002617049248822827320c441780eb013e23d4083801701ca1c94a01884713fe27e46798c911a4e19c49f581391c7d07be7b5903c82d32d543398b5082734c940358d3b2132190c4638dc10bda163c2944107813e03943928aa3106220bc07588f51786506c5dd94f110be282c0838b331f6e2c6440c964a820f1184b2540e5906220bc075809f11ea2b6a04fc831105e03ac0b481ef1546183c04f875d0f360b4416282cf282203941af8365107e17b483a40e59cde20c4a3880e507ce201c28d40e5906251c409c80e51526146a072ce6f24de0f8204fc60f03de2a8c0b48831105e03ac12b81f1042a086416082cd013e1b7c38c8e6f265e51c4a0885ef07ce0f8419980bf213210f412c8cd11d9a247c3b08355070e2c4a04fc60f02d2095c10a8051059a083c16082c7043201bc0f78831105e03ac36b84d70bda10cc1f380650a36027c875883d0a1e3c9c07281068a1f20c495c92371345027e04f9470886720c441780eb02d2135c3078257042a083c10c80e91f450a9626f86dd182d07be418882f01d64c940b482a504ae085410c82c1041e0b346048be31f4505a6418882f01d6158c0b486090faa143c307806f0f1617340f7943f0eb2575428d8f9d03da0b0c15f843300a2000c4a883652366298c04344338e4e209441e827483df158c0b4860917d61ec45518831105e1d3c0f7815307d20f9c21e83eb24362f0c5cb941b17762dd442f82659bba393a0f7c1690c121d3c835854f0ac6183c03787d70f622a8c418882f01d6146c2278bf7141632c42f781ef000626cc219963304c907be418882f01d6021c10681ef04820ed464e460f906220bc99280ea8c1305a42b18831105e03ac992878b14be1d4c84282bf104220ec40f4593906220bc6a680ea82d32a8c418882f2806164c0b48bb1174e420c4008baa8b27158c5518831105e2e3c5c88b8d172e588464789b11416516c43089b30fc115e66478a0a82d32a8c0b486c2835f376c3118e4f15e505a600b8673105e158c0b489b31972349a0b4c831105e05a400b8673280615e428d8847256a385c4ff89f9035e32446798ddb0d9e312c0f89023134e2c440fe92d28af320c44178169002e19cca018a1700064a4c5068a0b035e33cc6ed8cb10762484c6254563954620bc29088310dde186c9344317a68e0c5a2acc7590eb612443a5886917d5122e36f84df09ae122c370887525e620bc16682c7149e0f8422c8f02891720c4417850502a90e7e1ea92f284431c643d390a6834b048ca5080e6834321d438c8f7d034220c411085a10d220692110c6a902f2364ca208070834b21d438c8f7d0342210c00685a10d5e004c3fc82f70dbe1b840d2866d24aa31420d2c1f1070620c43d892f3059a293c85d92850a36069458c8bc3213e3aea0d2c38314762c920d0c05109a621d4418800d0f62023c1cf81c3091608841c1883f03421abc3fc8505034a352436f8a5b22a21d62282c64501d5069600684791062133424987b1034913365918b0916a22b1c5cb4493963e2dd45828ac7169911e659481b316ae2c3c23c8bba834b0694246cb2b162239245e141a59c9e30d450789d6834320d402884d3038619c434181a7034a06840978df11fd2146c4338a0d1246377c6ed95ef188612340808cde891b1a8472791f68443070c43a81350442210a245c1c310ea0edca48813504431ffc0d286ae824b104486b411ba35e15ac3fd410586762d2205bc7290a5100de5a48bc117721ac423b402d805a20cc1d7802d0072099c0e6803f106e00dc003864726aa122c09293a106c20d7c08d9199016d00de1d7802d0072099c08281cd04ba00dc01f8837091a1044336848b0e5e152441c89e7192208848d3832d092a10f422d886100261ec4ae789e4844320dc110448d806e2e8459e8b9d08bf113c67842af838203fc09a4299838203fc0984221a8ba529c70940398072088412e8664807300e4110825d24f629fa092c02d0be200dc01f83af021620dc275850509fa001c17f8e79024a286c24940398072088441b802d0be200dc01f83af021601bc14c887d08be37dc20882af09d6141427e812505fe001c73c42ff81a6295c09842af80da15acab64299805a20dc77085c7055e104450d849305310abe0168833005a00dc01f85c7106e3b842f8810b221e049427582998aea) (ReplayFast.packedGroup 6 0x69404e80fd02463d2497986e1058e068440e40fd813a069401981170e3221d47be8f491ea502760d2811711ea00cc41888152c7a20c400a811711ea2024019881513660034a06809d16161c6407e8383105e0ccc611892b125e224461a851b020205bc5b3409d905e20c400a811711ea06944048033102a26cc227851b0202088404e89b702de2d945b7860d0d7220b20b7c16f1612373c5c8422186662c9204ec0331366113c28d8101102a20240d2811711ea20c41108b2d0d720272110c933120e00cc4d988151012045c38c80fd070623d4418822116ca2ba458280f31129088601989b3089e146c08088151012045c38c80fd070623d400a8831105e05bc5768b09008a08bc752825282df183427896770c46413c35c8af68203069401981170e320054417816f0202352452d848a834b045c019865b0441045e00a882f173a00cc08b82a5034a270c392839f002a2d9a1cfc033022e0a940d283b121f20d7c91981f1073e08bc43a8a230cb6003441883b5171a2e5c57686b1008a0e4c129890111fe33dc63491d70de64b0c7368b90876b005474f439f8066045c152801516150a9639383b501f9069600a8b0b0066039c43a8117144620c4a76803301ce21d408b8a23002a3b44417803301ce21d408b8a2311ee00544188b51241a5a543d8839f0c5e146a08bc01500660034418882f022e048c40a81a508f21334249848d164a13c400a8b0b0d623edc25841c98e4a172c4648eaf0b3e072208bc033002a20c408b800d164a3d444988ba4822f00cc00a8831105e2e6c5ce8b53164a20544d989ab1ea22c2c117811684c32e5c4ed8b2280671c0432c88f50dca0054418882f00661c847b18f530eba035c7378d4113ad00ce3728015106220bc0198b8f17262d4458487b908920e341178abf13ad088e50688291d2500ce47a882f0dca0054111826100661cc45ce82a500ce1ee44eb8a0d1bbe376c75c84fb0b7208bc5818a21268a1b7227dd2391c321bda152c8f5002a3b42130c6e5002a23d40ec8ae725e623dc03782610432135c15291ad06be021c28d8fe9058613ec19d8155044a39bc6cc422391ea1b9400a883d107e088ca488ed0844720fc41e8383105e00540198f7d00ce264411146e5802a20bc32c87f5070620fc1d883bb077a1c045ce883111ea1b943dc8b93130e0f02372c831002a23d4585822f174a3b445b28aed2a422c8c02283331b3210f437281f114b6094c6b495bd12011b9641786e50dc2137c06b934f0f551c0632c80150e011fd632c80150fea1c02404c82f002a2e723fac7f5048a23d402884d311ea00544188ef890030c0499b84968ff3137c99b47f5802a2c2c43c8843002a1964417872112f9045e7db8f3c806b00d408b403180622fba3bfc0310efd1fae0188f5e8fcb00c43f2477380621dca3f0c035006224f2136c035006209b225fc031006a12fa3e1c031006a34023dec03521c91eee018803518d91e6e0188cec880b00c420244ed806a00c42764093806a00c40494159806a00c40ac474b806a00c48a746ff80621bfa1b9c03500620dca397c0351b511c1e01a803128111bbe0188efe8dbb00d40188f34881b00c420646d7806a4f7a365c03522c11b0e018803511251aa601880352d0d1a9601a915e8d4300d4018938c8d3300d401886ca8d2300d40188fde8ce700c401a931c88d300c401a84688cdb00c49954667806a4632332c0351e35183e01a87ba8c1300c48784593806241a22b1c0312269156601890fa8a5300d481a4517806a3f2a287c0351595141601a901c88c300d40189094886f00d48504433806a2aca1edc03500623d92005c03500150e1e01a888a86ff00d444742c5806a222212cc03500622fb212bc035006222fa107c031006a22ea0f7c035006223120e8c035006222d203fc035006201fa0cec031112d05a601888b680bf00c402f4139806222ca083c031182503ae01888ae81cb00d4443409f806200d44584015906220bc282882f1062027c083801502d203ac47a846101ca193c0ce813911ee592c0e88b8b171e2e345768b09005e07bc90641d1905e20c404f8107002a05a407588f508c20394327819d0272592c0e88af115e62bd45708673241a3ccc0f7c7b10b26146a0b4c16912490746079882f106203ac04f88f5020e005423080e50c9e067409c88f72c96112430f8ba9174e2c34a2b920d06fe1ec4495859319621ef20cec5211dca1bba09cc831105e03ac04f80e5002a193c083872b076a210c441925b264a4e6424886a52bae084c21b82c306c6200c60485ed1cd50056418882f01d6193c09c8107106220bc075809f11ea005429088830dde359c7724015905e20c4075809f11ea041c09c819d0e562064b258517101220c40e88b8b002a2bc20e8c403089223d42f08831105e074457681b71ca507460188035080611241998d3d0ce6187c5068a0b18fe28745798af51246377c658877b0efa367c4d7910d115d06763958b23164e3ea440c91248273041c418882f01d6027c47a864f08f204e4b3689ed1f5220344e54139906220bc075932501ca193c001851b052e496c083849107aa1564a438c090f622fac527863b0c7e09040ce83eb07b640acb5a843d00ca035490d964a820f0394418882f01d6027c6af8107154623d409c80030a364cdc50d969b08b2)))) (q (q (ReplayFast.packedGroup 6 0x98626c83330716148c03884cd171e06fc26984cf04c250ac5c4452d8a06401a130c32506660d145cb831704c209ac5a883eb07f211f49318b3b0472322a291c65117111336199838b09a61364266852300e2037c3318179172e37fc5fd83b916a11336199838b037e2e3425d8b93107227a467b92750ee213345cb44d3906e134a278c333071606fc5c685ef017e142c0258d6f09e214cc92f857100e21744291c32500960e2c199883913d2279c67f8bff06aa07c4931827716a2089491c450b961213ee0fe8c9889e317bc05f8333071606fc5c68837107227a467f835503fa2c24269cdcd171106fe26e85ef1ade02fc970871b172620e44f48cb119fe06fc61744cd8c9e2e220dfc7a1228606fc5cb44b78ae214ca258c279058e09ea249c629173112363e08a86833f52242e185c9033e004a245c06f064e0a5c3fd94e680c71dc4186806288f31efc12c440190662e221f7cfa70f790f069778860838712dc283967a825f070c95c812e877f440c26f8f3e877b0e4c61143bb99364fca1dbc95f04ad0ed6047808d0a16007412143b1834e4a721cfc96701d50e168b4868c86c71c8c48787a107dd0c5e037920e860f0ecc9c842a5a572019212dd5932dc1094e4b48258844303841d9821706c507e673090eb1d3a17320ecc06b22720b1c62b41d581c6567403841c98d721ee4ac0885f141a282c6ed88bd0de2161479141af97e2211c4ff8ddb19d636bc1b58838822f39bc08b41a583f2102461f41a1978e0e2c5964121802e211a08bcf5d178d04565e78d9d1771043e082894c81cb4b04032409d8ede1db4075408992e20ff402f40559e9a572c58b4033836a06c463d80ea802b005402a8ba5006600545cc809d002a2d4c08b8d3d141632c404480e5002a360c59240e581ca01540198015227e0384786817f0bde076426c866a81cb00cc08b801501ca005457740e58c3e2e6204ec015106202745c440d7852a01c204ec01500662e6454b801500662e644188f8b00aa00545d28033173220bc5ce88f5173622945d094a12245022eb5280e1182a4c7a033d2330ea5015600a805506660cec28d808b164901560068831002a00cc7a5882f00aa173c50680d71e1225cc07293d51e96173c5068ddf1e122e2408a80ed12e61bec033810f02423d5c04e4115980e184c5a784491295043e1df81d481cb20c400a8b89002a20bc5ce800d01160394019801510623d2c41785cf141a377c3588b9b1ec64a5c42c8ad281cb146c418801500663d2c41785cf141a377c5a981151fc21ac40d040d7801a0154418801500663d2c41785cf141a377c06b808b021e045407291cb171504567188b8e81cb28340068ddf0116146c418810f0b2e03943dc8999141a368c0d7963e821f0edc89f88570a5903960068033106223d418b40d7801a01544188015171220c400a80331e9620bc2e78a0d01ae25cc07284492d5e2d54358861b16ae23d45a640e5906200540198f4b105e173c50680d712e6178450988a31bbe248c5d0810f14822ea45938b55180e072474c83850d5a03d4465915d01ca38041aa8401019d043e4b98033106200547a58837034a043c08a86031459043e4b98ddf124600cc41880151e9620bc0878b9d039326146ef86bd0d760b1407a8e630c0d0696417958511ea51ba087c10f070a2d4a087ce990bc20dec07a8b531196457403a80cf06aa2e7461180e481af173c5068ddf164a2e245a989910bee07ea03ac40116c501560068831002a00cc7a5882f10da035c02a8f09268201d40d28e6f10ce28345058cf31bbe376c45e8b89174239bc7858827021e2e645ce8b9f0c361d7c78c91b712a631620d2c86d00ea4d040069498821f2ecc2918bb5142a0ef4a708b6b10861cac587405581ae003400a882f00aa39bc9a08ba10f7245ea06bc86d087a113c6fa851a80ab20c400a80331e964a8406b8d9b00a9035e41780d728064d04080cedf16fd035e4368831002a00cc41780751dae517c38f8d6c80eb198473e8c9b0f46216a02ac86d106200cc02a807517162bb431383bd17ce2d9203ac5e110da20c400a803300ea3e84036806f04b6184c7e84075801a0f04436882f0f42035c3d1817900ea0eec1de863480eb49fc4ab8df680ab20c400a8033105e01345ce86b1246901367838b8e80670054418882f00663c2402a804d001a292c4fe8e6f2806040477b807511d630d43868b9c80eb0134006803300aa040477b8599002a0882026c831002a0694026824500a201d477c404d802a015443c882f009a0ef4a508be712f901360d2824500aa00cc00a8831105e01342a188790e4a172c08788c903920c1c2ce848f0d5d06964048055106200545c48ba516163bdc5b381a50e42376474f41a5973626cc2aa40e798d22ffc2fa407589a60156404810100660054418883716a62e24073886b00ea1ee40d28b2506661ab45858d6715de45146ef8a0d00a9069600a883701ce01d440487b910d620c40198f09105e4a5404585e70a3630b419d852f1415039e00a8b531012040441880331e122e940b78b2501ce2e842e288a503433d8c5cd416fa6a2377c6cf40e790ea1c944f180e682470b140754117906200545c44101806620c400a8b89002a2d9c30a8b7881fb083c075409d97662d5c58786ad165100ce00a882f006621d408b88f50e32) (ReplayFast.packedGroup 6 0x744471420789ea3e1a100c04900be25e20e1c6b104e637a20cdc9b113a2345475c84a5030f0e1c85c415d9f3212620adc4b50dbd0556485825882470314065812282670ebc1b34119978a2e8205ccf710c9e39f414b934d017211fc34f8d5681bf3dc46d3885301be39f4330864f10ae04cc08c8003040104ce14b943f0dda05542a588330435037e7b888531b4e037c20b8e7d0cc2193c26682970266035452b83e1090a11fc0984133899e13f40ad85ef0b020e140c3852a81bf037c10041198772193c6d38f712682198c73e8661099a215c19181330bda03540ad815d00261a34a458c5d28ce4b7c08c861082bb03fc60e81a70c2220cc0e1415b8a0e3ac2099c323077217bc14c815b13ea135c25a87591f3a20cc39681ed04e9037e3278da701be0ee4025804d0f261984266858102ba17bc09984cf14ad057606a84fd1c0d037e6d38002809b037c1034039906e2f44026861d09a620dc5e88bdd009a18740cd8ba702ba2eb4039803915160e84a18883913d232c47228bab131e2e620cdc04d0c3a05745d68073106e00e454583a1033638a4a18419b809a187441b84d317a10576026861d106e2f442698073106e00e4545804d0c3a2f745e88a8f02ba4ec45d381fd0fd20e84520810b0335057641b8bd102ba2f742678d6f0eba01cc41b80391516013430e87a709222e9c9fa8baa82bb20dc5e8815d02d650c43ae8039151601cc1d08e1282d7198c67a415d906e00e454580730742013430e8a8f17a22f740b5882904de4ec45d381fd0626198c0ae880b107212ec8ed431380e620dc01c8a8b009a18745d381fd0fd20e845208a8f02162f740cdc513286205a67088e131072102c20484030ef627bc0b481071982247445490d482bb198473e864f266a0574189416b8fd201cc41b80391516013430e8a41151e042c5ee851317aa2f440cd8bab09a650c40b593b1174d05ae3599383134a26b44a689270bba05aa0cdc837009a18745e884d300e620dc01c8a8b009a18745478bd517a22f74a18819b09b23b2c5d344d9814a1fa41d08a410216144c44d816b83fa0e841aa835102d6102420180cf11962344352891b115a0674011877b21a6342c367419b87424ec45d381fd11360d4453d83eb167e45c475391af02e618fc0cd44cd8cc239f432782950ff50c5e1d084fa84c31ca42e38532840f0ee42b34073809a18740398b0c837f1ec468a4199848607b43eb875280e720dc026861d151e2f4403983b909a6013430e8b55106e00e454594311b0627e4224893119224642039c837009a18745e881bf03322f7441b8bd1151e00e4545804d0c3a0c8c130807309e2182a039cbad064601bc0258717271e08ec93184b11fea2e9c1608207059e089425d84cf0bda0ccc1c580730266004c076850306fa14c4495858f0b2a33dc3ab8c1a84c3066441b8a8f17ba012c39482610a5a0102130c04d0c3a06645ee8837151e1ca4a058ba70096136416782c103e211f41128bd100722a2c5d486b11af250c418b8261097617b43688133134a0e2c07696c684c32ea45d3804b21ba497c27585111a2626c467b8c6118123ad20ccc837151e2f740258bd1033245542f6826100de02fc026861d16aa133426c8ff509e337345cc44d98e520c9413e44cd906e00e4545804d0c3a2f440f884cd2862134e3278b98899b0e742018d191b05098641b804d0c3a2f440dfd3251731066606f81791bfd00e6026861d106e2a3c5e88bdd00722c3405dc04b076600fc0df4039906e2a3c5e88be1009a187441b8a8f17ba00e412296e317a2038425d84dd09b2133c5d380bb286244cc3278e7d06ca39dc16081f11aaa1acc0aa8baa81772e9c12288391c52384470989e9175a0fac3ae8eb519ee0d940f89233190e38ec5d4404d906e2a3c5e88bdd009a2a2c01c80e10bde2d4425d84dd09b2133c05d8b9703a62c24a4a819913d207c465895591cfd074e02583b3037f41f43e34199971a2d441c88245107227a467b8cb10da21b54661901f0eba2cec8d591a72ab248cc93240bb971a03842f784bb2266193c73e836529d639dc0f882c1292a27a467b86d102aa407a026c34506660e2c0df8b8d01762c240fe804d172e193c27884cd1cfa198c80f87931cce000c59d404d82160ccc1c581bf01762c245c6850b009a20e44f48cf7209a4e0c7148b3b17222e4c3e983d5033101365c68b8f009a08bc0e9419582d2247205dc4f106660e2c0df8b8d0a46134c5c9883913d233dc25d804b021609840ca8b8f009a49d436881d30ee207c41128b971cfa02ec1dc8f808a4702fc13044d38e5212ec199838b037e2e340858195171e013441c89e919ee1b440f8826103a6089477a83250331074e1c5883913ce2ffc4f78c3506661bd49d98379244a3bc42c5818f18fa235412b4195832a06669928b88832b1c5c025806b09a612c41dc80bb96a20e2c41c89e713e62ffc45181951e0203b405d81fb1b4a10f4291419596a201ac0d581d3033206546c68523a2422cea269c4cf06660e2c11282391072279c5ff8542899b37e441c4261899e136425d8333071606fc5c684d3099a2e3c1308b9322e620e42918c3d172227a44f3807119ee33fc5ff91c303e217b429782250472150e91280ed18ea01cc8b68b508a5f012c13c8ef507720b2c5a88bfb07da2e5c59d942b1ccd)) (q (ReplayFast.packedGroup 6 0x100621e8ac3002a2e8c67188730ba1075e21e8015174603c45928401066616ec59e848107d6326c2e48ba1187a20e44f489e7126e32445ff8e8f22ee437c66c947d02c6075c838448189022e846bc8b79002a2e8c2e590f28b7711648024481802a2e8c2d284810f6a1a8c4fe8b9a890321cc240440190e600545d185c30b762e8464d85fc85df18344fe8015174610041778ba10b4a0c0421e80f1164a28f45d28333107227a44f789e7196239646488bff04a2361c3f991f119b245dc317c77701f90bbe17780f1164a00543178ba28c1b10042d282ef002a2e8c0788b250c1a18be19485c3102e204458580131cf6116c5d2904d167918365cd8301002a2e8c5d0883913de39643f987f10eba1dc47458ba50ea60afc51f45fd9072279c2e8cc911c3612064cb8b9e880310045d082ef087a12041918015174633c45ce88330ba1159e2fe8862890300545d1883913ce32444308d591d15100621e8329161610043388015174603c42408b248a03465c5d2448199aa3dda200c48109061aba181c0151746022c84340f18cc6022c00a8ba319ca03c43d88bf7167a104400a8ba30cc610045d08861087a21ec045883913de30d41818b0b0a02159c0e28aef075e1262181c3ad0605159e00a8ba30cc6022c41c89ef186a10045d080f10f62217c338887b0c5e2d9c2e58fb90a032fac3ed856681e310045d08663011600545d1883913d232c407885011f2a2bbc34285cb0c191a1600a8ba30cc6022c2008ba10b4752242cbc75d1c25159e5ce8dcf173d14061f59355109217243ae948881e300545d1850116ce03c42b38ec081e310045d083290a0201441908327002a2e8c331808b1072279c43d86930b861724009935500e207147b780f1028a30a22b3c40117420c84829850116ce00545d192c90c722bba2aac77b020d14062008ba106522c2c1908327002a2e8c331808b107227bc61a887b0b96155482988330d5e2e740e581c51b9e01c40098b9f0a8214042d14555802a2e8c016856715dd14464198b9c8803165c00a8ba30cc6022c2888b9d1072279c64886850aaa10f459e86932d4a2bbc3468e8d08011a3600a8ba3011620e44f38c9123e218943f04685802a2e8c331808b1072279c5ff8c9113d232c451e844f0676173666c91770c4515563318b3d05da462c14b85550b990bb600a8ba3011620e44f48cb105d919ae8f286c28a2300545d18663011620e44f38c91114a2e6c7e785111679198e5d285550cb22de231acce301e32cf45ff8c91002a2e8c078833b22f118be00a90a28c1b18e45b345678c4a2e22045c845002a2e8c1c186050c1a159c5bc862f16a618d458583ab01162bba31ac6050c1a159c5bc862f20fe2d4a317c01517460e9c1d48b0b218e2bba2b3c6050aaa159a311d0df041e164a181c7b10605159e2b38b528c1b00545d1860d072a2c2a306c01517322e8c7ea8b99002a2e8c7d98605002a2e645d180bb048d182e3588d250f75181600a8ba307162c920c1c183173117de367834b1091124e2498ba28beb0ca496545e7802a36022e8c01517462e2430b80390b9b4bcc5bc456381ea158a2e2c015257e2e8a2dcd02d04ad169e911833d06f11666911823487f70ecc39183fa8a23316c585851115de5a942cbc55516f1144600a8ba30c7218c42888b6716f227a426e8cb125e6350c176ce45173d091e31b8aee821b10fc0864183802a3ecc5d1410d87da00545d1839d0b7227cc451846f066a27a467f835302ce04347c9846d22ba362c49b8a3d079e54140ee818301520b5c637814111ba237c478819d03a2080c2d387b70d45086e1f683351292251c491893706a60f3ca8282e3031a02a40b1821a830b0e74672410d87da0cd41e5801517460e742cc843f0b7227a44f389f305da061467f8bff1146362c1a98e41245245742368011048e029c08685968b7300547168ba28b3300545d1839d107227cc4518d8c8a9700542a542ed85da16622cec91506210bb600a8ba3073a2cf419a83ed13d233fc1a989f31146279c648893708ce0bb433d846d08de54140b38667015231da2cccb3d13ce324483b459781f20c4448d88d68b2b4d444918ddf240217946cf458b802a2e8c41c8567802a0e445d14555802a2e8c316863116ce00b4577447b93fa2e92096c3b901a204b213bc2390416150c23d82768a9700e45d1454384161c2c95245318fa6207a297c7a7207114ae6549436888f42b410c8a3e888b08cc2228378830b27cc45189e717fe111c0c2846e8a4700545d1863116f10dd64f38c910892336463389ef186a30ac28693af05e6095c414833f11aa0dd430280f88a230eac41c450d874e08bc41c8c0123f1142e4f48891164903c65778b3d072e589c227833b01e21f82283c0151781140e19990ec89d301fc48e44d381ba315a006c3b91e25001e7cf800d0f62134c00384e8828f18b40a344fba6f628fa27ac329270913c64f38bff192227a49278227023d136624a880f0931134e7cf8cf50caa13a2003c871000e3e3c60f44b590f61c74194850d23790e16224901286cf0dfc4b54313814e0dea17cc75325562082120c0130b861a14964401b8036295a11fc23f04820be417d8f4084e7296c1f2421b8282075e46d825882eb05d40eb414f829e0f8a0ddc21b037508ae3e0822b1b3109be35286d08437) (q (ReplayFast.packedGroup 6 0xc0c5ce850117423f3c00c8b3c8a031e1c266448b802a2e8c0b8c48b107100667a08ea72d4e2f642108018823713bc59e829f1d4e5a9c0b89143023513be2778ba507361332277c0151746022c6a2808b002a2e8c1818b9d01e22e6451e8cb111222c9441c89e719222ffc8c3924508a2083c2c98ba10f0a34d429b8b0a894b32c4a5b87ba891700545d18391072e0e541c58b5315de2c2c5928427041204ca181c0f1002a2e8c0a2c833007103c60788145060612245ce430390660c0a214c44d0d850c0e00a8ba31e4a0c0a0a2cba1028a2c941818015174618b45b38617171203c45a9863115de162c4f988a313ce2ffc64883910d2611246338833173a30ac3f0813f032211cc28691f906022c2c11283b325a105160788b531742043459e850101e22d4c00a8ba307220c0c0a286170c5a2e245b3844926a216546ef8b9d0ad207ea181c0f116a62de41818429002a2e8c18187e901e22d4c224839116f212949838839167a279c64888610f623a2c245879125e5122e5bc84ef0ea50c0e0788b5317420c0c5d29197167a0434245430396f22e84979801501e22d4c5bc850b0a460fac2018b250a820c0c1ea8297149d150603587a7043234d46fd4523802a2e8c1c88e108a1700545d180f116a60e449818b3c89df0a5c9794489802a2e8c5a98391132233c2214cb9b0b8a3fba0a2c14501e210a20a2c015174605142448b88894b3fbc5bc44899fde12220a2c0f1028a2e94214c08b0ce226440eb4145828a10a4245c86f164910a60a280f116a604348cb8b3c85db22f43a3414581e22d4c2248671028a279c64888650a21075e00a8ce91745072e201901306664d4a0a2c015174603c49878b52810b20e44f48cf70eea27bc61a8e59117a39343af91730e821fbc25280851a0a467a078c1d7174205143d88015174603c45928a3d03962e9404582ed0ef21ddc669810719ce05140eb81cb174a2e8417680151746022c3bc877709162e7441c89e7192210a2245c08b03ae2e8400a8ba3028a1ec40788b2508ce28f4678883919fa38440c989ef13ce102c72c8c351922041c075891708aa199410787f1066208bc81244298f621154419902885df01bc97941cb90e6072c51f842910b5072e00a8ba301e22c943ae82ed174a072c17785e683971d741768ba503ae2e840a287b101e22c9423389e913de279c2458cf71cb232440e587930f422e7c5cd8e4d1b8e386c3f187ef23ca064c16d84e92049122e3ae82ed174a279c648887303ae2e8432f8a3f0f26466c5cf843d1c350bb604582ec83af075c277848b174913be32f8cf48917022c0eb875d05db00547098ba283af0bb45d281d716ce2da42e5887b01e22c9427789e91962224459e850b0a464bcc1938413108e209438d848b002d142e00a8ba301e22c940eb8b6716d22c2c1d081450f624f1c3388cfc89df00545d180f1164a075c5b38b691eee2c2a176c0151746075c5b3887b028a196451f8b7908520c9c318861715de2e240e693c705da126a0ebc0151746075c2778ba50cb24382277c01517462e6c0a287b10d26022c41c8cfd13de279c61a8c9109de2e743e9830289df21840c986b11c9e488423dcd250d85075e0eb847a883f0ca468d42ed85fa414a0ebc2ed173e21ec0a287b1002a2e8c0788b250116107c5ce87050b6e07140eb44b5866645e220fc08b002a2e8c41c86b9011605143d8801517461a4c4f789e7186a324469994630de213bc67e88610803064c17286c285db21ec0a287b1002a2e8c0788b251fae2fac5d281c50116075e41c8cfd13d219c44488b3d100a1aba0a2c0f1164a075c1768ba108022e9420f85a3028a2e7c3c2856713d222442a08b3c828b10045d285670a1605145ce81d705da2e8420f85a3096a2c2c139d68313dd05160eb82ed1742107c2d184b5161610045d2887b01e22c9400a8ba30e0a16dc40d881d0b920c9c038904d167a05141398ffc8b4710045d2830301e22c942008ba503ae159c4f48891167a107c285854187c23a9c2a087508a1710045d291f50acd13ee04c8750883f0fac2008ba5011600547088ba28803075c1768ba1158621ec27d840119ea2044776440190f639ec40b8c4085db075c1768ba5083e10041768ba501e22c9400a8ba305df0e841d182ee8803168c5cf82ed174a00545d180f1164a1004585883913d227f467b8e4d1735100620086930a1510061768ba503ae197420045a385da292c5d2450b802a2e8c1c183b90c690bb617681d701e2159c4f4850b19622cf47a08d7f0eba1d443a9884b07d615061f18099853a0a5c04c80130a824adc48145238a462bba2b3c08b0bcd12061918a3e880321cc64d8e73092e072c7b341d781e218140eb42ef96162bbc43986590cbe28fc32e84291f81075e21e80f1164a1a4c00a8ba303ae2e9417784811742170c2e585bb16ce2cf419988911256282c6e491790801120617780151746075c5d2843d01e22c9434985e713ce142c6488bff167a21842dd87c10b7e0ccc8bb8b67080318843f042ef89020bbc5d084010bcd120600a8ba3087a03c4592869310f62e842f389e719222ffc43088630f820ccc8bb947d0bf61f82200c015174610f40788b250d26279c6488bff10c21f04199917728fa1f8471c81cd0acd0bbe00a8ba303ae2e9417785a283af075c20084fb1741) (ReplayFast.packedGroup 6 0x2ff2380c015286d1bfe00a90188df7005456b46e5802a5ba236ec015216d1b4600a92dc8d5b0054a6746a3802a5492350c01529611a7e00a8f968d1b0054a7a4685802a558a333c0152bd9198e00a8dfa8cbb0054a954651802a51aa327c0151515191600a8c448c6b0054547460d802a35da1e4c0150791181600a8b168bfb00545d745e7802a29522e8c01516bd171600a88848b7f00545e343c7802a0f1a2dac015179516ce00a887c8b4700544404595802a2f3a2c9c01516e5162e00a8b948afb00545c24569802a2cc22b3c01515f5152e00a88348a83005439a4501802a1cb21ecc01517710f1600a873281d3005423387e9175e2f3c28e8833178203a45a4912f1e66110c1f98cc30b1a1f3c34b867713fe27e4502820f1bbe24d44518915020a50dc23892bd079d03a600a851d13c2119c00c8015179e0f6485b884b13f2324407483c52dd2291a074c6711f5a3a047c18863053a03a488843d987b2140474080e901a627d2280c3d9078a2fac93d8540878b152c2b38501078a49ec1b183e28acf48b4797829f07aa05348d083e6878b140493d83630789152e1ec927b0a02190c2a396b323560f12280c14d0a0203a21e2ccbf1d0e327c1e280128a8340ac0a98fd90789148eb4d80188a3b00545e8451b9db60ba410740bb802a2a3c05d946a8a331ca4759438f802a4d2c1c78b5e8a2300545e78bc7177242dcb4e44fb89f61d4a068c0d100c9142e0f789cc8a034c5461043c5834e068c32183c500c913c600a955e89df2f842ba82db24864e4c8d59300899b00545ac8b5d16be27b4678934b17b65b8c66b82212a05129620e8ca689270cec898922882bb057424e448b945636ca244c64f003111ae9718018887719d44b1426d941a09b46dd41eb83d6438a0aac15505110ede5188cee873b194400c43798c8a00621bac0e900310d8e0bf843a86b346ac2be43438a32181a189c1b1089a11ba123c025004e0d62067c0cf06ad075e28d8b488237469c9324119864a0b4a086cfe301d503c63c2875327621d4484293a6817302c41ed4019817200545d180f1173218dc00c8b53021a2c9408c89e719223b6c08d83751615046e00a8ba301e22e6400c8b5313ce324476d8c2b248a083c48a89f3114627a467f810d164a0e74122899109120ccc633915d062234e208cc015174600647168b52821b00545d180f11732091c0868b3d002a2e8c0788b9900322d4c085811b083a046416d8b0b2422279c6488edb18ce0dd42888f4a815702ac189411b802a2e8c0788b991faa00545d180f1173200645a98991174a046c1c8810b021a2cf45f0857523560b6c585856703ae19dc1ba8510821b00545d1801916a60e4400c8b53002a2e8c0788b99021a2c9431486330c6e18745bc8b6715de02ec58584f124210ce6221866708d6236c08382ab0685047e66c833b023e00141ed43038516151216dc0e129d50b6600588e4831f0d9c29d417786720dfa03dc67700f6217a00cc01901730c0c5ce4085980a151200cc015174603c45cc8fd500322e940428d79002a2e8c05c80f11732046c06f824682e31bcc37b86bb09ed021600a8ba301722c9400c8ba502e235e45d086eb173e1ae43dc83cb08ce03c45cc8a3d06660e2c6638839010a33f46788b0b13d227bc5cd86770cea115467f8e59186a0d8c03f8eb916ce05dc47990a50eca080c37f4171802a2e8c0788b991faa00545d18b3d00322e946bc8ba102e2117a042c6b10f6602120b8c0b90c09046608c8b7881170edc2ff40198ace03c45cc808b0cea19dc08c8b7900322e8400a8ba301722c9451e89e913de279c6588c35192226bc423884b0eba10243dd8b9b27623eca045c11916f200645d080b9164a022c0b8845703ad05c600a80f117322e8c3198b670ace03c45cc8a3d13d227bc4f38cb1186a32444d78847109649143ae840927621eec5cd4119802a03c42494019802a03c45d18b991faa1ee400c8245002a2e8c05c8b25011603c441c89e717fe27bc61a8e5913d232c42338b990232060c128817110a21d743b88b9b15563eca0c1c5af1f9105c60458a3d0dde0b6416d85b4823303c45cc87ef21621d743b88b6715562e6a00ccb0b002a2e8c05c8b25011603c441c89e717fe27bc61a89e919fe2e6451e833329c208bc68781a506f20df45cf8b9b031e00643dc8eb9198e1aec6c386a10eba1ddc09c837f014a029c26b8c2e82071a645fb40b981e22e6400a8ba3017200b412340b981e2060a00cc019087a046414f80b9174a159c4f489e71962324443087b10a3a1d4a05cc0b902e22e6a05cc01506062e7408c848b13ce32444f78c350b66006421e80f1106a14045d08865110a345c338845b0172037c27581030c2105c63c684cc823703c42a54119803210f41818b9d002a2e8c59e84ef1736046c5d28119141a33ac0b8411986062e7400c843d167a13bc5cd811b174a218408c8d7908b9046e00a8ba301e22e6451e808b03ae20e433b867513d227bc4f38cb1186a32446db84a480330c0c5ce80f1173200545d18a3d02362e6c00c8ba5011620e44f489ef13ce32c461a8c91248a142c5928523167a52dc8c38db70f75148e7a0829f0f62462c4eb450b802a2e8c045883913ce32440788b99248a27bc61a89e9196228f487e8891135e2cf43dd86771f05006624589e71922)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe7e02383d90bc214742fe86270b2620cc00a8507025220a42df86e5066628642b48a0d19ae376c6f4860486c31edc1fd838c86b7216c329933485ab1d943b180ea83bf017c4e38782836b162c30985fc82530414094804707b20ccc2b483af1a3e194c1998569008e0f6409483af1a3e06d42be85fd0b2a21dc887888e836b04a408296a502b30ccc2b44129808e0f643ae8105066615a43928da30b2a21dc084c64d073a01c410c93970526073caac40978e0a0e7a023c75d0d8a1c3443c810903ae220c02383330b7e1da43b586c50e1a21e44438109008e1b942e885e103ae15a41b080970e4a044405f882b0bc21b142fe83b30252181419e833f02b2007456781b5141a2864686813b0a0d06d636285e11312376c2f5851d0e32373c283870f145d05662f085fd0bce034c2508387095221843e581de812f0e0c0eb8569083a16fc359835b012e07ac0da81731112174475e846305aa05620dac173041a22220acc33f067a07c441585e10bfa179c31f8375094200d41c3813903be06d45068a1319e626244518c6308de164c0ac851d0bd613f425d84b886c304240eb86c50e1a10742df8887008e1b942f0835f06c23b240f583a50b0a2226329807083d70f9c74381ea8b0b0cfc19e836106be17442f085fd0bce084c160820d0c0a499406982d509420e1c0ef84a9941a376c28e8833073f373c28341df9db6336412c4097811a07ac04b40478d8a1c3443c875d008e1ef43724047910e077c1cf80150a0e04242df876b0bfa011c33a8867141a282c6ed88bd25e2175c2ec80150a0e16fc2f3823106fe243488c8c490b0a36f2023c5d70bb21acc3b585fd0bce12a433b8867141622f4444823106fe011a444c5fd0cee4bc2254c5e70cda55146d741df873e141c362870d021216fc43c876b0d661d744b98a0d143217f42df81d70a0e00547c286750cee1acc4a789b112e626f444185d10896096448584a90512077c6d744a984b225a43598c491b2212a46de488390e23bea1cfc8870bc20d3e419851c82131b1444385bf10f21c343b587690eba222408487a3069e20cc2b485fd0cea19dc2df86b3002a1ef41cf487f8bce0964018810703ee41521cfc5d11ca2110c1f68a0d141625cc7f389370bb221fc1e7434f8bfa19d433b88890b7e1acc2f3834f0ba2110c1fb8507002a28645068a0b12e63f9c49b88bd0bb20e7c43fc285050e00c21cfc3cf1b220fc41cf43f790661e8a084c5bf110e0fdc08447bd90e21d7e42d8653193513b622783cb0ba21ef478e43f78d6611dc2ea813b9066162a084c75d0b7e1d7c3b4876b0d8a1c3443c888711121acc2fe85e70a0e0054084844f141a282c50992a11bb624dc451813b068a0d3c2e8920d07ee13b42948517122e03ac1f881b510fe0f3a276c28711250fde75c86ca82771acc0848a0b001e24dc5068fe71bb6248c22792a114261dac3b485e70ad2456c30288950a2e048c07583f71d1e432c1e7813b0ace0a149788d15044a13b42c9847d11052256359828703ee224e11888c2911f189c2c9488b8c56159a444c3cb0209221e362870d110b12242be48838ad21edc8ff42658b7e141c00a8265204522060da81b101f921fe2388285062121f65c98b910ec22e5a43cc5bf0b6a1d7c1ec48778b7e1d842da47c58d721f1464448758cb63b523cdce2118e201521c6c391071a1812003c5bf0a0e001c35c92a08d171fbc2b087f0862b409418a4001866e000227dd22d09f506be3b081ae829701ac69f40198296006231dc63b0031193632680188cab195400c463f8c7e00620a6c14d0031054e0a980188ca7194c00c46898d160062341c68300311a0634080188cff19fc00c464b8c960062324c6490031191e32380188a9b153400c45718d1200622a7c54f0031151e2a38018896b15c44d0401f8766007a000c0010f35121e1c584b4845711541154057890e015a25fd17f097d0d7638b835c8ac703dc2b1486d90f63caa435c2d121dd21a6807857c8e971c747ff43bb80de0eea091c0250245025e86b809689cb1c8c27240418e2e0102014c0290e95219603789f690b353342ca452d8e1e14b2102d27f040921463848898909b1c8ca05431980de0c6205dc0bb0a39210ea26859481330a7c04c48418f2225da37ec6fd0b6920fea188594907b441c2c5483ba186174241bce2703ad157e2af8568906b43142c948319a96179a417d57107b12066652857c902f57ec2df48159dd6075a408d4c50b7d203ead881d6901b3cdc302480b9e9a1812404c6170bcd201626890e88ff72d343198b548d473eb400c46438c860062301c617164115fe2da85fd2162164a057c5070f72179c2be80370c4e175c294891712ba13dc2bf8ff880eb4a143db81d70bfa15a42e88d8507da180c6f28a0b142624dc45186a3079e01d423680af0556077c63747f5903e206c19085a281a3295c06847c78462145a3dec3ed1fb5005600a90648a57005429541a1802a06823dbc0151c85015600a80548f4700549fc4757802a424a08ac0150229043e00a810e8e6b00545374105802a0412018c015006100de00a80368e670054855401f802a007a398c015225d164600a85908e5b005483d472b802a3dca36cc0150db11c9e00a908c8e4b00544f04721802a405a034c01500d11c7e00a921c8e330054823470d802a) (ReplayFast.packedGroup 6 0x77c004822710f61d743af422783be002443c887713fa16520efc1df0f6e15a40eb85d1087e16fc113870d0b2a1b14448894714160a3e2ca85d126a2286449181ca844f192400441df8012077c386886f10f1077e0eb85bf0eba077c1478ffd044e34d4302428f801221dc136c6490b29077e004821903be21dc51f859483bf085c30281d70b7e077c113c5d1087e141c3808ddf141a28620efc5d1042e0e34108821903ae0414096857d001216fc223822704da164c8878071251a20cc2c585d503be03b400c806484db04b42be86150275089e2ca875d1c8e17441c68605087e179c25084d5106601c42c5815f0baa02740ef80f501ee0b1434c82271b31077e91484931bbe1ce45068bf682b721cc3af4141887a126c24b81cd078d04b61bc800880674ec438e83291d7e1b7a004c009069e00ca094c65500e1011e0e3812c806700242be8129008e0f642df875d0a0e005413680330282118c0ad85950b4621dc147831f057a077a147c57d002a16fc283846307b2056c2ca828f0e3a168c78183250546499415ec3eb05631b9490d428f87b21c7471941df8e3a3c0c40e82fd05ee0f820adc35b0b8a04660ad86a30caa194c42b8071042a0a3c08c415b8e3a056c0a686df0aea1d2a0adc71d0c861954329815b0aa656dc038858f03630c9489c41418eba011c1ec8129001209b401985bf0a0e1ae400a857d08c605043de86690caa194c03882152dda0eec351827f052606c421e83df1432190c505853505d906c68d286e10dce054c1ba863f0e4612cca9980128283011c1ec8129001209b42df857d0a0e00cc62d8569002a17f42ca86b90bce05045058a19248a3b9c22a81ef041e09644b8809d135e102c06589ff1402248c7f38973137e0d5c29481dd1b2105063b6876f0bce32c486789af013a041c28b814114324914773845504b105065068ddb1d7100ce02383d90252002413680150a0e15f42df81d700662fdc5058cb10282165443b84250d09050635c875d17ee282c0078937141a25cc7f38ddf089e17f42f3875f10e216d43b2876302823a3c1e78285050e145c1bf82d50ce605840d84141889e1d7432a865300e208541dd827f07ae059416a88d90a2e151411892ba8067075c12286b907b217f42f3875d0ba21cc45fb8845141a282c5098fe712e624dc45e800f114600cc1f583ed057a0fc442d85690caa194c2e2821700e21fa408c81df04fe1572019c44f1d1e0f3c0a0828505620a1c3b1837f006619cc0d8c6750b5634220a0c5d9079e0f4414282b1050e145c1bf891513822374188878308e2016c0d8814084db0054283812904da08a630286e5045e08a2231c58b0f465b2a136c26d03ae18142df85070d720054004857d025217f41178283087a115c22a8de7268636bc2ec85d70baa19d44d889b704b2095c0188cff117a24cc4b488d51b2209fc0ee918b0ad201549128ded01f10a0e3028507293616fa136c6050b7e141c11ec0152c4508a62e8838d1b310026094804707b216fc3ae84630912165443b876f0eda00240eb82290a0e005411e871d2c46181211ec5070b2a17f436f84df047a181400190a71e760e0c2278e34847b141c2f384250e9615a40af8891020e282c50c924508c108a60eb85950bfa416c1148f3f0ad222445058833142e162a114c70520b6075c2fe88330b16000c85390af1e7629fc1c18de10acd0026244859510ee118c02383d9025217f43ae800910661c1436d905b266e4e3c2df85e70b16042462d83290e9638cc2b48e710292036413683e300ca377c21e845b01da452c6f14109a71e416c38286db266e3ff4084845b08b21f6c11e8de326d639c4241881a82131c147fe8e650db609a41f18149214d0026244859510ee118c02383d9025217f42df875d0a0e0054004858b0f4604248118a0b196228346ed85e70ad226bc7c2809d1d721cba004c5070b2a1db43b7875d0be2002411486048013141c35c83cb0bc2179c3ae84250e3a15a436d80091c6602941ba8719141a282c14189728e33286421e82e187c6193499b42838d721db43b78cb1117a26bc04e819d1212177c25784ab219900262b4876d0ede17842f3875d136232c486789af05060274002800911cd08a62f886b90b2a507461a822911d50b6613f918a845317842f38283000a00241144283986a283c42f8677248a28644d888bd0d720f2c1418155095e1d1a141c6b90796179c4d88c35196222f4507885f1432491433b81551b2225c402f8109135e15a20aac2e102a908a635c85df05b223a44b6822921664d0c4d886770cea22f414182588db7135c36f45858a0e16d42df94e10c0912e638589ba88c7118c25c44a59066141a231c5bf0eda1dbc43b85d1008e0f642f081290bce1d74252856708c615a436e8d8313fe27e44918c910b0a181438e8d8f0a0e416c7fe874b0dbe07c4105815f09ae0d5c0528dad0271161656385d088c721142d185d10b7e088423186050a0e0054372838d1c69129643b804707b21d742524463a71e45ac23144a582164ec43224129808e0f643ae8129094a05643228da30b2a4ec443b44639ffa416c3828462897312242ca44a582521c921cfc655111107ae1d281ea82530e7c2be8129008e0f643ae8105066615a411080e1094a165443b93b10b462f84254c4df2ab21b6c231c21903f1)) (q (ReplayFast.packedGroup 6 0x107c3ae80550f6e0e0c2da80070b2a10ac2fe85b3033e07040e3801322860c7413b89f91922081213bc59510921a841f585bb092d067e003842b0b6616542b4841f0eba1edc1c18277141632c4448884903ae0fac0cf4277800e10ac2d985fd0b2a16d42b48333083e1edc1c182059dce08143ae843d0b76386c4308cd903ae16fc3e081d104b20fe491f938913d6450c46f890b13fe40240af892304ed10ae00385950b6a15a41c48567083e1d7402a87b7070607342158013063a197c505927f092a10f470d864b228616fa32fccb1112221240eb83eb08b21252215d27f0f6e107c2b485b5000e1654215864b2286068432f8a0b19620c7c350465f9fba170618f81d688570604199875d087a16ec0eb889107f248fc9c489eb141627fc70d8cd921be248c2df81d104b2450c46f890b02be402413bd00306ad001e3d0865f0f1a107c2e0843d0f6e15a41c485670f42071c08b842b0b6a1d742fe925310c2283c72c80071b66164a003c43d0ad20e242b3833300aa1edc1c1804b0e4634ac69688190026166c2c587a30baa001c13b835c8b831edc2b483890ace1e840e3842b070617022cdc0ff1b2d15ce0e08c1d01fe0b44ac681a88abb012c391853289070c8c1689384883f157402a87b70706166c24185690712159c3398593083e1c343d0441f8e46012c42686930e321eac20f85730aee230238cd1430e1b071c30c4673890615a41c4855d0b6a166c3ae87b70ce6450c3c685950e1a19c42a681730c851c362d8815f0af6119c70b87c1108e27e45018c91133e3b9c21b869a8ce7166c2ae84830b6a15a41c487b70706068408b86730b2a473c28385130d261c1e41986508ce716d42b3875d0f42071c33985258a4a2182342c6930ca119ce3d0842b087a170642984988907166c25085c11c42120c2cd45c18aba43fc1c58e210b3601543db87a122862ccc0d081af16561c2c3198835009621342728e2500e1166e2ae80550f6e166c1c590ff164e27f459985c10cd2450c0d08d2b035e20d459588332a6119a603592f28b830e0c3db80550b360e2c5938e21039a20642e081a1228616dc30cc17d1bfd170640c859b07161edc59389fd0aba1cdc4ea8e2100aa1edc42685b78c5a20d22cdc55d00aa1edc1c185690bfa0e242b381cd0b361e848a18595022e27543ae806f064615b4766459b8c9617f2006c42b001915763ae80550f6e0e0c194871d0f2e1e9c3cc87850aba166c2b485fd071221b42b3459b80aa1edc19483831c420e2c4368b268abb015438e87b7065202442ae8e2107162ccc2cd883302ae12822cdc7b7038e0e0c5918cb91a1a285c21e8b1b266e12522aec3830ad216541c48567038e15b42ae88330b1f0054766456d887a113c24a933703ad157634987a3199515160a5859b0d1d12064398481270914e633b867510ba1fc415b8cbd09d313a418a45358c5a206226ac835096f1884419883c894318cc41a44939c42015402587b7109a1c8c27284b700e1006e915801a890701543db804d08e318a440c44638a9a1d4217dc47d0e520ca417d81570fb20102223c729065202442e08f6d02ad011e02584d1008e139221fc3790c6910e65df876117850e861a283a11015107e2df85b50b2a1e8c3aa43f18b760f8a1efc44b0d850f46193812c828318642b3412d8c8e192c03841038c2a162a04bc87b083d0086004875d025a025c010826d13fa165443b81030822050415fc6470c9637541e841418e0a05020cfc5bb09310116022839304a90506208887b0c8e192c038832704323e54a9395ff074a46c40cf95b70fce5b7c32141038042002404b826d13fa165443b887b020616fc3ae856906660afc323864b266e01c419383d10e0a1c742838605045e050461c43d190f6354441285bb18810cfea96856c85ab1c7416a433d80260c7e0a983e2857f15a443d805507121c7419485671aa216ec638426d801219243864021812e0024010870d232e21e2010c2bf0f6e16fc096857d00121b141368569066617442f3876f0eda1b749a8838513b6248c7f3802101961c1a15fc6e50ba216fc04b812d0afa00242f3875d0c921c342ca88770c8e192c8d5807104323ff41b2835f0a0e005405f838324360afc203882b013a1f1c6cc42f79d72145a15fc75d0012025c324859510ee1c3437285d10b7e04b42be85e7054608641698ffd04fe141c00a86b92a02286490d833d067e28345058407131222f404e85eb0e8e259c1628539233d0a8e15f831b24c9089e22a820e83bf172c725410390ee002443d80170b7e179c3ae87b1002a1c142db881d1036060419385c90d3201c40af809c815318542c9409785461654386822703be04140eb812d001216fc3ae809705ee1c142db81030d7e1b0439c873d0e0a113c5fb857d0bce1d745068a0b131224dc1eb83cf02ca1b7c04e84bb058a02a42f541038302179c41689731276283418f844f07ae0f3c0b2810301390c7e4b98a0d0e762fda17bc09703ae113c2df81052a02141a176d3550b924b2204bc009025a15f42ea858b03ae0a8c2ca870d044e077c08285bf05da20cc283844f0c8e192c038874b064e181404b8c23077a0e0c9658566812f24ac4978891186a15a404b90ae85db075c2ca85bf0c8e05fc9aa84390ad20b3444889b10e96315c16ac0970c090af61c485668547) (q (ReplayFast.packedGroup 6 0x9dc593887b09064bcc29a4277801a01543db809b00a6001c1c1832902d61282006c27d0bfa1edc02a809b00a60e0c003832902d6164c00680b38c4e2062006c09b00a609dc3db80550136014c00680b30b2a001c417875d034235ec78c427d81360e0c3db805500a60ca413e40b38706015404d80530f6e0ca4059827da4fe4b2a006c32919ea21c400640b38136014c003838300aa1edc194816b0e3e02cc13bc39d092105ae025872924120b3c13e40b3800e164c38f86510a2a026c029816b0b2a001c39981a10ad220bc3ae8277136236f4252409b9c420af42b44053800e20bc3ae80550f6e026c2b485b500a6164c05981a10f4a045c399836705ae17f42d8834281671edc02980b3000e026c15a871f01be107a15ac007013620bc15a86b10a0e20cc05942b58166001c029809b0b2616d4417875d00aa09143db86cd134a309c67b8c91140227448f883690bfa0ad420fc8330d590da62da85690bce119c2d886270fe615f406f859521fa39a44d786ee86873a246d9848b13a627444e781f703fe33cc45e8c910d9a1d0c70e896f1b8d0ad671e8366850b03dc07a803081671edc04d846700aa0914003882f0ad2014c2c582850b2616d43ae838305ae0d0c15a8e8d141e39641b481170f26354c0e380b30fe60c0424f88730ca10da63db8055000e20bc04d85b500a6119c1228569050a1d7405987ec868716a43df8e1f0ab50b5e3ae87c123e2282c50788bd1cb236cc3f785fd06020b5c4398c53270a354c2df42b58f6e026c2338055048a001c417856900a6162c14283330b6a179c085875d041e0964465891501660d0c1b485d50bb617741c381f70d9e26944d68cf71922249c4e887f3062a0ad402c92d906ad0da64758973184e396450686cf0fe607fc18a43438e661e5451f865081671edc04d80530b2616d402a85b1016617f2142c593066616d42f3875d0b2a22941428c9117fe262c746855b23e2083c12b8259122a23ec1b4834b03ee07fc4248235062a27fc5008ea31cb21fcc1a189730bb617740184343904e143c07a838110ba0d0a1b4c5b50ab6083c48a82590b2a164c2f3875d06d236d436a8409081633dc18a810713a216b43f943698b2a164c3ae84c3097a0da410785e701d6102c42489ff19e6248c36783570d6e179c1078031018603aa1b4c2a90a910a164fc8846816b02d41c3405380aa026c00387b70706014c1b38a4b050a1ab21b3c0b30f49014e04d85b50ad2001c417875d00aa1edc02983690342045c39983890eba22140cdc5130bce17542ec85d70b1620cc28381c9033633dc45e92750d9e38740fb8367233d0e26199894f129a23ac88289d1141626944df87ef1b8e2fdc36787e30e86387465e836d83ee25ba1b4c7b700aa001c417809b00a619543c940538bfa1ab438b88330b161e8c029431da50233dc658894f21fa212473489af0bb6017c1a5895909921b4a029c5b50b2a2294289875d00a635fc413898d1416156c7738d0d2392095c1b6895f09f2181a029c7a50b2a012c2b485b50eba0e0c13b89d11416217c50b8d0d0f62075c21e8f4100a609f418083230fe61ebc2d285770a6509de67b8cb10bed026e00387b700aa0e0c1c5809b04ee3ea44198039050b20cc02581cd238e54fc93f94670a9109de1c580550f6e09dc0598b2684ef18a4102c4891031026e1c58835050a026c02a87b7016721cc2418a3e81370e2c0038835096e3ea2003c0550f6e001c710838b0136450c3c880b3009a04de41a863325e62c9a059c007071602cc04d87852082450c40c80550f6e38840e383830b6e04c60258dff1b2e150c78a84ff1009026e0598055000e0e2c710841f0eba1edc1c1903f25a60ca43cb87a71666071c09884950f360a041f58b1b089e31fc419809a8263071c020871d026e1c0c4198509195604c209bc1a3026305f409840b380aa02cc40c81371a5620d209bc0b31032001c1c58205026e1e9a102c055000e0e2c10281a101662064710841f0f6e0e0c87f8277050b18cc59342779536073459981af16561c2c979832305a237ac83a84950472135c68381a301aa04c2102c0b31032001c1c58e2100aa1edc8a1804d106a04de3198669164d02ce003838b00aa388420f87b7070617840599143038e18b441a8723019e4112059c0070716068413b80b3026e43fc41483691c3628346ed86f3040909de02a8285106a1c8c13b42858c5a001a140c7a7038e105426c4277800e0e2c02a844f16361784710841f0f6e0e0c1408277107a033c0e384928503012c19487a70082055c0e384151a5909de00387b700aa3884426804b0716184c593812b13fa1eaa09bc007071606843ae80b321fe386c5068a0f1cb204dc35c82059656067e4199044826f015487f838b0c5a20d43918e210096376c1c189730baa20f44198ead1655033e0258d970b3604dc009801b02f634b2059c75d0f2e3b345994007883e1b1402a87b7070615a419983890ace001c19487970f4e1e643c28595038e15b40d0815f0ace179c3ae8245033e16ec0eb889107f248fc9c489eb141631fc4ff818d05020a1c142886119b2248c10782590e7e232c4768973040614a405980ce833f071c194875d092a127463883eb082a1fdc4248c7f03ae27e433887a313d632442b9827f10c2004c8be8014800f15a41c485670666) (ReplayFast.packedGroup 6 0x4e41a68e9512aa0d9c2ff88270a2e08c437c434b8e6e014c11d85950b6a056c28985690666179c02a835d0be220cc35685070d8a34ac3dc881910be28345058ddb1962224412889af208603ac09c89091d2a25542c8834d06960d9c41385d70a2e08c40f386f9051a01f427b4367931225cc26585ea86bb056c04d838b00aa0e0c3db8053047616542da856906ba1dc41ec81310a0e1ee41b3435d80a608ec2ca85b5000e1edc4238e1713f21ec43dc8c9106ba141a1c5c053047616542da805502b6001c3db851d1a5620bc3568771108e385c4fc87b119220d7615e8f0f03ad0abe0cd85b48477122440c841f105e1edc3298c9b00a6015404d800702b60da42fe804b0b6a15a419985e7070619540388323047620cc1c0850705361ee435882af0cee19d442d84852326075c5fb8a0d1bb625cc3368d10855f0154329865500e2001c3db83830136056c0258323083e08ec419829b077607c441780530a0e1ac42da87b9055e0d7442f8a0d19e64b3a1aec0070f6e014c1c5803706ba49ac009423b8f6e0154329865500e20c8c20f8c9b0136001c0ad83690096014c2da83830b161e8c2ea838b07a608ec01b829b085749ac187435d8caa01c4048830e8477012c38b823b040a1604009835d1839107e3db865300aa026c0ad884d02510e2e0298569066606843998f611b8d0a6e0f6829a8703012c9398d9686d32b0c240415b80a600141b485fd0f6e001c0ad4369800a014c4428053111d0c3e14b943f0b7618fc38942a98a9a16ea002c0530b6a15a400380550f6e001415487b1022e1ee4283830f105e16542da87710ea609fc15e81d7089e27aa187c70b0ea21b7ca9684b925e50bd68f8885f0cca2182154c00500a616542c985b50ad2179c02a82450f6e119c17a85a90b5a0da44178771108e3b344ff8a0108aa115c6798e5900fe083c3f7891d061e0164154877325e61c7a1b4c0530b6a014c2b48595100e075c04d87b7039a01541c1827d034200847228ecd14023964b0c83010c8e15b217ac0530ad2165404d87b7000a16d402a838305e90d9e403827d03ad08e611c8a0885eb201c0eb8f8900421dc413e83d885a70c8c20982972b8d09f60e682770b7604b4209946684ef15340a5812c82cf245c4c9830f00f201f433e400580a616542da85690666001c04d87b700aa0e0c2fe82770b1600140b386710cee19d413e82f504b211548f88a0d1416377c6ed889103ae3b3401082d30a0e08cc1c08343ac2e1bda17ac7b7000e014c2b485950bfa015404d846704ee0e0c002816704fa16d42c985b10bce09147c487770ef2041c20589af243628044fc8e59192214e2169ca33057a1f742dd8013038203fc167c15303510af6519922d0ea215342a785470b76004c99b814e84fb1ec408b885d0ea21d4c2a6854704fe13cc0eb84fb0b7647520b3c5b50b2617f42d885950bce059a0edc7c108f106b68f88ee708f2217a0b3c1610d3634244ce899b0f821efc6588c9104a2211c773862e82c338344d740058b1616cc2fe85950666042c1228467035609f402c840b135e06b40b0816713fe28044fc89231bbe3964648893506ae3a3c0eb80050b22218c3d88117087a12643a88547266d00162da8c9123e2164c2d8867500fe247418a8db1192247c433a825711e223543b88203000a076c07c8539070109f62fe85950b6a179c085846704fa19dc33a84370f82115476687770ef21faa13ec5b30bfa164c2da81ab094a1ee42c8885f07d6283c24f8e59060242c213bc61b0b2508163ee8462826f0b3c3a8405380a609da098c1cd026101ce020808f088d014e1c5805306f22c9a029c05500a60914349883300e5023600387bc80a701541c5809b0f6e0e0c13e838b011a014c2448fa880a70e2c09b88190c52014c5934137871601541028d2b026d081602a838b011a0af41f5800701361edc1c18323109a085441a82d3040a06841e982970c5a206424492b101aa18cc17a81cd164d0bd624f849505ea11940d193630b6508161c5808d21fe2cac0d78b330c5a0812046c05507160af41f5838301361edc19492cb164e11c402a82bd07d60e0c04d87b706524b2c04642d78ea20f54167c54700e10af61c58277057a0b3c16b808d20810b5e0a282cf85ae0b3c15e87b104ee01541c5800701361edc1c181cd259a41041a1804b009a3b1c4198057a38e068c32b807120de015ca33434380aa0e2c3db8007057a1ec416b92cd09aa410216bc38b00aa0b5c39488350c662c9c1bc827685af0af41c5805520821c5c26a42cf857a01541c582cf0e3a1c2c82042cf84ee0af41c58055000e0b3c820938f097204da167c277000e015415e87b10f6e0ca440e887b01190af613b80550716091424482bd059e2c9c0398633106a20cc6958fa8859f09dc244805507162ccc04d87b707060734979832325e635d490d8b1b087a104c24a42bd84ee12241c58b330f6e02343cd843d2435023602a87b706520e2c04d8245164e01cc31988350e5211f402688331d9e498c0ab81e9011a295c06a8c74856b0bec03b427d903218b441a86290c2e2c9c006883c80a7026c02987b6801b07346ff800d1d8d09de04d87b7071611c45938053839a015440c83830c5a20d47638dff0c2e20f4006c6190035001e04d80550f6e0e0c0038053065205ac00688350716)))) (q (q (ReplayFast.packedGroup 6 0x61c2e286750cee11ac2b482cd03ae194c32a9335030e19242e28920859b1ac42218e51066a0fb45068a0b141e25cc67989231bb624dc72c85d70bb21dd468883cf1fc60b7c43f42c3858601d60f2834b0c92061c39b85c5085217440eb844300e90b0e0f2864907ed09360f286490ba2061c2e287b106960b34126841f087a0b0a20fc1e5030e1cdc32485c5085201d2166c6d10ad10b0e22181d70dda04dc210935e849b15a42da87bf0bfa217421481d707da086c81741e5830e19242e28489083e0a8463c817f049a2d5458e8381166a10c40f282a7859a0a9a126c6490b8a061c20f824d0f62122415087b71072279c6488e51070220da126c78d18f205fc3a987510586093220fc64909124bd41a5841f0f6e477a20fc4890c920dac1a587b7083e18a483c44298caa194c99a8920883f20e44f38c9113de30d45bd8bad17523efc5d38c310d6233c4692885f0c2e10a21e9c29d0d450d2e0c386490b8a11aa0dac8091471061e1a583c10a0e00842da86490ba2045c2e285bf083e0f4c5078e59141628346ed84890afa06d42f886b90bfa179c372800f0d7236cc0e48e0501423ae40c343d39ca20f4a20fc34b0b7e0f042838649022e0084244857d0b6a17f41ec825f039214742f8841f141a282c6798ddb117a3c647028f23094625744b4919e883f0d2c08b83ba87a70e040eb43c18c9212241a743bb8dca21821dad30f16a90d2e1b5864909120d2c97a4189831230ca1b5c83306d50e3620e885a87030d6c32a87a086d7192401c435d99fe2a0c4a7435797021acc5be434da61a2c542938bbe86973e7c8f04337968e2944320833b22ee0cda19ec473242e11ba19bc66d129d078e0f1823484031a2c100431d90662eca167c62d16d9080610087f0826f1e4c09b42b5853e053a157c50b0fa10a668bb87e084eb1e8442a935e806b00d412b42339b8e386c3da91e5032608ca11dc08b0b1508de6e983a5222d05de19b8176837f13ac0df409b8a9e026a026c04d02a62faa119c15518a5084e6628b5083830d9410681c083db2d5484191e083830d9410987348343556416d821c82b710b418340d58ff61742061c38d2dc6174205dc03901760e342e840b3a16600c204dc4cf1af902362c9808b8c2a15f203bc647025a4d54193878b1f62127a039c60d0ea5015e208820500a728cc2dd833c809b05340f38f2f06e9001e3db80550136001c02985e70ad20ccc026832900ee162c04585fd011a186c28e86511d9601cc394847d02ae0ad44178507046e21c42ca81990342008402b9022811b014c03b808b0f4601342b48333000e026c02a87b70ca2209c03982fb08fa141c0f68f850ea616fa045c07700a6162c026800700aa1edc5b4859306f2185440c407780ee01543db804d00a6026c1c1808b012a20cc04685f5016604b43259072816731c42fa832917d61f54698868708b60a6430892c9276e1ea41da87ff04e9023602987b700aa026c003804d00ee022c4198507012a16542c985690bce17f40ad808d0e3a20bc358843b0382030c0e380b31dce096408390fd0efa07fc44e40b3800e079c02987b7009a02542ca80770b2615a404d8a0b1122075c9168a5706ea019406a80b283cf153c3a841c788aa1f3c11983c0818726bc4fc8c912c7226bc4fc8c911dce0ccc35889ff12e6248c679840b02be10ec2f8825903a2071c4a0835718c6030c2ef41c792161cdc80482d703ae113c27941c19cd22fa46d541658462079a046c329011a207a0adc0950b2a1ec45f587d5100e070407f81d70b761a24167408d812a16541948569210a023403685bd02b6075c40387b11e59056e19485bb1e5a2fac401908a811b421487588030ea1022e41980530ad2005404581d7100e014c02687b7011a1652045c053009a1edc02a83290706022c38a85948117014c00a85070042068465c886106d6388c423407780aa1edc026832900a615a4003809b070601cc39482fb08fa01dc045815724c6207c0f6823726f221c422385c70b2a033c98d8753002a201c1f081d6819f1ca44268ecb00e2071c067408b8382166a026c053047616540ad85130ad20ccc2f3809b00aa1edc1c181650042045c045882f0d5a1ccc419858b055e15f402685fd1b76015e18e8a0a809b013441987170096073402b8ec6855f014c0ad823b01160594399882f022e00840d085950ad20ccc15791488117014c0b281170042068411d85950b6a026c02a815b0f6e0e0c69588190eaa1c8c426804b0ad2022c3d181cd025604c46ff91c700e2141ca9f817b1d861702045c5130ad20ccc2f388330a0e022c00685fc82fb37fc0be838081171ae472286770cea27fc76691490cda376c22a808b19dd05961a58053047616542da815b0ad2179c04d8055048a1edc1c1834d105e1ab43b88833108e162c3d189f90cf219ec0e68ec7192237fc07691f1017e096412b88fb02ca0de42be416591b6211c4ff8ddf124626244fc83330baa45242f5850f10261b2445c92bb06ae05940a1434d869608ec0ad8053000e026c02a87b707061c8c68e8819069a20cc09887a2869b1c8c68e884d0d8a16542da804b0a2615a42f383830a0e1ee440381d7069a218421e827d0b661e8c1ae81c709ca01c492f838b8a8e59ea1aec499082a0e021a6c333141a282c6ed8cb104a226bc821884b01d6) (ReplayFast.packedGroup 6 0x1d740048427075a0e7c1918dee833719240cd80730bfa0024244857d0c4e164c1198724833701cc2da83d9021a045c2df85fd091215f412f85930e6600842b4819b071104360e08073021a0a5432e41c180e615a4086860507b207f42da8845000e000c19981c10afa070c283822f08d2344484e89b0838701cc08681dd0cb9070603983d90c0a15a42da88330a0e1ee40e1410d80e612242be85fd0ad2001c419810d0e4a223c1198008821b01cc2da85070f720ccc2fe85e707b21ac40d481d7089e3f3c6cc8a0d141e08c4679892312e639643ba90150a2e04320dbc3af196d04460168edc81bf00241d786531a3d01ce0e0800900e600b406f86491b463b72039c4890c923d5408884890c9209d40db851d0c5220cc039411184ea06dc00380df0c922eac0fd883913de279c61a8c912a52386c126843d073e04443848c6504d21b8213ac1c101be00241198110849b0e0470d843d04e906de06f829509120704324824d036d0a563c68009073e194c0f5424d80123b74119c84d073d07ee34e8b26835700242138983035611fc1f183a51d7a0e7a0f5c545061d077632a81ea823348cc069854f0eb1037e0ee80090382037c01681118c92122476e40df823207040858649000e4a1441c89e913ce32445ff81fb01be1224314811081bf037c3248119036e192408c800710720704085928513d2279c6488bff03f6037c122883913d2279c5ff8c91126e460c8f8917704b2095c46d88fb010a20da0fdcb3f007245dc2278bf70be2047a06fc6490382002406f8038823304640eec649175a12247984119801207043248229035204645da86492022001c0ee8b0f1e9e33f44f793eb186a538418e41dd8c9207ec5d3411983520704324800903ba08a40048f4f13d233dc7e984890c5204620eec1c10c9200240ee8229805a5a9476e41dd8352001c32483cb107227a467b88bd13de39644f38c9103ba07ee00484890c5209c20eecbab1f1a1e7459387e318a6370c0ee823283d71e4c00482050ca60c3c03841e59c361ed421e82d918a5078e004841708d619543298071052e4d341f3847f2505070632484890e4902167e7924f1f0e0cec2278084822304445c141ab8012109c67d81eb1aad06a600486550ca61e4c03882970855061e00486611e7d05d62ee838682b70da4004411982322df2088cce5022104de0048427247904c61dc813082532abc0f1924e82332e04590827127b504465c096251c3501d6469825901f2140a039cb7f160e517c3718cc680cf0e4497a4009891201d40048067022201cc324811900061c7490a8215073d04663248489106d01ce15085510e363b4c2a3952d1a8604a2033c13707b212242be85d100ea00243c387370dca019c2b480070666046408881d707da218c2768a0d1416284c13f8923126e228c0398e011e2e4574747800f286904463298009022201d208cc13700ce15a419980070dca0f64244857d0c9217f42e885e7001201d43f487a30cea19dc32988330a0e1ac408881d70a560fb40c38939129228341e7846d1ca20b8c15587c30b3904463c3804d02e9019e03383830186194c899865512fd019e09b8075001204640eb83d90222141c35881050dca12242be86490bfa17442f387e90e4a189c2c9806710c611dc5068a131bbe228c9278f871caa111411880ed0c0a14a41d9804b122e04d40d5833c80cf04dc32485fd091215f43928075001204640eb83d90222141c35881050dca17442f387870d2e19d433b8653030e44cc4a48a0d0caa11cc728807106021ec41ff81e701a6056c0338364830f377c4b9866d249d05d699a83e7052e04a209bc0750fd21924244851d0be220cc97a83910892061c41b8137067618a45d38ba9261e071c0ba89e6830f11240048075296a1e1c43087b10caa0b5a0bfc6750cee07920bacc9117fe0a6209bcb7b169e2dfc4348449072227a44f389f319222ffc4518b3918663c3c72a8a1708a2461c2c6811f041e061a08cc787009a10741f386550ca658d2088c07500121e1c32487d3040a454c0f387530a8e44cc32a863b0c7e04dc16b829505820a4422e83650026034c78a8175035100260bf85bf00ea00243248489069e141c35c85fd0afa189c2c980150a3a1c942e881c106c2282c088856906660d7411483ed0232075a088c17f0c9217f4244857d0c4e164c004834f002a141c392811119ae04141144111801201d40bf85bf038228346ed82d5091215f432485fd0222222a0e0c17f0c9217f42e883bb1a7a04ec00a41b7800620da088c6550ca601c410c84d30221061e0db8915067904661c08797023100260bf85bf07b21ccc3248489001215f42fe85d10bce0f0428380150c56184c37283bb030e48345068a0b1426175c2ec85e319e6377c45e88a30da60cbc0ee82ad0a520dfc36588d3121a1b440fd916f01f2110488c4187830e15a4a8583ba830f0f642e88489077648345068a0b0c0a25cc45e8105065e10740c3827f07ce05341d281c11111061e20e83b329d60d7c06e865307e905fe244817f030e451a0f6c66d06e1061e0bf836b091218a40c341e580fe220448e833c830f29348f0417f8c920dac0f640758c92171403a8381030e19242e2807518f205fc15081e509121974153843080eb01d416181e507b2141c12684890afa16d432485fd0ba2)) (q (ReplayFast.packedGroup 6 0x3a403a80150775040600d80c90bfa15f44478009019215a400d857d0e4a147419984670b2a0f643f488330a0e1ac408c86050e520ca417d810100960ee4931829b03e21d4c0108121026e27fc2f2892306a904663588fc503fa0fba06fc009298d0326003801b01922c845be8009170e2dec51a834f16fe20e44f489ef13ce32c461a8c9117fe43f44d792450351032600d94c10036409c03a86291752002435886291482037c5d8407580360d3a020c7d30579006e003807507b2010428386b10afa15a4064871f00360ccc08c401b8afa164c30a858b0a0e1b64358856910f60ccc0ac860518e213d421e83eb06ba24ac0b589dd02f6006c33f8f1f0c8505ae71b9362823300242b485950ba21b7413585e529ad032600481190b9601d402083d90a0e1ac42be85690b2a032425d85e30bd2253c4a689b113f2247c6c183550ba207f4302803d037e02da064c0090232172c020807507b2141c358857d0ad2165406481590c0a1ca4025804302d614cc27586dd086a12cc288835d09ce26c42bb96a10de105ae0808b6882b31ac40fe8c87192e26942f2894c8193002408c807500820f64283857d0ad2165434685670192325c30281590ade17420acc5cb10f62da401e875d0f623744275867f016e18443578acf032e58a208cc07502b1040619483b902d5032e20580cb04d501d6020807516fa04045bf8b21000e00245c38a3501bf20e44f489ef13ce32c461a8c9117fe43f46928cd3035101d603a80df1fed01360a684910099037e03a811901bd063e2f289da823300245dd8617171a18c4579818f107233ac33f93c7023101d602080df00ea04341678169000e20e20b4c9e913de279c61a8c9117fe32c44d790fd19ee24140d5410d801259d203ac04101be04340b48075031e010441c89e913de279c67b8cb1186a32445ff890521fa26bc014819b03571ac469281a99b921eea0cdc5cb16221ca402580430a6613f4567407580122f0c00486b114b217c40c7810b107227a44f789e7181a30d46488bff1a4a0ccc4a785d90a52372403a416981be04340c7804102d2056a0c7c7b707424f1c021847d076231c20b4c5cb107227a46758cf7120a00a49a8861710762c2443d81cd007a168428c415b801213c2086c0df0082001c086883913d227bc4f38cf7196230d46488bff120a43f44d78dc90c62182c57a410d8012567a06fc9a9165201045959045000e20e40e389e913ce32445ff8c0301be001c2f886930cfe4f1c3258151092221843f087b122ee0b5c94240df801232c40908b32808320cc02040958012037c2ca4041808215f42b483d90e56162c2ea86150b261c3c2e5800702b61f4c08680090afa162c30a85930b2a181404a90f7107504de4a689a5123e04da0adc00906660f642ca80210e663da44a685d1134a27e448f887b109e0fac27a860503fa04de3fe86d281bf43dc2e840419066037c590800716fa1cac0858eef0e1e172c02087d3021a00242898b87164228d43f48b072de205a2020c00916ee3bbc5c38b7d06ae005c6e28b07009614b4020883b080611247b485f318fd037e41980090c2e067c00380df0fa63bbc2788b8d147200a4584803d125a20ea014c1fd1eee27a467b8cb119fe303487e89af1cd23044075802904dd04669a88b56821b012c021853309fe10d475484e681bf1cac0cf88330012185c3498eef195e13c45c6901f0ece3714584804b0a5a010441d8bf313fe27e46ef8c911b92121c22487e0815f1054057409590f61f4c3878a9f025902060a98073a24204b2004c649091200240868427012a01cc1cf82191fe101ce03980810c0a16fc06f81d7026e16d47ee8a0d1bb653840cd40df812a043406f81aa812b01cc2be80810c0a00241ec80950b6a046408281d702b6063c0cdc34f0a0d063e3dc86b11bcd056e0048095010216d430288270baa162c41985070f72402c7e7411982b60434040800908d6078c429839f075e43d410681191aad056e03987330b7e00841ec857d0bfa020430285e7021a04dc2da815b020a075c2278e891fba087c2d585af141a282c6df8fe7001e07d40c7415b8012109c0ad81f121ea0d7c1b283a5199a11fc21782370719056e6df86cf13720792088c1110e490436244851d00e60024086807302b617f428e85690666020430280070b7e04dc2da865d1066066a0adc51d00e600240ad810d812a04320cdc507231215f42eb85d90666020430285bf033616d411580210a0e1614141822f0392189c4d889b708ae00c412b8cff120e07cc4558ded154d066e00488710f2e0d6a0adc0730afa15a40408007026e16fc39980210c0a0f640fe83330bfa179c2da81170456439c7268dbf1f4e3b9c42f85d90bae26b44e886750062249c1848a4301961412039c13700e502060408137826e0022040c15b091201cc2fe8081030f162c309857c82b7056c04086590d1902060048081026f21c43af879f073d02be2dd849a8103066c09b808100e61d5a040c0730012066c04080210e6619242fe85b507b2045c2be91cd0b2600fc39240818336061c0398009033619242fe85b50be20914233857d1066070428981a903ae0f6428386b10f7215f42f3810517ee071c5068a0b141e376c4b9800f1cb2345c75c85d70016020405741c180e60f6428386b10b6a1ee42c98501239a) (q (ReplayFast.packedGroup 6 0xb944af807c8173161c361407b82d6002402d8bbb00f652e40048e11177501ee01c805b174e002402d8bbb02f62ecc41c89e71922491459489e911222d045ff80050be2119c3f48a4501721934026933722e206cc03d963922ee1aec35e8259070e029410d8194817300245dd8017032d01ee004805b177620e44f48cb102f62ecc59480050bc206cc03d840910920aec61f407b80122eec41c89e9129e279c64892452c722ffc8bb81d120b2083c470825911de233465889af13e2267c4f78c35198233fc7bf86d7108e158403d8203040a0dda03dc2f3045e095434d837d022606e202dc00902f6016c03d81c3178501ee004817b00b605ac41c89e919ee24144f38c9113de30d47d485210d62349403d89ed1db602e497e8d2310c102e665890fd135e1eea03dc00902d6016c0bd883913ce32444f78c3524421ac46928e5913d23ea4290846700f64bf45e68cfd1cea19dc10781ef122a25841998cc7129e40ec2ff407b82d220e202dc17b00b601ec5958009178624b45ac407b80b605ac0bd883913d233dc48280091072279c64889ef186a27a46588cf70d6201ec5998b27163a077476d81e280f7002403d8bb116c200e441c89e719223b6c31b85f11072279c64889ef186a1ac46928bff13d251a4415844910c202e4a3e407b99a620e4675805d001220e44f48cb10d6233dc0ee89e7192227bc61a860b112219dc76d88631de62d6c59a843d009a0f8c890836280b7016c03d81ab01f108ce3bd8e12835720e44f48cf702f624140d5421f809a0b820d5c83913de30d44f38c9113d21ac467b8cb103ba2ffc66981aa8437153c338864281f305ac03d817b107227a467b89051962016c233864f01f236dc58d81fb8242212c1f581f3809a0f8c74385bb0d4606762a6864281f32c9c358883913d233dc65881dd13ce32444f78c350c16461c7bd840d1c2101ee02d8d4503e600142f0817b02d62cac01c8ba90be21fa441c89e719222ffc2438cb121fa292473489af020e272441c89e7192203e4647807a81f332c487e8a491cd226bc0ce810720b223e409c88cf03f608d441c89e717fe234c415837d016218dc07c41fb9056081418b41f382f605ac5958039175229243f4883913d2279c658889119222ffc73489af21fa2d0c08380eb13920ccc4a794030d661a94026807b032a19d42438fbc832b33f47c187b1014a153c3ad83d30c8502b6319802280b7002423387e902d605ec00285e116662f0c5d886b1107227a44f789e719ee33fc45e8c3519222ffc6929221007217c40ca882b265207cc1e5917703a207bc03f905912e2244414481fb0e6e013402d9275094e177c05680b1187a51f41f5843d22e20f94052829d0a9e1a8c321405b9072279c64886b113de30d4692922117fe20ac8bb81ef138e074449f88d113d233dc67f93290f02016c2078353040b18dc96c41fb80122f24a788fcd095636420f9c009178620e44f48cf719fe0654415932913de30d44f38c9124421ac46928bff126e2ec45a5918703a201fc46f89112876493c7c38a1904620c0a0cac009178620e44f486b128d104fe41c89e7192227bc61a922113d23dec3588cf7196207744f988a303c604fc2269651032a0cf20f1cd470c1507763be884905721b3a05bc5cb007a372c05b41c39c522efa03ac87b17d6206c40e85c300e904de38785cb026e4bcc16882cb10461f6c0e2853c8383081464a4185903642143a840c98fa6032202ed35116a901660048b6114b22d2caad833507da0614728907719b2086c50f8e5f08de0b743e189150622016402e915d1fd60ce20dfc449039506f63ae80170fa61d4c3a881a90e1e42148ce82f883531d4c54f881d05d60caa06dc0092001006e3e987530e1e172c00d881f01b64aaa0cfc44f249e33642d385b88337153c3ad41978012384c5dd417b906600e40b5c3790009059e9a88b4c829f053c009413790f61c3c2e5906725e503261ce82d680831d74020801680eb0c84009401b8b961c3c40d4005800e002403a8a0b13a224ac00283d90b2a006c2da87710afa15a42f3813713fe33cc4c48159066645dc8f880cb0192041c25f84c70bb23ed209bc0090b2a179c4d78137066645dc8f880c882b310240ff910a826f43f4080d043020d032612c81db0b063eaa03ac009000a0f642ca801b1cba16d2002c009003601d40028a7280fb42c40b84005803601d400280091f8501d61a78005800a2df400d8b83000e002476c400580120014a2a801b000a01d40048fa90f6e20e4675807d2d62383c4f6407d8f6e040203ac01b000a067c01480751c1e20cc41d40758c2e06f2014c83302b5001603e8ff7001201f4064807500360014014407d8012006c064807508ce1a4c2898007107200a44f489ef13ce29145dd8bb7176632c472c8c35192226bc1289043240633c4083885f00fa182433286170dee1fc4117816680fb01f465e82008053119c41c89e919ee24140808333107227a465889af21fa279c5ff8c9113de30d472c80291b9245e43058bbf0ee2410c08386ef0233076c3f74101801220e44f48cf7120a279c64889ef186a3fcc5e193b310c239d442f86b1032616240f640c9800e032430b8833171903264198009003613c47148ffa80eb002400d819f1f51006e0038101001203242e8801b0b2a15a46c189f91922) (ReplayFast.packedGroup 6 0xc2a581d70a0e15a42f3821b00f616fc01080150d72017c5068a0b1bb632c445e946313020324518874280bf17f410d85f10ad2179c2f08148806717f401985d100be075c2a582350ba2086c6958095004200545f989f919220eea04ac71d0f0a41b436d84df01b1017e10d88910886282c68680948067152c05583cb0a0e17f42f3821b0bc217c46958033066616fc01080150d7205245068a0b1bbe25cc65888bd135e250c4c080c90e861d0402f8909095e446447280b106f9052635c8333248a3b9c50c822708aa074406489ff1402248c4b989bf20b21d0c0aa82ad08120d42064c9af12860322055c1d7043602ac00a880681571c740ac906c813f02ac0a4809f164e065c5aa8b0d242205d6675805c813f02ac001814902ea01a441c823513ce324404f8ecb13ce32440bf4185965a4d445ad417f902e18ccb56409f81e21ec4430843d013d05d606395f51c2105260a4803882c34b1c5d441498156000c034814900f605845d48bab161a0596139883882c301a40a4807b1d9620e44f78c35102e18cc4068dcf16d905265a18b01107227bc61a8dcf168a1e149d8880e81cb0e7403840d98e3a1e140c2874b1c662fac0a480d901c902ae03480ab02b3137c0684115873a1e9a068c39d0e9502ae055806881830e74060403386521c743c2906d006638cc36d84df03324cdc3a5814901a20f8c027847f04f503264c080ea8183193403840ab8e3a35bc61d40338f0a00ca052d177033d01a600283790003016c1ec800100d20a9c2e8821b0ad216d45fa89f9192220cc3d18c66813f193402691a480d3000402d821b0dba17442fe856907b2179c00280690f46162c04f8507014a282c6588891022a21240eb85bf0eba0322052c58b0bfa1b94686409f8d62319c5068a0b1426376c65888a312a6027c189825908961f3c00892f080d3016c2fe8001046a20cc03440959db6086c19a88911ca2110c83b892b128e1634494856f01560f6a034c05b04361b742e8856907b200142f0850700d20f2c04a80210b7e00541848bf3244e48ec626933313fe27e40fb8ddb192248844b78ef2812b086c36e85d10ad21aac3f485d10436491476d80951a6e2fcc91389ff140a07fc6ed88a32442083c48a83110dca28da04ac7e90ba2086c2f3877d0ef60294326804d073a360c03889ff140a44846ed88a3087a488404a817e814b1dec3be875d1db649148d4885f0a36220412c87b101d6027c0b08a050b4a228c23a409fa1fa39a4020c9af020d000602d80c10b1617f42b483d90436001402085b5054e027c00085bf2202492a000c21b0b6a1dc42c587a308ce17f42f385e102ca27fc50089f919e6248c6ef81591cb232441748f83035a00040fe86cf0a1e029404d86848003156c746825711f6083c48a8333114a1dc418a85990fe60df42d780f301ea0004287837f0bb645220b2c21b293e16d204fc7a30ad2086c74881d68083016c060858b0f4617f42b483d90436179c0028165051a075c020821f0b7e1ccc04f89ff13f233cc64891d705d2217c0fb87c906663a344a682590bb605d204fc3d90ad2086c002858b0082087c2df923b0e66179c08a8e69135e03ac04f8a0d141633cc8eb81f7068e1cbc4a7409f84360f647348569000a010410f85bf2476179c4d7809f01d50106020821a851b15a4748821a82cb15a410d85e10a0e01a40b2821f0b7e15e4811421f843e211a0b2c02102ca087e4fc8c9110c610f410f416584361dec3be876707961ac42f389af01d6242419981c7051a0cf45068a0b12e61cbc0fb8164867b4914746820e80d315a410d81d7192601a2060c05b018220cc15342278d3247bc107409f9dce027c42f88610cea089a060c05b000a0f6406084a48013002421c428f80120a3a19cc00910f90cae00487f4863b00242e940e9801203a218bc00910850c2600485108607002426641158012045217cc0091fe5098e004826285d7002444642e58012348a170c00913d90b7e004873085bb002493442d9801253ba16ac009107d0b460048f90859b00242a442cb801229ca161c0090a410b0600486fa857b0024a0d42bb801253c2155c00910b10a9e00486ac85430024a9d429b8012529a14ac0090d3d0a26004943a84eb0024aad426f80124c7a134c00906dd097e0048a58849b00245e44237801216ca11ac0090b45086e0048594840b00245b041e380122cca0e1c00915f906e60048b86836700245e641ab80122f0a0cbc009176106560048b7482d700245cb4169801219ba0b1c0090f59044e00487ae81f3002458c40c780122d2a060c0090ad2165437586b1018200842df80152476201c55b89ff140227e46798ddb137e324479086cf189e0cbc910836d10bd03062fe85e10e6e01a403dc21f009a16ec2b8819c80d3002435885690b2a179c0eb833511220fe44d88a0b1a4a48848c3825700fe0964467891100f603044248069244e27fc4fc900912e624d49b8816325b103061fc83350efa01f44d789f904d6348449a8163069101ee00485950ad2075c1fc85e700f601f44248069244e27fc06081ff19e612fa03ec77d0aa901ee1fc8335018e09aa02dc05b165205ec03d800517662edc901807d06f22e9a03ec00919e22eec41c89e71922217c0c989e9196209444f78c351cb22914922861d135e060c7bf8139197a))))) (q (q (q (ReplayFast.packedGroup 6 0x25638287db012a004c325812d0f4e0c6c40e86a7103d025638285c30129027616482a2812b07640964081812a116c040409590f61c143ed864b0f4e206c40e85c91ba901d602c800300ea20cc1bc905e80eb000c04a807506f2056a03ac0950006016403a80692bea0274396806901674e3c346409d813a027e1bc8eee813b042c38286930b964e3c04e8785003614c4192812c813b58ac4488947141620ec6578443143e11bc72887cb19b20c041b987b1238a4e2204ac83300b101d64198075012a056a04bc5cb10f64f1c341864b025a1f6c297409582d601a4048d38f0c42065203ac83300d20de403a80951ddd01d61bc8833013d016603a8091043615a4283857d012e174402c858b0baa05ba02cc0910436025c36e85d10a0e15a402c80030d2601a42f880bd0b7e008400a86b917e635fc5008947141626fc72f886110be1d0422580b8812f01d4048857d00b2000c03481550b1602a42be81550b1605fc0a04091812e01d45908059000601a404880bd25a620e44f38c9102a22182048c00300d202444d4409780ea000c034809702ae0274b4780b3019220ec41c89e913de279c6588c35192206d44d78bf318561f9465740c9969e2ddc4bd92110d1a2c1c45085cb0e36053c021804b0b3e04ac32581b100e1027604b80690d8a02745ac81ab26a2248c81881be813b055c04b8075013a06e415d824d021a081400180690e3603243189211038603e4325804b05ca04ac199807101a23662064d3690409027641c800300ea016404b8157031e17c41e5869313d232c44d789f31146279c64889ef186a22f467f8ceb1a4e03242018bf31856397c12387e10d86061442e85870b121ae44c0809d076e1d1a064c9e71922349c4f48cb1135e2ffc4f78c35145a2d6ca7f8333090e250c4c090cf0ab20324075418f969e29346564157800601a402c80970179053e2e58518817b1e1402686470c9604b416b82970f62046c1f483eb087a486c3a5814e812f016403a800300d2025c5bf81552d19025e034800300b2056404b8157031e20e44f78c35017a373cb61418f80ea016400181570d1a05fe43d93c7039a1a04341812d0632004a0b0cb0702ca2e020acc7850c8e07ac096415780b201d4001806902ab02440aa86d8812f025c38e93370c961e9c15f41558cfe21ec0e692c90b92170c09693370b764142068c215064a089477a405980ea000c349806900b215a4283857d03ae03440488593020617c42b481d704361a4c084c891141624ac19a844f100e45dc77887e081a3086c4488a0b128e0fe419a85d1019648642218e511cbe11bc66c87cf037502ce06f81b880f721ec3c2807a813f2244b15409590f6172c505868d278e19c4325812d10be1e9c3d8903880b31fa404a809f03c60164122814e813f025404f8b1d26062c6a04fc095107227a4675889126a22cd204ac075000601a404893bb00d2000c0488075016201a40018091012a01d404f883913d227bc4488c352369027e0018069013e0ca4034871d000621ec8de8f0305fa31c436c40918122027e32587a6812b000c03a80690f0a024404f8b2b163620e44f38bff012a14dc57f40958e3a025204fc06900061e140488075013e02c608681b8813f01a40018785012220e44f48891102902563c2856520d9024643d807b87a2077a03ac379000500ce3c280748007000c1a78032800702442b4821b00d200cc38280030ba20ccc62f81f1073a315a001c069012200cc04a800300f6075a04ac06920b60342048c145006501ee4198115021100ce034803300f6000c048821b0ad2141c0eb80950ba203a46c185bf004200545008ecd137e10f4197827f04d20f8204ac1d70afa17f410d851d0c56189c30983330b261c6c04a8a0b1962027c0108846812b164c38d821b0c0a141c9228ee7012a16fc010801505061ae44238455229227fc2eb85d91bb602ca04acee7248a08bc04f892b1846489422a81d111ae31f404a826a813f32c4425809587d602c404a83210d450246048809f164e065c4968b54813f00cc0488629013d053e17282c0813f2c840dc892d169d024603d8003006601a4048814f17522c9c59f883913de279c61a8c9117fe05843c296391b92027c5e9414f806601ec31480908293373c57040918fd22c845bf883913de279c6608c9117fe2dec9228b070372119c31b8633282658e46e481a5041e1b5c917407b806601ec10d80910ba203a406cc021002a033e3728ecc8123024403440b18f0a02c41f593371a4207c42ba86e88163013404a91710ae21a8c0cc85bb0fae277a048c3290afa17f438e851d0c4e1c942c983b908fa498c02581e90486024406784db04c101ee019807b01622ea45938b55032e2dec0c7816e816300cc03d80ab8c524bd4590892d037101ee019851d19ca01ec01982710c5202ac841806910c210f405840c98a2e08c467740b186521c7476e87250772055c17d828101220cac2e380ce815701a438e87850155027e2f8804d0fc210f405887d70d46027c04a40b1809a5a9c3a9875105ae079c14e854d082a053a055c3291dba1c940ab82fb22e9027e321856b266d025602686430a9a0fc203dc07b164e065c8258b3e80f700cc85e88372096017e31481b8806701a404f821b0ad2141c019860500be1744117838480bf027c03485690066) (ReplayFast.packedGroup 6 0x2ce08080b3000a002441c89e913ce32c467f8c9117fe09440128dc923e203bc084855b04b2334c09581068213000c41c89e7192247c45ff8dc913de39644f48cb100aa01040ed82f504b21fb42bd875d067204b4037830e81df000c077952082030154004837900063fea077c00302f64e3c6f940b381de00243968005016605ea077c009000a05ec02a8131013d0326778918480ab002401c4023a306040412c400990660016004802301f2000c0d581e3000a070c1d1883913ce32444f78c3504be0be467e886103262ffc64883a3066608bc1798331244a03bc3484023801200140e180c9048a000c00481ab03c600140e183a31072279c5ff8c9113de30d472c89e919fe015434984670be20be42438eb906f221840f181c3074633f40c9805b0d8a000c0d981b905d6432c15c86c30406160c47889190045034631881b8819318940b54005800600240f18005074220e44f38bff13de30d407c81ab04be0be467e86710192024c0b540c9845e0d0c9124005800a03440018009036606ac0f1825f00aa0be4084816b000e20e46788cfd066627bc0c984550cf230d412b80c91f363ae41bf824d0bba4652084c00900060be400280d1036606ac02a85f1000e20e46788cfd13de064c22a8c350d260324361858905b103460048003036606ac0038097851233c2011c2b7062a1fc2004c00700122cac0118055012e33c421e81af165a016c0968647241607aa004c0090a9502b674d8027852e04b2012c025004e0dda04cc259060a0802006c831147100262f8809700460154349800301a22924199800d10722c444f489ef13ce06941158cb11cb232445ff8d871b921f8421e8009208601047de81db05ea15ec88e875d2cf6151c99b83e101320f8a004cbbd206e0024335400d81a2015405680d100aa0de45bf800d059d034602a80230be21a4c23380bd99e21ee467e8193107227a4658825113ce32444f78c351cb233fc82189af0666115464086c3021208bc19840ad95ea0de4453404184a2410c0204097812e008c05e80ad107227a467f889119062d0c5808b3b0f72024a056c245017a008c02a869308ce02b45a18b8f1122113c748892b0bf651f2056d285107202b466989e913de279c6588cff1cb232445ff82511906289c8bb81090f7247c4274868a817b008c02a80d1107227a44488b431602279c64889ef186a17c434987b919e233f40c99285045e08ac05e41098f7247c407b40d1848a17c401180550d26119c0568109168502b6001883919a627a44f789e7196233fc72c8c9117fe094464191f12c1237243dc80ac81930ee413e406b8f2204b2006c3b90019008e001805500460de437e40238216000c5df8b2f00d60e8441c89e717fe32444f78c3519822c5402a8467045e0694b1c8dc90662095c36b88ab04aa008c28983791d4101ae003806a800b00141bc8054812b19ec229886280d7000c02d806b17263fec310809480d7000c02a805b01920ee40e68b2f01a24bcc825806f00d60c8c41c8b47266e12544f3843d19220f0c8a182d281a3000c06483b9039a05f475040c995f21bf431c80959a562dc202ac095062e02540018e21019201545938a4117522eb4586945715e220e419981a513d227bc4f38cd3196230d45ff837d01de1ee46f48eb90d760dfc821813880ab0324233863700a9032604a855f012a18d40018245012a388423385f101a229047df8ba9175a33f441c8cf1032627a44f789e708aa334c6588e5919220944056c0f70eee19aa04ac095015a078c1d080f9000606ac41c89ef186a0ccc4f38bff045e0df407682f919fa1bdc3389109057902b604a810b08ce015602a8003015a29047df8ba9175a2c34a2b8cfd107233c4049819313de279c22a8c35192202f619886c2815b015400180ad20822cac597861d19fa3d3c67889ef017a279a056c055015a050430e80c882832c4419988390456334c4f381a519223b9c8c18fbd02571ddc70940c980aa20e43dc8cf113de279c67e80bd9cb230d464886750cee1ee43198695240a14e412b822f12be05c2056c05500062efc58a8839066608bc9d789ef13ce069422b8455198230d4648833104ae1b5c45580ad04a9025600382450006119c04a82f9032e06ac0d98cf1017a20e204ac095000e04ac0648b268257119c04a8003046e001c1dc824501a229047df8ba9175a33c441c8455087a27a44f789e719a632c472c8c9104a203dc2ab88010d1503de08386ef05ea1fc2068c095000e032602d824508ce000c314863304e234ac5b68b7110721ee467880bd93de279c67e8e5919221a5429c40958006001c04b8095051202e60d5809d99e206ca04bc00700062cac597845f1635025600180951f7e201c59f40958006001c02d86290c660254695904b166d025641b9079100d022e31981968007001c00140818b260de40454075996236dc8c3860a80b32c0c0b28b5a8023071443d85cb18e5000e001806900b2020403a856900d20164001801100ea164c02c8003011f20cc1bc823a8023086c0eb88911416251c49583f90dd61b143f488330b16113cb138f87249e159c07b80970ba230b41478cd900220aba03ac06900b2000c03a808181021c141bc80950d06054c04786430c960cfa047c1530d06023c38285cb10a2192c3d38647025a027429885530c85)) (q (ReplayFast.packedGroup 6 0x433f801710f6172c00886af00aa123c03b405d80022ce440a8631005a2b9202dc0010012044202ac75d002e2fac4104053858618a41654047a2ee1b0a004c3790be200940048047107227a467b890513ce2ffc64889ef186a014c5d98537161d014e65894b700a62ea4aee82331b6e461c19d91790cea03f2029ccb1296e01d429b8b0c808f000441c89e919ee24144f38c9113de30d45a18b01167e2d048488ee7248a1eec70883eb080e2cd4a1e957e804b031c0cb8289107227a44f38c9117fe21848c38637023d002612280092606001a004c00900822d645ab8a2d067600941fe8e10808300043268f3e804b20e44f48cb1296e279c5ff8c9113de30d48bb860a80473d640004009863a2cd45a18a29167e2d04358883913d227bc4f38cf7196230d464881dd1a4a3b9c3dd815f1c2204841f5849100020eb41af8f3f0a8e3e72003c31d168628a45a087e9027d000e1a28001800e01a43628003000217442b4821b00121bac3729351124640c40e54003800e000c0118b2f00022c7441c89e7192230c467581e3144a00945918c6b0ab609640a884048047008c02081b9004a037a020c02300021edc41c89e719220094000820518ce0de415e402380aa0004011883b004b20cc004402380021edc02d8009271e20cc10940098006000402380010f6e008c3498041004a014c004806b169e185c02e406b80021edc01280550081017600087b7017a2d62004c0010f6e00940208cdd0011015600087b71259014e1bc802380060004011804784361b742da85070f720ac2018c61b0b15008e00087b70082009401181750769008e00087b7004a008c05540258002000c17280b8804700c400180010f6e01041a6883913d2279c6758cb119fe324412880250b9e01744d7867723e2008a018c0010f6e010402d8d2b006101060008003165605446788b2e806300043db883919d6017431981668013000400196b0800b017c0cb4001800e0014048857d00021814023858b0006014c08b8009079616fc2da8569043600c433d8679066608ac06580408063001400180530b7e16d43aa821a80030014023858b000200c403483790afa015405440418baa0ccc2f3821b04b2236c020814313fe28147f389730d820a1405a405582621a32004c0050011014e034803100020154323933700d609dc0294055800a011c2c580310dd6000c2da8569043619740eb8245066a22444958a0b012a437c2ad807f03a223f446f8e911f0e04a4042860112e624e2023c83300630014048857d008e162c05480050ad2000c048857d008e086c01888770b7e141c35c858b0baa3a0c10d40318a2600142b480030b6a02442be80470062075c2c585d50a0e1ee415380010d26179c10d80550c0a0ccc117822b0196379c6cc86bd08ae02fc4e989ff141a42d4020855b013102fe6ef8ddb244a158c37b40318b16141c2f3821b066a22441fc8a0b012a437c2ad862313fe248c37f83530d761af40628030808f000c0028507017e181402382a70002000c00285b50436032443b85bf1afe26c4a7040c9825a0324154814a819304b420986c6817f011c2f88005000616d428387b9054e0004349821b00aa21dc2df81c91afe282c42f886123e2115c361405580aa04b2048c379000101563c882d2808f001400185b50a0e1ee4004c5690436201c0eb400180021474419800880030004004938f0e0d002600285fd000616d42b485e70436141c3dc80090c0a011c2c58dbb141a282c5078ddf1bb632c472c90b31f3626bc128818301d604e439781770c1e25ca023c0470e4a011c00180050012197430285b50a0e1ee411b80010bfa15a410d83c7066608bc6cc843d00aa164c2a091cf0b7e02440ae816d2d4e0f8c3fc8fae8123311c14e82f107d205b424e4055800a15a410d8003196a02fc84c826b07d60f9428f8496808f17c40018005001219742da85070c0a1ee400086c5046e17f42b485e704360ccc117822b1b3210f422b80470afa032c313822f0f7201545068a0b1bb632c48598de904a2410c35d8123012101563dc924500aa095c020895f13fe376c0b840478006011c2a0920b0dc21b7c52d84df2d01011e00285690666000c2da85e7043632d426e80bf04d60fac2058409024e10cc28f8f8907ca1d7443b84fb0dce0b1c80d40098012011c39240918f7201e43bb85af1f1101e63dc80eb020e04e402a8955141a376c17b8366808f00142fe80090afa223c002821b0bce15a400185b50bfa000428380090afa0ccc02340559dce0152023c0cb048a1ee4233804713a2282c0c191f101ee1de4204915905663482023c51301961ee43628cb104a2010482180eb027225540238055141a376c75c8517129e0d9c35d812280ab47c49228258808f012c39183b9048a119c03c8ee708ae1bbc5068a0f1b32377c72c822506f61fc413c80ed0b4a082c023855c801300142b483330436000c2da85fd0a0e00046958593048a1ee42f38467001216d42c985fd0b62179c10d8a0d1416283c6ef8cb11cb203244d782510afe060c37740098b621ee477391f1248a217c430820f0a723e244e887770ef232c44d780ea800b00140bd80550012056c02a816b0122001202ac00700a902ce5c9862116e10156004805516464f44591800502f64e3c3014055801202cc777837900a9) (q (ReplayFast.packedGroup 6 0x152a016c001000e5a94048802d0371024600080ff000e0244b52812b005b00040038091005a5a94065412b96fa04ac7148b8282630004114800681ff000400396a504e200fc04880cb9dde18b441982dc812304c406580510002001cb5284111dba3bbc0e6887b0122523407f82408263000400396a5075e104401f85f51db901fe000841103e5007e0e780008033007c1854007800e01fcb71800700fe00641c7412f85c20ea41314019825e001c03f830b10660062097c07f01150066003807f1fd200641c8830281332c1c1d58aea80ff001c04c807f1e710266000809900fe001c016812b0c5a0e54582412b872a2c1a062c001039a210473c81b705fe450c94c40b18fba153452f409980fe001c79c8001000e0e0c5f0857504dd01fe03f80410e560004020803f1dde20cc03fc0c50256044405880c50256044404c801900fe3a840d788108133000410b80990f1e3bf2095c001018a006400380d5059600fc31682dc825318c416540c5800241fc01c88330032001c06280d50c8a0446000872324cd03561cb8262818b00040628221022103160008019007e0b0c31982dc817f00043888995017e124406240bb9c5e000200cc0070032035405d81290616001a094c001071e431cb7140bb800202ec00340d5800e0354b71838f0202007e1c796e3003e0e44a81401f8002010c394801e8203431c00040d581aa0402093c39104090406033800681ab0004003838f2dc6074c1c880d4818f08141d380f8811713bc0004019818e001c00c81c3075603e404580d120fe0002045c0c7062e006606380cb032a006404540c7818e048c08083790d19048e0008647025a4d541938f94823f0e5c57a410980024d549038abb29b20bf468141018002031c43d80070706040479c802d039a014409a80ff04820c8424f849d07d64d5421e84b481ef000463885f501ee069c23293550b9235ca080c0c7000e0e0c33f80f706f2002436c40f780020bb42fa40f19eea0002077c71b1dc5031e0008007018e3ce401695a4818f00040208110803300043168639037200ec0e14007803220e44f38bff1922031c0038f0f1f0e20cc2fd816a81af08d46b881f880c301841e740978002350c072407ba0b61c1406f80e4803301ec00c8096817b50f40004097812e3bba032c0010c9a1d4c0f392332a4e038c06b80868033001c07b938f017a03bc04b883913ce324400c818900ca185c19c4065812e001c07b938f01e10066000800701ee1c24420938f01de20cc7f4883913ce2ffc00c875d01e10066000800701ee1c2453386e109b613441088071251a0064032810101da36e2080c00701ee4e3cb1540f7817a03bc41c89e9196253ca078c0ef107227a4658883b23d658aa077c0cb000e01ec39540cb805a000205ec007017a01ec41980ca81bf42bc00040cb90764c0cb1540c58002172c66b83b3009632ec299857702c502fe00085cb0e1e0ecc0258043273e14b427f80bf01a604ba03dc37900f502fe3ed9365002502f6000800700f600b443d81370e55025e419800680f70514003406b99920002023c00101c232d2019d3950001001e0238033035609d404e80010066011c1028007052a34bc15d91e0806700cc0238fe9060601ac9838b4280d700cc0238fe9060633c49818b46806701ec04b8b7f2d1a011c04b80330d2617c403589f924a1025e2a580330d2617c404b8033008e3fa4003878519ca17c43498c2d1e3a33643d887cf0ea61d44361854d0302004c148812c817317e46de4097808e20e44f789e7186a3244a5480970d7236bc50c8d250801025e04b8b44806701ec76e804700f620e44f38bff01722b4c31480328173000400383fb0e4902d63a9875103524e9c38d908480f70de4023807b1fd208d4003883913ce324450c88610f6203c40c58097a6062d6a03dcb4316b2582c5d483f3231e3cca023c047035601ec04b81b280f7000402380c70356001c21280f9016a06e41558c37049a01ec08640b5800206ac21280f9186e09341cd93b1032a01bc04540ab8c8e0266000935524790246b09800080ab016c3224047808e152a019cb7f2c4a501a008c001002201c410c8d4309c246c4a9340118e36004401940479072279c2f8805501221a4c023409180020244088409586be0002037c0010cb64bcc03782190f4e549c2f681d48123001c03a808580b60de4322405d877e000202ac05d00aa001a03ac001075e0e6202dc00109ba32d4326859703a90156000805525e60864211813315ca18e459b887509ba34ac6a1957680ab000459f863704ba2b92003c0070a9500961bc8038801300041d68b6910d604b2003c0250012001c5ab93031681001e0128009000e01549818b5880ab009400480070be220e44f489ef13ce33dc6588c3519222414a5b8075008d001e7f48b4314522cd4003883905ce14344f489ef13ce594461a8c9122c6182a012c5f1018e00943498054801317c402d869300122d0402ac83913ce011e227833b19222ffc0238f0e8013002402a807f80022dfc9f78631005a2bd2035cb43089e0cec6488bff2bba011e8bc8cd9008d015602d8693001217c435888a5107227a44f789e7186a32445ff92211a4a01ac03f8055089e0cda02ace13002e015403486d880ff589419d829880d7002402e4069800221ec1d7807680ab) (ReplayFast.packedGroup 6 0xac0198017001a1fa4016400d805600341228005071e528c4f48cf7120a00a2019c0050066098c0068128805300a400293cb0c622bcc09f8af4805300145758b4f16fa00a45bf4033800e003400281310e4900ae00680050d1a001c00682710066421c002802b2806005c00680052a9e047c42389ff19e6376c36684bb0e4a02dc36c409388b20a740ba4033800e0034138800500fe00ae3188262801b01040068005005500b60978e1280570e3c709400d801a1dc45d987e9000a0354678844900822d5a014c3a9027d003600b8245000a00345df8bb7008204bc528813f16b90036003802b018100160068005035620cc0ad837905a90016006802d05ca049c002809c801b028c01696e31c2600b4014803306f2028c9b780b3001a185c3ae80b3000a00b401980a300524dbc4f38c9101261a4c0038b510672112461881c103021f82006c7790eee00344f38c91169e2ddc618855b18d6594407e40b380660de408d40a38146040430b8029005a02cc5a84101814600cc1bc802d169e02ce1c88e128147024c02c817f00660de401480051e22028c3b89688812704740498162814700cc080811a812700a4059802d023a4dbcb71811b014600a401680050126185c5a88b8f089233c2049c00d16ee2dfc83c8092823700a40028ffa8167047408d802900660014023854101661d84b61816b25e502ce01480050165047608d802902fa060c7774029823a00b4014811d000e00cc0c98019005a06240c183eb109232cca81411d800e00b401981930eba19fc323812d01fe05c4063825b026a499408e82930c221b9c25980d2832720cc08dc007005a0014019811b1c260e44170411b8eba0a6c096829701ba046a0b1c02d00510556326839d026a031c0384033828a00ca029c155018100ce019802d2dc6014c41c89e7192200b400292f50892218483c86291f7d00ce029803303063b72029c033005a00140be80472dc615041ce8e130eba058a019c033000a014a019c02d000a001c070808b0bde00cc2ba875d053603fc09a9233023500060f2800083233654000405780ae000203bc0770001063e0ea8000831734bc0004189a19200020c2c2db0001060e66b800082ff18f4000403b807600020bec221000105ee6a1800082ef0c1c0004175a316000207dc0fb000105c668f800082df29ac000416d884a0002092c125000105ae420800082cf2b9c000416598160002043c0870001034e069800082c7429c000415f9eb600020aed16b000100fe01f800082af0d64000415590ca00020a8d0bf0001053e4ca80008297097400041479b120002015c02b0001050e75e8000828355040004137ad4a000209ad559000104ce331800082574e7c0004115a6aa0002086ca7f000103fe8d5800081f346b400040ed98b60002071c0e3000103860708000819b2fe400040038006033206ec4190001036e20d800081af104400040c78432000205ac2110001027e10b800080e708240004067875a000202cc3b3000100e61d78000806700b40458029adc6384a012c0010c8e0134033812c803b08d40269487016a046c351874f0c85006600080e117c24bcc26f9438800b000400c8007000a007401680250e0a42bc014812d01ad00a600087850f4e106c0a680dd23da445a012c019004a027c01c8025800e0064002801d005a5b8c41c89e7192200941bc802910c21ec40198147149900ce1ea812c80531a4cb71883913ce32444f78c350be2001c21e96af00525afc69380592d5a1f140c983de805301340394025805a001400c82351dba0004003801d005a03845f081150951007600083b300650066002801900021c6c325910f215e01c200cc005005a001c000823519ae00643c2812b009a03bc05a80d3054a2faa00cc0010e36443c85791ab00e2053406e91ed1ab9001600e8025005a006400282e5005a031c41c89e7192221843d889ef186a192c014800101f200b4102800703560a84286812b092201340f380ed1d2d001600e8005004b0de4000801d004a03840168019018e20e44f38c9113de30d4003819705ca3434430816b0f622f84419906b073a19341508c5505ae46ac0d040258086001a00ec019004a0072033d1ab23d10096016802480bf1d7400d8016804b5b8c003883913d232c4425812107d6013401383e6803b017c76e80010032017c016823501c2000400380250bde0e7432684e32ab201c400e821d2c8e20cc1e290ea80bf00b400c800700860d3cb71883913d233dc48289f31146279c5ff8c9113de30d497a844918ce594466c805f00ce18a48f38ba726122ea48fc81910f75017e41c89e919ee24144f78c3519622c1c5be8b7b16fe0b9c119822d0d51010e00080e10bde0e7432684cf00e25564106837510c9006600080070032017c863813103720934086802d017e010c1728c250355017e0cb80db0002065c01681d300bd006607f8001000e04c400b90c7005a00647094131800200ac09640ff81fe04c476e412b800201340954131805a022a07fc001005a074c12287e900ce03fa095c29f22e246ac3c4908e80cf1fa497a8629069e019c5208ba7027e2ea207fc001005a074c1228b4f146a2df45bd8391261e04fc4f38b7f192220cc69e8b76805b00041d78007005a347c3238130819727bc61a8b0516da373c5b7409180fe)))) (q (q (ReplayFast.packedGroup 6 0x181406181050e0208bc6cc892b0f6224dc030400b800a141c00580d700fe16fc01080150d72003e02a88471d9a280421e89bf001e0f82005c005001205b4302850703ae002c11e85be8023001402d80550d7215f44238ecd140227e44df8c910e86491414383cd08c214a48a4400b800a015402d81d7001205b430286c50a0e1fa439b8105045e113c0058bf71b32282c1c98cb1126e159c6db9097108e1dfc2ab8024801700243c2800b0f621d442a3802d00d2192c008402d8e4a009601c80f080170014004837900ea17f42b3800500aa141c00580910b7e008400a86b91d9a211c21e8a0102ea26fc007c27f0e85002e02a8005001205b430283930a0e08bc23387e903ae04142278f471b3224ac4978ddf002a1f343e78cb1126e33045068785212e461c9d886d7008a164a004c00500aa00b42c5800f0012174428383d9006e00942df800b024227fc6ed80b8804b001401280e8807b0de42fe403786f20014007802d0b1618d400283d906f2038402185fd00a6164c0268264805b0154002802d0d2617c400780090ba2141c1ec86b1004a00dc2df8021089a112c6bf89b1141611ec779402d800a00242e8800f0dca00f401680e8807b00140428054806f001402a8507004a16fc0108cb91431003e002805500b600f42be80090ba2075c22183f30a0e0f64358800f0b161754082810f006e1bfc4fc867b0cf224e450691eb23fa0f3c616807d05c60962007c00500aa003c34980090ba2075c1f9850707b217c40e3806705be330c3e689f90d8624d40c68e8e80cf001402a85d11e66075a01ec379001f001400485d103ae00bc074800f000a00f40eb404f8f463cca01ec00500aa18147f28700805f001402a8021002a4a9a007c0050bfa022c00280550ace17440eb838f005d002e00280550b7e005494f4009800a015402d850707b21ac404b80a30afa00f401285bf0042005400486051b9e26c461a8cf7117a003c50791d71e421d043a181f5098209fc005817512e210f452988668013001401285bf01ae21ec27a800500aa141c1ec8009009d00f600280a30afa025c43d850707b21ac40eb8105089e00f4302822f00ce162c2ea8de7251600541c1807680cf0014283822f07b2113c2be80670b7e008400a8dcf187226c41c1839319ee159c26282670b25019e00283d9089e1ac40348567077a24bc61a8de90f621b6443d85cb2caa04b201ec00500aa02cc2df80670146025c28383d901ee00f4027c71f009e3c844d28c691b5e08940a3812c807b00f432381088167025c43d806700ed028e1bc8097800a01542fe8097014615f40598a0b0c2632c40fd858a8167001406b80bb009a01fc06680b30b1502ee00280550a0e16fc010801502422864500843d137e0f8413f832e8147001404b85070082181401685bf1b9e376c02a89ff0241025e00285fd0a0e0f6435881d7020a025c2be80d10a26032c302822f0146283450586131bb625cc6588de90dea175c05d87cd1fd90346002888f0af9032e01f87248177001402a83d91cd20272051c055000a016c1ec86b114ba071c2279187248a218c10781ef12c202744ff8ddb12e619b42ff8d12813b001402a805b07b236dca5b80ea812f001408281d70bfa141c0208605012e052c2b34097800a015402d83d9038e08bc2278393077a36644958ddf0f9a33dc6588a0d212239a46db918701f90216010858e80b700142f34055800a086a00bc1a30175001e17780fe800b001400381c301a2001c051400d82aa17b404b4007802e0034002838f000e00140768f38802f003400b80050e4d00a604f815d0282450a00bc029002e20e44f38c91001a0f0c21e80552d5e5afc0d7930c80ab001c00280d701da05d4066851f00aa0de41d281430259015611b932c8067032409680dd052e293c3474029802e20e44f38c9100661784014805b00a901be2a3878f071646bc321853f06e9016e2f080052796227c04e4055800a1bf2019c02900662e0c5bf8a7719e100a6003800d019200a2019c007001a001402d864d02aa46cc04b4029801a001402a8724803f03fc2914017800a007caaa801f002e0034014883913ce32440198631000a2bd46c78af68067279c64889ef186a27a45ac8a2d16b653fc35c8daf1a4a115c0f64029800e00763c2948703160134012801d0d46190c2b580fe803f007c00b883913ce32440148a772add00a600680050109007e00b8005001a062c3c28007079208fc0a8801f0db21c6c88780ef02d603fc0b78070803f1e149d881670c8a007c06392f2802f20e4006800701da005c014863100dd005e41c800d000e03b4019801700de18e476580ca80df27bc61a800515ea052457b4033800a001c01981590e4900ce3c28005276201bc322400d800a00340e1803301a1030606e829714be18fc1f340b780ae482c09680b10b7500ce1bc800d006502ce21e8d0c81470de4019c005062d0036002800d00661caa039c073047102660af805680670de40a2800c802f001404c816116fd00360198017001a001479c8e12806700140198263025200cc00282630c6e0de4161409d800a3682019c007009a00cc09680dd23d100ce0028725000e0034014864d009a03fc1f39233026500b6326804d01fe0f9c14b80e4805300a42a5402b81ae049422d82b4805301fc003400d800a) (ReplayFast.packedGroup 6 0x5402a800b07b2001c30280110026174400e8021087a030c03183eb0046009601392648047000c3ef8003001228cc14e8e8703361d6c1ba85470e92044a010c0050006005402a80070c0a0c341ec80ad0f62434475b83eb063d00760018011069d004e0018009001602dc16880568023000c00a8055000a002c1ec80070c0a20cc04d80430b16159c1c980110ba2008437283c90c3e018c14f85fd07d6293c3a9865702ad004600180090016024c02b802b002602c4166400b800a002c2be80110b2600640814011800a015402d80150a26002c2be81d707b21dc400386050e6e00642c585d5091a0414227851d0d2600445068a0b141e377c4b98cb1126e396435a86b7208602746db94b712120b14083828b01ea0f5c95d837b027a092c08c401180aa016c0028015089e001c1ec87710c0a12342ea8e8d0ab6083c311801112ea28044fc8cf31bbe25cc72c83410d6a0a1495d837b049609243f986d5098e012200cc8330005002e001800500aa075c419800b0ace052c1bc804f0ba1002e00180051066162c003860501e60e4c103803c800f000c0148003000a015400580190b26001c00e857d0c4e17f405b86e51d9a001431385fd0f620304096401d800a000c02a80070016026437291bf0006001400388330b1600742b3861f00790076070818500a6036c1ee8c18800f00640038003000a04ec002808c800f015400a8007000a04140eb83d90016091402085d115c64a9c4ff89f90f8233cc6ef8c91014a022c1c740198006001400c86e5003a01cc01088330d1a000c039802110661c5c02580590a3a191c096801f096254fc9dc40218006026c043837500a5007600a8055000a000c00480190ba220cc2c5871707b2002c0eb810515c60fcc953929313fe27e43d887a31bbe24d48a283cf0ace09fc0258059029e1d6c0cd8c190ea604ac2a380d302ee044a00cc003007e01043954011802a015402d89ff141a3a34311400b802a015400180050eba1dc40ae83d8800f1bac001c011003a001c00c800b0eba027c37386d90016027c02c8015000a141c3dc80030aea03e416f40198032007600280150a0e181411780030186174437287b915be088c4304019801601ac3ae8011802a015400280030a0e1b945f84007802a015400280090a0e001c2df87b310ee000c067400780aa002400280150016000c2e88507000e0044302866701860c3411780190b2615040b2816b00da038c09a92f303e217f412789d91b6100660048055000a000c0088667001608fc0a884dd02f603ec2a54011802a01540028007001605f46958011013e000c2e885070dca1ee44308a0b19624bcc32b817b236647ac09a81d6802300142c985fd000a005428380030dca1ee42924007800a0154004800b00061d7401086670022007400c80070a820f240b286db02dd004600a8009000a000c2e88605061a030c283800b0dca1ee400880e7139e15fa010c37900161d74035817d0c890076002800900aa137443b817b25e50046004800500aa011c26e875d10ee06440bd80fb0c69002e0048005054d000e0028055002a141c00585bf00061814b2f8dce80070024002801500aa016c28380030b26002c2df887703921ae43dc82a701da075c7448fcf089e16b450580a103c232c429d8ee9095a0222005c54b000a00240058605054e000c2a0816b00a200442be801d0192024c11b86a3065a01bc0b4817902e60674057401d8012001400a8507045e000c2c987b9054e00741c183930ace031400dc6270bf900461ce81648017001400482a70006164c02e857d0c4e02ac2fe40038012001428382a70006001400580110b7e044400280550c0a020c6e7401180aa0054002800b0f7200cc007cbe503ad002e00a800900aa00143dc875d10ee00cc323806b022a1814117801d07060e4c04a8567018e0432001c0050bfa141c00d800b00061472005c0150012015400287b910ee16fc35c80110016075a001c01500aa001400485070f720a9c0018e171d9a19c421e844f03ae01bc00f400380aa00540028009054e006c2be85fd0a26141c3dc875d0ef21ddc0358605045e000c2b38393003a024c351806f02d205cc00782a90c85007600281d7020a5962001c00500120a9c283810b0072000c04981710d4601ba001c00500aa005402d87b9114a075c0828fcf1aea0ff403c8a0d0272377c46792bb014e000a00dc009000a015415384dd0a0e34ac3268cb50c0a063c6b7822f0eba450c0418720802b002400285b48013001400a857d003a162c054801b00121c1406f910f00e2192c010401b802a00243958005002a15f400e858b0152015400a801d0042008c00480bf00be006c002805500b61ccc2df86e50afa162c2ea85d107b200942608ecd256a45243e587c90cf600d2012c00500aa1ccc1ec912b0241006e00480bf0036192c2484023802a00243958123004300241a78015801201ec1bc8015003a18d200ac379000a015400a8235004217440048833037a1e8c95a4021811600560028055004604dc0eb844f0076005400e87a318fe0fac05e401d9066002200ac00500121d7413687d300c9003e07f83e3029a0e940a180708017035c00740098a96015400280090016005400e80d8802b001400585d103ae00bc02a8005001617440eb844307e6002428387850316)) (q (ReplayFast.packedGroup 3 0x15400580050012045c5f2400d800e00142df400b800e0154004800510ed001e0088007001600343c7914301fe007c0a68e8707ce336c3a68642801b000c002800d0afa001c0088a330026164c00b864701fe009200bc0050035004e00180070382054c005870914ce05ac37084db09a201c405a8017003d0036003800b0c9a0032003c01500aa016c00281d7000e1814082844f0022174406192471292251c4a28ddf196232442e640118006001400888330b160204001800b0e12191c0b5810d0e4d004600285fd0022164c00c80308023000c002800b271e20cc0c3400b800600140058593011e000c383800b800a) (q (ReplayFast.packedGroup 2 0x1d143a186bf0022155c395803902e1005602a800d1c8a0052008c01523e2156c74682530a75003e0048007000a01540058117001d00060028007001201540058117019e001400680150022075c1ec8017140227e44df8c910001005e002800d00aa2adc1ec40138006001400881d7026e20cc21f4011800e) (ReplayFast.packedGroup 1 0x48007000a01540058001022e033a000c009000e002c00680050006000400788330b16004c06b8117002a28044fc89bf1922218421e83e104fe))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2473442 : (runProg 6 (evenMask 217) (s2473442,get4 s2473442 0) p2473442).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h44 h45 h52 h58 h59 h61 h63 h64 h110 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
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
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2473442 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2892,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z866,Z3877,Z866,Z866⟩,Z1493,Z2183⟩,⟨⟨(R u71 Z301 71),(R Z3313 u127 127),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1013,(R Z3961 u45 45),Z1013,Z1013⟩,Z1621,Z2410⟩,⟨⟨Z513,Z3509,Z513,Z513⟩,⟨Z1163,Z4034,Z1163,Z1163⟩,Z1777,(R u123 Z2640 123)⟩,⟨⟨Z686,Z3703,Z686,Z686⟩,⟨(R (R u27 Z1348 27) u59 59),Z4118,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u7 Z1967 7),Z2777⟩⟩,⟨⟨⟨Z35,Z2909,Z35,Z35⟩,⟨Z896,Z3905,Z896,Z896⟩,Z1517,(R u44 Z2231 44)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3337,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1051 u69 69),Z3979,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1640,(R u110 Z2465 110)⟩,⟨⟨Z559,Z3564,Z559,Z559⟩,⟨Z1198,Z4052,Z1198,Z1198⟩,Z1828,Z2688⟩,⟨⟨(R u71 Z727 71),Z3763,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1390,(R Z4136 u45 45),Z1390,Z1390⟩,(R u71 Z2004 71),Z2796⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3096,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z949 u91 91),Z3923,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1537,Z2317⟩,⟨⟨Z424,Z3386,Z424,Z424⟩,⟨(R u70 Z1089 70),(R Z3997 u45 45),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1701,(R u57 Z2506 57)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3603,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R u57 Z1234 57),Z4083,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1881,(R Z2721 u61 61)⟩,⟨⟨Z771,Z3810,Z771,Z771⟩,⟨(R Z1422 u91 91),Z4155,(R Z1422 u91 91),(R Z1422 u91 91)⟩,Z2043,(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z986,Z3943,Z986,Z986⟩,(R Z1584 u127 127),(R u110 Z2372 110)⟩,⟨⟨Z463,Z3469,Z463,Z463⟩,⟨(R u7 Z1124 7),Z4015,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1741,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u6 Z635 6),Z3651,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4100,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u6 Z1921 6),Z2755⟩,⟨⟨(R u1 Z806 1),Z3839,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1476 u89 89) u125 125),Z2117,(R Z2853 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2897,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z873,Z3881,Z873,Z873⟩,Z1499,(R u123 Z2213 123)⟩,⟨⟨(R u71 Z309 71),Z3318,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1025 u5 5),Z3965,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1627,Z2419⟩,⟨⟨(R Z526 u91 91),Z3517,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1176,Z4038,Z1176,Z1176⟩,Z1794,Z2676⟩,⟨⟨(R u7 Z695 7),Z3710,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u27 Z1378 27),(R Z4123 u45 45),(R u27 Z1378 27),(R u27 Z1378 27)⟩,(R u7 Z1976 7),Z2782⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z2927 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z902,Z3911,Z902,Z902⟩,Z1522,(R u44 Z2235 44)⟩,⟨⟨(R u1 Z373 1),Z3352,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1057,Z3983,Z1057,Z1057⟩,(R u1 Z1653 1),(R u110 Z2476 110)⟩,⟨⟨Z567,Z3572,Z567,Z567⟩,⟨Z1207,Z4056,Z1207,Z1207⟩,(R Z1846 u108 108),Z2692⟩,⟨⟨Z735,Z3778,Z735,Z735⟩,⟨Z1394,Z4141,Z1394,Z1394⟩,Z2017,Z2802⟩⟩,⟨⟨⟨Z163,(R (R (R Z3180 u58 58) u61 61) u64 64),Z163,Z163⟩,⟨Z953,Z3927,Z953,Z953⟩,(R u63 (R u27 Z1541 27) 63),(R u110 Z2358 110)⟩,⟨⟨Z437,Z3410,Z437,Z437⟩,⟨(R u70 Z1097 70),Z4001,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1715,Z2551⟩,⟨⟨Z612,Z3616,Z612,Z612⟩,⟨Z1275,Z4087,Z1275,Z1275⟩,Z1889,Z2729⟩,⟨⟨Z778,Z3820,Z778,Z778⟩,⟨(R Z1426 u91 91),Z4160,(R Z1426 u91 91),(R Z1426 u91 91)⟩,Z2051,(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3301,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z992,Z3947,Z992,Z992⟩,Z1589,(R u110 Z2378 110)⟩,⟨⟨Z472,Z3481,Z472,Z472⟩,⟨(R u7 Z1130 7),Z4020,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1745,(R Z2593 u122 122)⟩,⟨⟨(R u6 Z647 6),Z3663,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u27 Z1324 27),Z4105,(R u27 Z1324 27),(R u27 Z1324 27)⟩,(R u70 Z1938 70),Z2759⟩,⟨⟨(R u65 Z821 65),Z3859,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1480 u89 89) u125 125),(R u44 Z2132 44),Z2859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2901,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z880,Z3885,Z880,Z880⟩,Z1508,(R (R Z2218 u105 105) u108 108)⟩,⟨⟨(R u71 Z313 71),Z3323,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1034,Z3969,Z1034,Z1034⟩,Z1631,(R Z2434 u127 127)⟩,⟨⟨(R u44 Z534 44),Z3524,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨Z1186,Z4042,Z1186,Z1186⟩,Z1798,Z2680⟩,⟨⟨(R u7 Z704 7),Z3722,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u27 Z1382 27),Z4127,(R u27 Z1382 27),(R u27 Z1382 27)⟩,(R u71 Z1991 71),Z2786⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u123 (R u121 Z3028 121) 123),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u27 Z913 27),Z3915,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1528,(R u44 Z2239 44)⟩,⟨⟨(R u1 Z383 1),Z3373,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1067 6),Z3989,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1661,(R u57 Z2490 57)⟩,⟨⟨(R Z576 u108 108),Z3578,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1214,Z4060,Z1214,Z1214⟩,(R Z1850 u108 108),Z2696⟩,⟨⟨Z749,Z3786,Z749,Z749⟩,⟨Z1414,Z4145,Z1414,Z1414⟩,Z2028,Z2806⟩⟩,⟨⟨⟨Z190,(R (R (R Z3184 u46 46) u58 58) u64 64),Z190,Z190⟩,⟨(R Z974 u52 52),Z3931,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u63 Z1549 63),(R u110 Z2362 110)⟩,⟨⟨Z448,Z3417,Z448,Z448⟩,⟨(R u70 Z1103 70),Z4005,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1722,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z619,Z3632,Z619,Z619⟩,⟨(R Z1291 u58 58),Z4092,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z1900 u69 69),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z787,Z3827,Z787,Z787⟩,(R Z1451 u61 61),Z2061,Z2829⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3305,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z996,Z3953,Z996,Z996⟩,(R Z1611 u64 64),Z2382⟩,⟨⟨(R u27 Z480 27),Z3491,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1146 71),Z4024,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1754,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u70 Z667 70),Z3670,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u27 Z1333 27),Z4109,(R u27 Z1333 27),(R u27 Z1333 27)⟩,(R u110 (R u70 Z1946 70) 110),Z2764⟩,⟨⟨Z845,Z3863,Z845,Z845⟩,Z1484,Z2170,(R (R Z2884 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2905,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z889,Z3901,Z889,Z889⟩,Z1512,(R u44 Z2227 44)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3328,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1041,Z3973,Z1041,Z1041⟩,Z1636,Z2444⟩,⟨⟨Z554,Z3547,Z554,Z554⟩,⟨Z1191,Z4046,Z1191,Z1191⟩,(R u44 Z1804 44),Z2684⟩,⟨⟨(R u71 Z720 71),Z3757,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1386,(R Z4132 u45 45),Z1386,Z1386⟩,(R u71 Z1999 71),Z2791⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z928,Z3919,Z928,Z928⟩,Z1532,(R u44 Z2243 44)⟩,⟨⟨(R u65 Z399 65),Z3380,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1074 6),Z3993,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R Z1687 u105 105) u113 113),(R u57 Z2499 57)⟩,⟨⟨Z580,Z3593,Z580,Z580⟩,⟨(R u57 Z1226 57),Z4079,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1864,Z2701⟩,⟨⟨Z760,Z3801,Z760,Z760⟩,⟨Z1418,Z4150,Z1418,Z1418⟩,Z2038,(R u63 Z2811 63)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u110 Z3204 110),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z978,Z3935,Z978,Z978⟩,Z1562,(R u110 Z2367 110)⟩,⟨⟨Z454,Z3441,Z454,Z454⟩,⟨(R u7 Z1116 7),Z4009,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1730,Z2580⟩,⟨⟨(R Z628 u69 69),Z3641,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1295 u58 58),Z4096,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1909 6),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z792,Z3832,Z792,Z792⟩,Z1456,(R u57 Z2074 57),Z2838⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3309,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1001,Z3957,Z1001,Z1001⟩,Z1617,(R u63 Z2399 63)⟩,⟨⟨Z496,Z3500,Z496,Z496⟩,⟨(R u71 Z1153 71),Z4028,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1769,(R Z2620 u59 59)⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3696,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,⟨(R (R u27 Z1344 27) u59 59),(R Z4114 u45 45),(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,(R u110 (R u70 Z1951 70) 110),Z2768⟩,⟨⟨Z856,Z3873,Z856,Z856⟩,Z1488,(R u44 Z2175 44),Z2888⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2893,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z868,Z3878,Z868,Z868⟩,Z1494,Z2185⟩,⟨⟨(R u71 Z302 71),(R Z3314 u127 127),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1017,(R Z3962 u45 45),Z1017,Z1017⟩,Z1622,Z2412⟩,⟨⟨(R Z521 u91 91),Z3510,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1168,Z4035,Z1168,Z1168⟩,Z1778,(R Z2643 u113 113)⟩,⟨⟨(R u7 Z688 7),Z3706,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1375,Z4119,Z1375,Z1375⟩,(R u7 Z1968 7),Z2779⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2910,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z897,Z3906,Z897,Z897⟩,Z1518,(R u44 Z2232 44)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3339,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1053 u69 69),Z3980,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1644 1),Z2470⟩,⟨⟨Z561,Z3566,Z561,Z561⟩,⟨Z1200,Z4053,Z1200,Z1200⟩,Z1837,Z2689⟩,⟨⟨(R u71 Z729 71),Z3767,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1391,(R Z4137 u45 45),Z1391,Z1391⟩,Z2005,Z2797⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3104 u108 108) u122 122),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z950 u91 91),Z3924,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u63 Z1538 63),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z427,Z3388,Z427,Z427⟩,⟨(R u70 Z1091 70),(R Z3998 u45 45),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1705,Z2511⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3613,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,⟨(R u57 Z1235 57),Z4084,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1883,(R Z2722 u61 61)⟩,⟨⟨Z772,Z3811,Z772,Z772⟩,⟨(R Z1423 u91 91),Z4156,(R Z1423 u91 91),(R Z1423 u91 91)⟩,Z2045,(R u63 Z2817 63)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z988,Z3944,Z988,Z988⟩,(R (R Z1585 u91 91) u127 127),(R u110 Z2374 110)⟩,⟨⟨Z466,Z3472,Z466,Z466⟩,⟨(R u7 Z1126 7),Z4016,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1742,(R Z2590 u113 113)⟩,⟨⟨(R u6 Z638 6),Z3654,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4102,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u6 Z1924 6),Z2756⟩,⟨⟨(R u1 Z808 1),Z3841,(R u1 Z808 1),(R u1 Z808 1)⟩,(R (R Z1477 u89 89) u125 125),(R u44 Z2119 44),(R Z2854 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2898,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z875,Z3882,Z875,Z875⟩,Z1500,Z2214⟩,⟨⟨(R u71 Z310 71),Z3319,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1027 u5 5),Z3966,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1628,Z2421⟩,⟨⟨Z527,Z3519,Z527,Z527⟩,⟨Z1178,(R Z4039 u45 45),Z1178,Z1178⟩,Z1795,Z2677⟩,⟨⟨(R u7 Z697 7),Z3716,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u27 Z1379 27),Z4124,(R u27 Z1379 27),(R u27 Z1379 27)⟩,(R u7 Z1977 7),Z2783⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z2928 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u27 Z903 27),Z3912,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1523,(R u44 Z2236 44)⟩,⟨⟨(R u1 Z376 1),Z3353,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1060 6),Z3984,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1655 1),(R u110 Z2477 110)⟩,⟨⟨Z570,Z3574,Z570,Z570⟩,⟨Z1210,Z4057,Z1210,Z1210⟩,(R Z1847 u108 108),Z2693⟩,⟨⟨Z739,Z3780,Z739,Z739⟩,⟨Z1395,Z4142,Z1395,Z1395⟩,Z2019,Z2803⟩⟩,⟨⟨⟨Z187,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),Z187,Z187⟩,⟨Z956,Z3928,Z956,Z956⟩,(R u63 Z1543 63),(R u110 Z2359 110)⟩,⟨⟨Z440,Z3412,Z440,Z440⟩,⟨(R u70 Z1099 70),Z4002,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1716,Z2560⟩,⟨⟨Z613,Z3619,Z613,Z613⟩,⟨Z1280,Z4088,Z1280,Z1280⟩,Z1890,Z2730⟩,⟨⟨Z781,Z3823,Z781,Z781⟩,⟨Z1428,Z4162,Z1428,Z1428⟩,Z2054,(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3302,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z993,Z3948,Z993,Z993⟩,Z1601,(R u110 Z2379 110)⟩,⟨⟨Z473,Z3486,Z473,Z473⟩,⟨(R u71 Z1139 71),Z4021,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1746,Z2594⟩,⟨⟨(R u6 Z650 6),Z3665,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u27 Z1327 27),Z4106,(R u27 Z1327 27),(R u27 Z1327 27)⟩,(R u110 (R u70 Z1940 70) 110),Z2760⟩,⟨⟨(R u65 Z824 65),Z3860,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1481,(R (R Z2142 u46 46) u58 58),Z2863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2902,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,Z3886,Z882,Z882⟩,Z1509,(R u44 Z2224 44)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3324,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1035,Z3970,Z1035,Z1035⟩,Z1633,Z2435⟩,⟨⟨(R u44 Z536 44),Z3525,(R u44 Z536 44),(R u44 Z536 44)⟩,⟨Z1187,Z4043,Z1187,Z1187⟩,Z1799,Z2681⟩,⟨⟨(R u7 Z706 7),Z3752,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u27 Z1383 27),Z4128,(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u71 Z1993 71),Z2787⟩⟩,⟨⟨⟨Z88,(R u123 (R u121 Z3039 121) 123),Z88,Z88⟩,⟨(R u27 Z916 27),Z3916,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1529,(R u44 Z2240 44)⟩,⟨⟨(R u1 Z386 1),Z3375,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1069 6),Z3990,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1670 65),(R u57 Z2493 57)⟩,⟨⟨(R Z577 u108 108),Z3579,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4061,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R Z1851 u108 108),Z2697⟩,⟨⟨Z751,Z3787,Z751,Z751⟩,⟨Z1415,Z4147,Z1415,Z1415⟩,Z2033,Z2807⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u110 Z3198 110),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z975 u52 52),Z3932,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u63 Z1550 63),(R u110 Z2363 110)⟩,⟨⟨Z450,Z3424,Z450,Z450⟩,⟨Z1105,Z4006,Z1105,Z1105⟩,Z1724,(R Z2566 u58 58)⟩,⟨⟨Z622,Z3633,Z622,Z622⟩,⟨(R Z1292 u58 58),(R Z4093 u45 45),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z1901 u69 69),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z789,Z3828,Z789,Z789⟩,(R Z1452 u61 61),Z2063,Z2833⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3306,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z998,Z3954,Z998,Z998⟩,(R Z1612 u64 64),(R u63 Z2388 63)⟩,⟨⟨(R u27 Z484 27),Z3495,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u71 Z1148 71),Z4025,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1760,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3672,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,⟨(R u27 Z1334 27),Z4110,(R u27 Z1334 27),(R u27 Z1334 27)⟩,(R u70 Z1947 70),Z2765⟩,⟨⟨Z847,Z3864,Z847,Z847⟩,Z1485,(R u44 Z2171 44),(R (R Z2885 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2906,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z892,Z3902,Z892,Z892⟩,Z1513,(R u44 Z2228 44)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3331,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1043,Z3974,Z1043,Z1043⟩,Z1637,(R (R Z2459 u46 46) u64 64)⟩,⟨⟨Z555,Z3548,Z555,Z555⟩,⟨Z1193,Z4049,Z1193,Z1193⟩,(R u44 Z1810 44),Z2685⟩,⟨⟨(R u71 Z721 71),Z3758,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1387,(R Z4133 u45 45),Z1387,Z1387⟩,(R u71 Z2000 71),Z2792⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u123 Z3083 123),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z931,Z3920,Z931,Z931⟩,Z1533,(R u110 Z2304 110)⟩,⟨⟨(R u65 Z405 65),Z3382,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1076 6),Z3994,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1693,(R u57 Z2502 57)⟩,⟨⟨Z583,Z3596,Z583,Z583⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4080,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R (R Z1874 u5 5) u45 45),Z2704⟩,⟨⟨Z761,Z3803,Z761,Z761⟩,⟨Z1419,Z4151,Z1419,Z1419⟩,Z2039,Z2812⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3206 u122 122) u125 125),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z979,Z3936,Z979,Z979⟩,Z1563,(R u110 Z2368 110)⟩,⟨⟨Z457,Z3443,Z457,Z457⟩,⟨(R u7 Z1118 7),Z4010,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1731,Z2583⟩,⟨⟨(R Z630 u69 69),Z3642,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1309,Z4097,Z1309,Z1309⟩,(R u6 Z1912 6),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u1 Z795 1),Z3833,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1457,(R u57 Z2078 57),Z2839⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3310,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1002,Z3958,Z1002,Z1002⟩,Z1618,(R u63 Z2401 63)⟩,⟨⟨Z501,Z3501,Z501,Z501⟩,⟨(R u71 Z1155 71),Z4029,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1773,(R u123 Z2625 123)⟩,⟨⟨(R u70 Z676 70),Z3697,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R u27 Z1345 27) u59 59),Z4115,(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,Z1958,Z2770⟩,⟨⟨Z858,Z3874,Z858,Z858⟩,Z1490,(R u44 Z2177 44),Z2889⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2895,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z870,Z3879,Z870,Z870⟩,Z1496,Z2188⟩,⟨⟨(R u71 Z303 71),(R Z3315 u127 127),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1019,Z3963,Z1019,Z1019⟩,Z1623,Z2413⟩,⟨⟨(R Z524 u91 91),Z3512,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨Z1170,Z4036,Z1170,Z1170⟩,Z1780,Z2674⟩,⟨⟨(R u7 Z691 7),Z3707,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u27 Z1376 27),Z4120,(R u27 Z1376 27),(R u27 Z1376 27)⟩,(R u7 Z1971 7),Z2780⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2911,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z898,Z3907,Z898,Z898⟩,Z1519,(R u44 Z2233 44)⟩,⟨⟨Z368,Z3341,Z368,Z368⟩,⟨(R Z1055 u69 69),Z3981,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1647 1),Z2471⟩,⟨⟨Z564,Z3568,Z564,Z564⟩,⟨Z1202,(R Z4054 u45 45),Z1202,Z1202⟩,Z1838,Z2690⟩,⟨⟨(R u71 Z730 71),Z3775,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1392,(R Z4138 u45 45),Z1392,Z1392⟩,Z2011,Z2800⟩⟩,⟨⟨⟨Z161,Z3158,Z161,Z161⟩,⟨Z951,Z3925,Z951,Z951⟩,(R u27 Z1539 27),(R u110 Z2356 110)⟩,⟨⟨Z431,Z3390,Z431,Z431⟩,⟨(R u70 Z1093 70),Z3999,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1707,Z2541⟩,⟨⟨Z609,Z3614,Z609,Z609⟩,⟨Z1269,Z4085,Z1269,Z1269⟩,Z1884,(R Z2724 u61 61)⟩,⟨⟨Z775,Z3816,Z775,Z775⟩,⟨(R Z1424 u91 91),Z4158,(R Z1424 u91 91),(R Z1424 u91 91)⟩,Z2048,Z2818⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z989,Z3945,Z989,Z989⟩,(R (R Z1586 u91 91) u127 127),(R u110 Z2376 110)⟩,⟨⟨Z468,Z3477,Z468,Z468⟩,⟨(R u7 Z1127 7),Z4018,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1743,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u6 Z641 6),Z3656,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4103,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R Z1926 u46 46),Z2757⟩,⟨⟨(R u1 Z811 1),Z3854,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1478 u125 125),(R u44 Z2121 44),(R Z2857 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2899,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z876,Z3883,Z876,Z876⟩,Z1502,(R u123 Z2215 123)⟩,⟨⟨(R u71 Z311 71),Z3320,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1028 u5 5),Z3967,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1629,(R Z2432 u127 127)⟩,⟨⟨Z528,Z3521,Z528,Z528⟩,⟨Z1181,Z4040,Z1181,Z1181⟩,Z1796,Z2678⟩,⟨⟨(R u7 Z701 7),Z3718,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u27 Z1380 27),Z4125,(R u27 Z1380 27),(R u27 Z1380 27)⟩,(R u7 Z1978 7),Z2784⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z905,Z3913,Z905,Z905⟩,Z1525,(R u44 Z2237 44)⟩,⟨⟨(R u1 Z377 1),Z3355,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1063 6),Z3987,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1656 1),Z2481⟩,⟨⟨Z574,Z3575,Z574,Z574⟩,⟨Z1212,Z4058,Z1212,Z1212⟩,Z1848,Z2694⟩,⟨⟨Z743,Z3783,Z743,Z743⟩,⟨Z1412,Z4143,Z1412,Z1412⟩,Z2023,Z2804⟩⟩,⟨⟨⟨Z188,(R (R (R Z3182 u46 46) u61 61) u64 64),Z188,Z188⟩,⟨Z962,Z3929,Z962,Z962⟩,(R u63 Z1544 63),(R u110 Z2360 110)⟩,⟨⟨Z442,Z3413,Z442,Z442⟩,⟨(R u70 Z1100 70),Z4003,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1720,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z616,Z3620,Z616,Z616⟩,⟨Z1281,Z4090,Z1281,Z1281⟩,Z1892,Z2736⟩,⟨⟨Z784,Z3825,Z784,Z784⟩,⟨Z1439,Z4163,Z1439,Z1439⟩,Z2059,(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3303,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z994,Z3951,Z994,Z994⟩,(R Z1609 u64 64),(R u110 Z2380 110)⟩,⟨⟨Z474,Z3488,Z474,Z474⟩,⟨(R u71 Z1142 71),Z4022,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1749,Z2607⟩,⟨⟨(R u70 Z661 70),Z3666,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u27 Z1328 27),Z4107,(R u27 Z1328 27),(R u27 Z1328 27)⟩,(R u70 Z1941 70),Z2761⟩,⟨⟨(R u65 Z830 65),Z3861,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1482,(R u110 Z2161 110),(R (R Z2880 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2903,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z884,Z3897,Z884,Z884⟩,Z1510,(R u44 Z2225 44)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3325,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1037,Z3971,Z1037,Z1037⟩,Z1634,(R u44 Z2440 44)⟩,⟨⟨(R u44 Z537 44),Z3545,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨Z1189,Z4044,Z1189,Z1189⟩,(R u44 Z1801 44),Z2682⟩,⟨⟨(R u71 Z714 71),Z3754,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u27 Z1384 27),Z4129,(R u27 Z1384 27),(R u27 Z1384 27)⟩,(R u71 Z1994 71),Z2788⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R u123 (R Z3050 u91 91) 123) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z921,Z3917,Z921,Z921⟩,Z1530,(R u44 Z2241 44)⟩,⟨⟨Z391,Z3376,Z391,Z391⟩,⟨(R u6 Z1071 6),Z3991,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1673 65),(R u57 Z2496 57)⟩,⟨⟨(R Z578 u108 108),Z3589,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u57 Z1223 57),Z4077,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1852,Z2698⟩,⟨⟨Z755,Z3789,Z755,Z755⟩,⟨Z1416,Z4148,Z1416,Z1416⟩,Z2034,(R u63 Z2808 63)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3199,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z976 u52 52),Z3933,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u63 (R u27 Z1552 27) 63),(R u110 Z2365 110)⟩,⟨⟨Z451,Z3425,Z451,Z451⟩,⟨Z1110,Z4007,Z1110,Z1110⟩,Z1725,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z625,Z3635,Z625,Z625⟩,⟨(R Z1293 u58 58),Z4094,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1902 u69 69),(R Z2749 u113 113)⟩,⟨⟨Z790,Z3829,Z790,Z790⟩,(R Z1453 u61 61),(R u57 Z2067 57),Z2835⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3307,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z999,Z3955,Z999,Z999⟩,(R Z1613 u64 64),(R u63 Z2390 63)⟩,⟨⟨(R u27 Z490 27),Z3496,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u71 Z1150 71),Z4026,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1763,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u70 Z670 70),Z3689,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u27 Z1336 27),Z4111,(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R u110 (R u70 Z1949 70) 110),Z2766⟩,⟨⟨Z849,Z3866,Z849,Z849⟩,Z1486,(R u44 Z2172 44),Z2886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2907,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z894,Z3903,Z894,Z894⟩,Z1514,(R u44 Z2229 44)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3333,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1045,Z3975,Z1045,Z1045⟩,Z1638,(R u110 Z2463 110)⟩,⟨⟨Z556,Z3550,Z556,Z556⟩,⟨Z1194,Z4050,Z1194,Z1194⟩,Z1812,Z2686⟩,⟨⟨(R u71 Z723 71),Z3759,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1388,(R Z4134 u45 45),Z1388,Z1388⟩,(R u71 Z2002 71),Z2793⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u123 Z3085 123),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z945 u91 91),(R Z3921 u45 45),(R Z945 u91 91),(R Z945 u91 91)⟩,Z1534,(R u110 Z2306 110)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3384,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1077 6),Z3995,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1696,(R u57 Z2503 57)⟩,⟨⟨Z592,Z3598,Z592,Z592⟩,⟨(R u57 (R u27 Z1231 27) 57),(R Z4081 u45 45),(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R (R Z1876 u5 5) u45 45),Z2707⟩,⟨⟨Z768,Z3805,Z768,Z768⟩,⟨Z1420,Z4153,Z1420,Z1420⟩,Z2040,Z2813⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u63 Z3231 63),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z981,Z3941,Z981,Z981⟩,(R (R Z1582 u91 91) u127 127),(R u110 Z2369 110)⟩,⟨⟨Z459,Z3445,Z459,Z459⟩,⟨(R u7 Z1120 7),Z4011,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1733,Z2586⟩,⟨⟨(R Z631 u69 69),Z3644,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1312,Z4098,Z1312,Z1312⟩,(R u6 Z1915 6),Z2753⟩,⟨⟨(R u1 Z798 1),Z3835,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1462,(R u57 Z2080 57),Z2844⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z3311 u127 127),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1003,Z3959,Z1003,Z1003⟩,Z1619,(R Z2404 u45 45)⟩,⟨⟨Z504,Z3505,Z504,Z504⟩,⟨(R u71 Z1156 71),Z4030,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1774,(R u123 Z2629 123)⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3699,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,⟨(R (R u27 Z1346 27) u59 59),Z4116,(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,(R u7 Z1962 7),Z2771⟩,⟨⟨Z860,Z3875,Z860,Z860⟩,Z1491,(R u44 Z2179 44),Z2890⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2896,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z872,Z3880,Z872,Z872⟩,Z1497,(R Z2196 u59 59)⟩,⟨⟨(R u71 Z308 71),Z3317,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1022,Z3964,Z1022,Z1022⟩,Z1626,Z2415⟩,⟨⟨(R Z525 u91 91),Z3515,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1174,Z4037,Z1174,Z1174⟩,Z1783,Z2675⟩,⟨⟨(R u7 Z694 7),Z3708,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u27 Z1377 27),Z4121,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u7 Z1973 7),Z2781⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z2926 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u27 Z900 27),Z3908,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1520,(R u44 Z2234 44)⟩,⟨⟨(R u1 Z370 1),Z3351,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1056 u69 69),Z3982,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1649 1),(R u110 Z2475 110)⟩,⟨⟨Z565,Z3570,Z565,Z565⟩,⟨Z1204,Z4055,Z1204,Z1204⟩,Z1841,Z2691⟩,⟨⟨(R u71 Z732 71),Z3776,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1393,Z4140,Z1393,Z1393⟩,Z2014,Z2801⟩⟩,⟨⟨⟨Z162,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),Z162,Z162⟩,⟨Z952,Z3926,Z952,Z952⟩,(R u27 Z1540 27),(R u110 Z2357 110)⟩,⟨⟨Z433,Z3401,Z433,Z433⟩,⟨(R u70 Z1095 70),Z4000,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1710,Z2548⟩,⟨⟨Z610,Z3615,Z610,Z610⟩,⟨Z1274,Z4086,Z1274,Z1274⟩,Z1886,(R Z2726 u61 61)⟩,⟨⟨Z777,Z3817,Z777,Z777⟩,⟨(R Z1425 u91 91),Z4159,(R Z1425 u91 91),(R Z1425 u91 91)⟩,Z2049,Z2819⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u63 (R (R Z3237 u59 59) u61 61) 63),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z990,Z3946,Z990,Z990⟩,Z1587,(R u110 Z2377 110)⟩,⟨⟨Z469,Z3479,Z469,Z469⟩,⟨(R u7 Z1129 7),Z4019,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1744,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u6 Z644 6),Z3661,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1321 u122 122),(R Z4104 u45 45),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1935 70),Z2758⟩,⟨⟨Z814,Z3858,Z814,Z814⟩,(R (R Z1479 u89 89) u125 125),Z2126,(R Z2858 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2900,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z878,Z3884,Z878,Z878⟩,Z1505,(R u123 Z2216 123)⟩,⟨⟨(R u71 Z312 71),Z3321,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1032,Z3968,Z1032,Z1032⟩,Z1630,(R Z2433 u127 127)⟩,⟨⟨(R u44 Z531 44),Z3522,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨Z1184,Z4041,Z1184,Z1184⟩,Z1797,Z2679⟩,⟨⟨(R u7 Z703 7),Z3719,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u27 Z1381 27),Z4126,(R u27 Z1381 27),(R u27 Z1381 27)⟩,(R u71 Z1988 71),Z2785⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u123 (R u121 Z3027 121) 123),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u27 Z907 27),Z3914,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1526,(R u44 Z2238 44)⟩,⟨⟨(R u1 Z379 1),Z3372,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1065 6),Z3988,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1658 1),(R Z2486 u108 108)⟩,⟨⟨(R Z575 u108 108),Z3577,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1213,Z4059,Z1213,Z1213⟩,(R Z1849 u108 108),Z2695⟩,⟨⟨Z745,Z3784,Z745,Z745⟩,⟨Z1413,Z4144,Z1413,Z1413⟩,Z2025,Z2805⟩⟩,⟨⟨⟨Z189,(R (R (R Z3183 u46 46) u58 58) u61 61),Z189,Z189⟩,⟨(R Z973 u52 52),Z3930,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u63 (R u27 Z1547 27) 63),(R u110 Z2361 110)⟩,⟨⟨Z443,Z3415,Z443,Z443⟩,⟨(R u70 Z1102 70),Z4004,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1721,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z618,Z3623,Z618,Z618⟩,⟨Z1286,Z4091,Z1286,Z1286⟩,Z1895,Z2742⟩,⟨⟨Z786,Z3826,Z786,Z786⟩,⟨(R Z1450 u61 61),Z4165,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2060,(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3304,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z995,Z3952,Z995,Z995⟩,(R Z1610 u64 64),(R u110 Z2381 110)⟩,⟨⟨(R u27 Z477 27),Z3489,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1144 71),(R Z4023 u45 45),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1752,Z2610⟩,⟨⟨(R u70 Z664 70),Z3668,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u27 Z1330 27),Z4108,(R u27 Z1330 27),(R u27 Z1330 27)⟩,(R u70 Z1944 70),Z2762⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3862,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1483,(R (R (R Z2167 u105 105) u108 108) u122 122),(R (R Z2881 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2904,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z886,Z3900,Z886,Z886⟩,Z1511,(R u44 Z2226 44)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3327,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1039,Z3972,Z1039,Z1039⟩,Z1635,(R u44 Z2442 44)⟩,⟨⟨(R u44 Z540 44),Z3546,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨Z1190,Z4045,Z1190,Z1190⟩,Z1803,Z2683⟩,⟨⟨(R u71 Z717 71),Z3756,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u27 Z1385 27),Z4130,(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R u71 Z1997 71),Z2790⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3052,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z925,Z3918,Z925,Z925⟩,Z1531,(R u44 Z2242 44)⟩,⟨⟨(R u65 Z396 65),Z3378,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1073 6),Z3992,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1679 65),(R u57 Z2497 57)⟩,⟨⟨(R Z579 u108 108),Z3591,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u57 Z1225 57),Z4078,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1853,Z2700⟩,⟨⟨Z758,Z3792,Z758,Z758⟩,⟨Z1417,Z4149,Z1417,Z1417⟩,Z2035,Z2809⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u110 Z3200 110),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z977 u52 52),Z3934,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u63 (R u27 Z1553 27) 63),(R u110 Z2366 110)⟩,⟨⟨Z453,Z3427,Z453,Z453⟩,⟨(R u7 Z1113 7),Z4008,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1727,Z2579⟩,⟨⟨(R Z627 u69 69),Z3639,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1294 u58 58),Z4095,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1905,(R Z2750 u125 125)⟩,⟨⟨Z791,Z3830,Z791,Z791⟩,(R Z1454 u61 61),(R u57 Z2072 57),Z2836⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3308,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1000,Z3956,Z1000,Z1000⟩,Z1614,(R u63 Z2392 63)⟩,⟨⟨(R u27 Z493 27),Z3498,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u71 Z1152 71),Z4027,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1768,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u70 Z673 70),Z3690,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u27 Z1339 27),Z4113,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u70 Z1950 70),Z2767⟩,⟨⟨Z854,Z3868,Z854,Z854⟩,Z1487,(R u44 Z2174 44),Z2887⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2908,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z895,Z3904,Z895,Z895⟩,Z1516,(R u44 Z2230 44)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3335,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1048,Z3976,Z1048,Z1048⟩,Z1639,(R u110 Z2464 110)⟩,⟨⟨Z558,Z3563,Z558,Z558⟩,⟨Z1196,Z4051,Z1196,Z1196⟩,(R Z1822 u52 52),Z2687⟩,⟨⟨(R u71 Z726 71),Z3762,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1389,(R Z4135 u45 45),Z1389,Z1389⟩,(R u71 Z2003 71),Z2794⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u123 Z3087 123),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z948 u91 91),(R Z3922 u45 45),(R Z948 u91 91),(R Z948 u91 91)⟩,(R u27 Z1535 27),(R u110 Z2311 110)⟩,⟨⟨Z421,Z3385,Z421,Z421⟩,⟨(R u70 Z1086 70),Z3996,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1699,(R u57 Z2505 57)⟩,⟨⟨(R Z601 u5 5),Z3602,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4082,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z1879,Z2713⟩,⟨⟨Z769,Z3806,Z769,Z769⟩,⟨Z1421,Z4154,Z1421,Z1421⟩,Z2042,(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z985,Z3942,Z985,Z985⟩,(R (R Z1583 u91 91) u127 127),(R u110 Z2371 110)⟩,⟨⟨Z460,Z3446,Z460,Z460⟩,⟨(R u7 Z1122 7),Z4012,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1736,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z633,Z3645,Z633,Z633⟩,⟨(R (R Z1317 u89 89) u122 122),Z4099,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u6 Z1918 6),Z2754⟩,⟨⟨(R u1 Z804 1),Z3837,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1468,(R Z2086 u45 45),Z2845⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3312 u127 127),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1004,Z3960,Z1004,Z1004⟩,Z1620,Z2409⟩,⟨⟨Z507,Z3508,Z507,Z507⟩,⟨Z1158,Z4032,Z1158,Z1158⟩,Z1775,Z2639⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3701,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,⟨(R (R u27 Z1347 27) u59 59),Z4117,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,(R u7 Z1965 7),Z2776⟩,⟨⟨Z863,Z3876,Z863,Z863⟩,Z1492,Z2181,Z2891⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473442 ok2473442)
