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
private def s2176902 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 136902151184565) (lf 136905372803241) (lf 136350717116456)) (node (lf 99516339626131) (lf 7121298999747529801888) (lf 9445818464107209818288) (lf 15705358438)) (node (lf 8264866511433774596240) (lf 15906480325) (lf 3522881) (lf 8264866511433774596240)) (node (lf 4094042157) (lf 16980336845) (lf 1523719) (lf 4094042157))) (node (node (lf 1613957) (lf 855787295844155546) (lf 62129722662989) (lf 1917114)) (node (lf 963853893275631750) (lf 125908377215173) (lf 16980484285) (lf 963853893275631750)) (node (lf 99517413531813) (lf 123709085573321) (lf 3342701) (lf 99517413531813)) (node (lf 11879702699) (lf 123710025195727) (lf 15435874311) (lf 11879702699))) (node (node (lf 1679517) (lf 106115557138605) (lf 139104127590573) (lf 117661971955796)) (node (lf 120409073901723) (lf 8486466157489772093574) (lf 1157563658807279808) (lf 120409073901723)) (node (lf 783718705347707014) (lf 14430036119) (lf 3359103) (lf 783718705347707014)) (node (lf 132504104607917) (lf 195720318328868) (lf 12885426193) (lf 132504104607917))) (node (node (lf 401425) (lf 105565935583390) (lf 1076488969238724782) (lf 15034171488)) (node (lf 12819112095) (lf 120410416439491) (lf 3162383) (lf 12819112095)) (node (lf 8560118009301034123428) (lf 8120967241) (lf 15301910628) (lf 8560118009301034123428)) (node (lf 1515577) (lf 16040911015) (lf 2064401) (lf 1515577)))) (node (node (node (lf 1204359) (lf 106115288604825) (lf 9150666052579048063144) (lf 116560312827956)) (node (lf 117110136348821) (lf 9445602263833815416992) (lf 2040023) (lf 16644915320)) (node (lf 11476983971) (lf 14027448523) (lf 3318163) (lf 11476983971)) (node (lf 11611234469) (lf 15101239453) (lf 13422362631) (lf 11611234469))) (node (node (lf 1122439) (lf 35738221977645) (lf 132507057873069) (lf 117660629778496)) (node (lf 88520954929301) (lf 8412670172895966150788) (lf 141304224751857) (lf 88520954929301)) (node (lf 6641602578041397330052) (lf 8265082710607389065360) (lf 3457393) (lf 6641602578041397330052)) (node (lf 12819226795) (lf 122610245099679) (lf 16107044871) (lf 12819226795))) (node (node (lf 385041) (lf 139101174472861) (lf 9298240007367613317292) (lf 126458065109076)) (node (lf 4093878293) (lf 114912455614601) (lf 3227907) (lf 4093878293)) (node (lf 1384489) (lf 8120885333) (lf 10201636888) (lf 1384489)) (node (lf 1482805) (lf 130307497435301) (lf 14362001425) (lf 1482805))) (node (node (lf 1450129) (lf 35738356260913) (lf 1657386792662171696) (lf 16107913328)) (node (lf 14966579355) (lf 981897982156300482) (lf 3522857) (lf 14966579355)) (node (lf 8560118009301034107016) (lf 14967070923) (lf 1917061) (lf 8560118009301034107016)) (node (lf 8120639541) (lf 128108608659657) (lf 117657945423896) (lf 8120639541)))) (node (node (node (lf 1597587) (lf 864792845361676440) (lf 131407546245291) (lf 15704948788)) (node (lf 1237015) (lf 1613893) (lf 25233924152) (lf 1237015)) (node (lf 55528894308389) (lf 16040714443) (lf 3539301) (lf 55528894308389)) (node (lf 12685025453) (lf 16980287645) (lf 14362001415) (lf 12685025453))) (node (node (lf 110512261243017) (lf 106115557187757) (lf 139104127639757) (lf 136352327729216)) (node (lf 720660063086346376) (lf 56630687883331) (lf 141304224686273) (lf 720660063086346376)) (node (lf 56627600613411) (lf 14295802005) (lf 3408249) (lf 56627600613411)) (node (lf 16040583343) (lf 53332689952801) (lf 2064391) (lf 16040583343))) (node (node (lf 1433735) (lf 9298023808193998979228) (lf 7449927759) (lf 16913170516)) (node (lf 10805813397) (lf 936859236700815496) (lf 3482023) (lf 10805813397)) (node (lf 10920724719606218129416) (lf 6510272537) (lf 12885991488) (lf 10920724719606218129416)) (node (lf 103366442524836) (lf 129757741613220) (lf 15033171985) (lf 103366442524836))) (node (node (lf 10403111059) (lf 11806208974138999439392) (lf 132507192074417) (lf 126458870415456)) (node (lf 8191210140627843104918) (lf 14027432139) (lf 3408183) (lf 8191210140627843104918)) (node (lf 129204227498147) (lf 122060489179290) (lf 2064517) (lf 129204227498147)) (node (lf 8120639513) (lf 128108608430249) (lf 136349643374616) (lf 8120639513)))) (node (node (node (lf 565253) (lf 105016045559963) (lf 1071986469458493610) (lf 14228602964)) (node (lf 87421443301523) (lf 125907571876035) (lf 141303956185273) (lf 87421443301523)) (node (lf 125905424130211) (lf 8781650092566125297862) (lf 3457383) (lf 125905424130211)) (node (lf 15906349229) (lf 6510338127) (lf 15033171975) (lf 15906349229))) (node (node (lf 368657) (lf 103916399665309) (lf 132507057823917) (lf 14631370824)) (node (lf 828750302635262088) (lf 127007083520195) (lf 141303956119745) (lf 828750302635262088)) (node (lf 6912598055) (lf 52232641372183) (lf 3539321) (lf 6912598055)) (node (lf 97318524526761) (lf 15101206689) (lf 11274616849) (lf 97318524526761))) (node (node (lf 1695919) (lf 4362592287) (lf 131407411994831) (lf 15705227350)) (node (lf 1548445) (lf 1044949476249731208) (lf 3244301) (lf 1548445)) (node (lf 101716705222821) (lf 8120967253) (lf 14362386518) (lf 101716705222821)) (node (lf 846777897163456660) (lf 196819964190758) (lf 1916945) (lf 846777897163456660))) (node (node (lf 46732801155093) (lf 141300197728441) (lf 132506789224625) (lf 16913268832)) (node (lf 106113677893785) (lf 14027432133) (lf 3178813) (lf 106113677893785)) (node (lf 129205167022243) (lf 15101288605) (lf 11274616839) (lf 129205167022243)) (node (lf 66524816023593) (lf 136904835899593) (lf 117659019165736) (lf 66524816023593))))) (node (node (node (node (lf 1204357) (lf 101716973658265) (lf 132506789159081) (lf 16912810024)) (node (lf 117110136283283) (lf 9445602264933595545776) (lf 9445818464106941382832) (lf 136354877866086)) (node (lf 8265006124671624773776) (lf 1941709) (lf 3547567) (lf 8265006124671624773776)) (node (lf 7315267629) (lf 16980336797) (lf 1523847) (lf 7315267629))) (node (node (lf 188423) (lf 103366643761306) (lf 1639371844329504812) (lf 16644522104)) (node (lf 963857191877664902) (lf 7822338331541218279556) (lf 140754468831420) (lf 963857191877664902)) (node (lf 125905692598437) (lf 132506252353743) (lf 3285391) (lf 125905692598437)) (node (lf 11879702695) (lf 123710025195679) (lf 15436144742) (lf 11879702695))) (node (node (lf 1679533) (lf 106115557138589) (lf 9298240007368016167116) (lf 14631469140)) (node (lf 120409073868947) (lf 8486466157489704943750) (lf 1157561459784024256) (lf 120409073868947)) (node (lf 1035920284480454790) (lf 122060220711062) (lf 3383707) (lf 1035920284480454790)) (node (lf 132504104607913) (lf 195719848296484) (lf 13422362641) (lf 132504104607913))) (node (node (lf 663569) (lf 105565935485086) (lf 1974385) (lf 15302606948)) (node (lf 14966595743) (lf 129206509461699) (lf 3211535) (lf 14966595743)) (node (lf 8560081976655523119240) (lf 6510157849) (lf 15435874309) (lf 8560081976655523119240)) (node (lf 4362543157) (lf 15503777959) (lf 2064529) (lf 4362543157)))) (node (node (node (lf 1335431) (lf 136902151184553) (lf 9150634525732254580904) (lf 117659824472116)) (node (lf 7822122132367603810436) (lf 13356277955) (lf 1892567) (lf 2064618)) (node (lf 93469629776035) (lf 14966989007) (lf 3375461) (lf 93469629776035)) (node (lf 12684992683) (lf 16980385997) (lf 13422878792) (lf 12684992683))) (node (node (lf 1237127) (lf 35738221977629) (lf 139104127639781) (lf 14631305280)) (node (lf 88520954929289) (lf 8412670172896167501956) (lf 141304224751841) (lf 88520954929289)) (node (lf 8412490009117514285188) (lf 8855446076609906966672) (lf 3482023) (lf 8412490009117514285188)) (node (lf 16040452267) (lf 1008928926708908190) (lf 16107233392) (lf 16040452267))) (node (node (lf 647185) (lf 139100905971885) (lf 1957999) (lf 15705210964)) (node (lf 10537361557) (lf 128107132035269) (lf 3285391) (lf 10537361557)) (node (lf 31339370061863) (lf 5839167513) (lf 11275378728) (lf 31339370061863)) (node (lf 1387141674337476644) (lf 129757943210180) (lf 14362484822) (lf 1387141674337476644))) (node (node (lf 1712273) (lf 11806208975238779568176) (lf 1657386792661942320) (lf 16644784248)) (node (lf 12819095703) (lf 1053955576194228418) (lf 3391797) (lf 12819095703)) (node (lf 102816082665643) (lf 14967070875) (lf 16107217008) (lf 102816082665643)) (node (lf 4362543145) (lf 128108608659625) (lf 14630977560) (lf 4362543145)))) (node (node (node (lf 1597603) (lf 1116998273120764072) (lf 131407411765419) (lf 136351522422836)) (node (lf 5838675991) (lf 55531042021443) (lf 17249018089) (lf 5838675991)) (node (lf 55528894341157) (lf 14966972615) (lf 3359079) (lf 55528894341157)) (node (lf 15906250925) (lf 1135030265628426396) (lf 14362402902) (lf 15906250925))) (node (node (lf 6198790635083801870468) (lf 106115557187741) (lf 139104127639725) (lf 16913006656)) (node (lf 828750302635278484) (lf 56630687948871) (lf 141304224555201) (lf 828750302635278484)) (node (lf 56628003282983) (lf 14295793812) (lf 3424633) (lf 56628003282983)) (node (lf 8781505959783715651750) (lf 123710025113761) (lf 2064519) (lf 8781505959783715651750))) (node (node (lf 1695879) (lf 1564735) (lf 132507192090855) (lf 14631485526)) (node (lf 1319069) (lf 8560226109437932765320) (lf 3547567) (lf 1319069)) (node (lf 97318121824421) (lf 8120885321) (lf 13422862408) (lf 97318121824421)) (node (lf 103366442524820) (lf 1062977070777794724) (lf 15033573472) (lf 103366442524820))) (node (node (lf 84672462880915) (lf 106115691389089) (lf 141303419347177) (lf 15705309280)) (node (lf 53330676293661) (lf 13758980293) (lf 3424567) (lf 53330676293661)) (node (lf 129205167038635) (lf 15101288661) (lf 1187975) (lf 129205167038635)) (node (lf 35737953542185) (lf 136905372803301) (lf 16912678936) (lf 35737953542185)))) (node (node (node (lf 1122437) (lf 105015911211163) (lf 129758144315562) (lf 14362820694)) (node (lf 118207768879251) (lf 125907840311491) (lf 140754200363192) (lf 118207768879251)) (node (lf 99517413499043) (lf 1712209) (lf 3539303) (lf 99517413499043)) (node (lf 8707709976289488486564) (lf 6510338079) (lf 15033491552) (lf 8707709976289488486564))) (node (node (lf 630801) (lf 139100906021045) (lf 139104396091597) (lf 123158724870216)) (node (lf 102815008792731) (lf 118211393167559) (lf 141303419248833) (lf 102815008792731)) (node (lf 96218610196643) (lf 1540282755446259734) (lf 3187075) (lf 96218610196643)) (node (lf 106114751783085) (lf 141302345375905) (lf 12080021521) (lf 106114751783085))) (node (node (lf 927837191354318982) (lf 106115691405487) (lf 1080995317913796814) (lf 131955757547606)) (node (lf 4228112407) (lf 113813212455107) (lf 3260685) (lf 4228112407)) (node (lf 128104984289445) (lf 6510256153) (lf 1785989) (lf 128104984289445)) (node (lf 170428463513638) (lf 196819494158374) (lf 16107044881) (lf 170428463513638))) (node (node (lf 46732801187861) (lf 106115557105825) (lf 141303419117745) (lf 15705342052)) (node (lf 123705863938201) (lf 1712333) (lf 3277117) (lf 123705863938201)) (node (lf 837765199746654370) (lf 14698586317) (lf 11275395112) (lf 837765199746654370)) (node (lf 66524279021593) (lf 136904835899561) (lf 14631108648) (lf 66524279021593))))) (node (node (node (node (lf 1335429) (lf 136901614280873) (lf 136904835670185) (lf 105565196386356)) (node (lf 99516339658901) (lf 9445602264933595480224) (lf 9445818463007429755056) (lf 16913317990)) (node (lf 11208532131) (lf 6375989319) (lf 3473751) (lf 11208532131)) (node (lf 7315365933) (lf 15101239501) (lf 12885426183) (lf 7315365933))) (node (node (lf 319495) (lf 104466155389082) (lf 139104396091627) (lf 2064570)) (node (lf 963857191810515078) (lf 8412634141899923931268) (lf 778303) (lf 963857191810515078)) (node (lf 125906229469349) (lf 123709085556937) (lf 3408241) (lf 125906229469349)) (node (lf 12819243183) (lf 123710025162959) (lf 1916935) (lf 12819243183))) (node (node (lf 918828892453732484) (lf 139101174472885) (lf 9298240007368016167084) (lf 123159530176596)) (node (lf 837756402579759250) (lf 5436416069) (lf 3195139) (lf 837756402579759250)) (node (lf 1035923583082487942) (lf 6510272597) (lf 3441023) (lf 1035923583082487942)) (node (lf 8855234388183685070992) (lf 130307766132933) (lf 14227767313) (lf 8855234388183685070992))) (node (node (lf 1187977) (lf 105015844126878) (lf 62129856946225) (lf 15436824678)) (node (lf 10671579287) (lf 129207314800843) (lf 3260687) (lf 10671579287)) (node (lf 8560118005452542083208) (lf 8120967193) (lf 15436128358) (lf 8560118005452542083208)) (node (lf 3825639465) (lf 132506789404901) (lf 109961363914776) (lf 3825639465)))) (node (node (node (lf 1597575) (lf 136902151184537) (lf 9150666052579047833768) (lf 14631206964)) (node (lf 7822230220957683957892) (lf 13624713411) (lf 16644882646) (lf 16913399920)) (node (lf 1351717) (lf 16040730831) (lf 3391845) (lf 1351717)) (node (lf 15906218155) (lf 16980385949) (lf 14227767303) (lf 15906218155))) (node (node (lf 1368199) (lf 1423172670715166748) (lf 130307900350669) (lf 123158187999296)) (node (lf 101715631349909) (lf 1630279) (lf 141304224751809) (lf 101715631349909)) (node (lf 8412526040113556504708) (lf 8855446076609772716176) (lf 3252619) (lf 8412526040113556504708)) (node (lf 12819226791) (lf 1008928926440472734) (lf 16643981319) (lf 12819226791))) (node (node (lf 9961593105864873607174) (lf 139100905971869) (lf 7584211047) (lf 131955623329876)) (node (lf 12684861595) (lf 128106595131529) (lf 3416479) (lf 12684861595)) (node (lf 10920724719606218145828) (lf 6510272585) (lf 12080685108) (lf 10920724719606218145828)) (node (lf 1387141674337476628) (lf 129757943210148) (lf 1785873) (lf 1387141674337476628))) (node (node (lf 10134659219) (lf 11806208975238779568160) (lf 1657386792527724592) (lf 2064602)) (node (lf 14966579351) (lf 1053962173398221003) (lf 3522869) (lf 14966579351)) (node (lf 129204361732267) (lf 14698504347) (lf 16644087928) (lf 129204361732267)) (node (lf 8120705081) (lf 132506789404873) (lf 123155503644696) (lf 8120705081)))) (node (node (node (lf 873787397950718084) (lf 1116998273120764056) (lf 130857723322570) (lf 16912908340)) (node (lf 5838659603) (lf 112713432342723) (lf 17249018041) (lf 5838659603)) (node (lf 95119098552483) (lf 16040714439) (lf 3408231) (lf 95119098552483)) (node (lf 12684992677) (lf 1826911) (lf 1785863) (lf 12684992677))) (node (node (lf 7379454313395251101828) (lf 139101174472891) (lf 139104396091621) (lf 116561655005256)) (node (lf 828746454143238280) (lf 113812943986883) (lf 141303956250849) (lf 828746454143238280)) (node (lf 6912548903) (lf 1761367) (lf 3449251) (lf 6912548903)) (node (lf 62126769446959) (lf 141302345490593) (lf 10200743953) (lf 62126769446959))) (node (node (lf 1433759) (lf 4362592303) (lf 132507192090831) (lf 123159664394326)) (node (lf 12684861589) (lf 1044945627757707400) (lf 3178765) (lf 12684861589)) (node (lf 128104447402149) (lf 8120885273) (lf 14227767301) (lf 128104447402149)) (node (lf 101167217803412) (lf 1892455) (lf 15301640209) (lf 101167217803412))) (node (node (lf 1220629) (lf 141300197744825) (lf 141303419314385) (lf 131956428636256)) (node (lf 123705863954589) (lf 1679563) (lf 3473719) (lf 123705863954589)) (node (lf 102816082649251) (lf 15101288653) (lf 10200743943) (lf 102816082649251)) (node (lf 66524816023605) (lf 132506789388489) (lf 98967321215016) (lf 66524816023605)))) (node (node (node (lf 1220741) (lf 104466222637226) (lf 130857655943338) (lf 1786042)) (node (lf 118208171548823) (lf 125908377182403) (lf 17249050861) (lf 118208171548823)) (node (lf 125905692565667) (lf 62128917192781) (lf 3178861) (lf 125905692565667)) (node (lf 7449485359) (lf 12913153249393488019486) (lf 15301640199) (lf 7449485359))) (node (node (lf 9887797121271134814212) (lf 139100906021037) (lf 139104396091565) (lf 136352864600136)) (node (lf 120409073885339) (lf 127007486189767) (lf 1157563659344281824) (lf 120409073885339)) (node (lf 127004935774371) (lf 14967038151) (lf 3219847) (lf 127004935774371)) (node (lf 106114751783081) (lf 1153045214564843680) (lf 12080783412) (lf 106114751783081))) (node (node (lf 139273) (lf 106115691405471) (lf 1080995317913796782) (lf 136353804124246)) (node (lf 6375858207) (lf 129206375243971) (lf 3293453) (lf 6375858207)) (node (lf 101716705222793) (lf 8120868937) (lf 15033475168) (lf 101716705222793)) (node (lf 170428463513622) (lf 1612349146650951718) (lf 16643981329) (lf 170428463513622))) (node (node (lf 99516071190675) (lf 141300197728417) (lf 9445818464107210014928) (lf 136354743648356)) (node (lf 123708011454617) (lf 15906513101) (lf 3350935) (lf 123708011454617)) (node (lf 1053937981860438178) (lf 16980336853) (lf 12080021511) (lf 1053937981860438178)) (node (lf 106115288703145) (lf 128108474212521) (lf 123156577386536) (lf 106115288703145))))) (node (node (node (node (lf 1597573) (lf 136901614280857) (lf 9150666052579048063176) (lf 109963242962996)) (node (lf 117110136316053) (lf 9445602264933327044768) (lf 2040039) (lf 16108044400)) (node (lf 11476967587) (lf 7449731143) (lf 3277151) (lf 11476967587)) (node (lf 11879686315) (lf 16980386005) (lf 12886007872) (lf 11879686315))) (node (node (lf 581639) (lf 1548349) (lf 132507057873101) (lf 116561118134336)) (node (lf 2214797333) (lf 8412670170696942895236) (lf 210014103650366) (lf 2214797333)) (node (lf 125906229502117) (lf 132506252353737) (lf 3441009) (lf 125906229502117)) (node (lf 16040468655) (lf 122610245099727) (lf 1917063) (lf 16040468655))) (node (node (lf 253969) (lf 139101174472877) (lf 9298240007368015970476) (lf 125358553464916)) (node (lf 981871590655615122) (lf 128106595147973) (lf 3219847) (lf 981871590655615122)) (node (lf 1035923583015338118) (lf 5839167561) (lf 1187973) (lf 1035923583015338118)) (node (lf 8855301943827497320592) (lf 128108474179749) (lf 14228267092) (lf 8855301943827497320592))) (node (node (lf 1319057) (lf 1581121) (lf 1657386792662171728) (lf 1917146)) (node (lf 12819095707) (lf 129207314768067) (lf 3457321) (lf 12819095707)) (node (lf 8560118009301034123400) (lf 8120770585) (lf 1916933) (lf 8560118009301034123400)) (node (lf 3825639449) (lf 136904835916005) (lf 116558433779736) (lf 3825639449)))) (node (node (node (lf 1335443) (lf 136901614182553) (lf 131407546245323) (lf 123157382692916)) (node (lf 7822230220957885309060) (lf 111063963566275) (lf 2039929) (lf 16913465464)) (node (lf 29140078370853) (lf 14966972619) (lf 3457381) (lf 29140078370853)) (node (lf 11879686309) (lf 16980287693) (lf 14228185172) (lf 11879686309))) (node (node (lf 1630343) (lf 106115557187765) (lf 130307900350637) (lf 15705047104)) (node (lf 101715631349897) (lf 56630687899719) (lf 141304224686305) (lf 101715631349897)) (node (lf 1368103) (lf 5704818709) (lf 3375481) (lf 1368103)) (node (lf 16040452263) (lf 1843297) (lf 16644104312) (lf 16040452263))) (node (node (lf 1302663) (lf 9298023808194401632412) (lf 7584211023) (lf 136353669906516)) (node (lf 1286299) (lf 1044949476249747652) (lf 3449251) (lf 1286299)) (node (lf 10920724719606218145800) (lf 8120967255) (lf 1523845) (lf 10920724719606218145800)) (node (lf 1387139475112755220) (lf 127558718357668) (lf 1786001) (lf 1387139475112755220))) (node (node (lf 10403094675) (lf 11806208975238511067168) (lf 141303419363561) (lf 125359358771296)) (node (lf 14966841503) (lf 7315497029) (lf 3359031) (lf 14966841503)) (node (lf 102815948431523) (lf 122610245001371) (lf 2064389) (lf 102815948431523)) (node (lf 8120639529) (lf 136904835915977) (lf 15704719384) (lf 8120639529)))) (node (node (node (lf 303109) (lf 105016045559979) (lf 130857723322538) (lf 13423296584)) (node (lf 5838725143) (lf 117111478853827) (lf 16712016057) (lf 5838725143)) (node (lf 99517145063587) (lf 16040845519) (lf 3424615) (lf 99517145063587)) (node (lf 15906218149) (lf 6510338135) (lf 1785991) (lf 15906218149))) (node (node (lf 237585) (lf 103916399665325) (lf 132507057823949) (lf 117661166649416)) (node (lf 828750302635278472) (lf 118210990497987) (lf 141303956250817) (lf 828750302635278472)) (node (lf 6912532515) (lf 5839052823) (lf 3473785) (lf 6912532515)) (node (lf 62126769446957) (lf 17248821457) (lf 10201735192) (lf 62126769446957))) (node (node (lf 1695903) (lf 532543) (lf 132507192090799) (lf 126458199326806)) (node (lf 1286293) (lf 1044949476249747592) (lf 3195149) (lf 1286293)) (node (lf 101716168335497) (lf 6510256201) (lf 14228168788) (lf 101716168335497)) (node (lf 103366241058964) (lf 196819964190790) (lf 15435874321) (lf 103366241058964))) (node (node (lf 46732801122323) (lf 141300197744817) (lf 141303419314353) (lf 136354475212896)) (node (lf 106113677910169) (lf 15906480331) (lf 3522871) (lf 106113677910169)) (node (lf 129205167055019) (lf 16980386011) (lf 10201653272) (lf 129205167055019)) (node (lf 66524279119913) (lf 132506789388457) (lf 116559507521576) (lf 66524279119913)))) (node (node (node (lf 1351813) (lf 104466222637210) (lf 1941613) (lf 15033909344)) (node (lf 711652314142883974) (lf 125907840344261) (lf 17249050813) (lf 711652314142883974)) (node (lf 125906229436579) (lf 114912858317001) (lf 3309933) (lf 125906229436579)) (node (lf 7449468967) (lf 123710025195735) (lf 15301927012) (lf 7449468967))) (node (node (lf 1417373) (lf 139100906021021) (lf 139104127590605) (lf 16913072200)) (node (lf 102815008776339) (lf 8486430125394151096454) (lf 1157563659344150720) (lf 102815008776339)) (node (lf 127005338443943) (lf 14967038103) (lf 3416479) (lf 127005338443943)) (node (lf 106114751766697) (lf 195720318328900) (lf 1523729) (lf 106114751766697))) (node (node (lf 270353) (lf 105565935583406) (lf 1080995317645164718) (lf 16913186902)) (node (lf 10805829787) (lf 129207314784459) (lf 3326221) (lf 10805829787)) (node (lf 6789194545579406164104) (lf 8120868889) (lf 15301640197) (lf 6789194545579406164104)) (node (lf 170428060712982) (lf 16040927463) (lf 16644186232) (lf 170428060712982))) (node (node (lf 117108257235091) (lf 141300197630113) (lf 9445818464107210014896) (lf 16913301604)) (node (lf 7084274890716363292816) (lf 1679557) (lf 3440961) (lf 7084274890716363292816)) (node (lf 1417261) (lf 14698586269) (lf 12080701492) (lf 1417261)) (node (lf 106115288703129) (lf 136905372803273) (lf 15704850472) (lf 106115288703129))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x5e406640898112090c0e94583835606bc085457f82f21c2420b430f8e1210520bdc059061e10742b2817a8aef0c5c22f857180aa0eb21b1c3630ae20d841b385ec8ae318ec1b285e486c719dc2f883630c7901962bb8570806b019401a45778aee19541aa85ec8af7035c1994577869e0d942f445738a9a0d3c2ab45718cee19741a885f08adb10542b284488ad70f442b0c1070ac115a6173828e8acb10540c6841c8ac3062409440158ad600522abc5590b25154e2ab858e8aa315442c3454f8ae2166a2a6c55d0b2d152e2b6858a8a9315a42c145478aa615fa296c54d0af5148e2a4857689fb15942b944df8ac214b226dc54b0a450cae2a784fc80d3156c26f40298a8e136a00dc01b0051007e00f832a80b706840344035803600d2019c01b00650036006805a8017002c02d40098012016a00ac5ab0029164e2c980148b1f163c00a45878b0e00522cdc5b30029165e2cd80148b1716bc00a45838b4e00522bfc58b002915ee2bf80148aef15dc00a45738b460052296c59f0029148e2bd801489fb160c00a44df8b2e005226dc573002901460288014809f013c00a402f805e0052016c02d002900a6014801480a7014c00a402b8056005201ec4fd0079132629184c8800314b4000403d89be00f226cc4d90079132626d803c800313240004137804a04da36ec4b10db91b8e10786fe865b083c37c432b83121bea11ac4ad0469061e10084ca80d301a40c3402180421b92194c0210dc50b0e01782c2858300bc16042bf805e0afa153c021054d00d6014803480d701ac19641c580d60ca2045c06b0655007600e808a811b007404640ff80d20712033c06701fd00ce01480328203019c08046b1805e1ac204fc02b013d028e01580a2814300ac0504145805a05120a0c02d0281029601580a485470084151408f803a023a0e3c069038d040e0338102828700b40a14147805a051a154c02105510a9601082a485570084155412d803e04b2095c01f025504a600f81288a570bcc29546e780421b9a0c3c187038d1c5624586908e270c7c1684401896e100424d4635869a18d223fc47f061a1212388c03105ad1c3e0f380928e1b00c405c470b81d2087a384c42708520112383c431094513860b9821c809b13840264509831a05f21cec39d0099137601e850909b91c1631a83610c890bf623f82fd09051c0e113821c846b08d4251470181fa1a4237fc40509351bf620286908df7041c09641098212087237cc031016d1bd60c4821c8dd305e410e44e9855a0c6c168444589760c9c24140cd844a087406682f6888710e427442618886010c222425f84c2015412f46d587220e3c02245e387160e3402245df82320f322e5c02d0da9171e00e8021066514ee2cb805a89c314ec270452b851a0baa281c5cf0bc60df42e3850306ee1ba2281c5cb0bbe14ac2f144f78a0613da295c5cf06ee0df437a85d28a5314ac29445018022030c28046f786fa1a4237ac3590b8d1bce04881dc8de307d424846ed80ea1bb2377c08303ad1bb614883328a0f04441e044ef8a0e13ba375c41f077d177e24485de8a6b04d41ec44f38a6a13ca28bc5350a2d1ba61a285d28a3314641e0450185d60dc2269c4d30a01131e263804c89ab135401e46e7851a0bcc15446c389621b0c1c782488d87128c1c8843a8493092436146e585fe0a8a371c2ff05511b8636d86df88821a8a36ec6db087a1a8a36dc4a3048e1a8a363c20901fa02da2a1c24503a511f607e86c6834f12140d3847c89d704ec0b244cd89d6133429884908a0f150c28544e5832a0752157c2af07ad132e11781d0873b13942658507073913a621b80448733134c27440198732129a00bc019002e0f0a368c2a1079510ee21d86d08db311341eb46d7889a0f6236ac1ad00b51b4e15683d689f313e4116453f8a7e13aa286c53f0a191b4621e80448a6714cc29a84fe899f133c2998490850f070c14346cf8476087a366c53709cf13141ec44d189a2139a365c3a705ca0dc2364c44100891ae635c84e68d8f070c14446c585ce0dc2276c4d309d91b0e12380448d8314bc2a0c5430a811afe289852e8d7b11ac35dc5330a6a149a35cc52b0a6d1ade21584a28a27150c28946b5879e0f34180843900891ac618a86b08d6705e420e46b18362016a357c16b0441135e26b86728a33143429f8530898b14ac28c4137826e04e426280008d5b086c1b846ab81b2087a354c25d043d143e268850e8127024c0ee46a7826a076a352c3030829135e26b81730cc2174c2ae86790d470e041c1804489c7133427581cc89af135c2e9855d0cf21a8c1118679047e138a351c41b086208fc11144d78ba6157426b80cd09c619e4218841a85ef105c20e819905ee011226bc4d70aba166c2e9821d01ce1a8c20b841d05ee1a9400a8661017a0b94022805b032e06b408546a585ce1982351c0e70ba6166c2ae81b100b60c4420d86790cc202f421844e38ba6157433c8661047a0b7c02244d781861982263c4e3007a131c26b46a185ce106a34fc1db0a5e1a762a184ee8d37063410e4431886610c40224699845e087a29ec2b505c20a3a262c04d098a14f42714697851a105234ac08706651a4e349865506c218da349c34f06a618ea302c1e903da1812348c6910d2619041a786448d270d641a486548d23193c32e83450ced) (q (ReplayFast.packedGroup 6 0x1e28180068007140c001443f8a0610fa384c5030e111c1e28187068b3f140c2cf46df8a061b7a36dc5030db515fe281857e8b0f140c2c3430f8a060c3a005c503001500262818008801b140c00646d58a061b52221c5030885033628180cc8dc3140c37045af8a0616ba36ec5030db9092628182488d6b140c35a46a38a061a8a2fac5030be900ce28180328d63140c35840458a06011217bc50305ed10c628184308993088c10e80e7099113660e581cf0786032417784d88227044c1e0818503951b9621284188a23140c1bf837b008913e60ea8117005513b628180030946065c0eb43998a060034372430783da124211cc503047109a62818431082d0606281823d0d450536077870a81b7079409a81110786142c28885130d3a0e6427683d907b6076c0ef8133029a072c0e7830701b6060413480c9009a13e23bdc503070a0e24022477784ae129a28cc5030ef21dec20f842b094210c421980cf01ae1df43bb822303ae07840bc810d0ab2198c28c866a8efb1de430e477b8ef2128c11d861c8ef3140c1c0838300061c1a3bbc50304760674383459b8a0612b42cd46078416122430587790c0e10143bb849a8af7140c15083cb079e15ec181819700891de62818615069a183c00386108eef12b430a4401841610023bac50305be0de4022476981ca1da23b9c0bd04451dc620185e88edf03f41de4737880612120aec7370a060574019413d827a05923b6c50307fe0c9c25b820d041600cc39c82d705160ca2175c2f505d51dae01f83928ed301c406245cf8a0600242e7476786120bc404544e38dce0dc406782ff0725024e27180928ecb140c005800d0012153a3b1c2c30ec30b5416b82f905511d0601881688bd300c40b3445d86b617a2016c5030059116e28180cb00890b6e22d805908b90a6e16d829a8baf07dc3a045638ac6175a087c1f3021d05ee18b817a8e5f01c439744fd8a06002c004800d09f91546281800b001200342a8475f80fe01ca2e5c5030b9500b6005802c833f067c328475d84ae04d4126475b8ac208723acc10702551b4e36982d08eaf003c04647438406021c38647378e721cdc16b451b83f212420f5c1eb09ef04d41ec851b09ee1d0a135c14702bd06de0da81b68307060c13547558186088a3a9c39f0a7505060848140817302e405b806d01491d4616b873705b10a6e216829b082a0c54147474f847608723a6c17908351d2e0e88239846e08e4022474983aa07441e683cf01aa0c040cc80448e7b05dc10e81b1082d1c8e10f822501b2062c0224721840a081c01945e386060364022443b871a178c21d85b7847a128a291c5b7001600340048522849b078c0ed41b7836e131a001c0030499173e00185ce887f000c21f470980061cf2383c0030e0d167e001859e8dbf000c36f459b8006166a36dc0030db500b6001802c8aff000c2bf45878006161a028c00300a10c3e001830e809f000c027402b800600aa029c00300a500be001802e8dab000c36a44438006110a2f1c0030bc5033600180cc8dc3000c384443b800610ea36ec0030dc1092600182488d6b000c36e46a380061a8a2fac0030d690116001804485ef000c17b4431800610c22e3c0d9019e08822aec191038d00a601484ad0a9612cc2a6806906fa0d642a94029848a00a4251410181a60402264c0cf018d00a62a48003005210cc264455983a6075c102812a89931a8c034419d81ae074a003c003000d04ce099819d07b1001e2598720800b0c5c20a40038b8e15642fa855d000e001400184c90a9d043e114810e8b8f001c00280030b8e000c00280070bea157424483590a951b360d882628beb001c00280030e46153a27dc22b0be913261a284c8896f12dc1ff849a8993154c1be8068845b08b426484fa889f1b342484019889e00623a3c44b094d1d160bb84168e87095c0ed47418222146628c849081d303bc07482208b8f171c2a9473f80ae0afa39ec42f085a011239dc08703a51ce61ff82d8849b092c12680448e6f0a2c16144e389c613c239ac21f044a062c1284733843e062c11246bb8d761242284c21f044606a4284473189ae187a2e9c5d3001600242a6472f81ca027a396c03105a9173e005800d0055091e123855b86ee173c2ad85e280eb01d40e6472b8382120203bc38706e619b2000c07700011ca61a4858c8e4f0b1c14582a48e430e343904717869217da364c0630e2d10fe21f86c88e4b054408885d48e431c84383472386ee156a390c2470bc51c7e0fb81f30c611c761a483730ca104c609883d88e370a3417982a48e330f341e883f905451c5e030846a8df70d3431f46ed8a6e13141ee469f826a1a7c24845bd8b7a0024006800b0a591336324844d0c99073626681cc8dcb002c2a546df8dbe128a361c3590c1d067e1a2865e82a301740308150833b06740cf814c8c6b05c420b45f580f60732016c00d001200b2210c3650be50c76210831d08cd166e1c083830b3514861ac8642807b108c01e85208baf175c2d084c68b67143429f83c30dda073a2d7c5c70d8516ae1e783cb032e04a2087c10f0395169e2d38645068e18ea2d3c3450c69168e106849a8b3f0e441c7859b88620924251453b8b9e14ea2cbc6430cc2164e1a2865289cf04d4273458f892207bc0f485f48b1719841cb865286270c2c18982d68b0f) (ReplayFast.packedGroup 6 0x4840e8421b84361892152c1110c29086e1be832884330dcc194410186b219ca055c20103a5019603281010d2e02ac10c821b0d1509de1d08318843708f424984a284331a8c34541018156019417f81010432086c1e383e70e321fa4288421b84320bfc055810100ca0aa4152851107de1fa210cc2ff015608641e383eb0e31086617f83eb055104061f983ff054902ae03280ab051a1a5c2958101078e0a6423c86a306ee08f436f8363001a086426182770336086c25e8370843302ac03286970a5604041e384790d4608f41b1800d06ee0a64145828d097a086223cc0ab00ca1a5c3454363835206940cd421986e2086c10c819b08f20d8a25ec3a70cb9040603280ab0d2e040425e8373052e1f642034697851a106c30b869704360dc407787ca897b1eb408080ab05160a34032852b0d160ddc38a82db0d2212f412d800d074e0c6225ec6a3047a0ddc26184a2820302ac146806502021444238810107d70df4345410181560a3403281010d460fac238c17308350fae08080650d460ddc17f82ab080602ac14582910d6a08f41f587eb0d210fae0d481a503360434344867b0786143c29b864b0c5e146c1efc3590bf9040603280ab051a04041b8821b0d421a2a1b1c24303361dfc238833f86320032080c0ab01de1a2c30b869708aa0032055c06505fe1ab41b9833106fa14441ef83e5097a1fb41e382a107d61fa432e833f0e7e097411881bf0336086c0b78147015608241b140ab8512057c08080ab0ebe006a19fc06505fe01643d48051018601cc19f85008fdb1ab417f83df07ca019415283f10a220df43eec7e90d150f961fb840305490f7e356837307ca0f7c15087d908191cbe131852b81de14aa1efc0650d5a14441be83e508121a2c0b983df082d0f96356837d0a22019439783c707ca08c40e0819b02e61a2a1f2c6ad06fa1cbc1f282a106e612fc3ee865d0e7f1fac39f82628fbb01643df877e8e5f1ab41be83730a220cc403282ff05221c9c15283ed0fda08c43ce87dd0a2208c43e781ff0312088c1b5872f06851fb617f82a507da0b2c39386ad06fa0dcc25f877f091a1fae13180eb01de0d0a356c06505fe0ca401082c707d20fd43568379008a1f443f4c61702e6105c20d82e508bd1f461bb868a8d5b1f4430b87cd0fd20b94356841a8fd3185c24683430fcf03ac2e747d18d121e96339871b86b2192a0bdc6a3047a1b7a032c2ff00ca0f1c310861702f61c6c1fc8719069b0dcc244834c82f7004c3e8817b01de003238dc6210c2e1f9c1b9871b0f491f9e31080650c2e008416383e907ea1f3413280eb068612323f2c6190c460d2430d47cd86d2105418b845e8f4b188403286170f4a0a8419887cd04ca03ac07087e507d60afc1a1865c8fcb00d405883628f4b008416387a504c91f4600882e70fa11b7625686dc8fc70d5c33b47e186f201123efc63f06c219e23ecc48b0cb91f5e06b80d903ad1f3602b87d884eb09040e8427384e609d41de47cb862e0032032c6210f96019238dc0ef04c901963f086210e360b343eb83310a220a5c03287df00ae015407580e70f9a18d43f1406586e601943ef47e380e6013a3f0c6210fc21f2e07783690f9609923f0c62105fe1c9c1a180eb0fbf185c132477f83621dfa3eac24103a5019607580e10162019238dc2ff0e361f5415247dd83fe01923edc3430ed20dc2295c05701ce14ac1b847d980b209923ebc6e706521f5600887d18fa20dc23e9c6510cbe0d2434747d1819e039c06247cf8472075a3e6c3ff07de117a3e3c0090f8d1f2e0d884148f8f014c2a5835306c21df41cf85d28aaf1f1c2ab47c98efa0d242a947c786a6151a179c2f3051a0a8a3e2c24103ad1f0e328865f068e18fa2a6c5530a9a0d142ab4799852e1e623e0c2970cb91efe16582f903891ef61ab86548f7718140f186308f730d241ae86368f6f0d6430f47b58ca21ece1ac86788f6319443d7c3490cbd1eb616582f905551eae1ac866e854f0b1c14582a68f530f1c0d687a782ea042a3d2c0eb06861a4230bc1b10352105a1a6c6170c360d3430f465d8d2618f432e834d0ced034605a80b701a202323d1c4210cf107fe0ff873a8f43197c1a78678895f081425747998f3218fa3cfc20503a11e7633f85b10bc21a1430180db0c291e6e32f83970cf11e6632f834d0cf11e5e32f86510f2b0d2c2f9479383a2075c101801c8f231e443c985e706a219123c9c345069617b23c8c65508ba19023c7c1f50d3d1dee01f80d301ae0034004801b0b9e02c4291835f06ca154c3bd854c826f04dc0ed46a585be1a923c6c04505be0c3a3c5c417084e1b843b9c2390ee5039607580e5044901c6072807101491dbe25d876e8da30fd4368424b849610f4251478988aa115c2e742d3852a0b4c3c3c2f1051d04f608b813c8f0b0bfc1204783864e0ef20ecc12103b11e060de815e8eff0694240477d801a00240058556838f059c0b2818f038d03fe0c780fe8e970aec1a14477860612b423b828501a61a6c02244778606064c02280cf043d11ce0f48490848711dc239819a8483090c120804489c308f427045e3895a167a257c11703a110ee11180e7018d08ce1198231008908fe11f823d00890616257843a830706140c145038a06178a390c5030e411c8e28187228e93140c3a5443b8a0610ea385c5030e91))) (q (ReplayFast.packedGroup 6 0xb7c1728045053a0022170c2e7051e105418a87ec859b1d340bc810b05ca105c0d7845e85970adc14742c781861ccc10f83710a220a8c06c82f507250afe29e8052855f08c408487f28437086c34583f507ee00d415783d1023e0afc1d4848c857f0aa4146800d0ebd0abe154828d0ad6106c1b7876501de089210dc68b05520a341fb803504360aac06082af07a2049c08f83710eea144416f82e70e460e4c2a5829d81d60a72157c28d05520aac1e880c10ac2106c16f8561055e011406c8222855f065411142ab80120e6210dc3f5006a086c1e881270a220a8c31d429d81ae01ca10dc68b07ea0fdc01a82ab0435090e005800d0aad086e1e882430436158420b844b0a6e131414e42ab87ea0fdc01a856b051a1a8420b82bf068603943c442a988ae1d12151c3750fc10a3617284550829090e1b9869284371c5c24887b903ee18220d9c1fb0be505f6399851082ab0b84006414180861daa062c21f044606a40be40718d0a180c34786330f1e1852035c19504a100d601084870069019600680c106e100d601a837d06ee1c540104035804200d410d848b10021f9201ac065006a1444357803507ca144201ac02109161f4a010c06b02820fbc01082ff006a0aa42bb86e706e20e0c00880c507de008417f803505560504244806b06ee1b6c373837107061a8c166823d0182128c0818071093202dc3c84141804200d437382ff07de01ac1bb83830e4e05043ed86908283008401a86e705fe0aa41f7806b06e21a8c3d6872700ca08f423880c10282102416d8319001a06e40aa4141804200d437382ff05520fbc035837101821a8c11e87ad0e4e01940a084a281b716b42ee86830c02036c33e414188de0cfc10e406b80d6008417f8035028215dc15480110dce0fbc271837106f203120a1c1210f25050617f8021006a0fbc27183790dce1c9c03587db0fa501ae17f8021006a1b9c1f784e306f20aba01ac2ff07de008401a834d051a01ac2bb801106e2033c062c0c500ae1fb4310406b806a0d3414683ef05160dc424680cf0ed20d0a01ac243078e00841f782ff00ca01ac1fd83f90e320bcc008828b06e2033c060804508e2023401a823d09261b7a01ac0cf008a0e4c24480710069023611c87ca806b0b6c00981430022023401a83190366003201ac035077202c4328834b0cbd01ae12183c700420fbc17f806509021a8c1c18377047a1b7c26185e500d60b1c16581c105b61c1414c850108ea0ff414c83c70ffe05043f9406b85e60a8c035847105160b6c1b8831901820032240c2ff00ca120402280bd0e451c16357831889030194240447588ea03043fd804e88eb0e6400587c884870f1c01083ef05fe0fd417982a305160dc406780c1008a1c1411e86df08ea11bc19f82428e0b008417f83f505e60fbc1b880cf055f0f940224021804212241b9837d055e1e6410d42af86fa0194382429d8cbe18fc157868480430df40328021053a101c14b87f8853b0df42888065053a086c240c68b03831abc238402186fa14441bf83ef05fe1f040e0872700420a343ed83e588e21a2a19fc16b067d008617f81c106fa0a4401083e50f3907063e0837306fa14441f782ff00ca0f1c1fb829d04361ff41b880c301821ffc0b7810b0382051425f805909011ffe017802b06851ff61b687228f830dcc3e0837d00ca1fe610d87058d1614440b9851108361abe1b6873283830704119819a8aef0fcc1ff82aa87df1abc24483ee8ae308cc11043ef8ff21abc1b582ff00ca15dc351837706fa15c438282ab07de1f3439986208db712b436d47058aee0ddc1be86af07f2169a2bbc7f90d5e0bfc2bb87050ae21ff415583ef0f9a1a2a3fec7050a221e641b580650ffd1c162bb836904321c140d5868a8aef1fe4357836907ce1ff42bb84150d151ffe399821a8ffb1abc1f387f906d20e843f6868a8ff31abc1f982ff07fe0aac1be836b00ca1c8c31246af90061ff43ff806506d61a8c40287f90c4208f4357480590060ddc348837d10071ffc345480186e61f023ffc7fd06d206ac38287f90d221ff41b481ab0ff21c143e047fd86d60bfc032872304351fee0b782248ff30e9c1d4800c8e0b0e841d1800c8d5b08bc10081a0836705ac0d981910439068610e81a10505179611986ad00890d2e1a3834b0bc918ee31d87048fef182408885f68feb08c4356c16b0d591efe12b86308c770d641ae863a82ab05ac0aa819a89031efc24047f382de042a0aac15503650a9615286028fe305e411240218436019401082ff0662144437ac2390dea1f3a3ecc22f03fd008610d806505fe0ca40108239043e030c3ec448180161e9c2c181a3090118be344862f0a3617fa3d3c7a700151fbe3a680530fdb10540d5845e8fd719441ae863e8fb30f1c14f82390f9e087410f845b02e605bc2a4421b869a086a2b8c0590ae11f1e342868d0c0618cc3dec44d03d50d363e383f9069a1ef21eec44d07b91ef63e383f90041187e33c865f06a30d442f9461b8c3e18641a2861a8b4f169c31b87bd0c811f2e0eb81d1040e00723e3c6250c460ddc3dbc37d0f531edc30c47178e2e17e23bfc3590ce1155e00485568ebf00243e385468d5b06ec0cd400585ca0012036c06d005506ae20a81ab08351a5e30284908cbb1e84347452b822a042a25ec05508bd11e6227868487d7) (q (ReplayFast.packedGroup 6 0x86c06e81ff0d1a099c342844d006214c429b852f0a1a14a4262854100421b6425382ad0d16189412982d1007a04cc18d87670a9e119c20f874c84cf1a1430a81e9092214dc29784c50d3a1b64156832e83ff1e8c3da81138d2a1e140ff40dd81ba047433f40dd8d0a086c000811d0d1e101c20480dd04ce1a3422685310a6e14bc28684c50a82008436b84a7025e1a2c312825302261c7432f4113807a04cc2a781790dd2044c295850281bb0dcc000821b023a1a3c20480dd04cf12440f482b30c2904e609d878081bb0004328868d0436047434784090a6e14bc262869d0db21b5c1568305056618543d785e10b620ebc19a83990122099c09c80dc856707f431282b30995099e0f481dc8437000408e868f04ce0bd433f86850d1a18cc180861503ea1bc429b852f098a150434e86d9055a086c197c3950f3612943798342860318cc18386790a621434010830085eb099c3da868e85df0d64323426786e61a14133865100021a3c3d7868f0d2e14dc29784c50a821a7434686d90c66185415681f50732086c04884a503b9099e312811d0002099c20442b382420a8a133c68b06f20dd41518239024205cc3aa8792833b109c0ce424d8256041c06441a98352087a116c00d0ba5073e119825b0509072e0fe812102bd005e351836908e100060e580170002100c31e837d0c9e0ddc3f141cb802e000420182f4802f005c347419b82e61d5408a854a81bb03741ce40178002100c00b83730fbd045608a8171033506ce1738564833b0b7c3a6413585be035c02240c981920b7c20d40db833a0112064c7730089005e00084030fd5000600080c9087a1a8a000c0010d1203241be80c90d6a00043118001019204741c080170c26180438f867d022218c432786830f7e036c09a824d09e214fc19781ce802f000c25186a308de05cc31a86a1002d05f607780c102f904ce06182c70d9608941d481770011044e3a686e905be08ca064c0010d1d01ee22882b307ad005e3aa854a800300041be811d002e19fa01ec2e70595005e000837d00f60004099868500f600041b9803506f6118c01e82670c4a15bc2f08603002e185415281f70bae1244298850d0a7e0f0c08981cf03960bbc064822c802f1a540d98016873f08cc149403d8e6215bc2f086030c660c0430a82a500790c0634a8420826710a4288410f80be018413740018002192409986848003047403d8001021e191c1bb87aa821f0ddc1e283770702118c1cf85c50aaa186418086090fee0ee401ec5d703f2146c298850d0a7e072c08783c304560bbc01e430180061464351846f02e61b941b682228003047433f80010c05005e00b82530d3d04061ac862c80031ed40f78000802f090400b869880030474248853709a201ec20583010002124429b84c5020218ca1a5c2390527087c00bc21d017a0a4a000c651092214dc26281fb0a62143400b837508c6000430a834b0d3d0f161ef85f687731ad4313439f86b21cc21a6c5c506b21742080c101089614d21a5c2530c4a08e410e86e9043e05cc095845b03ad0c06030805d029f04d40a7429382e60112098c131043907ee013802507b504c60b982a282030d2c21482a280f7047403d867b02020a4c2ff862f092207840fd85ef0d2a04c439d42938a62143401086950bde0dcc1b2867280430a4437580208203192c3458377020109660c4875883070ddc339837d0e3505fe1be864902670ddc3bf413184820c04010407b823a118c34585d90ace19ec30885ff0bae04440fb84910a62143429f83c306fa0bbc325807b02fe1a8a03dc1f70846147c26e807b039d000608881f7092214c428683c30bae0bbc29b84c509a204cc29c84d30a7e0004228813104b2060c211851f09f61372098c1f7009a14740898422800304440fb84910a6214341e182930a6e131429f85d70262043c26c8001039d0d2e25d83270e560a8a14ec2b7005d047608e8623069a0d2c1e2842b07a20a7408e839f000e1eda1cfc39f07710f1e1c08002878b047431043b98dbe0ddc26142f586ee0bd208ec34b023a0e0c21f429d86960d3421a829d05e60f4214ec34b086a04741a68621086a0f4414e86df073f06543514399873e0d0a1c9c1e90c1d0dbe0f4860886970d2c312434d878a00821a5c11d0d161c24217868f06fe0a8c3da433f84ae18ca10dc68d0d0a18cc2268776838308c434d417b817a1aaa08ec035043604741e882f302f60a7435187e903810a761fb846f0ac2105a08ec21b006a0f4408e812382461a8a08ec21b006a0f4419f840d023a0f4417985610252065436f875506ee130c2a48561025206543aa82bf053a097412d800c867f0cfc344411d823a1a8a19fc21b030a0fd417ac37d0c750bce09386a2853b04a40ca875a843700d410d868b067e0bcc17a829c867f1d340bc82cd05be0b9420b811d008a117c05e86170fe10a76170829d0a950bce345821b006a0bcc1e88127023e0bd4170829d0fde014c02780510546144416f877b07250bce345821b05e60bd600283690fd90bce345821b006a0bd429b84c50d1a1a1422683d9025e0b8414e87ef0a9e0b7c172817905e6042a17ac21b09221a2c01a82e1053a1fbc17283d105ea04642c742f58a5a013c02887ff03ee090c1fe84da85e7047420b804508be185c2e3429d81860b1c1b887e90c2e) (ReplayFast.packedGroup 6 0xd60cc8250800b00d4002865f0b36196201ac0350ce600d41a2864a806b00142cd81a6800b001432c8005007a186c32f811d006a0bd401a811d0101001601e8041023a00143454041834e00f400280410c960d14338826b0ce9010630d823b05e61e7a002c61b007a0014020817900ca1e2c22a800b0182088c0ce82388083010401e8005023a05ac0a0812b0fae1e3422580c90c92189c0f585f681930d14338862d03d617f2020c61b007a001403280410186038c064879081c7030c1318009043e048c14640c980fa026403940418c3600f4002806500821532032c45702ee1e2a020c2e7007a001430d804100ae01940a6823905fe15a407182c080830034131817f00820d2a002c16b0c3600f4002817901920b340858181028a06b40d780cc8303048c3cf40c98c3600f40b580050102045c08d82a5049902060bc800f04761d3c2578223017a10c43e587e90499001630d803d05ea032400281d103ae081c0658223043e05cc0bb826306ae015c027845f0102036e3528044800b08e411b82df06ae153c06182a506e200143f640c98c3603240958259032e06540c040c98c36081409083570a9e0a9406480db000a0eb43f6814d05be08e206dc0c3058e0dc410b82df01b50d5e15282e705c206ac3e684e285eb08ec3bc82f5060312540e842f585e604ac0cb87e909c10bce09086a28563010401f844682d705ac3c842558472011405e80c482d705ac30d803d031e10dc1f983cb053e169a0b5c61b007a05ac3c884c1040e082c2d3418f840e063a0dac42d05be06ac3f687cd05360dc406187ee831f08e43a481d3024e0214022416b860208ec01a849d07020e0c35182f30f961d24061875509321b3c0b5872f07a500d621582f307a200d41e6418188e21fa41b68220812b09540da826e80f702f4112403d831e01ec17a807b012a19541ab8181012a196c32b844d00f6067c01e81eb0bf100f631b865508ba00f432c40958c36135c1a2807a807b101401e407b8302190432486450c9a11341cb86270b8a15543bb854509e6145c36c807b0562095c0f1809485eb0bd4314423585ce01920c0c61b033e12a40c0420b87f2126a0d1c4b5064e126c390875082cb05a40b281a3028d069e11a865081c7038c3c8418f8c1618241a2860e82b3082c37f4129896a0ffc24d8327034e12141e6800b031e056409442118422126a196c327080208360198750834f12d41ff8327034d03b610684b681c700c42028313075a03b4071832c866b0024006800b0a8d08d61a28678826f0c9c3884097866a08d204ac1dd012e025409b41a184b6068219ac4a108ed0cbe02184ec860b096c35641cb80861bd20e4c1bf039506e60e487ba82470664281411584121d0202dc62506ee0c1201ec03d0856048c1e6403d841e00c4371859b07020e0c351849f093a06e408a803d00b60b64373841a838b121423f81c4824b079c092816902ca06f40a341e7823e1c2a049c7950cbd01e603c81e701250c6e103849a8517083c24d40fb896a0c9c24d83bd00ce03ec15185f50886063c24240af896a126c0578066843312e42d1415d841e00c424d83b702ba0b62057c4b5064e1e0c057873902bb0b5c145821880cf12d419383bd01a60a8c033805700aa0574185c485090610a423040cb80de032c00e43058912186a180c3c70dbd0bd61a2862c84d717f43de862c823b12a408e416d889a1a3202dc01f02da016c13542ef80ae12f2152c3030891099e33f82a50601067e0cf8678849f03841de424b8d4a15b210dc3790e11080e172856483ff0c1c2a8418b85ee062c12740b781c203ac05b419b83fa1f520c1c1bf05010606351843d0b6d05fe370828c823b092c35140dd813600aa000c11d01ba000433e83770cde0df417740038636000a000c0dd06fa00040bf85f10406086a0bfc00101ba0df41bb818102fe179a0c0c35f06b217b20bfc36506be191201ec76701160c3420a402182e61d52001c381047e128a000c0030d12008406e831b023a00042038003081203740c08035007a0e043518249037e066c311400381ba05fc06e80030305008606e83770ded000e06e818104ce0474000840901ba06041bb837d07021a8c1c18433037e045401a869103fe04740008409080e03741bb8031000600f4010849106de0d641c940218a6214dc28684c50db20084156876701160c2c1b887db0186014a0ffc00103fe0372133c381049107fe1bb867506fa099a0c0c1ff03021a220ffc1ff030203741c0823f0c4107fe0c0868100020474204840701ba000c0c082030986128c20f868700620df40ff82f50203040431342f5860a1bc20ffc6c30c11060606e82f503fe0604311431b870610c2182c44d0a6214dc2868529098a119c18d8021889a00843694301889a0f04285850d0a2614941eb84e908cd0bd606e837d0d460ddc0ff823d0f510ace33a826786b219320ffc00101ba0ddc26183830e0d06e6219805b037209a420d831108bd000e0ff80030be203741be83770437193c1ad867683ff03740ff811d000210240fe824507d61a8a101c37701b907fe06e837701ba0004261877900061cc41b285ee80070374000811d0812080c1c086a300060faa099c1210089037608e867f01ba1a3c3d080dd0d1e1e8c347821b01ba07fc30a8473023a000420484070d1e)))) (q (q (ReplayFast.packedGroup 6 0xa540158117027104b602c84f900260a540a381c900890296089802d07fa0a9c202820900621c34042813f052a194434780a50f6502e605c808706660bfc0cd40b9805a10141048031025a1c0405c412d805a101410480eb01ee1c34042813f00861a442ad87d2814b0c9419482d080db045c1228792805b02641048031005a015c04e80f7024a1d0c03680130ec501b6104802d01ee1c34042809d013200c402b875102ca048417d8044805b00b404c82090062021c03e8085015204c4036812d05aa0adc05241318026045c0f384eb0016029415d8760825b01b414a8241008a06fc0984099841200c41f8813b0132173c15e812d00fa122c052409987e20824018813d013203ac07b804f0e1a0ae404282d705aa0be409fc2410306011209dc13f037a059a098c0e300b201540de81670b960a02096c20900621c3416b82d501f20be4040c24103b20112016c2090062074c016816704f61c32016c2090e1a08240ea8153022e074c0cd803101fa03dc13e80b50062020409f83e3005a0c7c16b4081828e01640d782fd01020d041618011014904a61fc857a82330df430e4109860e1b043bb410587ae1afc18341038fae1f2a032c0c100c903fe1d8846a81f70454079c105028d03c61a48590815b0a14056828281ab00c405840d38062058a068c5bb0e4a16e2065c21502c102de0dc86050c2502be10486f881470ae414740a184f209f405c409780861442049c3610669023e079826c811b1f3c11b81890445022e05c807b81a6040a033c2fb0115016e243801e807b05cc214841680670b9422c86b28043101410785e8803f1224001c05b000a0604001801f096e03b41ff832704020cb41d0876d04e6008200fc005000612e40c08159003e061c1178201060a03fc105828903a6096407e80cb0445007e002800309720ddc0c08159003e097412d803d0eca0e8419083bd054603f4019841f0fb900f612d825d09721b74105803d07421d9201ec25b04ba09cc19081a7006b003400580090a91007e00280030972060404b801f07420e8c3b28035007a125c0d08375046500f625c81590432083201ac325076608cc0dd80d50089007e00180050302025c01a803d04c20b6c163837504661c8c10e80c1017a007c02282af0fea153c03d8764807b00141268002806700cc342868d0f3a0a441334035800a000c0c0802189720fe40ac837504661c8c152821d017a0a642b0804503821c62001c0050302000c25a83ff064e126c01a802103460c6c1d08066806b00d41d1824e804300140c0800307fe00841ff80fb07420e8c11a8128806b1b340d28262804302bc1ba836b0e45000e0028035007a1f440028003014602841ba8239089200fc010808c807b00f401a8005011e085c1ba8238811f00f401a800503020fe41bb808f016e0344192829f05b2024c01940d184721a6c22340b7879a0f2c08f8127053e0952049c00506ea063a047c1b5069500f601a800503021014102849b09561944047803d0125023e01a800503021014102849b09561a2c1ba834a806b00141bb80350d0a023c301816d09ce13d201ac00506ee060401a803d0f2d028e10d80a18fd20a8a01ec031041e02dc1318059014100d600283770d16001401a8377007a05dc38180a281431014018828b041e1d441dd80b8807b00140c0803506ee00f416d80a10eca0e84163807b0a9e034410e816f0545034611380a38c66095c078407b86420ad40aa8276807b00141bb80d10eca0e8417282c7007a153c37487f1039e1d3201ec005033a04c201ac035030200141bb87c7000a10140ae4035800a06041fc807b006a00cc108803d00b20edc3a8403d806a01ec002837703020fe401e814501421d941d082c7038d00f60028377025900d603d800503020fe401a8055014604240618073007a0322084c05500b20424028813b02321e9a084c29902fe0a8a01ac181000a01ec1bb83f9025a02843b283a1058e05040b58119056200d41e78109053e1fcc022416b8bbe050201ac2b10069050615f829900a502861bb83a301820282096c0d104d61d92068c3a302d501ee002837703020fe4068812d00f6030c0a0407b851a05d410e822500f602f401a83cc851b16ac14c8050825b0fe41bb812d028a1d941d082c7038e0ddc0da876505260e84172819d02460b1c3f7426b85ca0de40d482a2838f09ac14682a505320a7c1e481c700a50a963ad83ce851b1d6c1e6426b84d60f3c1e582b100d509ae14c829f00a601ec1e681c78fe6111a03dc56100f601aa068c3f9000a00c4145820f0956071c02a80b9076a0b1c05280d0838f071c0a38119021215740b4424d86ea0e7a11ac4390545085e10f821d017a030c12c87ca83d705dc06641cf817a00d2046c197011904b6060814081eb065c09640f18cbe194430a80790be5028616380a101e203d439a41a5834a120a0ddc1bb039d06a60b987090835000e2558002834f06d41bc82a30e1205cc3f4847106da15c20cec2e70546048c2384181800a0ddc3e1417f879e065c1e5416b829a030416387f1009d053602a80570469050639982a28257159c2d285d9098d04762af859d0baa131a071c14702cd035605e80c98352088a047c6850c2a18cc3ae860281030b5c16a82f90115019617583708083078c0ee403d81aa023a002c4890009) (q (ReplayFast.packedGroup 6 0x4342f0803503ae03b61a4835500cf171404385b4806b017c1138245006a1702018c3e707d217742e1848b006101661a4865280630d4c2e44029880a00c4014805900cd038e06086a881470b9c05182e08027004c06940db840e007c288808709ca1cea06bc73d08bd034e20b841b06220ba2067c58308bd03360d887e681970adc14b872c818f12ec0e183270e6d030e1d483a7001100fe07e84bb007d029622680a4817f18740178624814b07cc27b408b889a029203fc0ed011500b603f802c813f030c01640118022031a007c00f013d02ee28887b480b702ec05f805a8177086c05d40c580121b2c34840bf885e144205dc42b085e19e434783590a221942042c08507221c1a05cc667005e1a2a05ac1ad028902be05d822480e701cc0164005800a007621e86a3084a199a002c00507160e3c00e40058952128c11f800506ee1872002c61d090e0df4002406f8606048c03740ad88aa115c00440a183ca0282027c403009d026621284570822115400480e70246026412e862481530b3c31f40a18a0e13bc35340998446097a044c4170622106a042c38f047d020e111821d01ce098a033c0670ea101f61bf801e80df087c0e080cf008901a60bc822280a70974004405183fa02241208098809f034c0654043804600940ef403f84120a1a01ac46504e1005e1c68706802b12240178653006a005400b823b0dde049c36a4015802a12ac017801a806b0054255802f002e12b411d8035002e003c11d86cf00de072c2ac40358036004400780830dde156402181970312023404e80bf04c6016417484190ccd007602d84890b2d006e33083450c85005e00a80170476127401784c900361b540c483008037040c08381890036035c24a81d28037007402281d30ab20bfc24c83ca802b005400d802f86fa016a00ac23b09460c0c00a800f005e1c1c022850900de0cba017c03f01ae156200dc23b09460c0c00a84c9031a1b54022810301ae041c2ac40178476081c39d81d103a6016c042807d002e0624022801b0606128a00dc23b040e1cec25580a10476081c39d805b0912006a016c05300a2013c00440178476005a00dc5930c85005e21d874e802b08ec25186b7087e110406787d7023e0312005c1c308061112004c0090eca0df429d40098012121c00f853a80130aac00d800b0012003400b8015005e1ffc245839509fa117c226800d00160024248852f0a820cac0348035005a129a017c2ab0efa002c00680090692154c05685728037006c0f6855080370784005800d0012006c2e781ef09b607c40f485230b7a02d43638021010e18ea00bc2ab002e122c057401781520aac00b800d0016002419a8361045a090c3a987fe802f0aac005800d001200bc00d82d505ae0c9c116857306b21ffc2a982a1002d02be005800d001200bc00d82430ae60c9c1f682d6815b0dcc29d40a9800214ea049c03f02e609a2016c253019a05cc06d825302f5005e11682ab07560eb404982ab001a002c004802f002e12440ff81ef03d207c426d85bd005a148a00bc00d0016002426f82910a6214341df841f006a0cac00b8764814b095c0ee84a701220e5408282ad0685022e01886e3041e022c02b80550ea211ec3b880f302d1028602d8660813b088c10e80e70d99026e12b862a81330fac022406d874a1d2a015c4a3047a156a014c209006203ec0b34021805602bc0188209016a01f43638087004200a404c80f700da067c1a182b70ffd0266014802b0e96026407c803107e20af416b831f008a04840df81148133016401580af01ee08240188099080a1b8c050827f095e038a04cc02b0062082405a80870d8e1a42014c021006200a418983f1080a00043364029805602bc07b8031041202d403e86c7075a01b414e8031041200ac05780f700da1b1c1d680f9005200b2036c1170272002a016c031041200ac05a807d010e122c0168405000201a2016c1250ec100a61d68013091612241d5800102ca0b4c0994021805602bc07b8031041202d403e808701f21b1c122806d0052008404c802d0286011204cc2b7056a0eb2010c099005600c410480b500fa021c07c806d005202bc07b82b5001a06f415b86c70136172c0108690813700c4104802b016a01f404380f900da00a415b86c7015e03dc15a800d037a091405684ad0d2102660188209005602d403e808701f201b401486c7068600b40228121037e1bf408a402d852a0bec168402b841200c404c802d07fa101400080b90226026c07c80a5048a01b401582b70a860744054812102b601141408295013a04c416840a5814a04b404ec0b9013a026c04c802d080a000407c80c7041200c409d81bd035a057c0e48117008a00ac14a82dd059504ee2e78265057608bc111817302f2011401582950e2504b6052802d080a026405c83fd0226027404d8403041200c4130813b005604b408b87ad054e1b9c09c85cf0ca21a3c16d8319074a1eca09dc0f90172044c04c802d080a00041fe803100260adc09882d1052a0904022812103920d8c0a340f98412021407c870c82631eb414782f106120bb2052c0b9013a026c1048031014a04b415b82d10f0e0824098870d01f20202098c209010a02a409f412d8056045c09c85cf05760b4418f8274814b02e404e809b0132082401880a5015203e409685cf0102) (ReplayFast.packedGroup 6 0x197c1be86528037190c1ac866080070df43458003029a0b9c288817308e206640744007816602c40ab8212800703040be837d0a221ccc12e800702e600ac0c8819502460dcc075837b00aa015c00184bf082e112c00d810b025e0f84000848d019e02d418581c506860b240b481e108f21a3a00dc007018214440b9873304ba00ac091841700060df411b8191032a0dcc075825300aa01cc016861f09161cfc0a382ef002b013c038400780ae05f40324005800619b400284890006001c2c584870172187400a86650ca61834334844d0036178c315809b0eee1514279851700820cdc36c401b8006122432980070035003e115808e800f003c01480070171003e00f80030c86009c01280030912123c3158653013600a4255800f0042183405285fb0dc617ac03c8227006a02e2010c003005212ac0104025803e12240018653000618e41a38642804700940114029800619b2013c4870006199200fc003070e19b2005c01f001606da012c00b003e0132011c00b09a9000e24484870046121c24480250006036c1be861e804b1224243800306fa00940148489004e00bc33c84c10cbe1b8c1a8402f890e12240138025080a01fc30f402580521224243800306fa1f1c24484870006144405c837d017e05cc03e80290dc200f401282a90d4202b404e836d028a039403587f300e600b430f4029817212242438003004e025c018802f025200a405f823301c60a4c12d800905ca094c28884710c2a107c342867f0142180a014c031005e12242438003004e025c05c84010c0e197c33c83970a2206fc01485f3017e08cc071829304a6096c387800909e6080c2a28746806312242438003012e014401380b9017e12242438003040212dc094822f030e02ac12c85110662088c0cb811b0146027a013c02f0cf2122437d865e804b106c20e86e1013202bc056402386e6000a010c5190ccd007e00f859506fa16c200fc58d006216b4078801f0916168200fc01f0b2212242d680230b52009c0f481ed03de07c42be85850af215d401085810b121f641ae858c8047008c2ba81f10075008e0118599007607a40f681ef0afa16142bc80210091008e01180250a6e160424881e103d207b40f7857d0b0a15e4117847c8047008c01f857d006e16b4023804280930d842c44047804612cc2d840438b320d641b2858d022615d201dc4910a6e009626281fa804700dc0128023008600ec297869d03bd010e2c281ed0b5900fe01b85ad03d200ec297869d0085009e0128027089a1bb4248403b806e12442d6403985ee05e40c54037803e12242c8401f8b2a007c2d68037069e166201bc01f0b5a0dcc394401f87aa007c1b980370a0a131401c85a9000a16c201cc025004e0f7201bc599072e008c013833a806316c4017859480570154041400f8cd20014335400b8bc2002c07685dc801700e401d80470092012c01b812b0b7e019c007812f092214bc34e800b04a6076a005c0390076011c024804b006e019c007812f0016158c227844b0b0e07ac0a3400b807e176c03384910a72134c22980310b72122c2e4805f069e17042e8800b005500fe03384910a72134c29b852900c2018c02e846d083e17642f0805f0b8216fc225841702e6001c01f405f80ce034202ec06701f100fe36a834c801f003c2df402b86a6170a007c02b04a600c42dc804b0092011c01d80370072003c2e2835906920d741af85d10b92170c2da848b0ac603cc2ed8403064e04dc19e876f007d003e040802b04a6003c01fc5c100ce0172007c047009200e402580370076158c015848f006216e412d825d0012123407985db038600fc2e883a5064609cc3b783850b6a01441b385c300de01b420180c7001e03d40b0403f806216e40e1836106ca170c2da82090ee100ae033806100960124023803b00be00dc01c803f0102158c07985db01ee13fc13785c1005617142d785e08057017c030806701ee13fc13785c106b200ac2e840f780ce133a079c06701f5020624585c9069e0d242e880770b8901761838533021d00ae01585e0807f017412b85c100ce00c42dc806100960124023803b006e018c01c85c506b20d241af85d10b9216d4245803f0ac6176c22686bd0921017612b85c100ce012c0248047007600dc01c85e1005616bc2e885db069e12442e48537091614a402e406f87fa15ea015c4b300de00aa033c08101ee03cc033808183da1702033c1e1006216e407e85c306ba17140f485bb00ce0e241c2808081fb00c42dc81e903e216ec01085b481ef07a42dd403181ee17740f7803080bb158c0308063089a11aa018c047009200e40258037007600c42b1806100ba03dc2ee84910a6e13440a740fb889a03e635d86c881ef1784076c02f0b99034612b810e806300e4025803b009200dc02380310255019e1ae836700cd00c601880d1090e177424585c903de03dc086834f069203b42e885c5070a1f12079c5d106b20d942e281130b6903462e0848701a21772018c5bb007200ec0238049009600dc018811d022203ca018c0f900620f3402d85cc81f316ec08680f381e607dc07bc4910d720542079c4870bb903460fc806100be124429c84d304ae09ba01ac4ab002d00c6018814900c2018c243848b0bba17240f783530b860fb42ed84910a6e14e429484d109a61b2423680d102a2))) (q (q (ReplayFast.packedGroup 5 0x42015c0c10021009e1c0801080370ddc008401585ce0042006c7a90025002628c8000800b001405b4007800a130a001c0050d11000634580110002003400286250006032410f822300d205cc1518511018a03bc0758371026a01ca001c0050d1e001c31981ed000e189400182370059001e31282310059000e3198615044e000c19f80070012036401c4009800a002434780730122010427984ff04da029c2f980dd0f620dcc3d04009800a07343474007800a1854347822700e9000e002862500560b7c1728413081e0894111861704a600a406682390012000c07080d9003601ac0c880070d1e1944013835d0c7e122c22f81470029001e31287570fe60014347865106be001c2f9402b86e20014312802f054600ac112817701861972017c1730446066420d400d8c4a0b9c362802d001a06ca016c0050d1e0a8c05d400d862e05cc2388199044203a40d8800c8003189405e836d005e027c0168001061e092a000c625005e027c1b680c1000200340d881ab0606048c1494001800a1894017809f005a1a3c06080ad0d1a112c33f836d017a116418a8685000215a414882ff008a11c40c98197083e0efc285850f0a1a144c29b852507b21244234812f03c2052c0b08602805f00141b68625018202f40bc86b30836112c056841f0606048c02d868d008a0a4c33f81970fe61ac409785cb00660c3434280010dae145428b850d0a4e0efc2338291058a02a2016c0c1017a0b9c02d81a90356011414d8008804f00143e9402586fa0042011c09f0021006e06c8250802f002c0f18271012a08a40114013817e188a008c0050cd6005c33080250c5619b4008860d03ea00bc30e85310cce0d641b08365003e190c31c85eb010a004c261849d0da2198c2d981110bf6100c065802d01ba035403980df00f50046002866b0036001433580170cc2009c33686d5071e0e4430e8667039602340b9843101ce0044069402f800a19ac01286f10c55009e0438026804b001433580170cc2148433686670b5e0084012401b802e006a009c66d000a00bc30e8085002e123400980210985009600b802480271094009402f802e0014335848b003d005e00b8035005e00c4332402f891600143358059005d00d6334866d030a1872018c0050cd618ac0f684910a5e1a742a0809b089a042408281dd01160ce4329402f80ee190a015c1b101de0c5c00440178cda091c25980168053096c0294017802e199a013c3650bd50096002801f0cd500862cf849d0daa0e3c1be849f023205cc238809301a60b8c24580d680270e3c36a837d02e2004a00fc48f003e0d3c34887a106fa198200fc48f0d22) (ReplayFast.packedGroup 3 0x5cc01a4007804a1c6a002c005005e006c003800f0025001600d8007000a0094015800c800b006c0128101005e006c003802500161cc400b82b306b20014248852f0a8200243234017804a006c011873106b21332007c011004e08fc383400b805e006c00385188013155412b81ed02120c1c00c839b0a6e14e4004852909a6182418e800f002e002c07f402f800600b600d80250f49008e2458022805700cc008843e8047006c00f4015802a00ac0564015805a00542bf8022802b005420a4029811205cc2388029005e15c201ac011008900ce2518027047d00c62518027049100461c18010805f0db4008402d817a)) (q (ReplayFast.packedGroup 1 0x1cc4003801b0016003400d80050042007a005c02d001300140088027086201140b98028800b001400d802500190016013802f000a109400a823f0446) (ReplayFast.packedGroup 0 0x1000a000c258801d0061000e0038003000e002400940078036)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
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
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h44 h45 h52 h58 h59 h61 h63 h64 h110 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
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
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u62 := (R u63 (R u61 (R u57 Z3106 57) 61) 63)
  have u53 := (R u63 (R u61 (R u57 Z3116 57) 61) 63)
  have u29 := (R u63 (R u61 (R u57 Z3118 57) 61) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1414,Z2691,Z4045⟩,⟨Z453,Z1634,Z2909,(R Z4153 u53 53)⟩,⟨Z787,(R u70 Z1950 70),Z3619,Z787⟩,⟨(R u6 Z1071 6),(R u110 Z2363 110),(R Z3951 u29 29),(R u6 Z1071 6)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R Z1478 u125 125),Z2765,(R (R Z4085 u29 29) u53 53)⟩,⟨(R Z524 u91 91),Z1733,(R u110 Z3204 110),(R Z524 u91 91)⟩,⟨Z882,Z2042,Z3817,Z882⟩,⟨(R u71 Z1139 71),Z2410,Z3967,(R u71 Z1139 71)⟩⟩,⟨⟨(R u70 Z278 70),Z1518,Z2797,Z4113⟩,⟨Z622,Z1797,(R Z3314 u127 127),Z622⟩,⟨(R Z945 u91 91),(R u123 Z2216 123),Z3880,(R Z945 u91 91)⟩,⟨Z1204,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3989,Z1204⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z1583 u91 91) u127 127),(R Z2858 u127 127),(R Z4132 u45 45)⟩,⟨(R u71 Z720 71),Z1889,Z3382,(R u71 Z720 71)⟩,⟨Z999,(R u44 Z2240 44),Z3926,Z999⟩,⟨Z1375,(R u123 Z2638 123),(R Z4011 u62 62),Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1418,Z2695,Z4052⟩,⟨Z466,Z1639,(R u123 (R u121 Z3028 121) 123),(R Z4159 u53 53)⟩,⟨(R u65 Z830 65),(R u71 Z1988 71),Z3756,(R u65 Z830 65)⟩,⟨(R u70 Z1089 70),(R u110 Z2368 110),Z3955,(R u70 Z1089 70)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1492,Z2783,Z4092⟩,⟨Z554,Z1744,Z3301,Z554⟩,⟨Z892,Z2059,Z3829,Z892⟩,⟨(R u71 Z1150 71),Z2421,Z3971,(R u71 Z1150 71)⟩⟩,⟨⟨(R u7 Z286 7),Z1523,Z2805,Z4117⟩,⟨(R u6 Z650 6),Z1832,Z3321,(R u6 Z650 6)⟩,⟨Z951,(R u44 Z2226 44),Z3904,Z951⟩,⟨Z1269,Z2586,Z3995,Z1269⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1589,(R (R Z2881 u52 52) u64 64),(R Z4136 u45 45)⟩,⟨(R u71 Z727 71),(R Z1900 u69 69),Z3515,(R u71 Z727 71)⟩,⟨Z1003,(R u110 Z2304 110),(R Z3930 u53 53),Z1003⟩,⟨(R u27 Z1379 27),Z2676,Z4022,(R u27 Z1379 27)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1422 u91 91),Z2730,(R Z4058 u53 53)⟩,⟨Z474,Z1693,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z474⟩,⟨Z860,(R u71 Z2000 71),Z3783,Z860⟩,⟨(R u70 Z1097 70),(R u110 Z2374 110),Z3959,(R u70 Z1097 70)⟩⟩,⟨⟨Z187,Z1509,Z2787,Z4099⟩,⟨(R Z575 u108 108),Z1760,Z3305,(R Z575 u108 108)⟩,⟨Z902,(R u110 Z2161 110),Z3859,Z902⟩,⟨(R u71 Z1156 71),Z2444,(R Z3975 u62 62),(R u71 Z1156 71)⟩⟩,⟨⟨(R u71 Z309 71),Z1533,(R u63 Z2823 63),(R Z4121 u62 62)⟩,⟨(R u70 Z670 70),(R Z1847 u108 108),Z3335,(R u70 Z670 70)⟩,⟨(R Z977 u52 52),(R u44 Z2230 44),Z3914,(R Z977 u52 52)⟩,⟨(R (R Z1317 u89 89) u122 122),(R (R Z2592 u113 113) u122 122),Z3999,(R (R Z1317 u89 89) u122 122)⟩⟩,⟨⟨(R u65 Z405 65),(R Z1613 u64 64),Z2892,Z4141⟩,⟨Z735,(R u70 Z1935 70),Z3574,Z735⟩,⟨Z1037,(R (R Z2328 u105 105) u125 125),(R Z3936 u62 62),Z1037⟩,⟨(R u27 Z1385 27),Z2683,Z4029,(R u27 Z1385 27)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1457,(R Z2750 u125 125),(R Z4079 u29 29)⟩,⟨Z501,Z1722,Z3096,Z501⟩,⟨Z875,Z2005,Z3789,Z875⟩,⟨(R u70 Z1103 70),(R u63 Z2390 63),Z3963,(R u70 Z1103 70)⟩⟩,⟨⟨(R u6 Z256 6),Z1513,Z2792,(R Z4104 u45 45)⟩,⟨(R Z579 u108 108),Z1775,Z3309,(R Z579 u108 108)⟩,⟨(R u27 Z916 27),Z2188,Z3864,(R u27 Z916 27)⟩,⟨Z1190,(R u110 Z2476 110),Z3981,Z1190⟩⟩,⟨⟨(R u71 Z313 71),(R u63 Z1544 63),Z2844,(R Z4127 u53 53)⟩,⟨(R u110 (R u70 Z679 70) 110),(R Z1851 u108 108),Z3375,(R u110 (R u70 Z679 70) 110)⟩,⟨Z988,(R u44 Z2235 44),Z3920,Z988⟩,⟨(R Z1321 u122 122),(R (R (R Z2616 u49 49) u52 52) u59 59),(R Z4005 u53 53),(R Z1321 u122 122)⟩⟩,⟨⟨Z437,Z1626,Z2904,(R Z4145 u62 62)⟩,⟨Z777,(R u70 Z1944 70),Z3598,Z777⟩,⟨Z1048,(R u110 Z2359 110),Z3945,Z1048⟩,⟨Z1393,Z2687,Z4038,Z1393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1415,Z2692,(R Z4046 u62 62)⟩,⟨Z457,Z1635,Z2910,Z4155⟩,⟨Z789,(R u110 (R u70 Z1951 70) 110),Z3620,Z789⟩,⟨(R u6 Z1073 6),(R u110 Z2365 110),(R Z3952 u29 29),(R u6 Z1073 6)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1479 u89 89) u125 125),(R (R Z2777 u53 53) u62 62),(R Z4087 u29 29)⟩,⟨(R Z525 u91 91),Z1741,(R (R Z3206 u122 122) u125 125),(R Z525 u91 91)⟩,⟨Z884,Z2045,Z3823,Z884⟩,⟨(R u71 Z1142 71),Z2412,Z3968,(R u71 Z1142 71)⟩⟩,⟨⟨(R u70 Z279 70),Z1519,Z2800,(R Z4114 u45 45)⟩,⟨Z625,Z1798,(R Z3315 u127 127),Z625⟩,⟨(R Z948 u91 91),(R (R Z2218 u105 105) u108 108),Z3881,(R Z948 u91 91)⟩,⟨Z1207,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3991,Z1207⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z1585 u91 91) u127 127),Z2859,(R Z4133 u45 45)⟩,⟨(R u71 Z721 71),Z1890,Z3384,(R u71 Z721 71)⟩,⟨Z1000,(R u44 Z2241 44),Z3927,Z1000⟩,⟨(R u27 Z1376 27),(R u123 Z2640 123),(R Z4012 u62 62),(R u27 Z1376 27)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1419,Z2697,Z4053⟩,⟨Z469,(R u65 Z1670 65),(R u123 (R u121 Z3039 121) 123),(R (R Z4160 u53 53) u62 62)⟩,⟨(R (R Z840 u89 89) u113 113),(R u71 Z1993 71),Z3775,(R (R Z840 u89 89) u113 113)⟩,⟨(R u70 Z1091 70),(R u110 Z2369 110),Z3956,(R u70 Z1091 70)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1493,Z2784,(R Z4093 u45 45)⟩,⟨Z558,Z1745,Z3302,Z558⟩,⟨Z894,Z2061,Z3830,Z894⟩,⟨(R u71 Z1152 71),(R Z2432 u127 127),Z3972,(R u71 Z1152 71)⟩⟩,⟨⟨(R u7 Z287 7),Z1525,Z2806,(R Z4118 u53 53)⟩,⟨(R u70 Z664 70),Z1837,Z3324,(R u70 Z664 70)⟩,⟨Z956,(R u44 Z2227 44),Z3906,Z956⟩,⟨(R (R Z1291 u25 25) u58 58),(R (R Z2588 u113 113) u122 122),Z3996,(R (R Z1291 u25 25) u58 58)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z1609 u64 64),(R (R Z2884 u52 52) u64 64),(R Z4137 u45 45)⟩,⟨(R u71 Z729 71),(R Z1901 u69 69),Z3564,(R u71 Z729 71)⟩,⟨Z1032,(R u110 Z2306 110),Z3932,Z1032⟩,⟨(R u27 Z1380 27),Z2677,(R Z4023 u45 45),(R u27 Z1380 27)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1423 u91 91),Z2742,Z4060⟩,⟨(R u27 Z484 27),Z1701,(R u123 Z3083 123),(R u27 Z484 27)⟩,⟨Z863,(R u71 Z2002 71),Z3784,Z863⟩,⟨(R u70 Z1099 70),(R u110 Z2381 110),Z3960,(R u70 Z1099 70)⟩⟩,⟨⟨Z188,Z1510,Z2788,(R Z4100 u62 62)⟩,⟨(R Z576 u108 108),Z1763,Z3306,(R Z576 u108 108)⟩,⟨Z905,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3860,Z905⟩,⟨Z1158,Z2470,(R Z3976 u62 62),Z1158⟩⟩,⟨⟨(R u71 Z310 71),Z1534,Z2833,(R Z4123 u45 45)⟩,⟨(R u110 (R u70 Z674 70) 110),Z1848,Z3339,(R u110 (R u70 Z674 70) 110)⟩,⟨Z978,(R u44 Z2231 44),Z3916,Z978⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z2593 u122 122),Z4000,(R (R Z1318 u89 89) u122 122)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1619,Z2896,(R Z4142 u53 53)⟩,⟨Z755,(R u70 Z1938 70),Z3575,Z755⟩,⟨Z1039,(R u110 Z2356 110),Z3942,Z1039⟩,⟨Z1386,Z2684,(R Z4030 u62 62),Z1386⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1468,(R (R Z2751 u113 113) u125 125),(R Z4080 u29 29)⟩,⟨Z504,Z1725,(R (R Z3104 u108 108) u122 122),Z504⟩,⟨Z876,Z2011,Z3792,Z876⟩,⟨Z1105,(R u63 Z2392 63),Z3964,Z1105⟩⟩,⟨⟨(R u6 Z257 6),Z1514,Z2793,Z4105⟩,⟨Z609,Z1777,Z3310,Z609⟩,⟨Z925,(R (R Z2196 u41 41) u59 59),Z3866,Z925⟩,⟨Z1191,Z2481,Z3983,Z1191⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1562,(R Z2853 u127 127),Z4128⟩,⟨(R u7 Z703 7),Z1879,Z3376,(R u7 Z703 7)⟩,⟨Z990,(R u44 Z2236 44),(R Z3922 u45 45),Z990⟩,⟨(R (R u27 (R Z1344 u25 25) 27) u59 59),(R (R (R Z2618 u49 49) u52 52) u59 59),Z4007,(R (R u27 (R Z1344 u25 25) 27) u59 59)⟩⟩,⟨⟨Z440,Z1627,Z2905,(R Z4148 u53 53)⟩,⟨Z778,(R u110 (R u70 Z1946 70) 110),Z3602,Z778⟩,⟨(R Z1051 u69 69),(R u110 Z2360 110),Z3946,(R Z1051 u69 69)⟩,⟨Z1395,Z2688,(R Z4039 u45 45),Z1395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1416,Z2693,Z4050⟩,⟨Z459,Z1637,Z2911,(R Z4156 u62 62)⟩,⟨(R u65 Z821 65),(R u7 Z1976 7),Z3721,(R u65 Z821 65)⟩,⟨(R u6 Z1077 6),(R u110 Z2366 110),Z3953,(R u6 Z1077 6)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1480 u89 89) u125 125),Z2781,(R (R Z4088 u29 29) u62 62)⟩,⟨(R Z526 u91 91),Z1742,(R u63 (R u61 Z3227 61) 63),(R Z526 u91 91)⟩,⟨Z886,Z2048,Z3827,Z886⟩,⟨(R u71 Z1144 71),Z2413,(R Z3969 u53 53),(R u71 Z1144 71)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1520,Z2801,Z4115⟩,⟨(R Z627 u69 69),(R u44 Z1810 44),Z3319,(R Z627 u69 69)⟩,⟨(R Z949 u91 91),(R u44 Z2224 44),Z3883,(R Z949 u91 91)⟩,⟨Z1212,Z2579,Z3993,Z1212⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z1586 u91 91) u127 127),Z2863,(R Z4134 u45 45)⟩,⟨(R u71 Z723 71),Z1892,Z3386,(R u71 Z723 71)⟩,⟨Z1001,(R u44 Z2242 44),Z3928,Z1001⟩,⟨(R u27 Z1377 27),Z2674,Z4020,(R u27 Z1377 27)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1420,Z2698,(R Z4054 u45 45)⟩,⟨Z472,(R u65 Z1673 65),(R (R u123 (R Z3050 u91 91) 123) u127 127),(R Z4163 u62 62)⟩,⟨Z845,(R u71 Z1994 71),Z3776,Z845⟩,⟨(R u70 Z1093 70),(R u110 Z2371 110),Z3957,(R u70 Z1093 70)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1505 u29 29) u62 62),Z2785,Z4094⟩,⟨Z565,Z1746,Z3303,Z565⟩,⟨Z896,Z2063,Z3854,Z896⟩,⟨(R u71 Z1153 71),(R Z2433 u127 127),Z3973,(R u71 Z1153 71)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1526,(R u63 Z2811 63),Z4119⟩,⟨(R u70 Z667 70),Z1841,Z3331,(R u70 Z667 70)⟩,⟨(R Z973 u52 52),(R u44 Z2228 44),Z3908,(R Z973 u52 52)⟩,⟨(R (R Z1292 u25 25) u58 58),(R (R Z2589 u113 113) u122 122),(R Z3997 u45 45),(R (R Z1292 u25 25) u58 58)⟩⟩,⟨⟨(R u65 Z396 65),(R Z1610 u64 64),(R (R Z2885 u52 52) u64 64),(R (R Z4138 u45 45) u62 62)⟩,⟨(R u71 Z730 71),(R Z1902 u69 69),Z3570,(R u71 Z730 71)⟩,⟨Z1034,(R u110 Z2311 110),Z3934,Z1034⟩,⟨(R u27 Z1382 27),Z2679,Z4024,(R u27 Z1382 27)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1424 u91 91),(R (R Z2747 u113 113) u125 125),(R Z4061 u62 62)⟩,⟨(R u27 Z490 27),Z1720,(R u123 Z3085 123),(R u27 Z490 27)⟩,⟨Z872,(R u71 Z2003 71),Z3786,Z872⟩,⟨(R u70 Z1100 70),Z2382,(R Z3961 u45 45),(R u70 Z1100 70)⟩⟩,⟨⟨Z190,Z1511,Z2790,Z4102⟩,⟨(R Z577 u108 108),Z1773,Z3307,(R Z577 u108 108)⟩,⟨(R u27 Z907 27),Z2170,Z3861,(R u27 Z907 27)⟩,⟨Z1172,Z2471,Z3979,Z1172⟩⟩,⟨⟨(R u71 Z311 71),(R u27 Z1539 27),Z2835,Z4124⟩,⟨(R u70 Z676 70),(R Z1849 u108 108),Z3372,(R u70 Z676 70)⟩,⟨Z981,(R u44 Z2233 44),Z3917,Z981⟩,⟨(R (R Z1319 u89 89) u122 122),Z2594,Z4001,(R (R Z1319 u89 89) u122 122)⟩⟩,⟨⟨Z421,Z1620,Z2902,Z4143⟩,⟨Z769,(R u110 (R u70 Z1940 70) 110),Z3577,Z769⟩,⟨Z1041,(R u110 Z2357 110),Z3943,Z1041⟩,⟨Z1388,Z2685,Z4032,Z1388⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z1476 u89 89) u125 125),(R (R Z2752 u113 113) u125 125),(R (R Z4081 u29 29) u45 45)⟩,⟨Z507,Z1727,(R u110 Z3198 110),Z507⟩,⟨Z878,Z2025,Z3810,Z878⟩,⟨(R u7 Z1120 7),(R Z2404 u45 45),Z3965,(R u7 Z1120 7)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1516,Z2794,Z4110⟩,⟨Z616,Z1778,(R Z3311 u127 127),Z616⟩,⟨Z928,(R u123 Z2213 123),Z3868,Z928⟩,⟨Z1194,(R Z2486 u108 108),Z3984,Z1194⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1563,(R Z2854 u127 127),Z4129⟩,⟨(R u7 Z706 7),Z1884,Z3378,(R u7 Z706 7)⟩,⟨Z994,(R u44 Z2237 44),Z3924,Z994⟩,⟨(R (R u27 (R Z1345 u25 25) 27) u59 59),(R (R Z2619 u52 52) u59 59),Z4009,(R (R u27 (R Z1345 u25 25) 27) u59 59)⟩⟩,⟨⟨Z450,Z1629,Z2906,Z4150⟩,⟨Z784,(R u70 Z1947 70),Z3613,Z784⟩,⟨(R Z1053 u69 69),(R u110 Z2361 110),Z3947,(R Z1053 u69 69)⟩,⟨Z1412,Z2689,Z4040,Z1412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1417,Z2694,Z4051⟩,⟨Z463,Z1638,(R u123 (R u121 Z3027 121) 123),(R Z4158 u53 53)⟩,⟨(R u65 Z824 65),(R u7 Z1977 7),Z3754,(R u65 Z824 65)⟩,⟨(R u70 Z1086 70),(R u110 Z2367 110),Z3954,(R u70 Z1086 70)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1481,Z2782,Z4091⟩,⟨(R u44 Z540 44),Z1743,(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u44 Z540 44)⟩,⟨Z889,Z2054,Z3828,Z889⟩,⟨(R u71 Z1146 71),Z2419,(R Z3970 u53 53),(R u71 Z1146 71)⟩⟩,⟨⟨(R u7 Z285 7),Z1522,Z2803,Z4116⟩,⟨(R Z628 u69 69),Z1828,Z3320,(R Z628 u69 69)⟩,⟨(R Z950 u91 91),(R u44 Z2225 44),Z3902,(R Z950 u91 91)⟩,⟨Z1213,Z2583,Z3994,Z1213⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1587,(R (R Z2880 u52 52) u64 64),(R (R Z4135 u45 45) u53 53)⟩,⟨(R u71 Z726 71),Z1895,Z3512,(R u71 Z726 71)⟩,⟨Z1002,(R u44 Z2243 44),(R Z3929 u53 53),Z1002⟩,⟨(R u27 Z1378 27),Z2675,Z4021,(R u27 Z1378 27)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1421,Z2729,Z4055⟩,⟨Z473,(R (R Z1687 u105 105) u113 113),Z3052,(R Z4165 u62 62)⟩,⟨Z856,(R u71 Z1999 71),Z3780,Z856⟩,⟨(R u70 Z1095 70),(R u110 Z2372 110),Z3958,(R u70 Z1095 70)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1508,Z2786,(R Z4097 u53 53)⟩,⟨Z570,Z1754,Z3304,Z570⟩,⟨Z898,(R u44 Z2132 44),Z3858,Z898⟩,⟨(R u71 Z1155 71),Z2435,Z3974,(R u71 Z1155 71)⟩⟩,⟨⟨(R u71 Z308 71),Z1531,(R u63 Z2814 63),Z4120⟩,⟨(R u110 (R u70 Z668 70) 110),(R Z1846 u108 108),Z3333,(R u110 (R u70 Z668 70) 110)⟩,⟨(R Z976 u52 52),(R u44 Z2229 44),(R Z3912 u29 29),(R Z976 u52 52)⟩,⟨(R (R Z1293 u25 25) u58 58),(R (R Z2591 u113 113) u122 122),(R Z3998 u45 45),(R (R Z1293 u25 25) u58 58)⟩⟩,⟨⟨(R u65 Z399 65),(R Z1612 u64 64),Z2890,Z4140⟩,⟨(R u71 Z732 71),(R u6 Z1924 6),Z3572,(R u71 Z732 71)⟩,⟨Z1035,Z2317,(R Z3935 u62 62),Z1035⟩,⟨(R u27 Z1384 27),Z2681,(R Z4027 u53 53),(R u27 Z1384 27)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1456,(R (R Z2748 u113 113) u125 125),(R Z4078 u29 29)⟩,⟨(R u27 Z493 27),Z1721,(R u123 Z3087 123),(R u27 Z493 27)⟩,⟨Z873,(R u71 Z2004 71),Z3787,Z873⟩,⟨(R u70 Z1102 70),(R u63 Z2388 63),(R Z3962 u45 45),(R u70 Z1102 70)⟩⟩,⟨⟨(R u6 Z255 6),Z1512,Z2791,Z4103⟩,⟨(R Z578 u108 108),Z1774,Z3308,(R Z578 u108 108)⟩,⟨(R u27 Z913 27),(R u44 Z2179 44),Z3862,(R u27 Z913 27)⟩,⟨Z1178,(R u110 Z2475 110),Z3980,Z1178⟩⟩,⟨⟨(R u71 Z312 71),(R u63 (R u27 Z1541 27) 63),Z2836,Z4126⟩,⟨(R u110 (R u70 Z677 70) 110),(R Z1850 u108 108),Z3373,(R u110 (R u70 Z677 70) 110)⟩,⟨Z985,(R u44 Z2234 44),Z3918,Z985⟩,⟨(R (R Z1320 u89 89) u122 122),(R (R (R Z2615 u49 49) u52 52) u59 59),Z4003,(R (R Z1320 u89 89) u122 122)⟩⟩,⟨⟨Z431,Z1622,Z2903,Z4144⟩,⟨Z771,(R u70 Z1941 70),Z3579,Z771⟩,⟨Z1045,(R u110 Z2358 110),Z3944,Z1045⟩,⟨Z1390,Z2686,Z4037,Z1390⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z1477 u89 89) u125 125),Z2753,(R Z4082 u29 29)⟩,⟨(R Z521 u91 91),Z1731,(R u110 Z3200 110),(R Z521 u91 91)⟩,⟨Z880,Z2038,Z3816,Z880⟩,⟨(R u7 Z1129 7),Z2409,Z3966,(R u7 Z1129 7)⟩⟩,⟨⟨(R u70 Z277 70),Z1517,Z2796,(R Z4111 u62 62)⟩,⟨Z618,Z1795,(R Z3313 u127 127),Z618⟩,⟨Z931,(R u123 Z2215 123),Z3875,Z931⟩,⟨Z1200,(R (R (R Z2562 u49 49) u52 52) u58 58),(R Z3987 u29 29),Z1200⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z1582 u91 91) u127 127),(R Z2857 u127 127),(R Z4130 u62 62)⟩,⟨(R u71 Z714 71),Z1886,Z3380,(R u71 Z714 71)⟩,⟨Z998,(R u44 Z2239 44),Z3925,Z998⟩,⟨(R (R u27 (R Z1346 u25 25) 27) u59 59),(R u123 Z2625 123),Z4010,(R (R u27 (R Z1346 u25 25) 27) u59 59)⟩⟩,⟨⟨Z451,Z1633,Z2907,(R Z4151 u62 62)⟩,⟨Z786,(R u110 (R u70 Z1949 70) 110),Z3616,Z786⟩,⟨Z1057,(R u110 Z2362 110),Z3948,Z1057⟩,⟨Z1413,Z2690,(R Z4043 u53 53),Z1413⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
