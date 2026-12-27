import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s2471399 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8523833451) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 3506559) (lf 15235113123) (lf 15235113123)) (lf 68723570860077) (lf 68725718605853)) (node (node (lf 1302673) (lf 3326217) (lf 1302673) (lf 1302673)) (node (lf 10920940892388331913224) (lf 15704342535) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 6644342851) (lf 6510321745)) (node (node (lf 87421443301523) (lf 3473717) (lf 87421443301523) (lf 87421443301523)) (node (lf 91277957943850287122169894) (lf 136350717116456) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 12175328513094859710530) (lf 13208364209366475784230)) (node (node (lf 6241361941) (lf 3375457) (lf 6241361941) (lf 6241361941)) (node (lf 1396149973036711974) (lf 138553766936676) (lf 1396149973036711974) (lf 1396149973036711974)) (lf 6107586579) (lf 8389435437))) (node (node (node (lf 1597587) (lf 16980345020) (lf 1597587) (lf 1597587)) (node (lf 125905692565667) (lf 12214255621) (lf 125905692565667) (lf 125905692565667)) (lf 851282596235411612) (lf 139103053766861)) (node (node (lf 1319057) (lf 3277077) (lf 1319057) (lf 1319057)) (node (lf 8560118009301034107016) (lf 12214255633) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11953940561512599404548) (lf 1153045214430625952)) (node (node (lf 2214797333) (lf 3309887) (lf 2214797333) (lf 2214797333)) (node (lf 7583703085) (lf 116560447045686) (lf 7583703085) (lf 7583703085)) (lf 5167996997) (lf 62129454243881)) (node (node (lf 6375612447) (lf 3506535) (lf 6375612447) (lf 6375612447)) (node (lf 855784546461073558) (lf 139654889193596) (lf 855784546461073558) (lf 855784546461073558)) (lf 1818822) (lf 61030076833871))) (node (node (node (lf 1122439) (lf 140754603065534) (lf 1122439) (lf 1122439)) (node (lf 56628540153895) (lf 917509) (lf 56628540153895) (lf 56628540153895)) (lf 34638576148511) (lf 53332690034767)) (node (node (lf 12013723795) (lf 3211553) (lf 12013723795) (lf 12013723795)) (node (lf 129205167055019) (lf 917521) (lf 129205167055019) (lf 129205167055019)) (lf 1630403) (lf 15504007363)) (node (node (lf 828750302635262088) (lf 3342663) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 3959840787) (lf 12483166266) (lf 3959840787) (lf 3959840787)) (lf 7449747535) (lf 1117020816129425576)) (node (node (lf 14966579351) (lf 3482023) (lf 14966579351) (lf 14966579351)) (lf 1531963) (lf 52233044189211) (lf 1144045712696983726))) (node (node (node (lf 1286289) (lf 3227907) (lf 1286289) (lf 1286289)) (node (lf 127005875364007) (lf 12080021511) (lf 127005875364007) (lf 127005875364007)) (lf 1144019321196298398) (lf 140202833862863)) (node (node (lf 117108525670547) (lf 3457321) (lf 117108525670547) (lf 117108525670547)) (node (lf 12684992683) (lf 126454038577176) (lf 12684992683) (lf 12684992683)) (lf 14027366537) (lf 127558718603428)) (node (node (lf 120407194820755) (lf 3375445) (lf 120407194820755) (lf 120407194820755)) (node (lf 1387141674136125476) (lf 128657491050586) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 16040714439) (lf 1071985919098699946)) (node (node (lf 2885984291) (lf 3162491) (lf 2885984291) (lf 2885984291)) (lf 105015911276699) (lf 121510733373595) (lf 679987)))) (node (node (node (node (lf 548871) (lf 8255266875) (lf 548871) (lf 548871)) (node (lf 55528894275619) (lf 1089543) (lf 55528894275619) (lf 55528894275619)) (lf 8389107765) (lf 68725987057693)) (node (node (lf 1433735) (lf 3260685) (lf 1433735) (lf 1433735)) (node (lf 101716168335497) (lf 16643981319) (lf 101716168335497) (lf 101716168335497)) (lf 97322144410151951708749891) (lf 12986944728738600452128)) (node (node (lf 10671562903) (lf 3408183) (lf 10671562903) (lf 10671562903)) (node (lf 16040468655) (lf 102266661453876) (lf 16040468655) (lf 16040468655)) (lf 120410282221763) (lf 131407277777063)) (node (node (lf 12684861595) (lf 3514795) (lf 12684861595) (lf 12684861595)) (node (lf 11437260579116744491030) (lf 136354877866086) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 51132995624981) (lf 13429788193593710182444))) (node (node (node (lf 73733) (lf 69826438225983) (lf 73733) (lf 73733)) (node (lf 125906229469349) (lf 14227767301) (lf 125906229469349) (lf 125906229469349)) (lf 1135011022027194524) (lf 123709890928797)) (node (node (lf 1543675923) (lf 3227927) (lf 1543675923) (lf 1543675923)) (node (lf 58827831861283) (lf 14227767313) (lf 58827831861283) (lf 58827831861283)) (lf 125907840311491) (lf 6778806339)) (node (node (lf 88520954929301) (lf 3408193) (lf 88520954929301) (lf 88520954929301)) (node (lf 97318457409680) (lf 126456051843126) (lf 97318457409680) (lf 97318457409680)) (lf 761933) (lf 66527500738601)) (node (node (lf 4228112407) (lf 3178861) (lf 4228112407) (lf 4228112407)) (lf 101717107875993) (lf 14899789974) (lf 69826438291535))) (node (node (node (lf 1122313) (lf 141304359002337) (lf 1122313) (lf 1122313)) (node (lf 88858040197222780681601030) (lf 16912449541) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823216672815) (lf 69825498701855)) (node (node (lf 29138736029715) (lf 3457315) (lf 29138736029715) (lf 29138736029715)) (node (lf 1417261) (lf 16912449553) (lf 1417261) (lf 1417261)) (lf 1892551) (lf 8634112179769926238370)) (node (node (lf 50029725442067) (lf 3342667) (lf 50029725442067) (lf 50029725442067)) (node (lf 12148170915) (lf 119860995244116) (lf 12148170915) (lf 12148170915)) (lf 6375989319) (lf 7181459531)) (node (node (lf 6509830175) (lf 3424627) (lf 6509830175) (lf 6509830175)) (lf 94905178124558541550665770) (lf 67626206978075) (lf 7584211025))) (node (node (node (lf 1417349) (lf 3318163) (lf 1417349) (lf 1417349)) (node (lf 8486322024707362447494) (lf 12482723847) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 4228358177) (lf 14967070879)) (node (node (lf 117110136316053) (lf 3244331) (lf 117110136316053) (lf 117110136316053)) (node (lf 846773498580123812) (lf 138548666662936) (lf 846773498580123812) (lf 846773498580123812)) (lf 1044949476048404616) (lf 1892455)) (node (node (lf 981871590655615122) (lf 3490133) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1387141674136010772) (lf 139652607492186) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 62128917192783) (lf 7584178221)) (node (node (lf 6644097059) (lf 3375485) (lf 6644097059) (lf 6644097059)) (lf 855787295844221082) (lf 999920078253801626) (lf 2039929)))) (node (node (node (node (lf 9518817198302440767492) (lf 8389615709) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894341157) (lf 1089553) (lf 55528894341157) (lf 55528894341157)) (lf 95509714816837451367415836) (lf 105181121517887267174711324)) (node (node (lf 1695919) (lf 3211535) (lf 1695919) (lf 1695919)) (node (lf 101716705222793) (lf 17046683655) (lf 101716705222793) (lf 101716705222793)) (lf 13624729795) (lf 123710025113761)) (node (node (lf 12282159251) (lf 3522871) (lf 12282159251) (lf 12282159251)) (node (lf 12819226791) (lf 125356405981236) (lf 12819226791) (lf 12819226791)) (lf 129206509461699) (lf 1044962122311188646)) (node (node (lf 14832378013) (lf 3424613) (lf 14832378013) (lf 14832378013)) (node (lf 105015777091735) (lf 136355146301546) (lf 105015777091735) (lf 105015777091735)) (lf 12544200348022960848916) (lf 62129856929871))) (node (node (node (lf 1122437) (lf 14093884496544365527102) (lf 1122437) (lf 1122437)) (node (lf 8412526037914533249156) (lf 15033171973) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 4228341791) (lf 139103053717661)) (node (node (lf 1812127763) (lf 3162395) (lf 1812127763) (lf 1812127763)) (node (lf 96218878664867) (lf 15033171985) (lf 96218878664867) (lf 96218878664867)) (lf 15369674949) (lf 6913024035)) (node (node (lf 101715094462601) (lf 3547567) (lf 101715094462601) (lf 101715094462601)) (node (lf 3691421747) (lf 138550679928886) (lf 3691421747) (lf 3691421747)) (lf 14027432133) (lf 128108608659625)) (node (node (lf 10805829787) (lf 3342701) (lf 10805829787) (lf 10805829787)) (lf 136901614280873) (lf 8120868889) (lf 140203773485287))) (node (node (node (lf 237585) (lf 1157564759124410592) (lf 237585) (lf 237585)) (node (lf 100616656707747) (lf 139271) (lf 100616656707747) (lf 100616656707747)) (lf 105015911309471) (lf 12913288357932668928030)) (node (node (lf 29139004497941) (lf 3309861) (lf 29139004497941) (lf 29139004497941)) (node (lf 368683) (lf 92369177608216) (lf 368683) (lf 368683)) (lf 15503843527) (lf 7047258149)) (node (node (lf 10404224882845128286226) (lf 3178833) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12282388627) (lf 128657088397396) (lf 12282388627) (lf 12282388627)) (lf 14027448523) (lf 131407411962059)) (node (node (lf 87046200935750735069642768) (lf 3252619) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 94905178124557991190806554) (lf 104576584825608357357961290) (lf 7583965233))) (node (node (node (lf 1679533) (lf 3449251) (lf 1679533) (lf 1679533)) (node (lf 57727112241189) (lf 14630469639) (lf 57727112241189) (lf 57727112241189)) (lf 175926021685280) (lf 17114587295)) (node (node (lf 7822230220957683957892) (lf 3178801) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228259887) (lf 102265856147496) (lf 4228259887) (lf 4228259887)) (lf 1663051) (lf 57731273252903)) (node (node (lf 2214830107) (lf 3391835) (lf 2214830107) (lf 2214830107)) (node (lf 103915996881045) (lf 15033303136) (lf 103915996881045) (lf 103915996881045)) (lf 14027448525) (lf 8389484621)) (node (node (lf 11208532131) (lf 3473789) (lf 11208532131) (lf 11208532131)) (lf 1548349) (lf 53332555817045) (lf 140754200363192)))) (node (node (node (node (lf 1204359) (lf 17181941980) (lf 1204359) (lf 1204359)) (node (lf 95119098552483) (lf 11274616837) (lf 95119098552483) (lf 95119098552483)) (lf 139100906021037) (lf 123709890977949)) (node (node (lf 270353) (lf 3326223) (lf 270353) (lf 270353)) (node (lf 8560118009301034123428) (lf 11274616849) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1613893) (lf 1153045214564942032)) (node (node (lf 18143619768341) (lf 3522875) (lf 18143619768341) (lf 18143619768341)) (node (lf 1450033) (lf 136351522422836) (lf 1450033) (lf 1450033)) (lf 1053955576194228418) (lf 62129454243941)) (node (node (lf 1302559) (lf 3359079) (lf 1302559) (lf 1302559)) (node (lf 855785096552530086) (lf 16912449648) (lf 855785096552530086) (lf 855785096552530086)) (lf 14295793812) (lf 62129856897071))) (node (node (node (lf 73735) (lf 141304358887615) (lf 73735) (lf 73735)) (node (lf 30239321546787) (lf 15435874309) (lf 30239321546787) (lf 30239321546787)) (lf 8523341879) (lf 9298167940976811278492)) (node (node (lf 10134659219) (lf 3490077) (lf 10134659219) (lf 10134659219)) (node (lf 129204227498147) (lf 15435874321) (lf 129204227498147) (lf 129204227498147)) (lf 56630151012419) (lf 15772459235)) (node (node (lf 720660063086346376) (lf 3342661) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3959873587) (lf 123157785346106) (lf 3959873587) (lf 3959873587)) (lf 1695823) (lf 16712016101)) (node (node (lf 10671579287) (lf 3375473) (lf 10671579287) (lf 10671579287)) (lf 1116994424628740264) (lf 1794139) (lf 140203773485231))) (node (node (node (lf 630789) (lf 3162371) (lf 630789) (lf 630789)) (node (lf 127005875314855) (lf 10200743943) (lf 127005875314855) (lf 127005875314855)) (lf 140200551833775) (lf 123710025195679)) (node (node (lf 83418980732527781374738436) (lf 3309863) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 368677) (lf 116558433779736) (lf 368677) (lf 368677)) (lf 15638077639) (lf 128108474425509)) (node (node (lf 102814874558611) (lf 3342673) (lf 102814874558611) (lf 102814874558611)) (node (lf 1482805) (lf 139652204838996) (lf 1482805) (lf 1482805)) (lf 13893198023) (lf 130857656139978)) (node (node (lf 1008894837821505680) (lf 3449251) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 103916399648939) (lf 104576584816600607743361050) (lf 1007699))) (node (node (node (lf 647185) (lf 3383707) (lf 647185) (lf 647185)) (node (lf 10920940892388331929636) (lf 15301640199) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 1597507) (lf 53332690051105)) (node (node (lf 30238650343447) (lf 3309875) (lf 30238650343447) (lf 30238650343447)) (node (lf 7449468971) (lf 125355600674856) (lf 7449468971) (lf 7449468971)) (lf 50033081278531) (lf 13208364209916567371814)) (node (node (lf 2214830101) (lf 3277149) (lf 2214830101) (lf 2214830101)) (node (lf 846776247694688404) (lf 126459138850916) (lf 846776247694688404) (lf 846776247694688404)) (lf 6107603027) (lf 7584129069)) (node (node (lf 11476983971) (lf 3383707) (lf 11476983971) (lf 11476983971)) (lf 8389107771) (lf 51133398294605) (lf 8523849851))))) (node (node (node (node (node (lf 286725) (lf 8523833435) (lf 286725) (lf 286725)) (node (lf 8338730055520019054755) (lf 3539327) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723570860061) (lf 68725987057749)) (node (node (lf 1433745) (lf 3178765) (lf 1433745) (lf 1433745)) (node (lf 101716168335525) (lf 15704580202) (lf 101716168335525) (lf 101716168335525)) (lf 5033746499) (lf 6510321697)) (node (node (lf 100615582834835) (lf 3506485) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879702699) (lf 138549740404776) (lf 11879702699) (lf 11879702699)) (lf 113813212455107) (lf 131407277777123)) (node (node (lf 6241624093) (lf 3408225) (lf 6241624093) (lf 6241624093)) (node (lf 1396149973036711958) (lf 139653278580836) (lf 1396149973036711958) (lf 1396149973036711958)) (lf 12470404363979179180050) (lf 13429734147099646853164))) (node (node (node (lf 1597603) (lf 140754468700348) (lf 1597603) (lf 1597603)) (node (lf 125906229436579) (lf 12214902838) (lf 125906229436579) (lf 125906229436579)) (lf 1135011022429913260) (lf 139103053766813)) (node (node (lf 1450129) (lf 3293461) (lf 1450129) (lf 1450129)) (node (lf 1400875) (lf 12215001142) (lf 1400875) (lf 1400875)) (lf 14295802051) (lf 1859683)) (node (node (lf 1677893641) (lf 3326271) (lf 1677893641) (lf 1677893641)) (node (lf 7583703081) (lf 119858981978166) (lf 7583703081) (lf 7583703081)) (lf 630859) (lf 66527500754985)) (node (node (lf 2080595991) (lf 3539303) (lf 2080595991) (lf 2080595991)) (lf 101717107974313) (lf 14899789974) (lf 61030076833839))) (node (node (node (lf 1237127) (lf 140754602934462) (lf 1237127) (lf 1237127)) (node (lf 56628003266595) (lf 1089648) (lf 56628003266595) (lf 56628003266595)) (lf 69823216705591) (lf 69825498701915)) (node (node (lf 12013756563) (lf 3277089) (lf 12013756563) (lf 12013756563)) (node (lf 129205167022243) (lf 1187952) (lf 129205167022243) (lf 129205167022243)) (lf 15503777987) (lf 15504007331)) (node (node (lf 1269787) (lf 3162443) (lf 1269787) (lf 1269787)) (node (lf 92484965266054652776169490) (lf 136351925076026) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 5302214727) (lf 1925227)) (node (node (lf 14966841503) (lf 3539313) (lf 14966841503) (lf 14966841503)) (lf 34638710399027) (lf 51133398278219) (lf 1076488969238724782))) (node (node (node (lf 1417361) (lf 3252619) (lf 1417361) (lf 1417361)) (node (lf 6715398561535624495238) (lf 12080701492) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1144019321196232862) (lf 140202833862815)) (node (node (lf 117110136283283) (lf 3522857) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879686309) (lf 128653061865496) (lf 11879686309) (lf 11879686309)) (lf 15637979273) (lf 1044961022799544484)) (node (node (lf 120409073901723) (lf 3391829) (lf 120409073901723) (lf 120409073901723)) (node (lf 1387141674136125460) (lf 14630649946) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 16040845519) (lf 7584178277)) (node (node (lf 6644080675) (lf 3187075) (lf 6644080675) (lf 6644080675)) (lf 105015911211163) (lf 122610245001371) (lf 1666398938913718322)))) (node (node (node (node (lf 286739) (lf 8255135803) (lf 286739) (lf 286739)) (node (lf 29140078370853) (lf 1106053) (lf 29140078370853) (lf 29140078370853)) (lf 8389107757) (lf 68725718556749)) (node (node (lf 1695879) (lf 3293453) (lf 1695879) (lf 1695879)) (node (lf 128105521160359) (lf 16644104312) (lf 128105521160359) (lf 128105521160359)) (lf 13356277955) (lf 141302345490653)) (node (node (lf 12282175639) (lf 3424567) (lf 12282175639) (lf 12282175639)) (node (lf 11745452199) (lf 116560312827956) (lf 11745452199) (lf 11745452199)) (lf 129206375243971) (lf 131407143297191)) (node (node (lf 14832345243) (lf 3539297) (lf 14832345243) (lf 14832345243)) (node (lf 101717107957927) (lf 138553901154406) (lf 101717107957927) (lf 101717107957927)) (lf 46734814781461) (lf 1957999))) (node (node (node (lf 172037) (lf 1720444884832075870) (lf 172037) (lf 172037)) (node (lf 125906229502117) (lf 14228168788) (lf 125906229502117) (lf 125906229502117)) (lf 1564735) (lf 139103322218701)) (node (node (lf 1812111379) (lf 3277079) (lf 1812111379) (lf 1812111379)) (node (lf 10994520702001000833058) (lf 14228267092) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125908377182403) (lf 6778806307)) (node (node (lf 84122774184073) (lf 3440961) (lf 84122774184073) (lf 84122774184073)) (node (lf 97318457376912) (lf 128655075131446) (lf 97318457376912) (lf 97318457376912)) (lf 14027432139) (lf 66528037642281)) (node (node (lf 6375596055) (lf 3195245) (lf 6375596055) (lf 6375596055)) (lf 136901614297257) (lf 14899789974) (lf 69826438291503))) (node (node (node (lf 9739988966106397196292) (lf 141304358969569) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 88859811084653856798556166) (lf 16912523388) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823216672799) (lf 69825364451407)) (node (node (lf 29139004465171) (lf 3178789) (lf 29139004465171) (lf 29139004465171)) (node (lf 3288703019) (lf 16912621692) (lf 3288703019) (lf 3288703019)) (lf 13893165251) (lf 1876069)) (node (node (lf 50031738724379) (lf 3359055) (lf 50031738724379) (lf 50031738724379)) (node (lf 12148170899) (lf 123159530176596) (lf 12148170899) (lf 12148170899)) (lf 7449731143) (lf 7181459499)) (node (node (lf 2214830105) (lf 3473779) (lf 2214830105) (lf 2214830105)) (lf 94905178124558541550665754) (lf 52232909905947) (lf 7584210993))) (node (node (node (lf 1679493) (lf 3326211) (lf 1679493) (lf 1679493)) (node (lf 8486322024707295297670) (lf 12483354682) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 4228259873) (lf 140202699612367)) (node (node (lf 117110136348821) (lf 3260715) (lf 117110136348821) (lf 117110136348821)) (node (lf 1433647) (lf 139648178307096) (lf 1433647) (lf 1433647)) (lf 127556637982856) (lf 61029942616163)) (node (node (lf 981886983952629915) (lf 3178841) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103916265447603) (lf 125359358771296) (lf 103916265447603) (lf 103916265447603)) (lf 62128917192781) (lf 8389484645)) (node (node (lf 3422904355) (lf 3391869) (lf 3422904355) (lf 3422904355)) (lf 855787295844155546) (lf 120960977551514) (lf 25233924200)))) (node (node (node (node (lf 1204357) (lf 8389369917) (lf 1204357) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 1187973) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 103916399665325) (lf 123709890978005)) (node (node (lf 927837191354318982) (lf 3244303) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128104984289417) (lf 17046757502) (lf 128104984289417) (lf 128104984289417)) (lf 15235342531) (lf 141302345490593)) (node (node (lf 12282224791) (lf 3359035) (lf 12282224791) (lf 12282224791)) (node (lf 16040452263) (lf 126455917625396) (lf 16040452263) (lf 16040452263)) (lf 129207314800843) (lf 1071984270166769830)) (node (node (lf 12684861589) (lf 3457381) (lf 12684861589) (lf 12684861589)) (node (lf 101717107859607) (lf 138554169589866) (lf 101717107859607) (lf 101717107859607)) (lf 121510330671253) (lf 62129856929839))) (node (node (node (lf 1220741) (lf 1720444884026638398) (lf 1220741) (lf 1220741)) (node (lf 8412526040113556504708) (lf 15033475168) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 8523341883) (lf 9298167940976811344076)) (node (node (lf 5570224147) (lf 3195163) (lf 5570224147) (lf 5570224147)) (node (lf 102816082665643) (lf 15033573472) (lf 102816082665643) (lf 102816082665643)) (lf 125908377247941) (lf 7181459523)) (node (node (lf 101715631349909) (lf 3391811) (lf 101715631349909) (lf 101715631349909)) (node (lf 3959857203) (lf 139650191573046) (lf 3959857203) (lf 3959857203)) (lf 14832771277) (lf 16712016103)) (node (node (lf 10805829783) (lf 3285391) (lf 10805829783) (lf 10805829783)) (lf 136901614280857) (lf 8120967193) (lf 131407411994831))) (node (node (node (lf 368657) (lf 141304291885280) (lf 368657) (lf 368657)) (node (lf 127004935774371) (lf 1187847) (lf 127004935774371) (lf 127004935774371)) (lf 140200551866551) (lf 15101321435)) (node (node (lf 46732801155093) (lf 3162407) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288703013) (lf 98966247473176) (lf 3288703013) (lf 3288703013)) (lf 14027382981) (lf 6778560549)) (node (node (lf 10404368998033204142098) (lf 3211601) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12550824099) (lf 14227996756) (lf 12550824099) (lf 12550824099)) (lf 14027448519) (lf 131407411962027)) (node (node (lf 123705863954585) (lf 3375481) (lf 123705863954585) (lf 123705863954585)) (lf 105016045559987) (lf 104575551798932480008470554) (lf 62129454063665))) (node (node (node (lf 918828892453732484) (lf 3482023) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 57727649128487) (lf 14630838362) (lf 57727649128487) (lf 57727649128487)) (lf 1441185969645944864) (lf 9371954918371161129118)) (node (node (lf 7822230220957885309060) (lf 3244337) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7449485359) (lf 116559507521576) (lf 7449485359) (lf 7449485359)) (lf 50033081294923) (lf 61029808365607)) (node (node (lf 1946378261) (lf 3440987) (lf 1946378261) (lf 1946378261)) (node (lf 846777897163571364) (lf 136354475212896) (lf 846777897163571364) (lf 846777897163571364)) (lf 15101206735) (lf 8389484589)) (node (node (lf 11476967587) (lf 3506557) (lf 11476967587) (lf 11476967587)) (lf 4094124085) (lf 53332555817037) (lf 17181909176)))) (node (node (node (node (lf 1335431) (lf 17181941948) (lf 1335431) (lf 1335431)) (node (lf 99517145063587) (lf 11275378728) (lf 99517145063587) (lf 99517145063587)) (lf 139100906021021) (lf 121510733455565)) (node (node (lf 401425) (lf 3178773) (lf 401425) (lf 401425)) (node (lf 8560081976655523119240) (lf 11275477032) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55531042021443) (lf 1013431976714698912)) (node (node (lf 13745439023113) (lf 3277117) (lf 13745439023113) (lf 13745439023113)) (node (lf 3288719401) (lf 138550545711156) (lf 3288719401) (lf 3288719401)) (lf 1053962173398221003) (lf 66527500755045)) (node (node (lf 2214846491) (lf 3408231) (lf 2214846491) (lf 2214846491)) (node (lf 855785096552530070) (lf 17046683760) (lf 855785096552530070) (lf 855785096552530070)) (lf 120960574849172) (lf 69826572574799))) (node (node (node (lf 188423) (lf 141304358756543) (lf 188423) (lf 188423)) (node (lf 56627600613411) (lf 15436128358) (lf 56627600613411) (lf 56627600613411)) (lf 8523341871) (lf 9298154428528259072156)) (node (node (lf 10403094675) (lf 3490079) (lf 10403094675) (lf 10403094675)) (node (lf 129205167038635) (lf 15436226662) (lf 129205167038635) (lf 129205167038635)) (lf 1468216364241534982) (lf 15369789635)) (node (node (lf 828750302635278484) (lf 3162439) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 3691405347) (lf 125356808634426) (lf 3691405347) (lf 3691405347)) (lf 5436465227) (lf 136904835899561)) (node (node (lf 12819095707) (lf 3408241) (lf 12819095707) (lf 12819095707)) (lf 1116994424628740248) (lf 52233044189267) (lf 140203773452495))) (node (node (node (lf 368669) (lf 3187075) (lf 368669) (lf 368669)) (node (lf 100617059360931) (lf 10201653272) (lf 100617059360931) (lf 100617059360931)) (lf 140200551833759) (lf 15101321423)) (node (node (lf 99516071190675) (lf 3375401) (lf 99516071190675) (lf 99516071190675)) (node (lf 499757) (lf 119856968712216) (lf 499757) (lf 499757)) (lf 14027382921) (lf 125909316706469)) (node (node (lf 120407060603027) (lf 3162451) (lf 120407060603027) (lf 120407060603027)) (node (lf 33538661834789) (lf 123159932829786) (lf 33538661834789) (lf 33538661834789)) (lf 14966972619) (lf 130857656139946)) (node (node (lf 1008894837821472912) (lf 3473785) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 103916399648923) (lf 104576584825607806998102042) (lf 1007667))) (node (node (node (lf 385055) (lf 3178761) (lf 385055) (lf 385055)) (node (lf 89464347790445215167578120) (lf 15301927012) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 4765294659) (lf 6510338129)) (node (node (lf 30238650327059) (lf 3375413) (lf 30238650327059) (lf 30238650327059)) (node (lf 4228243495) (lf 126455112319016) (lf 4228243495) (lf 4228243495)) (lf 58829979639883) (lf 108202919607636519910162470)) (node (node (lf 4093911069) (lf 3277151) (lf 4093911069) (lf 4093911069)) (node (lf 846777897163456660) (lf 128658162139236) (lf 846777897163456660) (lf 846777897163456660)) (lf 5704933443) (lf 8389533773)) (node (node (lf 12013854883) (lf 3408255) (lf 12013854883) (lf 12013854883)) (lf 33539064504365) (lf 68725718605909) (lf 8389615723))))) (node (node (node (node (node (lf 548869) (lf 8523833403) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 57349) (lf 1351717) (lf 1351717)) (lf 4094074925) (lf 53332555767837)) (node (node (lf 1695889) (lf 3195149) (lf 1695889) (lf 1695889)) (node (lf 128104447402149) (lf 917511) (lf 128104447402149) (lf 128104447402149)) (lf 5570617411) (lf 53332555735073)) (node (node (lf 10268893331) (lf 3522869) (lf 10268893331) (lf 10268893331)) (node (lf 11879702695) (lf 139649252048936) (lf 11879702695) (lf 11879702695)) (lf 120410416455883) (lf 128108608643271)) (node (node (lf 85837127663781805736280084) (lf 3440993) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1396146124410372118) (lf 128658296356966) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 1744981) (lf 13429788193594112835628))) (node (node (node (lf 873787397950718084) (lf 2089087) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413531813) (lf 12482723845) (lf 99517413531813) (lf 99517413531813)) (lf 1135011022429913244) (lf 123709890928845)) (node (node (lf 1712273) (lf 3162391) (lf 1712273) (lf 1712273)) (node (lf 58827831877675) (lf 12482723857) (lf 58827831877675) (lf 58827831877675)) (lf 15369543875) (lf 6913040483)) (node (node (lf 2214797321) (lf 3350935) (lf 2214797321) (lf 2214797321)) (node (lf 91882494582086001678942224) (lf 123157516910646) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 663629) (lf 66528037642341)) (node (node (lf 4228112411) (lf 3391851) (lf 4228112411) (lf 4228112411)) (lf 101717107974297) (lf 1818774) (lf 69826438324303))) (node (node (node (lf 1368199) (lf 140203706269886) (lf 1368199) (lf 1368199)) (node (lf 56628540137507) (lf 16643981317) (lf 56628540137507) (lf 56628540137507)) (lf 69823216705583) (lf 53332690034719)) (node (node (lf 801725406134829203) (lf 3293473) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 837765199746654370) (lf 16643981329) (lf 837765199746654370) (lf 837765199746654370)) (lf 1695943) (lf 15772442819)) (node (node (lf 32437673631771) (lf 3195211) (lf 32437673631771) (lf 32437673631771)) (node (lf 12282405043) (lf 138550948364346) (lf 12282405043) (lf 12282405043)) (lf 6375989323) (lf 7449960523)) (node (node (lf 1318945) (lf 3359091) (lf 1318945) (lf 1318945)) (lf 33539064487963) (lf 51133398278171) (lf 1144045712696787118))) (node (node (node (lf 1679505) (lf 3260675) (lf 1679505) (lf 1679505)) (node (lf 8486285992611741450374) (lf 12214255623) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1144019320927797406) (lf 14967070927)) (node (node (lf 99516339658901) (lf 3162411) (lf 99516339658901) (lf 99516339658901)) (node (lf 12685025453) (lf 10201464856) (lf 12685025453) (lf 12685025453)) (lf 127557309087940) (lf 125909249589412)) (node (node (lf 120409073868947) (lf 3424597) (lf 120409073868947) (lf 120409073868947)) (node (lf 1387137825643986964) (lf 136354072559706) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 8781650092566125297862) (lf 8389533803)) (node (node (lf 2886000675) (lf 3195259) (lf 2886000675) (lf 2886000675)) (lf 102816351084699) (lf 122060556427466) (lf 1859763)))) (node (node (node (node (lf 548883) (lf 114248139091603012690067514) (lf 548883) (lf 548883)) (node (lf 55528357437477) (lf 139269) (lf 55528357437477) (lf 55528357437477)) (lf 8389107741) (lf 68725718556701)) (node (node (lf 1433759) (lf 3326221) (lf 1433759) (lf 1433759)) (node (lf 101716168319113) (lf 16912449543) (lf 101716168319113) (lf 101716168319113)) (lf 13624713411) (lf 123710025212065)) (node (node (lf 100615985488019) (lf 3473719) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819226795) (lf 119858847760436) (lf 12819226795) (lf 12819226795)) (lf 129207314784459) (lf 1071984270166999238)) (node (node (lf 10805813397) (lf 3375461) (lf 10805813397) (lf 10805813397)) (node (lf 101717107957911) (lf 139653412798566) (lf 101717107957911) (lf 101717107957911)) (lf 6241820693) (lf 62129856929895))) (node (node (node (lf 303109) (lf 1720444884832075838) (lf 303109) (lf 303109)) (node (lf 6641602578041397330052) (lf 14630469637) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4228341815) (lf 139103322218653)) (node (node (lf 3422724115) (lf 3424537) (lf 3422724115) (lf 3422724115)) (node (lf 10994736874783114616866) (lf 14630469649) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 14295867589) (lf 7181492323)) (node (node (lf 101715094462613) (lf 3473729) (lf 101715094462613) (lf 101715094462613)) (node (lf 97318323159184) (lf 12214730806) (lf 97318323159184) (lf 97318323159184)) (lf 13758980293) (lf 136904835916005)) (node (node (lf 6375858207) (lf 3244397) (lf 6375858207) (lf 6375858207)) (lf 136901614297241) (lf 8120967253) (lf 110620845065368920025317422))) (node (node (node (lf 11342651529) (lf 141304224751841) (lf 11342651529) (lf 11342651529)) (node (lf 88859811120685952352403462) (lf 17046683653) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 96114251522628260181950494) (lf 69825364451359)) (node (node (lf 46731190509587) (lf 3195173) (lf 46731190509587) (lf 46731190509587)) (node (lf 3020251173) (lf 17046683665) (lf 3020251173) (lf 3020251173)) (lf 127007486173379) (lf 6778806309)) (node (node (lf 50031738740763) (lf 3457359) (lf 50031738740763) (lf 50031738740763)) (node (lf 12550856883) (lf 125358553464916) (lf 12550856883) (lf 12550856883)) (lf 7449862223) (lf 61030076801067)) (node (node (lf 6509830173) (lf 3506547) (lf 6509830173) (lf 6509830173)) (lf 94905178124558541550600218) (lf 52232909840411) (lf 62129856716849))) (node (node (node (lf 1417373) (lf 3350935) (lf 1417373) (lf 1417373)) (node (lf 1384489) (lf 14227767303) (lf 1384489) (lf 1384489)) (lf 4094042145) (lf 140202699612319)) (node (node (lf 6641530511650192507012) (lf 3309867) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3288719403) (lf 98967321215016) (lf 3288719403) (lf 3288719403)) (lf 127557309087880) (lf 57731273482279)) (node (node (lf 981886983818403986) (lf 3211609) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 99517816152213) (lf 126458870415456) (lf 99517816152213) (lf 99517816152213)) (lf 12396644407632502292496) (lf 7181475917)) (node (node (lf 6644129827) (lf 3416479) (lf 6644129827) (lf 6644129827)) (lf 846779546229620890) (lf 122060489179290) (lf 141303956185273)))) (node (node (node (node (lf 1335429) (lf 1711436586065559612) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 10200743941) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 103916399665309) (lf 123709890977997)) (node (node (lf 1187857) (lf 3260687) (lf 1187857) (lf 1187857)) (node (lf 128105521160329) (lf 10200743953) (lf 128105521160329) (lf 128105521160329)) (lf 15235375299) (lf 141302345474257)) (node (node (lf 6715326495144419672198) (lf 3391803) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16040583343) (lf 128654940913716) (lf 16040583343) (lf 16040583343)) (lf 129207314768067) (lf 1071983720075411622)) (node (node (lf 14832345237) (lf 3506533) (lf 14832345237) (lf 14832345237)) (node (lf 105015642841239) (lf 139653681234026) (lf 105015642841239) (lf 105015642841239)) (lf 14765695172) (lf 69826572574823))) (node (node (node (lf 1351813) (lf 14093884496544365527102) (lf 1351813) (lf 1351813)) (node (lf 8412526040113757855876) (lf 15301640197) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 4228309039) (lf 8265136760400524181660)) (node (node (lf 3422773267) (lf 3244315) (lf 3422773267) (lf 3422773267)) (node (lf 129204361732267) (lf 15301640209) (lf 129204361732267) (lf 129204361732267)) (lf 8412670172895966150788) (lf 7181459491)) (node (node (lf 101715094446217) (lf 3178821) (lf 101715094446217) (lf 101715094446217)) (node (lf 3557187619) (lf 116560715481146) (lf 3557187619) (lf 3557187619)) (lf 14832738501) (lf 136904835915945)) (node (node (lf 12819112095) (lf 3309935) (lf 12819112095) (lf 12819112095)) (lf 136901614182553) (lf 189124053729304) (lf 131407411994799))) (node (node (node (lf 630801) (lf 141304291852512) (lf 630801) (lf 630801)) (node (lf 100617059377319) (lf 1105937) (lf 100617059377319) (lf 100617059377319)) (lf 140200551866543) (lf 123710025195727)) (node (node (lf 46732801187861) (lf 3211559) (lf 46732801187861) (lf 46732801187861)) (node (lf 401453) (lf 100065759117336) (lf 401453) (lf 401453)) (lf 15637995717) (lf 13134550210374361710628)) (node (node (lf 102815008792731) (lf 3244369) (lf 102815008792731) (lf 102815008792731)) (node (lf 12550824083) (lf 136353669906516) (lf 12550824083) (lf 12550824083)) (lf 14966989007) (lf 131407411765419)) (node (node (lf 123705863938201) (lf 3408249) (lf 123705863938201) (lf 123705863938201)) (lf 105016045559979) (lf 104576584825608357357961242) (lf 13577312605488242360368))) (node (node (node (lf 253969) (lf 3514795) (lf 253969) (lf 253969)) (node (lf 57727649128485) (lf 15033171975) (lf 57727649128485) (lf 57727649128485)) (lf 175926021586976) (lf 1843297)) (node (node (lf 1237015) (lf 3260721) (lf 1237015) (lf 1237015)) (node (lf 3154468903) (lf 119858042454056) (lf 3154468903) (lf 3154468903)) (lf 50032947060803) (lf 56631493189671)) (node (node (lf 4093878299) (lf 3490139) (lf 4093878299) (lf 4093878299)) (node (lf 846777897163571348) (lf 138553498501216) (lf 846777897163571348) (lf 846777897163571348)) (lf 15101206733) (lf 8389533797)) (node (node (lf 12013838499) (lf 3539325) (lf 12013838499) (lf 12013838499)) (lf 4094124077) (lf 68725987057755) (lf 16712007864)))) (node (node (node (node (lf 1597575) (lf 140754468700348) (lf 1597575) (lf 1597575)) (node (lf 125905424130211) (lf 12080021509) (lf 125905424130211) (lf 125905424130211)) (lf 139100905971885) (lf 139103053766869)) (node (node (lf 663569) (lf 3195157) (lf 663569) (lf 663569)) (node (lf 8560118005452542083208) (lf 12080021521) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55531042086981) (lf 1153045214564941984)) (node (node (lf 1677910037) (lf 3309885) (lf 1677910037) (lf 1677910037)) (node (lf 7583703087) (lf 139650057355316) (lf 7583703087) (lf 7583703087)) (lf 1053962173398212802) (lf 57731273498665)) (node (node (lf 2214846487) (lf 3424615) (lf 2214846487) (lf 2214846487)) (node (lf 828762948696850582) (lf 138555109113976) (lf 828762948696850582) (lf 828762948696850582)) (lf 120960574849172) (lf 69826572574767))) (node (node (node (lf 319495) (lf 140203773386943) (lf 319495) (lf 319495)) (node (lf 30239724216359) (lf 15704342533) (lf 30239724216359) (lf 30239724216359)) (lf 8523341855) (lf 9298167940976408625308)) (node (node (lf 12013707411) (lf 3522847) (lf 12013707411) (lf 12013707411)) (node (lf 102816082649251) (lf 15704342545) (lf 102816082649251) (lf 102816082649251)) (lf 1468229558850871302) (lf 15369789603)) (node (node (lf 828746454143238280) (lf 3211591) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3691405331) (lf 126456320278586) (lf 3691405331) (lf 3691405331)) (lf 5436465223) (lf 15638241449)) (node (node (lf 14966579355) (lf 3441009) (lf 14966579355) (lf 14966579355)) (lf 1116994424628641944) (lf 52233044189259) (lf 140203773452463))) (node (node (node (lf 630813) (lf 3195139) (lf 630813) (lf 630813)) (node (lf 127005338427555) (lf 11274616839) (lf 127005338427555) (lf 127005338427555)) (lf 860289795624386718) (lf 17114603743)) (node (node (lf 117108257235091) (lf 3408169) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879686315) (lf 123155503644696) (lf 11879686315) (lf 11879686315)) (lf 15637995657) (lf 128108474179749)) (node (node (lf 120409073885339) (lf 3227987) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538661834773) (lf 125358956118106) (lf 33538661834773) (lf 33538661834773)) (lf 16040714443) (lf 130857655943338)) (node (node (lf 1335331) (lf 3506553) (lf 1335331) (lf 1335331)) (lf 103916399583387) (lf 122610379350219) (lf 811091))) (node (node (node (lf 647215) (lf 3211529) (lf 647215) (lf 647215)) (node (lf 10920940888539839889416) (lf 15435874311) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 5033730115) (lf 6510338081)) (node (node (lf 10256524826167014998022) (lf 3391797) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 7449468967) (lf 128654135607336) (lf 7449468967) (lf 7449468967)) (lf 58829979607107) (lf 13208337187768711561254)) (node (node (lf 6241394717) (lf 3318163) (lf 6241394717) (lf 6241394717)) (node (lf 1499191) (lf 15301738596) (lf 1499191) (lf 1499191)) (lf 5704933395) (lf 8389533741)) (node (node (lf 15235080355) (lf 3441023) (lf 15235080355) (lf 15235080355)) (lf 33539064504349) (lf 51133398294557) (lf 8389615707))))) (node (node (node (node (node (lf 286727) (lf 8255266907) (lf 286727) (lf 286727)) (node (lf 29139809902627) (lf 1105925) (lf 29139809902627) (lf 29139809902627)) (lf 4094074909) (lf 68725987057741)) (node (node (lf 1302663) (lf 3244301) (lf 1302663) (lf 1302663)) (node (lf 101716705222823) (lf 1106032) (lf 101716705222823) (lf 101716705222823)) (lf 6644392003) (lf 6510223393)) (node (node (lf 100615985504407) (lf 3359031) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819243183) (lf 100067638165556) (lf 12819243183) (lf 12819243183)) (lf 129206509478091) (lf 131407277777095)) (node (node (lf 10537361557) (lf 3490145) (lf 10537361557) (lf 10537361557)) (node (lf 1396149973036613654) (lf 15435956326) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 5704933397) (lf 13429788190295175299116))) (node (node (node (lf 1089541) (lf 69827243663455) (lf 1089541) (lf 1089541)) (node (lf 125905692598437) (lf 12483338298) (lf 125905692598437) (lf 125905692598437)) (lf 1135011022429847708) (lf 139103322218709)) (node (node (lf 1204243) (lf 3211543) (lf 1204243) (lf 1204243)) (node (lf 58827831894059) (lf 12483436602) (lf 58827831894059) (lf 58827831894059)) (lf 117111747289283) (lf 7181475939)) (node (node (lf 10330320810210796666888) (lf 3375425) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 97318524526761) (lf 125356540198966) (lf 97318524526761) (lf 97318524526761)) (lf 630853) (lf 62129454227497)) (node (node (lf 6375596059) (lf 3441003) (lf 6375596059) (lf 6375596059)) (lf 136901614297269) (lf 1622166) (lf 69826438324271))) (node (node (node (lf 1630343) (lf 141304359002361) (lf 1630343) (lf 1630343)) (node (lf 56628540203047) (lf 16644087928) (lf 56628540203047) (lf 56628540203047)) (lf 69823216705567) (lf 69825498701903)) (node (node (lf 1220629) (lf 3391779) (lf 1220629) (lf 1220629)) (node (lf 1053937981860438178) (lf 16644186232) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 15503843527) (lf 15772442787)) (node (node (lf 50029859676187) (lf 3244363) (lf 50029859676187) (lf 50029859676187)) (node (lf 12550840499) (lf 139650460008506) (lf 12550840499) (lf 12550840499)) (lf 7449731147) (lf 7449960491)) (node (node (lf 2214846489) (lf 3391859) (lf 2214846489) (lf 2214846489)) (lf 94902964506261946789871642) (lf 67626206978123) (lf 1144045712428351662))) (node (node (node (lf 1286277) (lf 3293443) (lf 1286277) (lf 1286277)) (node (lf 8486322021408760414342) (lf 12214919222) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 4228358193) (lf 17114587355)) (node (node (lf 117108525703317) (lf 3195179) (lf 117108525703317) (lf 117108525703317)) (node (lf 12684992677) (lf 136349643374616) (lf 12684992677) (lf 12684992677)) (lf 114362498449544) (lf 127558718357668)) (node (node (lf 837756402579759250) (lf 3473749) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363464594523139899412) (lf 138553095848026) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1712209) (lf 7584178253)) (node (node (lf 3422871587) (lf 3219847) (lf 3422871587) (lf 3422871587)) (lf 855787295844221098) (lf 122060556427418) (lf 1851570)))) (node (node (node (node (lf 548899) (lf 2072701) (lf 548899) (lf 548899)) (node (lf 55528894308389) (lf 1187845) (lf 55528894308389) (lf 55528894308389)) (lf 68723570810909) (lf 105180088500219139439820828)) (node (node (lf 1695903) (lf 3162383) (lf 1695903) (lf 1695903)) (node (lf 128105521160357) (lf 16912539772) (lf 128105521160357) (lf 128105521160357)) (lf 15235326147) (lf 141302345490641)) (node (node (lf 10671546515) (lf 3506487) (lf 10671546515) (lf 10671546515)) (node (lf 16040452267) (lf 123157382692916) (lf 16040452267) (lf 16040452267)) (lf 120410416439491) (lf 1071984270166999206)) (node (node (lf 12684894365) (lf 3391845) (lf 12684894365) (lf 12684894365)) (node (lf 105015777091751) (lf 15704391786) (lf 105015777091751) (lf 105015777091751)) (lf 5704818709) (lf 69826572574827))) (node (node (node (lf 565253) (lf 1720444884831944766) (lf 565253) (lf 565253)) (node (lf 8412490009117514285188) (lf 14630821978) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 4228341807) (lf 139103053717709)) (node (node (lf 5570207763) (lf 3490073) (lf 5570207763) (lf 5570207763)) (node (lf 10994736881380318609451) (lf 14630920282) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 15369609413) (lf 6913024067)) (node (node (lf 101715631349911) (lf 3522881) (lf 101715631349911) (lf 101715631349911)) (node (lf 1466419) (lf 136351656640566) (lf 1466419) (lf 1466419)) (lf 14832738507) (lf 15638257893)) (node (node (lf 86441664369572614550798358) (lf 3309933) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 101716973658265) (lf 6510256153) (lf 110621361578709332567638062))) (node (node (node (lf 6198790635083801870468) (lf 141304291885304) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 96218610196643) (lf 17046741118) (lf 96218610196643) (lf 96218610196643)) (lf 105015911309487) (lf 12913153249393756454942)) (node (node (lf 46732801122323) (lf 3227941) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094009387) (lf 17046839422) (lf 4094009387) (lf 4094009387)) (lf 15503777987) (lf 55531981545509)) (node (node (lf 50031738707987) (lf 3490127) (lf 50031738707987) (lf 50031738707987)) (node (lf 12282388643) (lf 126458065109076) (lf 12282388643) (lf 12282388643)) (lf 100949364644900102929465414) (lf 109412288176132714901618730)) (node (node (lf 6509830169) (lf 3539315) (lf 6509830169) (lf 6509830169)) (lf 94905178115550791936065562) (lf 67626341195803) (lf 7584161841))) (node (node (node (lf 1679517) (lf 3416479) (lf 1679517) (lf 1679517)) (node (lf 26940786663461) (lf 14228185172) (lf 26940786663461) (lf 26940786663461)) (lf 175926021685296) (lf 17114587343)) (node (node (lf 7822122132367603810436) (lf 3440943) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3288719399) (lf 100066832859176) (lf 3288719399) (lf 3288719399)) (lf 127557309071496) (lf 61029942616103)) (node (node (lf 1286173) (lf 3359067) (lf 1286173) (lf 1286173)) (node (lf 103916265447573) (lf 128657893703776) (lf 103916265447573) (lf 103916265447573)) (lf 12396716473473078755344) (lf 7181475885)) (node (node (lf 87650737709102135901454371) (lf 3441021) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 855786745484361882) (lf 1810525) (lf 17181909224)))) (node (node (node (node (lf 1597573) (lf 141304224522429) (lf 1597573) (lf 1597573)) (node (lf 88255274414894044026257412) (lf 10201636888) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 139100906021045) (lf 139103322218715)) (node (node (lf 139273) (lf 3293455) (lf 139273) (lf 139273)) (node (lf 6789194545579406164104) (lf 10201735192) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1017924579749298371) (lf 141302345474209)) (node (node (lf 1253401) (lf 3440955) (lf 1253401) (lf 1253401)) (node (lf 8781505959783715651750) (lf 12080513076) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 981897982156300482) (lf 1908841)) (node (node (lf 14832607389) (lf 3539301) (lf 14832607389) (lf 14832607389)) (node (lf 105015642742935) (lf 16643981424) (lf 105015642742935) (lf 105015642742935)) (lf 14765695124) (lf 62129856897103))) (node (node (node (lf 1613957) (lf 141304358887647) (lf 1613957) (lf 1613957)) (node (lf 1368103) (lf 15301910628) (lf 1368103) (lf 1368103)) (lf 4228309023) (lf 9298167940976811344028)) (node (node (lf 5570256915) (lf 3277083) (lf 5570256915) (lf 5570256915)) (node (lf 102815948431523) (lf 15302008932) (lf 102815948431523) (lf 102815948431523)) (lf 1630279) (lf 15504023779)) (node (node (lf 6789122479188201341064) (lf 3227973) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3557187603) (lf 119859250413626) (lf 3557187603) (lf 3557187603)) (lf 990906280989769924) (lf 15638257833)) (node (node (lf 14966595743) (lf 3342703) (lf 14966595743) (lf 14966595743)) (lf 833265998702641304) (lf 189124053827608) (lf 140203773485263))) (node (node (node (lf 368645) (lf 141304157634784) (lf 368645) (lf 368645)) (node (lf 127005338443943) (lf 1187975) (lf 127005338443943) (lf 127005338443943)) (lf 140200551866527) (lf 140202833862875)) (node (node (lf 83417800140907063963435012) (lf 3227943) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4094009381) (lf 102264782405656) (lf 4094009381) (lf 4094009381)) (lf 13356277897) (lf 128108474425541)) (node (node (lf 120407194837147) (lf 3293521) (lf 120407194837147) (lf 120407194837147)) (node (lf 6863008549520194945170) (lf 138552693194836) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 16040730831) (lf 129207851638955)) (node (node (lf 725166411895472272) (lf 3424633) (lf 725166411895472272) (lf 725166411895472272)) (lf 105016045559963) (lf 104576584825608357357895706) (lf 1007715))) (node (node (node (lf 385041) (lf 3547567) (lf 385041) (lf 385041)) (node (lf 10920688686960707141640) (lf 15033491552) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 175925887369248) (lf 6510338141)) (node (node (lf 30238247673875) (lf 3309873) (lf 30238247673875) (lf 30238247673875)) (node (lf 4228243499) (lf 123156577386536) (lf 4228243499) (lf 4228243499)) (lf 58829979623499) (lf 13208364209916567371846)) (node (node (lf 6241361947) (lf 3178845) (lf 6241361947) (lf 6241361947)) (node (lf 828761849185206420) (lf 139653010145376) (lf 828761849185206420) (lf 828761849185206420)) (lf 1008921229322190992) (lf 7584129101)) (node (node (lf 15235063971) (lf 3359103) (lf 15235063971) (lf 15235063971)) (lf 4094124061) (lf 53332555816989) (lf 140754200363192)))) (node (node (node (node (lf 1335443) (lf 140754468700348) (lf 1335443) (lf 1335443)) (node (lf 99517413499043) (lf 12080685108) (lf 99517413499043) (lf 99517413499043)) (lf 139100905971869) (lf 121510733455517)) (node (node (lf 1187977) (lf 3227925) (lf 1187977) (lf 1187977)) (node (lf 8560118009301034123400) (lf 12080783412) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 11953868503918561476612) (lf 1153045214564843680)) (node (node (lf 2214797335) (lf 3162431) (lf 2214797335) (lf 2214797335)) (node (lf 3288703017) (lf 102266795671606) (lf 3288703017) (lf 3288703017)) (lf 1679437) (lf 66528037642343)) (node (node (lf 4228128799) (lf 3457383) (lf 4228128799) (lf 4228128799)) (node (lf 855785096552431766) (lf 139654620758136) (lf 855785096552431766) (lf 855785096552431766)) (lf 14966907031) (lf 69826438324327))) (node (node (node (lf 581639) (lf 140754603065566) (lf 581639) (lf 581639)) (node (lf 56628003282983) (lf 15704563818) (lf 56628003282983) (lf 56628003282983)) (lf 34638576148527) (lf 1826911)) (node (node (lf 10403111059) (lf 3178785) (lf 10403111059) (lf 10403111059)) (node (lf 129204361715875) (lf 15704662122) (lf 129204361715875) (lf 129204361715875)) (lf 13893165251) (lf 15772475619)) (node (node (lf 828750302635278472) (lf 3227975) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3959840803) (lf 128655343566906) (lf 3959840803) (lf 3959840803)) (lf 6376005711) (lf 16712016041)) (node (node (lf 12819095703) (lf 3457393) (lf 12819095703) (lf 12819095703)) (lf 1116994424494424216) (lf 67626341212251) (lf 1144045712696983758))) (node (node (node (lf 9887797121271134814212) (lf 3219847) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127005875298467) (lf 11275395112) (lf 127005875298467) (lf 127005875298467)) (lf 1144019321196298414) (lf 15101321375)) (node (node (lf 99516339626131) (lf 3424553) (lf 99516339626131) (lf 99516339626131)) (node (lf 11611234469) (lf 125354526933016) (lf 11611234469) (lf 11611234469)) (lf 15638077637) (lf 127558718603460)) (node (node (lf 102815008776339) (lf 3342675) (lf 102815008776339) (lf 102815008776339)) (node (lf 29140480991253) (lf 126458467762266) (lf 29140480991253) (lf 29140480991253)) (lf 14966972615) (lf 129207784521898)) (node (node (lf 2617548835) (lf 3539321) (lf 2617548835) (lf 2617548835)) (lf 105015911276715) (lf 122610379350171) (lf 811059))) (node (node (node (lf 9961593105864873607174) (lf 3227913) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10920940892388331929608) (lf 15436144742) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 5570601027) (lf 53332689952801)) (node (node (lf 10256632915856606773254) (lf 3424565) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 7449600047) (lf 11275206696) (lf 7449600047) (lf 7449600047)) (lf 12175256455500821782594) (lf 13208364209916567142438)) (node (node (lf 4093878293) (lf 3342687) (lf 4093878293) (lf 4093878293)) (node (lf 34638307581975) (lf 136354743648356) (lf 34638307581975) (lf 34638307581975)) (lf 6107586627) (lf 8389435469)) (node (node (lf 12013887651) (lf 3473791) (lf 12013887651) (lf 12013887651)) (lf 68723570860085) (lf 68725718605901) (lf 8389615675))))))
set_option maxRecDepth 524288 in
private def p2471399 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dc43f386bb18531d8c5b54bfd87c617b25d6c88516de1fec5ba880716b618845598a330c4601cc20c880116ee1f6c53b85dd0bc20fb41f482b30856115c2298093164a15742ac883f0fce211c5b98b71175a1fac4e98879120e0e0c5e4c0f50b5522165fe8b77110a2f243aa875705820b0c5598a771466308404985590a22156c2d58025184f03043f34c2188ae19c44224bfd98422dd45e4888505820b0c15d8ab314ee28cc4018bfd16b61454289850d004a024c039816506aa188c6114c039106300a610cbc9110a0b0416182bb156629dc51987f90ffa2ddc5ad85150a261434012809300e630840b2835508ae30960cb83e898470fa40e185e698432f2444282c105862acc53b8a330ff21ff45bb8b5b0a2a30640128c1f82ca179a609c8731325301e120838098071de402f4bc9910a0b0415d8ab314ee28cc5e48c0316ee1fe44018b7516b6058c0b2815d01262fbc03987590c42158c2f24c03910a2f241f28c030ea61f9a601c885156628cc1f182c114ee1d645f7884502be304a5e4cc1f14ee2acc4428c07180617b45ad880316ee1ff45ba882105761f6c3eb8a330eb2206c3f286b90d7e2fbc423884516d62db45b88b730856114c5928bc313a621e4483838301ea03140ca80730c5e2f2260fcc07180617b45ad880316ee1ff45ba87d70f161ec45b88b6d1036211c5b9871f178630764e988791332306e37b8c15896e1682601cc07110a0b0415d8c0316b6200c3fe8b7716ea30543ac8837103530563f2881b10760fa2601cab314ee28cc2f58c1916ee1fe45ba8c030c4601ca603c88505822acc53b83dd180e2ddc60a8b750ffa2d6c2f68c198cda19ac0494c15980e2ddc44283d507ba0f641608417161e2dc460b8b6d182a211c3f387531081305e35f87e6982b2dcc1f887db0e3e1fac4ea886f11fa0d8c0638ab314ee28cc3f3875317de211406281c1182719bc0494c0f8e7e1fba603c88507ba0aec5598a330ff2200c5ba8b5b0836304a601c6210bd522165598a33110a301c3f283ed181e300c5bb87f910062dd45ad841b0832304e2f58c118c4201ca601cc0f110a301c3f283ef156629dc22b8c02981f221460387e507da0fbc5598a7714662ff45bb845708aa024c2838513181d301e53b8ab3180e2ddc6088c010eb530466038b77110a29dc519845707d60fbc1a98355004a1d7c5598a330a2a142c607cb5b0ffa2dd420d841900e5301e4428a771466200c5ad875f0a2a2ff41f68c0586a60d540124bfd8ff22dd420d8c04910b2acc53b8a33180e0624442816302ca2fbc3ad8c0116ee30145fe4885910a301e5598a77180e059405f835502be2d6c1f3880316ee11540498bfd0ab2156c2d54c0b89321662603ca7714662fbc6058bf1004a0d4c6034c0b981605a40c58b5b0ffa30364108b7498172d6c4018b77146629dc22b81bd03720f9c5fe8353004a12442d54c09818e1662603c3e70eb606ec5598a77062a024c2ae8bfc910b2d6c3fe8b7510062ddc5fe8ab314ee28cc1f883d703120f6c20c841700e62c3c285852f0a0e22140af81bd004a1b1c3ad878b0f622dc45b68c0716e6211c4214c078fb61f5c38f87eb13a6275443c886f133223f437c8361046e0814101488596b61ff45ba880316ee1f6c5598a7701261ee43ad86b90d7e20645b5884716e22e945b98bb513a627544eb887910de21c4483899911fa24ac1b08363041e08444428af6980b2acc51987f910062dd45ad84190a1a01ca5fecab314ee28cc3af875d0d8a1b1c012816502be2d6c4018c0116ed22165598b5b100e2dbc4018b7714ee05a405f8bfd110a300e3ae8c018f721edc0494885818e147c5598a77156228c429785070a5a024c3dc83170632166c1d0846f08ee2d2c592843702f2034c02f81d1110a279c4604bfd818e147c3ed87d7156629dc5588a75146208dc5fe852f0a0e14b404982eb04ae09545b68b250df20e042cd8797086e2d2c03f80d517ff224442fc05f10be22125fec7d70ebe1d7435f878b0df22db25fcc3dd02c6059453b8a3317f200945f88bf697f32acc53b8bf904062ff45b7875b0ebe1574189809297fb08dc1f887250fb61f5c3fd8b75082e2c3c5da89d313aa21e4437899911fa0d841078af704a62db45fdc78d0df12fe63638bf78ec62dba5fac85b019e2fce42c801097e31b1428a875e97df1b14363802497db004402f885913c6220a5f5c38117d3274c5f3c9f9120d2f9603f856d17c7223c4f1895097c310644104bdf8a262f7633585e497b71f945de4bd9888620b25ebc4c90b4112fe25f8bd58a1e125a5e9c245048e2f46008807f10ba279c4484bcf912201fa5e6c77516e12f2e43889ee97932dcc5a58ab314ee16c456e81050b4e169426286670ce220ec5ad80930af20c2c16083a116722c9419c880b0fc62ed44e289f913a52f1e247848d0eb12f064248b7117862f045b64bc58216169a5e1c71f0fd52f063f58717175a13242d088370e192efe2648bbd84b21c425ddc361177308143724bb789561b925dac7250fd52ece071859886db088c1a5836d004a12ac2cc4bb189621b7a5d7c0e90b312eb638f872516da1adc5b54bab896208a43714ba996261c7c58b4ba7969e1c7c5a94ba5974a2dfc5c48719172d2e965d28b790e3e2df25d2c71b0e4a2e1a5d1c0330176061c0b3808100e5) (ReplayFast.packedGroup 6 0x28645208a39146a0c8c35282810daa34ee69288dc9a7319bc69bc7bb107d34d6264870c9a6720ac64589809a630c440494d2f874e1fca696cd29125134ae2a0882a99db00b401487170e7e33b2694c9ed11f9343e687882a9a4f194c2d24d2593da263a457c989115d348e5e18795191d348667f8a45140e009c67e884b1492290451885690b4e169425b84c9098218fc3338a39180a28b43cb87e70bea1a8c3448701189a260268fc7f30fde1c5c3998d1f148228e43ca882c99d733fc522802d00521fbc38b873f14822864470c27d06462384675847480af283c5038057141a169c2d2855f099218fc32f8a39105e024c4fb82eb10f2249c4e984750fd62f0c39183249a3f00b401489f713fa21e443888db121609f41c08a1906620ec450e4bab8e2e1c6c3918a351756286268ec4c90b51346e3cf87009a3312b42ca4d17920e27e44934d15805e00b42d385a5099218fc3458a39105e16544fb84b110f228d44c6871b18f9344e3f78d0598aa3412688c87113ad343e6468bc29a1b23c4458c9e31161342e41d85a49a13275c4ec892a9a0f045c50785b10b6628a451886270b2a165c2d385a509a6197c350818d03ad341651c873f04822862681c7cb08e9340639f8c9899ff16cc6588a3099fb21244238a310b66291267dc1c308c933e6417854d1059224603f8153112222ce4f388b299ef1c5c016802905020c8c5204cf586ca33c667888fa99e71e6c4154cf190f227dc4174cef882e0fa2676c27d143133ae439892c99d31f2c2374ce784521cf43704ce593b6338e61686f899c312cc0394cdf868a0e9c1cd4cdd87f2205266dc87311c133663138cd79092206266ac7e311f627e44e24cd38cca144c2f64cd18ff2200c5248a2d0c2e333e32985e6999b129c2ca4ccb899e16aa664c815198f2754662c9ed13d5330e64588fa998309f460689f6997f20b43ca8a40997b1c845204cbb805a00ac1988365070232e65f388fa996f21bc4cd4cb58c8620ba659c63f0b4932c632e85a498f731ec4704caf882e206a656c2290dc132ae3c5870e995314542f64ca78c26179a652c8771209328e43c89f7105932864ea8c9f93da23f41b24969868a0e8c1ce487590ea25a264ec86f131e1b5264dc84d0fe5259e4c989c112cd258e4f6896299330ec43fa4c979826240264ac4b10dcd324e3ea878d0f0d3246424881a991f20b4646c9d3191727e44fb4c8994821dd451a4c878dee321662689d29907275c4ec89bc9903199c2d54c7f8bea205263ec6a50da931ee4e089da98f3213440d4c7786a20d3c01248d793a2235a63ac3c9122721e44894c73869a0e845078a0708a2113c0494c71866631be016802b06c931b625b85a698d712c42774c6986ca2872633c72d0fdd3196264871098c7224c630c9d1127d317e35687e298bb1adc5d84c5b896e1bda61acc3511f931662bc8a2898af0d141d3839c98ab13242d34c53916e23ae4d988ea98a30ccc1ff8360989f0cc412083650dfa23ec626c9f91331312e29a80729893065c31c852f0ebd311e42587f2988b2fbc0718596988714bc40c4c41866227dc4fe887910e223ec493890b06c611c408c8382975b15845d64c3f8f7a15840494bf985861d825d6c315012522163618024861322145b787fb16ea0c244108c3f17f20c244428b6f10022ddc3fd8b75100e2d6c5598a771466106c20c8073188217a42828bad108931064428b6f187e2fe44008b7707ae211261fc88516de20045bb88070cce2d6a61ec78d16d92fe6184888516de20045bb87fb16ea2fe441b881898771c643eb83230482083c37c8c3784f230a64cc8c0d93f2236a5fcc309110a2dbc4008b770ff62dd44038b5b156629dc5fc8839175a15742f483d710392fe6184888516de201c5ad8bf90aba17925fcc309110a2dbc4038b5b181a2fe460cc3db0bcd2fe64428b6f10022ddc3fd8b751086211c5b98c0d16e230645598a33083601cc184880716b6179c4428b6f0ff62dd420b8b0f07e220045bb880716b61f6c5598a7702c6024c3de8b6d1786275443788fd06c208144428b6f100e2d6c0b2830914ee28cc2f287e717f214245b586bd004930664428b6f0ff62dd420c8c0d861222145b787fb18190c264428b6f10022ddc3fd8b75100e2d6c5598a77146618843118073083230dc5d68c1910860c244224c199832177c5e0c2b307d52eb622b845501250c264428b6f100e2d6c3fd8b75175a20045bb8b7106aa29dc5198353004a1f943108ab30c4601cc20c8839106e0c241f585ed05be12343728c2886131e2c4428b6f100e2d6c3fd8b75175a20045bb884716e60d345928bc113aa21bc4c789d310f226645b88c3706aa29dc5198353004a1f943108ab30c4601cc20c87d707ca17840b1809306121ef41748b6d040a1c7c37b86f9096e090424b8af70932089c36a8b6a986f2eb41aa8a7714660d4c012888516de201c5ad880116ee19ac28785ed07c22114615c5610b412eb64428b6f0ff62dd44038b5b0c422acc519862300e6106453b8bad07ce0fa415b8165185600925d6cbad110a2dbc3fd8b75100e2d6c3108ab31466188c039841910022ddc53b845518322ff41f6816514ee28cc6158025187230dc5b54c398d7a1f9a61bc76316e130d64f689d498672b740698b0e98630e0437c8c2f921a30b64e0899e9857)) (q (ReplayFast.packedGroup 6 0xd92682cd0511f935b634681389ad7276c3f54905885a11c244cc90511321faa6b4c4a50dc5359e4018d129acb08746b1c6bd0dc13586128839c9abf196c6aec4c50b51356e11b87149ab313542cc4d5789561b7a6a9c2230dc1353631384b10b3933de173807298d3013409e41a9887220b2000c1a9148a000450a8c690fb600b401587ef19da28741b288fd10de1fcc46e83b519ee2862676c3b30fe531a652281a90fb61f5c017802d005631a438b8ced143a0d9447e8d4d120133b65228ced18d13536437887311ba264c36a8a41146a1cb439d8a391a0e2862634ca4518d21fd265dc6bf0e1931a652281a90fb6000450a802d00560ecc1d683b5143a288450c836511fa21bc46e892918d229344008439147a32ec11b82411472352e35f8c649a57322c4f44d218f2a328a67ec7170e721ccc67a41a9948a06a467e4d1587e2206a67ec001142a33f450e87f3005a00ac1d683b514422864198836511fa21bc46e8cf70fdd34164f688dc98d300b40148a41064609dc1bf884718d211ba63ec331144106a65228d1519fa287407a87f50e2e00b401587390e6606a451a8a39046e341463e8a2113260e74439832f12020d9268ac001142a33f450e80f5005a00ac1d683b514422864198836511f623f447f887910de21c44fb892913de3454518884d109629245208a4d0812347e191843908dd34562d2863f1a2629344238667149228b42048c7e9a2710e44174d07805a00a43908d069a170b9c1bb4d0786460a0267ec001142a0ecc3fa8ced81ea33f45108c57046e06a638b87390e6606a46764cf599ea28e267ec001142a0ecc3fa871701ea00b40148d011a0a1ce43998cfd143133fe33e847499fb09f40d4ca39035228d267acc7d146933ae11b86fe99a3107440d4cbf8d721f9a659c61d104131a62048a48988b1ae43704bab87f20f2a506c53f1a55255e26484ec929b189c40c489990ee277a436c07f10da2262470c3ff079521a63f2875a90c705942f6456f8f5220aa002c3a70fe9000608b80f5004e00040028a450b6216cc67f8a291462293466888050ff2200c5128a49145a18740b2815d0b2e03b402cc4171041001607a800118aa28e408b802d005200143f78d3d00b21c5c39f87391442286451a837f04fa06a669d8c7c80b31fcc3f78d3d0e7e28846a683b6800b283c503802700b229344028803100200145128a2d147a10ac21c8a210b4e16941a6855f0cd21f9c1d0809317de0c2c07fc16507dd016667e8a490ffa28b402bc6670b49001662a8a390fb6281c016802b004e20143fc8803100228945248a2d147a21345208a310b4e16943ca85af098218fc4198a29180a27dc30e87e710f2311447d8c688003001452280f519fe29342d98a31023e283c503800111c2341c52480571442169c2d2855f099218fc32f8a39105e024c02c89f70e4621e450c892704aa11c44b484091439015e07a8cff149a16cc2d88a29023e03e402b40598fd6274c43c89f7197d015e5188a0f140e01645068a050b4e169402b84b70abe132431f86530cbe23c447b8a39105e28b4049885b10d227dc4ff82eb111e255c43c887300fe249c4e9894d0f5211c43f58bc308121c6c2b78a1d146a153c5d584fb0d7228f2000c0f5141e281c506802d00520004502842b035210e421d843301fe288451288a9069a218c2d385a50742224c2af84c90c7e197c11b807f1472024c3d4825510562864501872304fa238e43b88e291c3291467f8a4d0b6628c42d88d15145100160028a2111c234f2639c9d911bd23860028a21023e03d4016802b00022814470842b0352337c07f8a1d1152218c4498c73149a212c67e8a31149210241b485a511fe199c4388a2d13de31fa639c42b19be28745068a05087610cc03f8a250a720d34639839b046e0eac50c8ceb10f227dc659882b0f52355a675c02d005600a446d88fb04ee119c1b448e1805a00ac4708a4d1a1633f466f8d59149123866008a1911c2355a65ec1c30622118a470c8e1143a00b40148cf50666169c26285a5144a31cc31f882f13ee21e446d82371a9530061d5893f8e7e1fd2470cc57074e1fd438b8237005a00a46a98a1904fa236c43c89f7196620ba002c0f5141e281c00288e108560dfc21c8a4d18aa210c4208a390ce2300451e8a410d5a169c25b87ef197a1cfc50c48e1823e03d44708a4d1a2633aa470c0f51a26347a002c0f9023e03d45038a0d005a00ac0138005140a23841bf842d087210d45128a4d1a4231544258cfd00fe28e45188a491482224c431893f0b4e169425d84c10cce301451687e70bea1a8c65e8a191a02287420483691aab2f2c40a4cbd805a00a465e832304f630a437e48e1805a00ac6aa8a4d18aa33f451c8a491482238450c8d011ab3287420484711a5a0da2470c02d005232f412088e09aab355450e833119eb00b401585a50c7e33d26aacd551aaf315451c4d559aa6286465f89f7148221e4191892708e9354e017802d19321c5c39d8735148228d451c87950d4a20b46a8c9f710f2263436a4d4f8c8e20ca6a6cd0114321f6c016802904820e04483887911b6352e65e827c98fb00bc0168c7c97972f2c47f4d498f2a351e35286f69a8b1a9437e4d438d4a1e5438c86f89a8309643874d3f869a114c1f44d3d805e00b401487f30fde0eac38b87330e72) (ReplayFast.packedGroup 6 0x199c31c8495158e029404f8e030e2e2fe43f589d310f226647068e1f0b4e139c088838d09621f9c44287409c3f1c5c561808500ca12dc26084c90a2e2aec3a08e1f157e38a63c686ad0ded38361d48c0c9c07197455985ef1062018403286670c72125456380a50142027c27784ed0b26167c09c8c0c97f317bc32e8ab300c201943338639092a2b1c5fc8c0d8b662a5a5fcc5ef0cba2b0c418806100ca199c31c8495014a027c0428a5714262fe42d384e7020a12c42518025156e145c3b18abf0d8e1f9c0ff875e97f32b1c38b87eb13aa21bc47e89d310f2266455186670142027c0428a5700ca284c25b859f0982132409c8517018e03a406e8a9f004a0cc41b18bf90e7a388a5fccabb0e2e2b0c55b86a50dee1e2c3c683f3157e2a9c4c9c6c717f1125642387ef1c1a211c3f78667155e19745598e17092a380a439c0f518d9125655d88470fde1c5c3f98ac30d4a12544398a9f041e264c4208323181a2a8c2298d8f154d264e55d8ac30c7e0214041883d13261f0a6e7c33106c1264e54f88470646264c54b83ad15463036120833104f230347144993953e073c68a836108ee0cbc3ed87e10666249c3f38aa710f21d4c1f7896f02861752439c6a5108e1fbc38b87f3158633b41d38a971546073c120832310e621043c586f9133221e44938d1508ed21ce4238dd11035125638b884711f623f443c886f133224a424a8a9f19da0e9c54b8aa3039e37cc1918e2708e912564808873132623ec43c89990d4a211c052809f041e1b543b18499157e139c24a84b71b9d302e0638c0a9c5b34541b04e2b81ea169a714c90713320e0437c8e2788561e2c4204e2581c60de2711c3b901d20ef2418c06500c220c432e86670c6920c64188ac29c43083c36a4e118ea60fba6eacaa715460d341f4483180ca018441886350bba2acc5558e111546386c567863f014a027c042808314ae01945098e1715761f1c3ca8dd5157e387c55b87190d4a388425a84e7096e167c37b899d10e227f44158833100a10ac553834d0fce0e6c1d086c707560992710c08300c6008c36287610fce0d341624dd58f2a2004356882b13fa21c44ce8e210e723752710c0a5013e13b43fa84b707561bdc3908a9a9b9720046e54e1f8106018c35c875f0fce0d341a782c49c232b3c555863f1c2216b45638acf100a2a9c4008abf1556028404f80850106295c5098e1715761f1c3ca85af152e387c2cf84c1027e30141d983b50fce2a7c54d86b918762ada70fc0a5013e019450984e709da1ce45e384b49c3b132455d4c638976318c03f4e119c22386e2d68ac69c23384470ccabb1c2f029404f8e1589921ccc2764e118f2a20ac4fe8871133a38442d68ac71be61fd2708c795105627dc43c89d31c222a7c70a8bc3158d38561d98e138b5e2a5a708c795105627f4438899d13ee21e44e988fb0146027c1988bc3158e37cc705823704822a6c1da829b152e0814707c0d306c937ce38b87390e7e2adc54d86a51bb3090437c4831959e2aac31f85ef0d16194c5578579100637cc56387f30fde37f455d8831153e1ce46ec8e0d8e7e2a6a6eccac315762adc35287170f2a37645518331196f09043f186f9196e271a6ecc795014a027c1d68a9701a620ac4fb89fd10f221c44b0899d0b22376437b4e0b8872344c704c3811c0f27f4702c9d9121520c669783b115462a6c4188e038e722ada418c24108721c5c40186a515861e5441886f91c0327f46ffc9d9133937f639987ee9be737cc5674dfb8eb22afa6f9c653155e200c55585790c7e17bc6f9887912de27dc2e8882b09e21e2c5618df98f2a1e3c55d8abf1bef1afc3ac4df590f227dc6894df39bda274c4b080a50142027c3f5871709da13bc2cf8499027237c606385909bdf042c09f4ded8b622a5a6f5c0611426042c08880ee9bd3018c50981f50459379e00f80210d91221652b8a130d8222126f2c3451bc71adc3f34de187e220526efc20f06d137761208ddb864609fa6ecc499096e139a6ebc3f3154d37563b18ab6892b020c0318841107e206c40c849507aa0b140ff8dd384021f9a24ac08500ca1d743ad85dd092a145a6e8c0830102105c697845c9b9f1e2c37b4dcd8146027c1d58d7a9b971e3c4154dc987560e726e3c3f1104137161d887f09b87097c38a4dc184be1c426dfc5190bd936f62198cb49b771b243f3492f940611c443bc877125d36e63cf86f69b6f0ce41c14db58146027c1d582a09b671e7c37c4db18bde166a6d7c38104de11ba6d6c42d070536ae24c859a9b53090437e4da797d20e0a6d2c3f106e5368e42388189b43187440c485d93ce21726cfc1cf08ed2ffe5ff807e9b3b0b5c16984769b370cc41c14d998e9e148c27f4d9790021e7c0d44d95839210dc23a4d9381a20d8a6c8c3f308e1363e19983f306c1363639b870c9b1709641d048839106017a6c4c76315852fce31f86430bca2aba42dc85b17e5361e3928ac29b0b102440a4d8381a60d8a6c0c76b156d26d603f87ad112e25f44da42a5854a0aa42ea85d10296053c27e84f717d935fe21988309287278c4a14425891a14b425a4423884a01b42114d7d818204526bdc259053d35e662185169aef14d425a4d758142029434f8ab29ae728ec51b8d718d6e1b8a6b7c5ed0bca16ac05f862302cd30463118c10898f131c3864c7d98fa))) (q (q (ReplayFast.packedGroup 6 0x3d42d24123955e190c4018ab710360fc40918aa30872344c4fb89f9124e1fcc46fc47108de073c1918a97076a2a6a091cd2f0fe61fbc54f83ad07561c5c54b8a9b039e0c8c10784771256276446f88ff0502048c1b44e199cea189c559836d156e2abc24a8817108e2b3c56188030c8639f42d084b71c323a4638c8d491c0220ba6fcc78b1bf13a3e700882a9d1b1e5437b4e7586da2adc1c9ce4f15950db624a80a50142018403285ef06da2b2c31c863b0d3e0e4c567884b1c622b1c5538e751cd331ac663ccc70fd50e4e1b6806100ca18e45578acb092a17bc1c98495104a0294050884f0d3d242e1a287e68727169456187fd07262a9c73480f515861ff44858ac315460d343b28cbf157d242e4f489f913ee27bc4ec890b08720e1c41682370f161e3c3ca8abf15761ae4745c72d0e1d0e4e07a843318d627bc4f489d913f2242c4fb882d0f161e3c3ca8abf15761ae4396870f0fea08dc1c9838715453a1639c8bf89d071e545614e758e2e2fe26eac42b087210cc6ea436d95860db440b8e75158e2abc24a8e83159e200c70e8e7d1d0a1cbc55d87951d1320b4743cc8d0fd53a16052809f09da13246918aba9c3b029404f87170e3e38742764e83892a0294050809f00c2284c52b80651ce218d425884e7096213042d285990172009435e8c391d0307d43724e7d885639f273fc4cf0b4139f60408061087210cc5518aa7069a0fa40b480bf0b490db61b68aaf092a0294050806100ca17bc34f863515862fe438b8e7d0e5e2aea73ec0a501421a7c559883f159e1e54052809f1006190c41589fd13f627644f6899d12e212c427384b70dee1a8c3ee86ad0ba22afc73dc4f10eb139d639c8e749cf327fc3ea89bf938226fa73bc84d0d3d39d603080650fde21345fc86349ce73014162436d86da020c04286b90d6e1f0a1b6c0a5013e0db455d872f12ad0db624a80a50142020c030808500ca1ba43e3836d0c6a39c6424869e9bd30d2c3f3436d9426295c25887e70dbe1b941b6873d1bd139be54d83af153d39b6219882c9cd70fcc19983629cb71f7c1c04893912601fa4c7cd1508e1261e703838290f326244c3486f954610ac24a8e5b13a6275443c886f120e263c2d280f507060cbc3ef83310fce2a7c735859906f2126410286db156e1c9436a4e6b8102295c07480e3022938c624a85ef00ca01845658e31155e18e43fe884b158e2b0c3ba8ab71cb6275443789eb1cd31d946c28abf153e399e35c8e63868e1f9a72dcbc31c6f2f5c55d4e31959623f45618e311596125452b8a130fce30141f085ed0a2a38da72ccac31c6338c471b4e57804205946df48fd892a01940308e5711fa211c4258acb1586211431c8e37092a295c5098e5b1cb20f9a72dca5714261d4c3f38e599cba3012438c871018e23fc1b14e5383fe1f9a47ece57092a020c040806300c2211447e83e707d239540b4801f1ca61f9a72ac1651caa1f9a47ec495108a2b0c5638e570bde02140418a5700c6284c3f28c0506a60d1c1aa8a9f11fa21245658e5b1cc61f0c16383eb0eea178455b84a51cb1398e52b8a13180a125472e4e5b810602040318061155e05a43fe83eb1b0a0b1c4f587b110de2aec604c9d5178523f65638347153e0d541a98a57142630143f2832f092a21143c58ac31cae020c040806500c601845598e5b1cc618d40b483eb058e1d543d88abb1786274c4ea887910de266447e8e6709561b941028c0906c9399e5638ac315761c7c55b86a50dee12dc732c4a3092d398e30e8e618b5a2aaa72fc0f50705396e52b8a13180a125403280610c7a18e472d8e5d8a2a17b41f28bf09cb72b2c1a98a57142630143f28ac3010a020c03187c3058e0fac3ba85e1156e12ac72cc6df0e0e125a72bc06300c2205c72b83470851395e40b8495108a2b2c561808501061f9c72b8abf0f861d8c35b8ab69caf38c45614e55810a020c52b8a13110a2fbc3e14e538ea60b1a71dc0a1013e0ecc71d4e4d8fca1d62718c6b91c6139063968e1f8d6e1b826fac3d90ebd33763ff83ff102931ae3ff8cdc97f3029404f8c6a90631f6c1c044959c82387c551849517f22b2c56788310c7e39345638ac30eea2adc3fc8df5014a027c4e987eb0e2e31aa726caa30ff21fbc38b8e4d0b4e12dc7278ab70e5a1cec5618abb15361e54120882b1c021bfa728c6a51b5139363f78aa30ff203d47268e329c9f1dd45614e4d8e2e1cb439d8ac315762a6c3ca8241105627f4438890b133a0e143ef86f89c9720541078e4993ea32941b04e419c3e12545fc863f0bde0214040868b0ce6177c7204e4793ee39164fc89b89c8339045654e438f8e1d62720caa3159e1fe4041808108ca344c4fb887913d220541f8840907f22a7c5538e3f868e0fa271ec0a5013e1c5c39484ef09622ada71dc0e9028138e669588149c3f2b0c24a8bf915962b3c418863f0bde1fe471c89e910f227dc41587951c3e2aea71cc7750eca2adc55f86b91b0a1f9c1a28a9e9c6f1d9455f4e358ec62afa719cac31c631dd455b4e2f8142027c606c10b075a04fa5fcc831010a020430e86270ce5125603080650cba199c31c8ab30bde12545638bf9181a20c405280a1013e04fc0a0859f0b26139a70fc0a5013e295c50984c918aa139c08884a31c1b00944428e03869e1f9a5fcc8310bde1974559806100ca) (ReplayFast.packedGroup 6 0x3b0609f8ebf89ba169a75ec18d03b206dc2d24ebb8386118a75cc71b0fd6321437e4eb786ee0dcc0c980ee9d6b0fe459f4eb3806e1b8a758c3391d5f10b41c04ead865e1f9a755c9c70fc53aa610e86e09d4f06fc2d24d31808a34c2602c45318093a8e01980370b313a6e1998331163d3a3622d8671108539ce0df85aa9ce300840118df29cab1a943538b849a7734ec13e488f93c6223a71dc48d0a31384e01980370b35362642b883e9b030ccc1b04d7588a60e8263bc847107d30161a683a093d70b0c3af496593b225924c8c5150eb124463ba8aca920f362455b48fd8eca2b2a442c9d9132118ee4838ac7110a048c24a80830102284c52b85a50b4218ec42388430fe60e4422e88fd0fce0f844888c0491fb020c4428907158e18ec4238123092a210c2d287f307220204042883f08ba16843f787070fca39543e187510bd918ee0918907158e221430e8aab0c2e2acc31d8e2f1c2522b64ec88ac8c772b3c24a8123120e2b1c44285a1096e169430e80a1013e020c040806300c2284c52b80651546119421c88fd102e2b0c31d87f50e2e27ac3f386a30e0a39c471a8abb1d1a27fa4f5c0c11afa0504078834706922e8c0128911892217b231dcac3159e2a8c07a808300c6284c52b80850c760e0c4888931140639c470b8abb0f8e1e54739882d10022afa31dcaa306620ce454f8aa7076618ea47ecaa3092a048c4838ac70b4a168421c87f30fde385c38b8aa3096e03d40408a57157623f408a83b3076a2a7c54d833104820e0c48689c1133e3a0c37f48fd95761c5c25b80f5010a019406080bf18ee2a9c39c8339156e2b0c1c18c2f1a9122164428aa3159612542f785a501ea35d454f89eb11fa2a9c3ff842d13ad23f62f78123154612542d280f50b42284c52b8c05092217b41f088fd159e1fe45f7c43913ad27ae0918907158e2b2c44284950b4a27ac6ba8a1314ae38ec08287e717de2afc7428d809c771694051809f010602040318a1314ae02140328115017216642d2801f0b421f9c73e86b90d7e08cc13584d5053638c61db87f49aeb048c4f586131566241c56384950b4a2214041808114ae02140328e3b152e04546be80bf1aea2b3c3f38e7d0bda1d44422883f1c6211726bac5a5017e2a8c04280651aea10ac2218c77154d35d62d280bf01ea2b2c551882501060204042806508ca073c63b8aa707f20ce42388d17070531de72b83ef0fce306e3ab85ec93d712544838ac70246169407a888515462b2c05280a100c201942f7863d0d3e212c5618acf0ff210e44eb8a9f183620b44fd89ed13d61d946358abf0eea2a9c7338ab698372b0c04180631426295c3c5878f1c6a3a6a4ebc3311d323612442c907158e048c24a85ef13ae19d43098d75155616942d08e2f109604446f58a9715862b3c25b8acb1426295c60d8a9f074e0d141bb87f50fce22145f784930db207dc3644c1b8ff2029404f840901a636144f789d912ca23fc4ce8363065e1f842c884990fce13bc38b8c1a93af2b2c4838ac7092a01845098a5700ca17bc31e85a50b4238bc08889d7159e3a9c0768599091631dc3f3888517de135455f87f50ff63a8a753c123092a241c56385a1010201845098a57010a019469783451c621f9c0b38bef092636fa4ebcacb0ff2209471789d71d463a9642987f29d472aec0308a13074e0eac54f80ed153636142cc89ef093227647428991156e3a86352871d1c413a7e63b87e69d3b1ab43cf8dd89d3739cc55f4e9993de3a5e70283829d2b24c44884e938d721b7a739c7e70eb21d6c28a81ff1ce53a3661686f6920f241c5614e7d804202fc6df4e778d7208a43724e75900220b2738c7e51426295c71a882d100a20045538abf17de05942f68e5f8eae0fba71ac7950f1e2aec35f8abe91fb125447e88429c1b02040308df98186059a63bca1314ae31da483c4951426295c2f78df91596241c2d281111c1a2aec72f8a9f068a1d9471a8abe9cbf16940888acb1426295c5e189d513da27ac3b28cdd157e2a9c5f78e37869a1f9a706c907092a169408885a113af284c52b84cf1c19241e24a8e371546397c07a8df91596387424a85ef0b42275c56787eb13a639c44fc878b120e211441f842b07060ce47188aa69ce312dc551808114ae27544ed89ed138227ac4cf86f70dfe1f5c35186a5046e090455b8a9b1ce235f43f34e718146027c73883af1b0a2a7a738c73d053d275e55187f90f2a1fac4eb89d913fa06a272fc4950b4937e609186170c3a39845594c1b8d4622147468aba90df0e0c3ed882c8c77020452b81151afa0db605f83e88247125405280a100c20194557836d156e048c31a863b0d3e39c473b881715862b3c5638725100639f4744808500ca1e546fc8abb1cfe145a091c4951c6e1254557836d156e39d43138ab302462b1c5618c1b159e168425b85a50e4a284c52b86a51786276c4e0899f0dee1e2c3c68845107e2afc40b886f072a044471acbef0fcd306e39288030c862f5c55d86a50f2a306a70cce87105d37ce1ab87e69ba330743f54c1b905627f44ec899d1835237e72f85a4824739d43138ab306da125470c8123159e20fc42187f30fde38d455d8ac30f1610ac031806110360fc46e8842111be114c4958aa313b226746f94e3595862adc3d88e34824739d43138ab31c320db40918ac293ef)) (q (ReplayFast.packedGroup 6 0x27960f989e494cf1cac3f5490587660e9c5728b2d039e2412531cad3075a2c1a52fc6b90eb61b840ff89e494b7083c6284a578e322bea52acb27075a2b7a525c37706ea0b9c1174a0b8e661fd2503c33313f3083c1b049ed885a11ba4f3c515092d279616f822c93c70ce421682410702278668b846e93b31c646a44025948600924e8ca2b13a1273e51189ce939b292c4e649cb9466272a4e4ca471391271652789c4938328fc4e049b3943e26ca4d5ca171355262651d898892fb28dc4be4975943625d24b8ca2712e125be517896e8127284c049495f9426257a4aeca1112b901060188040924b009c4924303806a3c5a16ec30305b9013e018804e8097025c01c804a8127282c049401d803a024a00dc01b0125006600c8092804b2a1c01249d194de00924e7ca67004927365478024939729dc01249c9951600924e2ca930049270654180249367298c01249ab94b600924c4ca7f004925f653d802492eb297c012497194d600924b7ca730049257e52b802492bb2954012408981120092043c0870049011e0238024808b0114012404180820092492ca070049022e04580248087010c012405f924a017a008c9250021248e492892291032494440407f92fa01fa433c97d10cd23164be88c4914725f4451488993662222435c9b310d521964d9886491eb26cc47a48b993a222e2430c9d110c1233e4e888ce91532744454489f93a2227a43fc9d110fd20364f3880c92b7279c4d5494593ce2512473c9e711cd23364f388cc913b279c44e48f993c623e22c1c9e30b05247e4f1891e91cb278c47248d393c6234a452c9e3114923264ec88c8929f27b4755448993da122244ac9ed1129252e4f68970922b27b448a48c793f2231a44bc9f9112d24c64fc896e835f24c40d74919926224622a7c9890a9d22364c4888c830b26240c24933931225d20f7c9c103dd20364f2880c91f3278440647e3939e1f8a477c9cd0fc523264e487e2918f27143f148bd93961f8a2c1c95b0b0522ee4af8582917325742c1454f929e153a44bc94b0a9d12264998488868723e41a1430191de0c020f7c8c903dd225646381ee835f22f40d7488d917606ba0c2c8b9030901fe44b807e9113225403f405f911a017a443c88700bd21ae444805e802321ac008486790ce0042432c8650021218643080109eeb1c7c38b872315fe08a464a42a590120a925e9c03d17a53dbe0168f6e9d731a9475c4f478d723d1a6bfc8051afd346e3568d1a9d9b011c7664ed5869e3b52677c34719dd30fe0238c3e81fb00ec07e432581360c920e8c09903a1036601580d897b320145ec4217805a085a109c02d042508560168214849700f41254249807a0922126c03d049912ee01f84ba897b00fc25e44a1805e128224fc02f093d15b604e856c809700a402540d78056035a7b9c7f910593dc639c87f49e2f0b7c78b42dd81460b726e6c7351b9935de01b8d769afb010c6be4577814a15da076c03301d903be01980ee81e300cc078432b81460caa196c0a30659075e05081d683b702840ed404f8082013a5d6c04717590456021811484d301141344263808a098a079c03301e50ca60518328846b00d411a41d981420762133c04504cd09ae022826a84cb011413244b5806e12d2119c035046508be01a822e846300d4118422d806a08b278cc0331e3138ee2968e3a884b00dc2124f6f8d4a1abc35888598022085442c89e311950b7616e83289edb073c2384f6b832e18f47b4c07108513d9e28985e49ecb144c3af4f638cca17927b0c4d10e29391e3d98f5e98bf391c41649c793da271c62f4f5f8a261d627aec5130d7e1ecc3ac4f5b8a2615927acc4c50b413d5e7228b529eab18fc34d4f53809a05027a8c5630ac216aa7a7c9d31916372a7a6c36111ff276447f4f4b844e1b824d2c9ed13493d2625284969e8f1d6429686de9e8b06f41f44f4385760f9a447c88f00fd3d0632e88429e7f182479ec40f10293cee17f82fd07013ce62258f378c9220ba79ac0d1081e0d8a799c18106c53cc62ac87589117017c4be888a9e5f17d45a44edb9db62d32796c73b0fe93cae3528b4c9e531d945ab485d90ba0042793c4b70b513c9643483e6926f274449b4f23899232ea790c2f105de0e0278fc2c107cd3c761f883e69e37031c1b14f198176061c0784f1783e608ca78ac04d026d3c4e2f7882083f707ec0fc83e69e231e2c4224f0f8e6e1fd2786c2450d621be2785c4af0dcd3c262ba869a9e0f1e7c4154be397c601fa782c2c307cd3c0e26085a69e030d1c1f34eff89321b5277ec4a50dbd0db61aa836c9df718fc2d04ef98982168277bc66710893bb67768b529deb1264778c4b71de13bce3b18b509de3159c2734eef8e761fc2776c77516ad39163b28b50933339144cc47f78e7e1fda775cb531dba2d5a774c4cb0b413b9e28884969dcb159c2764ee3895e1b7a770c6bf0eb53b7e185875a9277278c49d4edd8eea2d3276dc77516a53b6612c8398933b27644ce86f89daf0ce422183ca9dab097c1d04ed3837e11860e185a488bf1184046845e9b831b0c6e0499f8dfe20c64ce899f13b227044fe890d106220b2768caf716e22ddc59c8ecf864610cc2374ecd88a22eb2765cc3506c13b26318862f00e53b1e315862d00e53b16147828d09dd3b0e037807108413af61d6810b1d7a) (q (ReplayFast.packedGroup 6 0x1ca4832498f8fe6263c0e78a63162e0c8c68a89eca08f414c4a78e3d8b0221823b6cf4f03de3f74199876d1c7a28bc5ae864308660fcc41789fd140623fc688887706c2411c3f54a2f8e5228ba716cd291c593c863c2805f136138f67ee8f2116ba2dfc3218e3c9e433f7467883330c7e190c5b287f30b4a03d42198a0707e623ec6948be712520e0c7b68b23075a2b6a3b6c76d06663d3c0f785851fba2be457a8afd0c8610cc1f9882f13fa27ec50188ff1c0a344448a887707960f247b6814b029e3c8458087eb0e361c5c57d86bf207d3c8656883f306661fcc1d6846f1b020d8c57782d31e42082406c82ad11d622823b6c1ef0eda41a657c876315fd419e0858c548edb3d3c0f7876d0c862d7480ac76316c51db63b68fdd19e24052817cab914fa2ffa80acb7f1c7b3e743f787f3140621dc3998b7d16f240548178a548edb0ccc2c28fdd1c7a190c5ae8a2d155a1a9c10787290fd627546928d29129e1b541b08365015e1db43b7847f07fa160c4414e3da0ce1c5c39487231c7a2de45eb8c55207e070436086c30ce625f47df8105009d419e7ee90658fd6418e4e9906199163e7282fc20f18153d3e0f78f4ea0bb1fac60589d49e9f2c745828b831e9e2e7c3f98a0707e6416e694892920ae41661918b9aa0af367c4f68aeb075a2cca82ac7631735302e6928d290daa302c1b24f4f97062c147d88a2f8fd627546948a0683df3f748098f4f0c7e28bc5bb8a7516ea28c45588a3315662bdc5ad8b73161e35e4325864d16de2f5c0f78b6c955f042c2d24a2f9e9e18fc80990550c8628bc57a8aaf16ce2d946bc8b6117ae2d7c391879f0d5a374282acf4f0c7e404c7ee8a4f173e29345488acd159e2c145d08b69163a35e43208645172a2f5c5c681ef8e461fac4ea81ef13b5414e359904f8afe253a0f7cc2d06661ab44a785810afe406437c87a311262184154820703dd406611f823b17a13d3e8098f4f17422c7480c904ea0a30fcc1b1504f973e2c145c687230fd6275469483330962166406390439a2a0d8a80cc6b70e5e40fa7a7d0131fba40645ba8a3315662bdc5b98d7916de3d3c8278b6c9e9f1adc5d887170fd63d3c5b85019a0263f7480c8b03173a410c5c587230fd6274c645882b0f2a2e62821cfdd0e5e410c4fe8d1120771fac3958b98a0333f7480c8aed143e2a7c58c8d79162a40ec589904f8e461e7c826ce87105540ee39785b315a612c462a84c90b3204ac2755019a03240ea825c4b7178940ee75184b117f2165476486e705ce206a80cd0190e2e40dc4fe8a0311fe37fc68888770fd60fcc2198a47158e2c046bc8b9108de36041378db2a06f3f747ce50199fba40ec219882f13fa280c47f8d1110ee40dc35b83f3203140de1f98afb206e41266c7904784ea11ba822c6b7207d410e35b882b20831e2c69a503f97ae315469a8563038219ca81ec4990dbd40ee7ee8717086620bc4fe8d110e5e40da81ccb0120222e5a81bc7eb171140d6085839aa0670fec818c20b06c140be1f9902d8646367a6bccd791d922062815cfeb166540a62c0857f029a2f426bcc6b910360b9c17086e50eb61d7c255855d1af1409e2cb80c7204b3fd41b150238d721d6440c881b1886407a7e6c91712e60a941e44daf86660f041d68b231f9a10cc1f989fd140623fc70288771b5e3602810c6b91032206c36f8535203f065c31a501d90ca22aa80dc877140540567ca84430482405280ccd81202f081437050159c0e3f1a809c7390fdd4046191846ea01f27f44fd8a0311fe245443b900d86c60f2c7b6847102e202ac0cd900b82a60364804c89f1169401e2218382a00b1ab43cf9003929e27ec415500189623ffe39c86de9ffb1adc396870c9ff71cbc36f4ff9888e11145ff4ff781b221944504ff587e2208a7f9c3ad0fe53fc60a78bec9fdf227c4434fed955e007400c801b12dd3fae1f98fe98646278a7f3c4a1002224e27f2ce9507013f8e199894e9fc31d8c5cc4fdf9f9e05427eec80510162da27edc8a911253f661a782649faf3e547eac94f13f53f4e352894e9fa309046714cf1886633c45034fcf91662f3a7e6cfcb1f2d281e1f98a069f9720144018b369f9320147cb4fc786720e027e2c2b50eb93f0e2cc848b0b4d3f06337867100393efe2aa855f09d93ef67d284930b4d3eee21683f908dd3ee62b5856917fd3ede59f842d07953ed60de81689f672ddc2fa8b689f632e0c3948b049f5f0c3c18982029f5b097438a4fab85861d6a7d4c55b0eb13e9e3ff87fb167d3e9602380430b4d3e8e0e786889f431ff43fd8b609b671ab46d94f9f96de17d45b04f979f2e3e76219882e9f3706f40b34f99972a1dac5c14f979a262c7a7becf7d171e1dac5be4eb3806a3aca7cac443105d3e4e59e8b290672110c1e44f9197062c145c68e5116653e3e01a803306ed3e363638f8b86921f9a7c4c7ff0ff22d1a7c3c6c50fcd3e1625184e69f071b043864c3d987a2dba7c0c7270e562dfa7bfc3490fce07dc1b94f7d8eca1dd45bd4f7b82ce17aa7bcc013002a0d5a7bbc77516fd3c5e5b585b315bd3aae01181ff0a2e1d826a4c6c50d8e0092549ca8f0c721652547c599032a1652545c11107352a1e3fe87ff166d2a0e66e8a7f8eea2c4253dc357008601141cf4a7780de059a539c03500660dea537c047008a1c52535c75b0dca) (ReplayFast.packedGroup 6 0x41be2dc906ea0d742e48358e6ca17339b41fd90b90c8e192421989fd11fe41dc4fd89150416081c10783330b72206c1f8836307960f240678153116e22cc4758a0310ee27f46ff820508e211bc04c831b04de09d45e782ad1b6629e47208a7ca17342e4223882b2177280c43b9022a17316e41fd882b20df27f44fd8915140621dc47f9077066631bc21983f308de36041b183cb07920c8c18d831f040e033c0a988b5116e23ac156906f216f15ec47ac6b311910fee54d8a1b07f618fc40c8c110c46188419983c111ea1e2c41483f321622b4485ac0d31eda42ce6968362a16316942d08109020a059c2f68559092214647d290af8d8e42b615c875a91eb2a6c50d83fb10323044164864914ba286454c85b9086623d441643fb886620bc501887713f624544fe88ff07e610cc52e8a19153216e46c0902307f623d2855c43311ea20ba811c3f3039211c21fdc3fb06660b3421983c891eb27f447f9077140621dc4fd8915066610cc1f9902308de0f2c1e48d8106c601f405581e102a622d445b88cf11ea21ac10a8777064941de19983fd208703541b15023940621dc4fd891513fa23fc199843307e60f2c1e4836308de02ac0a982ed1f9d403e0f7900f100a410c5d0500f83de408c8079077174142a600e80190089429e1b18173079542962d98ae8a147148c3a75077973a2c0c2dc9076a14322cc47382ad079e02ac0a9509f91ce2f3a84ec9e50eb5426e35c86e4a0ef2b245468433201a20b4417854d0c7e192484d87eb0e462f5c5c5500fa08636845aa8af314da2aa480786490c8e41dc84dc9d513be34a448a8877204b0ccc21983f32049426644e80d8a12f1d8c5cb4899841e1ca444c8d80a12b23fc847c36320f3031c2cb502383de16e48118b031742423c31f87ef0b4a03d4806909517021cb45cc9079171542563f983330866281c1f988fb1a522f9c49483831eda2cc41d68ae8a11f423c8098b80a01b280c43b89fb122a27f447f833308660fcc806508f99e22c0a811d023208736845ac5023866616e46d08af3155229b480786490c8e10cc1f99043204620b4495892911fe24541b183cb079202ac0b9908785f22242821c3f3066627f44fd8a0311fe245443b902586c60f2c2378f6d08e202ac0b8831b01b2227c449502390360fc4219846f06462d4a807c3330b7210cc1f9900f105d402e055900a8e93156c71d41ef9fba07bc3a48b1d16162bb458790230b5a2c62811cb0f161a190c585876d8b5e1fbc3f98a630e660ce458982411c151d260f7876d16ea421c5b98749194a277c810d0910fd51d267ee8b7706661d248218b5b0c9a192c5a58af7211e2dac2bc8ab1146229d419980cf212627f484887eb13aa253c8128b6f204640843c5872f105a2db422286af0d622f42812c64d0c96414c8125091a1222bda849caf71a221fac848c72b16e1409635a885d21222f3a3a4cfdd16962d6c57b908f16d640945bb8f9d16962d6c2bc833313fa27ec68888c912961fac2e887170e9240845b7502586664092848c4450f4e20b2812c5ef0b1a4092847c579156228c453a8333041e1ca43f589d51a52253c81983650d521aac06a80cf10b6220c3bb8b70a10f07bc3b68b4b16b615e47ee9087211b404c5b5508b8e5a1b827f5c7ef0fe61cb41d68b6d16e23fac59250899232280a843caf70666281c47d88c70d4a37f45b650858e5a228e5b6879516e11db60f7876d16b2228c831c5ad173d228e5ac8b0511462e0c81590598b5e2baa815c7ef0fe61cb41d68b8d20562e6a451c5af15d61fcc1d68b33085a281c1f98d2912524164237476d83de3f743b688a320c6190c841c5ad169140ce1999032a0c716b4831508186ca162e3ee858b0da9418e3b6906320ef1fac3958b52a06f0d443f348a39fba228c5b386431f3a280c43b843307e611bc1918b9891473f7445190370c862d245b2907720f62d7283fc5af15b541f63ca8bd8a0f71fbc3968b5f16c641e63ca8e6ca0ef190c31f83330b5e2b6c3f985a5075a03d45918433070641d665c8a06a0e7325c1b250718b4e169426784cb0ce6023413248a393f6252c4fe83330782228c5aa8b650af217c432188c90ba21a8c2788cf116fe1d245c89023103620643af819705c20c3c31a82c50a6a07cc37248a39146190c83689fd11fe281a451c8a319e241b68098b5c94ab15ec2be885a914741b452a8a0310ee27ec4a5891513fa23fc199843307e63db41e58d8106c611c41e4846f18de052c0a7820704160264191831b055a23b447488a3111603642f985790ba22324243906f950a218252aca0310ee27f46ff8e0511fe0ccc21983f31eda11bc6c08275064609bc6d983810fde1fcc52a872d170d41b6107906b93fa23fc68a8d808edb2bcc3b68a2f8b5a2c023b6caf515e617c42bc876c931f16bc568476d8c86297450c833308660fcc41789fd13f6280c70288c9122a252c43b83cb079217447b6814f029a07b42438ad110ba229c3f980fd075a0e0c57741ef9fba07bc3b68af716b62dac587898f145e2dca4c7c33315ee2ddc3f7898f16de10cc50383f319e223ec4898c8b07960f2441685cb05461e2c46386a30eb5263e38b833315ee083c3538c0b1252263a7a7c63f13ed263e1e083f31da11db60f78fdd1e9e1db45768b1116362c343218433105e280c43b898f1632))))) (q (q (q (ReplayFast.packedGroup 6 0xd8c66e83cb07920b340f080ab0c0e221c445886b119e23b445b821502a61dac03d82aca20f429c52e8a9906660ffc3248647224a27bc4f488ff1226322c1b183cb079220b4055908680130f047c48008a203006c4e448b9965e44345734009a22e16e419983ff214e440484a89ef13d223fc4898c8b18de3604819836314b60f2c1e4882d105e081c05582f90c92054c45a88b7113e23ac06c82ad0f3e1d3446488b90012447455a8c671571425619983ff19ba17bc892882f212a27f2853c33307fe429a880c5b906660ffc88089ef13d223fc4898c8b18de3604819836307960f24416882f040e02ac17c864902a622d445b889f11d60364156874d119222e4004911d0b662b12880c33307fe33742f7860718ea4404892882f13fa27ec47f891518de0d8c52d83cb10d6031c05588a101b216cc88351258cee337288bc33307fe445c5909123214f3cfc4f789e911fe244c8535123955228a42dc833307fe448c41789fd13f623fc7028cc5122a0e0c66e83cb0346181c876512394da2aa451485b906664464890ccc5219d445e5368aa9145216e4199900d105e445c88e911f9e7e2f2c79a511d8c8e192419983ff223227bc4f488ff1226322c1b183cb079220b488dc0c9210d4466323864906660ffc66e860718ea217c4458bcf135e446441689fd13f623fc48a90ed0795446619983ff0f4e0be43ce83c90f06245c47f8a5a98eb0ccc63a4fef9fde036288bc37d0b72442431f9115a01a20ba889c33307fe27544e98cc51a5224546458cdd1e7e0f2c41786070c9243b2888c79f1711443e085839b0b4e0e7c1a783510b2a122c022510d8c7e2aba885c74b055944265908aaf15b1441e5aa8b7f220b12c42cc5103821604f2880c3ff158a2aa444c90fd156943fe2d98a88a1fb12c42ca50fb9b0240cc87bc20717d943c62558594a1db0ccc819836310d602ac45b8152a04307bc8108b77160a40ae3018cdd13de23fc19983ff0b5a0d8c52d8b9f01a62e0c8158aeaa04307bc1e08f89086643b457b902121e20ccc1ff90f7105e27f44fd88ff198a0d8c2c68cdca1ef0ccc1ff81a70796245c7f5c8ff06c6296c7f550f195ee16e487b8ab114620ccc1ff90f921e220b287cc79d16e143de57b8ab1146229d42dc90f2a1eb0ccc4f789e911fe232448983cb079207b43a682ad00b6082c0a980cf06cd43ce19983ff21de33e4878c9fd13f623fc662891520ee40cc66e83cb0c1642c44588882a1df0ccc1ff8889111e22dc8778cdd0c1618344418c75a0660b4463a88faa1df0ccc4f789e911fe244c85883caa0432bdc19983ff16e622645b5902113aa274c48a8c8b079220b43a382a30f1643743ad8b6ea04340845b950ed8b720ccc1ff860319ba27bc4f488ff1226322c1e583c9105a20bc17c86490c8e43b454c8a5d21bd43b64f785b907fe0be447f83331b0240cc1b190b1040e161c45b88c911d643ae3a682aca1d303541b350df979e22cc858c33320ee0d8c06781528edb1dd457243fb855a0f3a0f7c1ef07f62c7458d876d1b422c2a3b6cb1b161e2bb486f8b19086620143b6863f21624382873cb170f2a2c4a872cb150f1e2c5a858ca9f143e206460886230c420f047f990b1160e16943c5833917b2438e07a8986a1c316bc56950df8b5a2c3a849c5a501ea042c6db8b0692ff1aac354885c87f707bc1fd8b7512fe36845a5497f96ee2bdc5588a75066616e41f9909312fe281c1b18feb96d6034c7f58adca1bb1adc35c8b6d21b71e7c5b7497f87e610cc402833311f6244c64583cb079220b441781a705f21534327c86d12fe193a849c3f316e60f04849892b1da1434e7ed81ab0705403e5b8878f16dd0fee80783fb1742434c86cc5af15d1435e2bd857d10b943560fc82c4a1a7201458183330b5a2e7421983f321a2281c5c08ff30fde2cc43968b991fd22e2a868c8fb1a52322c417863f0b4a433c0858b30a19f24244fd83831e9e20ba82dc8dd04f10fee80781ef07f6201482c880520b5432e43f823b009609f21fdc3fb0666432c82d8aeb219b0fcc85a505b960a16b45cf83f320562e0c3f9905b140d432e2d68b9f0b5e2bac7f990c9885a2cca863c34f06a22712862c25f09a242a2861c09701360a02860c1430bcd42fe17982fd04f11206240894ea17b0fc40a183caa177344448b4a2f8cfa11c21fdc5b907f628bc85e86490c8e10cc85d882d217e18fc86050bf86660fcc85a85ad06662a2456290bf11f62f9c48983831fb602c41e550bf866641dc1b180cf15122b147ed90bf12113f6e1c18f3b1fb603f2860c33308660fcc85a85ad15ce2abc59750bf922a0f2c84383c8a17b16e47ce90bb93fa23fc8199077066631bc501887713f6245421983f3204611bc1e583c91b020d8c18d81e1019e16b40a98a8920df22d445b886111d641ae85b82aca0c32a8c7178a9687f70fec835906f20c218fc41483c1103620641f88ec30c4636042108d2912521e2c85d506187f641bc40d83f11b02418447d506fa0de3e7432483c11036206476186230842206c40c862307e220a431f878b078242f4694892921773db42378323217542f640d88190c460fc410582070f160ccc2dc83c120ee0d8c06780d321760c8c3c7879d08de24a448a83cb0792314e0a98c53055942ee03490b115c941be8378447217542e65be878f16f5) (ReplayFast.packedGroup 6 0x34a448a9077210d46068c09171100a10cc4168795230a23fc1f98bab140e36045a78b4d040a39028c2c92b22dd46065a9902588662eaa5d1cba30b0a40948c089fd13f6280c47f8877230a4626219918787e640428c2c915100a0ccc5b18a85148210cc1f9847108de0d8c6c083cb079240cc0e6831b0156081c8c1c0d91136239442d9053055946068128805066636f421983f3064620bc237863f0c8624ac56d85a51c0a2abc07a8383164536f64028dbd16c540968b89024a2c31a8c62d51498aa615da812c433100a0ccc417882d19f2190c3248a71155a2d8c1f9916f22921e74495888911fe22dc6d783630192054a5d1c5850b7210cc5d191612049446e0e28deea1a312dc24b502595922a342c28805066620bc67c863f0c92169407a911b15d22abc5988383219e43445f38915124e409288dc805105e192467c882d15922a342dc833307e645bc8a4892b125223fc48a8daf06c6446c1e44ba3886616e42c28805174645844164ba38b72161440283c10f16458430e8e13105e18fc2f285e70b2e1654296848d2296039c06e8ba302ce023c04390af1c753e6e7cd85eaa2ff156428c5153a2a6179244fc89f01b145f637289e50ebd45ee4f286e0a2f3133c4e4517791ca0ab28bac9af0f0d455e2fb9156a2e71d8c5c85171940621dc8b7c43322db0fcc7b6516b90aa00228b4c55f0ce5459e8b28382a0930fcc824516581ea31528b1c5b90b0a4586402900ca2bf0d3c8aec6c70fcd456e2f3914b0b2d45661a78c38a2af052c2ea5155a29617aa8a9c1bd0bd5454644488c2a29f098438a514d84b60e628a5c187017603b28a4c33307e63db41e59147922a24a28a2c72304821fac5f48fc6a2872f5c5af5141818e371c1b14f3386663cca89ec72f1a69421e199836307960f2406781a7210d3e764028f9ca25316b45b24f3387fa3cca87cc52910bd43365e7907b91ce0ab27d9c5ad164136be19983fd1b252eae19990cc83df276c61686fe80130f040f78f8900122c745d58b0f161a17d483d4bab801207bc1e08f89163a2c3c2dc8daf1f6627f44fd8a031c0a245483890f9160e0ce42218bab0803100416883c89757110c3048607153a287444188b106720e0c8948baaa1f321dc7f9902b15a53ece00481ef07823e2458e8daf161e43e45878fb315a6444e63589f510ee40aa803c339200d40ae21990449f673fcc58384431f2a2f6431f8fb3198a40aa6d7c00903de0f047c48b1d1b5e2c2c88989fd13f634446628c6b0bde44f289fc5b315a544f658c913d15da4194394913ea27b2bb431f87eb0e4644f2889c009163207bc1e08f89163a2c3c2d99112a27b2f5c589511395a6444c662913d1f3944fe87e8b10a27b18fc5578b070672110c8675113961e31ac87cc6771f39437638b87290e462c4462e8b12a10b1c8c1208beb97d61faa83dd07b161a36f45874fb3902a10042018fb2a0f727ec838ccc518d536be58784331b5e27a46628c8b105e18fc81590e0a08b0fe47b6502b955e2c1c19c90ce9b5f36bc5874feb953e006400e801b13653ece58786470c922a745308a1d1f662f3c42f877b162d297e52f87e69f671e7458b4daf8c0631aa004c1ef001236bc5828feb1f6633744f788ff14b62e0c87c9013173d3fae8158b7694f7042c1cf839b069e0d448388a7a9e5f180c7974daf801207bc1e08f891b5e2bdc57a8433226d36be004833303de0ffc1e08f891b5e2d6c2198feb11f632944898c8b13ea0f2c41785c119b93fae21990451fd62d2c19983ff07823e241b18a5b018e2dac89c89e9191620b484287ee9fd72d6c19983ff0bf633747f589eea08b2d6c19983ff07823e245b9889916d641ec8228cdd227a23ec4899112a08b27bc4f48d1119161fac41687170e461e2c86e9044a27b0ffc1998363018e44e666e91198bde165a889cc8b07961704417507b96e60ccc5a585fb0af233744f789e91a22232464587eb0d4620b438b87230f16411669a8b6c9b5f00241e081ef1f1210cc8539137145a29c45569113208a2d946d788fb194a322c4fa9119105d36be89b8aad14e228b4853913914b62d746d78adb223a20bc4fd8cc5212936be89b8daf13d2322c83d4dafa26e2ab45388a2d214e44646d787f2a08b0ffc44c87eb16ba1c5c391904516bd44ee0c88140a2730ccc1ff8433226e28b45388aad1692180c66e89e91226322c1e4882d105e33e417c864921dd44de2fa864319ba34ac4175135969e1e545a94a518a02252402f8a51002144ce1d68f70a253068c0588152a24b22645c19021866644a2004d02100122c1419981ef07fe44944f788ff06c6296c5c180c7220a2d62892cb59160a43e45cf83ff19ba44944808c1316b217bc2ca849921fa37f45c18ea1171944ae352871d0da944962f78890a1db069487650f996b20ccc1ff8899170644ac1ff8899170644945ac48918666423a004d0210b720f040f78f8900122bdc2198ab1146229d419983ff226227bc4f488ff1226322c1b183cb105a20bc67c8173015643e40d38890a2630ccc1ff8cdd0a5231d4896817703020f2c897c36311fe245a896c60f10d625e2895c9ef11fe44a61b19127818e4412892ccdd220f17bc87e4009a04216e40f783c11f1210cc0049106a22f006c4ba510794322a6419983ff214e441c41789fd13f623fc66289151b02)) (q (ReplayFast.packedGroup 6 0x461a8d9c62721f946c65038b4ca35f281c5ae4e978c2e20826a6c63f100a0ccc33a8b97150a2b0421983f31a9a2b9474b87eb13aa274c4ef8d29122a322c43b836307960f2467c882d08e205e40d382f91da13a5e5cb83f311322df4219863f100a0ccc38b8723170e1adc69a84c90f1616a441680f5021627f474b8b2c9a9b2e5c1f9889916fa0ccc8d787eb13aa34a41b18d83018e35345a951af972e1c8c5eb8b86a09321dc82451ad8c2643f281cc3f3207140ee81d8b9c94c71a0c238400994c6203c4298008a3570afc3ad51678efa45343bd8882a29b18242018814a1bb0d3c8a6509385e60bf413f50218d722ec27dccbb11615298e8108b1d100a2c3c5769093162e10cc7dc863f0646168425b84c916261c843ca882d13fa280c6ff887713b21bfc8d38b110482298c7b84fb9961e10cc402882f140621dc576832308ea072423783f507ee469c4ff89bf13fa38146398a9d14c2287486e8fb908661c845898a0b14c60ce48b34fb98faa15ac7dc885f10fa012c13f823d047e298c5058b12a1bb2a745308a1d0f3a1e6c86e8bcf162246a63bb885ea34f073c23a5093a0422c6c5878b19212646962d68b0a99d712dc67551a38d6208ec37c50dd8f161e3c3ca8b151626297e35f872f14bd424e8108b1915da4374588872920422c744028b0f086641943f5863f0c86274c5868be70c3a179c8919093229543768108b1d15da2c644028b0f21fa187458690dd0c8641928d0c5b3161d467e2198f6ca33b1cbc62e519b8eea2e0a892cb8322371dd45cd505790be072418d8bcea0430a948928b77160a2e6c19183f320422e0c1078a070e4e24046948cdb12520a044f68d9f08ee415c0248b3322362baa810cb0517360c8c1f9919d20422d645828b9b06460fcc1998d8315d6466c4958f711c0a0eb4599842d0706278c07a8c55171940865828b9b06460fcc810919d9a5224a48cd502187e640828cdd0571ee1465e0e780d8a32721dc4c55125854a2ddc5cf91250b5a2d62892c2a5160a2e7c1f988991706464c4ea8d292249464e3f587170e4631745c65125960a2e7c1f99124a2a3031c2cd51378ec62e52897c0a901f9448e30e8596a23f187487e4ed1a2a20742152c2a51da1447645b88ed0d7246641028367019e16240a988c900f6442e0f6910aa22b0ccc2f785c10b2e0f2c063912ea21323fc1b150a7a14e2db284ac88b11da0ffc1999094a1eb2dc45ba87751ee22daa86fc77516d53b4657b8ab114ea201419983c116e210cc1f98ed1125624a449388ff122a322c8198d8107960f24417900b99f220b410381a705f20e265e7878f20f50a964028333054a0ffc1c48a9914ba402c579860319ba27bc4f488ff1226322c219913707960f244178cf9105a069c17c90dea14f1afc837500d8eea2be21c4c2a507fe2014199900b086644dc88a900d0c0633744f789e913ea38144898c8b10ee0f2c4178cf9105a069c31f838921ea026c4f69192a01b4454402913716924034853882f224618fc884511587fe0ccc88f8805226e447488a4389807600f452c8389232d43d619989e912260f2417c83cb13de23fc8c7807f11122f3c47688b721ea15f486b8153040e43a28ccc7390dc1447e3018d8317972f2c66e511da1da2014199911f226e28a4536911ca32f2abc5325193952a2abc550516b97960d8a876c5af1551425662890ed22d5402e15283ff100a0ccc2c291930c8619242199197214e42544f789e911fe244c1b1900b0795465e402909513ea465643b9044a32716144028433226e44528c8c77515bd463e015802d06cd46360639118a31717d466e518585461e2c3ce82ad11da222c55e8ee11571460e04e8fb8a2d70f3c10382aca2c71dd45bc4dbd8e5a297a5d1c72d0fe929ee3ba879516f10a96402833317462a6452e843307e629ec57982a50c7e190c3238bab15a22abc2d28aef01ea433c1c18d29122a3a5483b9087140620b2152c3f30866297450c8a99100a0ccc41789fd13f624544a583c9054636f457a85790be223242e882a50d4613c43af8afc9b7b297450c8a990b7236f2855c13d027e06340ec4dbd86660fcc4028433105e27ec48a83c9140621dc4fe88ff1b02408c16690aa94f72e8c58183c114f618fc3218af50c3a16942f38597037202fc8a580e702cd29ee2c28ba322d610cc52e8a1b143220141e0882f13fa27ec50188ff10ee45bc568916315ea36f457783ad155e29ec08585a71da645a26dec333100a0fcc21989150796053c0a583c91c1636041b182f503ca0b348c14ba3a2d62e8c6de50a1875a1fd2837c7331a6936f6402833320de36f421983f3064611bc4958929124e23fc48a8c8b06c6360481983cb105e20b467c8173040e069c321879d0f1e29c455690a1179d46061d68a0a9b7b20141998b5316c62a145208ac11b7a190c2bc85f108660fcc4fd894f122a252c35183c9054a17441518b8f09e21d7a837c5b9230246144fe89fb1406245443b918920dd42c649e84baa0df23fc402833316a62a14520843307e6408c23783631b020f2c1e49033063602ac103906f216146162dc8805066646147ce864908660fcc191882d08de1e743c7892b125223fc48a903306c636041e583c9015605cc1038c52a30b16e4402833316a62a145608ae508660fcc417882d19f218fc5578b2d219e) (q (ReplayFast.packedGroup 6 0x331448a8cdd0efa24641e5877b02ee44b2462cc5f18ea23d46a6900b11f62312805ccdd0c1a20143be860b111623b41ff87650bf60ccc4898c8b212a0f248db80070559231647a88c519b923d66a68c5f11e935361998d4d18dd317e3ba8805156a317c55c872d231224ac35b88ff202e314262fc7210f2a317c8dc48f58cea23d463ac9f510ee462247ac3ff100a33748988919222a29b21fdc38908662b045208a8507f60ffc402833311ea27bc4f488ff1226322c628836320660f241e5882d19f2081c06781a705f2224c03f886111da41aa47ac3ff100a0ccc66e860b0c1a31d4445885f135e23d43c18a5b11f6244c64583c9079620b467c81a705f22f3a47ac805066623d447f90b706c6033c87d48f5900a245c4fe900a87f72d4c5608a41150a0ffc40283330cea0fec4f789e911fe244c6458c5106c640cc1e483cb105a33e410380c70156069c17c889300fe21848e888ed16c60ab42e588f487f72d4c5608a4107fe201466e911522610e268df83ff100a0ccc33a8a8514822b04219882f13fa27ec662891519ba10041e483cb02ee14a444589af110e23fc1ff833314b631441b18783040e02ac3a58861208e42dc896427182520024824843304e20fec5628a89148a0ffc40283332072192c326891913de27a447f89131916314481983c9236e20b410383889233193432583ff100a0ccc66e877d0b8217fc30083cb10be24645e78a03236d40e613883fb158a2a2452283ff06662d9481c89ef13d223fc84a836316aa031c8e8503984e20fec5628a89148a201433a9131212a249c81c509587fe2014199891319160f2c8db8cf9034e43ba83dc76517210fee1ff880506661cac53389d513b6274c6628d29122a26fc6458cdd0efa463c1b091b71e661dec3b2820707f60f24416879523090fee799833307fe463c40288292372220c84a88e50b820fea805c3c90e8e20b2138cac114822a141ff8805066619d4219827111f632944898c8b13ea0f241e5882d19ba0be40d385c121e644c2138cb9708660ffc44c8b7d15822a1431f833306c6031c8828b531b062b941388aaf165909c61ff833306c209c41ff833306c6033c6c18805105a33e44628cdd13de381486948c586660ffc2c6c58d06c522ae3958a6718f609fa452c14f02960362138c9fd1c0a34447e382710fd51d3635186e082530024462874d16062bfc452863f109a297454c8805066619d48e3843307e62bd4325864d02522bcc2bc88ab11f634a44898c8b118e24a41e491b7105a07b42378bcf0f1e0c8483d48ab87e610cc52e8a99100a0ccc1b1907701a6033c5688ff315de402c7028fdb070620b407e8a03115621dc444831d08dd402e219892b13fa11c48db8ed0914b0fcc2198805066620bc4fd89150796280c43b89fd1c0a23fc426867506c611c406381730156066c81d8af301a62b440e88ff3117e2bbc45280fd070533c63b18af88e9b23144028333001233c43a68a8d15922e6421983f32015427e6968d828e9b474c42691c70e9a35366948d2192524622094c84d0c4e40ec2d28d2102521a72690c84d0c4e40ec2d2869d01720634076474d909a20141998d210c9619343a68d4d236210cc1f98a07230e0d8c6c18a79156a24ac49380cf15be38146458ff3105a3f6c5934d4d86660fcc1b18ca3818e40ea3a6c64d0c9640cc42688050666319c6a68ca30af210cc1f991871b0224ac4948927040e232448a8c8b079246dc416874d0f2a0ab453e8ab9213d328e4028b4f0866461c3ca8ca3124d3536199884d1a99348640291af0866461c63389271a422d7a8e9c3f308662b04542884d100a0ccc8e38b630c9619348e988fb1a52244c645892907920f2c416846f0b960be418f88c7179e1d340f6907aa3a721341f98ac114822a141998a071b020d8c5be820718ce35345c38b530af2360c0678ae51fe62cb44f1824106363f1c5e7890910ba1abc4a751d18c26165a866c763165533c6462800919e246fc5cc4cf1a37e33c2813c84d20253536313902699e32134402833308660fcc678882f16fa27f450188ff1c0a37fc43b8d8106c611bc13a826f1f8e2cb45218ac31fe61fbc572872d01a62e1c5a98db31b4235e45c748c5900a002433a8d4d153229745808aff0866231441791b7105a33e43c5878f0f2a2bf457d90cd14be2be285dc3c921761faa866c3f306662ed44ea8d29122a363c1e483cb041208440d390cc918b0fcc19989fd13f6280c47f8d11122a21dc6c78363176a0f241e5847103c20b340b9819b024208540e888c511a1473e4a8856ca39b197c32d90a8a3972be48e4c76315f9402e8059186a377083c13e51b9813a026c3ea51b7900a11143ce882ca0cb430c1078ab4892b471405080a5092a1a8281dc6270b2d35360048d4d173240ec21991b69a9b41246a691b9086646ea824d049237e2e5a824c8050866419441789fd140623fc82451c78c2e20628e2c0a1014a1a7a8e1c87b009547062b6805f12b143a619983fd21d12fd65fa88829ff71adc7fd513d8d6e44f28dfc8050866461c8ded01b105d46ee6528d2913be24a48dd51b99a9a10cc40291bd0f161e3c3ca91b7237146f641689fd1406344443b91bb94ce40e28dcca6717222e245038a5f16fd402e4958929124e23fc48a8c8b206636041e5900b079146de4ef91b590ee) (ReplayFast.packedGroup 6 0x1ae0359236a04710c48114d6d900a111c79b406b8026005c00a806b139e35b41a68345240e01a403380330062490c50b810b0b4a108409c8693103935b60098017002a01ac4e780330062490c50b810b1ada16926a7c79b1a9d3ace919847082f711d40bd846e944f212441f406b80d60cbc75989d317ce289c46f524b9b8e11ba922cdc708e1289e0359207085610e45278843109248da1b5c017002a004c35386a513821ec451d406b80d6492c5278017002a004c1b58eb313a62f9c645832f006600c421c885507061a4c5138141248901ae00b8015002618fc0128eb313a6322c9258a4f1b96270490387e5103201ac3ac84390f1620ca925d207002e005400980250fca01a401b80350dca28dc3b189c1249a493c40c806b0eb21d7c3dc83d9058901ae00b806b2495493e00b87e500d620dc3ac855b0cce145a926d2070fca005c035881b104220dc3ac924b8ab6177428b52498cce25ba903c017002a004c90352478cae210a922c9ab2487005c00a801306d649064e4923d806e00cc2d8923ca40f481c4e65205806e00d49024eb3802e0054009802506d627243f287eb176a3aca91bd237146548fe108840506c13cee2248f3b105948de00b8015002648da91ec59913a148ee160875aa473005c00a80130bde180c70989d0a46f0dac91ac9c90b5a29ca513c0f506fa0dac019803102720eec1a38a270b4a18fc7e45233838a03d40198031023e04e450b523188720e02917c8051cd948b631f85aa9d671c5c7598a36a44b1fe46c2521390fa012a7bcc5ad1465326e0e181bd07d5319e019803103a606fc09b4a739d4627421b5c36b143e319c539834700d2019c2138f79193628ca7bccc67002e005400980251ef2286c904c73f244d480646582129ef30dac50f83451446319c539834700ce01a42138f79149e289c402842d07e23a8c515832f14222824191846f125624a44938e05122a322c1c183cb17b233e479c80b10b5e3f6a633d213002e0054009802518ce1ccc51d4c6786d6287c00b801500260ec44ba92130fda1c5c1a28a23068e289c216832f04820e044868c2d0e7228dc3528d4318ce1be452789cd0f16480441f4c6787f20c8c4f18a3b18ce4822909c7e5002e00540098eb30fde28dc909884d2447483c4e652139d4628ac1b58a1f002e005400983b3244626aa1b5c017002a004c90389cd06d621349128a1724561fb4909522b80ce00cc01881b2a4531aa4355885aa44f01a40188035053a0a841828328a44b3a8c5158013002a005c90389cd06d62134911c5af14650dae1b587eea4430ed43f9436b8e2e004c00a8017240e273419787390e7e1ccc3f98a3712ea2624012820f10360fc41b58361144624041208cdb243f0c8c13c521d848209e290dc017002a004c907520b8e76482a881c0330062440a90cc32313d90dae1b5806900ce0d3421041b3828204f40d981d8a42f005c00a80130e5a28dc90ac7630049484e01b803100d64526275914909dd48468cc8a36a41f1dd4012520d893a126c5f652078fca00dc00b8015002600d4903520b804a48263ba8a36a40f0094902c7750dca28da901c8c713d147fe2ad85ea9ef33de41b591fea403211c033806b0cce19747518635103147fe42387f2a3fb06dc0ec51fb876647e60748374a3ef107420f80729897206c40c841d083e312a67bc81b10321b840cb8cf6a3eb0e0c8f9ce950fc547c61738189085147be1f482e107dd47b61fc8fe8a3d706c434d51e985ea079415551e786461cac3ea51e58fce02f41a98046a3c710340e58476a3c30e0c8778437111d477e3ef8360a3bb06dc0eb51db88a60f9a8ecc30910162ce28ebc7ff23ab0c2459c49cb9566006c00c89caa3a71aac19a894ea3630e9c1cc518f807e217c88a51858cde1eec42251318372045288ec6c10d86270288ac54921e706b45e750ef87060bec1c240c981920cdc1b14ce18b2e16640cb8ce0a1a71cf402684ea97f71ab45fd50958dba14da835c7290fd5412600d801d0085411e325856e992f325c89550398c9620aa805c5b115bd35362bc85d498eb02e407648f593aa1faa0f6c6270c262d9a094c009025209c457f8433100a07b447a8b0118ea286454c83ff066627f44fd88ff198a245466e877d07920f2c2fd860b0c1a1dd43b2886b11162be488e8afc91eb07b452e8a9907fe201419988f51a9a27bc4f488ff1a22244c64583c9079646dc67c900a9a9b297450c8a9907fe0ccc66e877d0c16183442f8d4d11fe16326a6c805122e27f41e591b719f2069c5e74919986a0d8a47ac1ed14322a641ff8805066620bc4fe89fb11fe3444662891519ba1df41e4860b0c1a222c4688d4c83db297450c8a99100a19d448c8b0103da23d44fd8c75905a1e2c3c7879515fa31d457d4dbd83c20b341564c758d7e1dd46de8af883db286454c83ff100a0ccc0f6882e92332bcc52e8a1915320ffc40283330cea31d441791b719f223d44ea891913de27a447f891307920f2c805c1a71126233c6a6cbb506c2078416682149233297450c8a9912321dd457a91ad15f131d61ff833303db27f44fd88ff198a245466e877d07920f2c3bd877502ee222c89688d10b8a23240f6821506c1317e3928af8918b16c456843fb8ca62aba1c4c1e3042909c6094800904e20e241fd8433118923d61ff88050666)))) (q (q (ReplayFast.packedGroup 6 0x207c5118439149e10ac7a0481f80ce287c0358033002e005400980351426381474a892b13be384c40f8a46986348f44d54a13802e00540098a131256344461889c91c27019c50f806b0066005c00a8013006a0ddc9248a17075e25d43f587291ae228da618ca2307020e0c07a8067143e01ac0198017002a004c01a8377076225d41208c55147529ce2fd87fd1029284e511838300ce287c0358033006a0de41f88eb2903f0ddc1bc83b107e225d4237832314850b4e202903083a710141b0806985a611ba033c81f142e074c034810900ce00cc018858b827247f42d24069802e0054009806914e5024e301922480d3288c0348a4f0872074c40f8a17066201ac00b80150026024c3eb88011382162c3f38cbf24561afc51b83b5131225d438e8c310f2a290a2c5c1d31466005c00a80131ef1024e0098015002e288c0348a4f0872074c519806703b2207c50b8331006600c409c80f50706242470289fd105e20b431f8f791a4a074c40f8a172456293c511833100d6005c00a8013076a1f9c2d089750d4612dc4a78093138232fc35f8a371312083c38e858b189d024e3cf84c9147501a6035881f142e074c03381d900d21f9c01b8033006204e42cc80f50b3e28ac0098017002a01a4333896f03a628cc2f892330d4619bc04980671f6a288c0358a131c2625c422a927507de28fc364830f06161c4c90b8f798b5a2722709c331085a202c8fa4da985820fba509c6a30026005c00a80690cce25bc511833114261adc35c89ef131228fc4038d850fc6253c4e68e9513aa0e0c012922317862722509c6a30d7228fc40388c880d301a45098da9148e211c63b8843175a16826d4cea31456074c7bc468d910e1636467821486d7152437b406983a6019c0ec835900d2005c00a8013139a10a46d481d31466207c50b80330062005c00a8013245604e407a92350812207c50b8a230662005c00a8013076a25d41c18e051256404401241d380d2019c1ac836b08521a34527865d103e285c0e9858d1b53288c0358069002e0054009842b085a25c41f3926d1089074e019803103a6042409c458d8026005c00a868d149e19741b589cd0812207c50b8a230662284c2c687fd12de349c2d080f502120e0c7028e951256277c2378da9107e2eb47a04da9802e0054009884b139200943e787ea8b1b288c1988013002a005c1b589cd08121a345278cb101ea0e0c4eb89090bde34a4709858d14551a5e4948693998a3612346c013002a005c1b589cd0812207c50b8a23066228445048033006210e43fc868d070603d409c81c508e224ac49388ff19160d8c4168cf9089602a47ed468d8ff210245088a09004e24247028cc51a5224ac4fe922506c249c4238882f105a33e416c852902fa0bcc0d08bfe86d7207c50b8013002e00545118331006600c41b58a4f08721a5c31f865312de200c34686931a26438c09c4d738fc609047f2468d86d6293c0098017002a1a5c329896f100618fc5118439103e285c19880330062344c4fe8a031c0a21dc1c180f5027207143468ff508e11a5e511836b149e10e440f8a170026005c00a8331006600c46d4884d139200946b987eb13a6277c5f38877070603d409c81c50d2e49126d4ca2306d6293c21c881f142e004c00b80150662169407a8383121a3a5461689df0b4212dc26489891b5227245e18a429b5301ac00b801500261fcc1da87ef0fce25d438b86a31b51319e18a846486d7207c50b8013002e005451183310cba212441f884324160c541b589c918ce4844097810924ce1a7a908ca13006600c409c85a903a62eb2633ca23062a207c50b8013002e00541988033006204f463380f501260e0c3dd80251d2a26244ef8bc286d7005c00a8013006a311c1da8975249e1a8c1b59210a417288c0358067002e0054009842b085a210c42089710cc2198c32b920aa4eb0b0422a83eea49f212c3f78717107e1e2c618924ea4e7102421c833113fa280c47f8e0510ee0d841c0826f24e1471e42691c6a4e31024237526f858e0fb287bc20b21ed410e20390429b2310b46c8526d861e024c3db82c6a4d71e3c73a5241905e33e4327481f802e0054009881f248149267519248a4d303d465852678aae024a91cd2391465207e40f8a331d4616bc5155223944601ac0338017002a004c215842d087225c452788471082210c333866f0ce2482e7da8093061e0fba40fcea31456482c2f780d3022e288c1988359002e0054009881f06c634a49118a3724c6213442589cd149e10e43fc90cea4c71fcc3f7873b076d207e00b801500260fc420489cd109a207a911c359002e00540099223022e498a905c013002a005c93289cd0812045c511833101a60d8c47f89ef2416212c9128a4ea4170d6400b801500261fcc3f7920b076d499608b835924c721343f987ef0e7e0eda86bd0d7179d49861318714a4bf17bc40a47a58f4a223a92eca3b0d6e1b926b8c037006a1c5c3918d708897112c1c181ab105d496e0558150a4b30c2c1635257889603e41c15255a1362702929c73d0dcd246e435891aa4a30054009801714e5493e6fe8a3aa49b1d9401252498b6228aa6b9c717006e00d4392871f1ae535c66b88a3aa2cf1ffc8b352438fd648de46389d2a467005c00a80130af24922672c24119ca299a618c2411861481e3c686ad196d) (ReplayFast.packedGroup 6 0x38d631d859497e74a844fe92a315862fcc55988fd25362b1a5f9c63b0d722afc72c8acb1c6a21245678bf31b9538d631d91c5251638d2952c1c708e14a8e95089fd0dae23f45638e5915960294050863b0b2a206455585ad15862acc34d88491c6b18fc71a8acea5431adc55d86b9157e1a8c052809f1bfe4a8438b86d72546139a950cdff0d6e2aec35c8abf0d46029404f92a109da4a8e25b86f70f1a2b0a950c6b7157623f4563871f15854a7e0b283eca53b10241b1529b97f23982719c877205923f65618e330c7623f487e8aaaa53302e42d352979ae211c294ac6730b4923f647e8ac2a16b2fcc85a8c2d13fe38d2949c48f096942d6052809f09de139c38284b713b22aea71ace351b9620ac55f880525262a9a5f9c0a50142020c040808500ca18fc34d8ab30b4216943218bf309263fb428c85e70d8e02fc4af48fd91fa38ce55b8e330c76020c04080850eea1d8c5658abf109a211c41086bf0d8e1b145598acf07e22aec4af8e35216a276461689ff245e2a9c949863f0c86307c7f652938d8e1b144af87e501060204042882b1066200c2158fed02ca397c2f550b5896e16842d3863f022204145518a970872073c497883291fb2b0c35c8abf216a23f2948c1650bd542d671987390fea1ae455f86b7157618ec35180a5013e21344238ab3159e42d454d8721064613b425b88211b720fc44d1887708de367c21c9060a16b18ec0418081010a0eac1d883b515463fac54b84390662371c85a4e338c7638cc35c8abf1586206447e4e338c7638cc946528f9c0220b2946c81915954a2e32e91c4a513028404f83a5027d4a1e34d8ab2a50b03a42cb52838daa1f7c1b2528189521d642b08496a4ff0d1c1a2927d87f22c7a780c4171e0149ee58f8b471d3a2cfa93cca0310ee11ba93bc39d1c260e6a8a3c42d067227b48a383c8a4db0d1c1b9926788261054039525d86a60d544e7525588aa1ee442252518e6a3262927c8150ef6100c441524987620ecc02752459266280291ec6bd0dc948e63ba8b269c7b15fc71e5235868e47e2919c819146e48ae20c881a9fbf176c2e881a502ee3f7a913c88511fe477c36a5223854e1d3a90dc2570e1d485e5958765165948462618710a4172a8c00d8019003a273a904c6bb0d7a273a902cbd718aa070408a4a2f945e19dc40a4a2f93ea21dc51751ff86920d2c34851f7905a33e451f82f3179d3abe5a28eaf16614796511833b10c1473602f89b10f05443e36691dea207110c5ec83810f16356a879c0e301d605a2862d1ff0bcd42a61988380a093064c07650318f1a2c527decaed16262c1c58b8fe916113e96405894e98970c845ff40138026312a7bcc01323ed3b2e00991cc9d93004c8244cf7802633da670c01319c13b1e00991e49d6f004c8874d7980264312618c013215130460098d788113004c04440878026021a021c0130085022e009808a808b004c02240478026011a537c01314dd293e0098fbc9477004c7644a3780263b1a519c0131d6d287e0098c1080e7004c0394a1b832e062c1f54a178a5a145a194c2e5065126ae0c481668d23004c7d2406b85be0b12019c0130065019e0c58168806f0cc476587ea806b14fc87940338f161e54537898880630dd41bc83b1045d009e35f8714802f082419a8364802b044c1cd401380ce005c00a8013004e287c01883a7074a30c44e4403180d6009e0338037006600c400b8015002649444d589c90b6216b450b8a33021604e40138a3b099216a434884e6804f00d451b8017002a004c4d589c924a216c450b806722060ea44ba8729041e1fac4ea8d25004e163c89549aba4a2019c5278a331356286c1d59208949f019c2d78a17075a3de24d5c9ab006a28dc00b801500261fcc4268a4e935700d451b820f24a2019c00b801500260eb44d580d320622624013871d11ba24a4902802506460a040928476a40b005c00a801307e2102463c89cc97972f2c62851f58d7e1ed491d50e38f622102818c733006e00c426484ea942321343f74a09880a08441b441af829a10c40d7420d863e083413c4027806a28dc1078d251a5244ac1b4836505b6101c01a8a371422009c293849b1412220a7fac64d105d3f9608983a09dbf3b7c132406b80d6287a76fc3131dbd3ed63cf8e74941328240138337066a216a7c7c43d17fd3de6881806680d701ac7c74eb38bca3a8e2b18758948f1edc3358844947f067c0d0882e806b00dc01a86e7147e1ce45234e13862209924ccc9990fa928fe01b8035147e49726b8ccc51251290e11b83a0947f005c00a8013148625d46b88037006200d401283230fd6276c4df8c2d0dca1a8c35c8a3f0f1a1f5477886f68e8f1d1c1e44a43802a004c00b806714860ea46184a438e7a489a177c2fb05dd28ae0f381df06c10bbe177846e94470cf42be894e903f02a45f640679486207c0098015002e019c50f8a23067225c45158eb31399293e90d89cc945701ac01980351427105c1bc481f80ce287c511806b006e00cc00b8015002600d440f842d12e2284c1bc83f1082e273491c8a2b102a486c3fd9255146d28ae5098067143e004c00b801500d600cc01a8ea3145628cc1bb89ef1a22384c52383b30b5e26aa509ca23103e10e45278013002e00545098849139a0094759c017002a004c3b28775240a270435c8a369427)) (q (ReplayFast.packedGroup 6 0xdc441052c1958e361c1c987eb13a62f9c4ea8d29158618ec4888a970142027c0418081010a4b0455392c315460ce4216838301ea4b1454d83af1fd60fcc1b180c702714b1655189df10ee371c90c52c392222a5c0418081010a0e941d48feb140e2a6a960cac71b0e018456787eb13b6336c5618911152e020c040808525822a8c1d283a9069a114c7f58a9b041e0c8c13c823702160e82960c3930c764a1c957c059153d246e48d8410a50f4abc9438aaa98b7316c27352af86622b1c6c387eb13aa34a431d8911152e4b041f892af0b2d4b061c992bf8c76208295ec0e90b35361e6c38ac6a577019455985ad0c764a1455552b981d20de295bc0f519014ad61288398a56710b46db491192222b0a6e6c47108ee0bc4192491192220184567863b1b9a368c5635289803e07c451951c586620e1274fc3f11a7d373603285b3156536d63d58f7305f6294a6bdc02101d90a7e7008832812b38e4416406180c20a7c04a4bbf9a520da214fc63b06fa019455988fd20c216bc555859509463a7a04ac29f00c201945598ac7177e2aec3ca879f0b662a5c0858094941f0b5416d8476812b1c6c3f589d51a523494050809f012a020c0408a0f010a04e409f9289018e0ea47f58a091536083c89583690a4e101c2048f20977f2b1c0308065156616cc8338a96957f0e941b9490790be484a14fc061120e1c5c3658063157e2efc5638d7b15761c7454d83ab1b6a0a7c1194d7b977e385c5634bbf8e2e23f4394871b15362efc55d4abf8e2e028c04f8abf158e1ca438d8a9b15760e8c6bd4abf8e2e0012529c6a50df1241e5298433154e241c0304a5394a62b1c6e68abb0d4a01841be9061157e27f45018dff10ee1be411b890700ca2acc412808301022a9c231916f153e46c61a291b094a7018447e8a529b9b018447e91c5153637345638a538fd6274c6458a52a55b07c411751c580c22afc4fe8d1120d62b1c030806515662afc501887706fa2b0c19191a720c12afe47e8a53a45e4712030c0651566294c04a8a0f154610e40308a9b0c762afc4188abb1c2e2b1c83589d313be322c5f3887710664ab456186470c9208f41918e0d8eee223c0bd8c02906310e4352871d048220c437c4abf87262a8c55f8a0310ee18ec21c895f15852afe551878b0c7623f4561878f157e4acc70688051cc62a9a959c3930c7601840418825010223f40428feb02522a9c3ad882107b21f9a706c081010602140328ab317e638347f652ad8102020c042806515662fcc7f68439215248c454f87db1c1b344c31f8e0c9acf09044ce406180c22b0a14fc0a3013e0a840f8829e97e7190c6b34061954601845638bb513a62f9c645843917e621bc7a78832a50f2b1c032928697e723f43c5879515761cdc69a406180ca209447e80a30142027c0418063010a18ec0308bf3152e0ed40a092ad19da326442987350f8e1d8c55f875b10420dc420b90d5052d2fce0308aab024701942d78ab280c318ec47e80611a021cfc3fa83b50b2e03b405e87e680cb2b0c0328aab024643f455b8bf312214ac60be8470a55f031c1b180e9153d4aae20492a986620d8a85ac2c51cdf1f1c3ad412380ca2aac30981229bd710346eac60d1029255e43b847680cb4aa45678bf315961fe40328585014a028404f80830102018c03080850c7642d434d8fed0c7e17ec2bc8deb12ae344c4178aa302160e9409c84291e3237524abcbf3159601949548acf0ff24aac56380a1014a18ec34d80810106021485a8fed0bf615e46f589fd13f6344466289570fd6361455d87231cdd37ae31f8585014a028404f8141027e031c6f5859f1546344c4fe84e712ca12642c852aba5522b3c03292ab087238bc55152ab81422fcc56592a9159e18ec052869b0c7e1fe441789fb1296331495552ad8142027c0308141027e02e407852ab814218ec05280650d3618fc9548acf17e62b2c3fc808301020214717865308ca3fb42fd8a731b0a31ac6a683f1153e2a9c0a18e3e92af029404f87eb0e2e255a625c31d18953f661cd8fd9073d4aa605280a10c764a9e32e869a9cf739ec2e852a398ae11927aac79d08923dca6fdc0d306d137b61118378892b1eac7b9406597e62b2c47e80a50142027c041808500ca18ec6f68ac7092a1a6c425865315863d5455b8e170e721f1c27784a50a2e1d946fd4f5597e60e4a706c8fd0bce1f9c1a38e0c9c3b102c2374bf3814a028470e8495109a21245638f5517e54a8628a85e4977b1cc45de529b864611da945cc8d1ce92fce56788fd17e610e42198aa3238b38dc55350b5814a0284329869a9c3b185c0914bf3959e2b0c70e89fd1a222fca70ec8fd010602040428dcb105e20cc55f880510061e2c5538fed0eb6185c41083dd199d2fce70e87ea920f0d343f388fd97e62adc0328907252618ec47e91c51566197456790b5158539661bb80b9146523f647e8ac7120e2aac050863b014a3962943c5ad1565471647e8ac7120e398272cc5ad250d38d616a846e903b212440e495f8f96492a483c63b1c6a123c2cb89070d8e257c05c8e590b4d0a2e1d0828b073539665f98ab7010a020c040863b0b2e38d424789070d8e257c0718feb0d4623f456386bf15761c6c24c87eb13aa349436a820f1536018c11980a3013e12dc26a8eb9046e0a6a6b5cc2d1ad5241e55f8bf3120d) (q (ReplayFast.packedGroup 6 0x21042b187b90ce23fb23fbc06107e20f043fb875f0eb20c3c9a687b70f62006c5af845b16463fa457a896f87621fca3fbc06107e20f043f286c70d8a1afc4b78b5f269a1d7418a87b70032116c0df81bb164603147f4836f0fee2bd29a7c6c7269b0c34162534b9682202c5b1534980c218849a3cf7910354d160308ee319ed4d0e36f86e709de1af4026822ca68315642488516a67f008c28882c6a67b018428680730c32055c2f3533b8e6a1c3a632c73718c94ce608883a0a66f08747d753358f7a2112976c1b925d94cce0c681d6a663070c997c1bb0bcd4cb615d875a878b0f142ea532b8cb63d62994d325162d4c9e3cf8b14a64b4c14588532387f229ca990c6a7246d4c7e46988caa63b202c2bc894ea6371d8c588531984820914109531788160c8423753158eca2c528bbc9df10ee274c5f389d5122a33143ff83f9067231ac3be8fc707960f2429481770eca220c17781e522ed496e2ec85d1034e496a989c10f010d4c460df80c485230184148804ea61f253c867530d93f62f62080c101010d4c2e0e49182a613110c983c94f13f620d2982c775163507ae0f582aca60734ac7ce53018f3e20c297fcb0906722c1a97ec52f0a314bee59d820f15e14be658483f91f794bde0df845ca5eb17b42f2818b02cd4bce036863ca5e32d04977c77516754bb605f8166a5d7018442190d5107d4ba65838ad316124b9e2169044a5cb1dd458b52e380c2006476452e1a5be2d3a96ec6a525b94b7e7e48b6ca0632c5c8188b12a5bb1bdc38e92db8e322bfa96ccf2f169617ec5ad44db89ae136c29b52d78aa214ac2bb52d5884a17b42f2818b0a6a18f2968c1090b4931a612a839883b707640ed818d18d14a060c98428a40f0eac1f781f904c94796186875aa3b7281c6969186a263116489851578cde45363db883ea2631ee4420511d862a1f0a88ac0610036007400c89cca21713ac27685310969440e43b8f6ca1ab06fc5d65097893213aa31dc63b164d414e02682a0a08f0c4c032502f8226169280cc5af15a901960308064a00b131c5c04fe180c219c47e0801b0032482c022804307413f262d78ae09f5b0ce48814a8b8e42481a138c26d04e104a64128128854b0d6415245038d8a140a3e0c35115151efe030818700e518de3df80910f8118ce319806f0c6d3e563ef91e484e320941384ce58e463392094c359025110063ff8400854b20941524ed790024012755c03d2031140e28192809d0b1f947554e83947240ba730c3c11f9138be3ff914c9c37202c8ab4db9900e414a698c5631f5130c63568db8806b027401a4bf99006411a567c03f22292b2e3618fac958f20147ca4ac3900a3b5a4f5c6c713d52aee3d88026956f0d348ed4ab385a2442a555c30b21a901ae0f9806a954702fc8984a9b8d7e447254bcb850eca2e1a4cfc775170d23f6030801b003200744c4463b8eea2cb2263cfe11725048e26380a0814b01843dd8c3f01021c42051d097172102860308019003a006c537409f960209645c4408180c234c2032c01b186101860328ab300c22adc0408739158e18ec7304085845a1b92040ce1b0101020e1918d291252367a040c065156602049688ac681032a8c0328ab300c22adc0408acb15863a1455580a5013e16bc2768a97096e13247b88abb20260ed44238a9b159e1c8412084391d06267a040c085010602040518feb00c22adc0328ab311fa10245fc86e10dbe2aac10284990c06048c70d8aa30662373c47d890311fe2f9c43a89ef0b5a205456387d90b22031c0504e1b97f22aac0918a9700ca2acc7178e1aa5a7081424c86e6a5a32fe473052cf885620b231dc63b00c243f455b52cd88863f1a5fcc06117f22ada051c061156e019455980a3158e3a1455585af152e4b2e1d98f708147019455985b301454b2600f822314654b1e2048dcea58b17d463552c38872090485452c187e200da95fc3530fcd4aee3b88bfea55f0d342298398a51b0d1408583a50739418600f80ec9c2f0d145198e59003e49da679c64719e5028654b80a1013e04e40a0906101ea0ed470b83851536090455d528787f248628a0c73b154d3c7621c8c411a25393e323856e9c9303a46ebc3af06ed361e2048e489957165c05c85a4954f0ed43fa4a9f887242a21c9c34d197d018e11b8caa80c318ec0308e4f251901860318061159e211c1c949119ae2486209bc4911c99018e9608911152e028404f8141158e02140418081026e3fac0318aa31b0e1fac4ea8d2911fa031c3f3832f069a375c1b14137958e2444051d2bb152d018e96083930d96018c0518137085610b45539287153e105c780834706e60c0e0f9822e826f0e4c5638d870fd6277c43b8ac301462a6c191846f07e24afa051d2c3154e028c9638a9e81470e4c0518237158e4b046c387eb13a62f9c4ea8d290c76244454b80a1013e0cc41c280f5228204da051d2c3154e4b045638d870d96028c04f80830102018c0428297040a4abc962842b258e3fac1198303006e0d4c78e52c7872618ec02c52af872618ec19892aea58b027c05192c1052e08149618aa707262b1c6c387eb13a62f9c4ea8d290c76244454b80a1070603d409b80c706ca4aba961c393158e4b046c387eb13a62f9c4ea8d290c76244454b80a30142027c216833907020e0c11b80f5052e04dc1028d8f153e) (ReplayFast.packedGroup 6 0x1a42a2cc1bd069a0fbc7a282e1058d515e59f942f8eca2d02a00c70b0ce219bca00883b106e500c7f087e50141500e338866f28060984a1787e5069e50e438a542f84c20e84a17859f1595500e1a8801904c24ce2a00c70b0cde19c4a00811106a2006422c9382a8031c2c33786712802210422c94031d92293c05054018e1619c43de8fc128061a42385c70b2802515a385c01f28261c2c22c845b28091c2ea098351108a1c2c99c5401a8022114a1b8ed5287216aaa00c45908b620e4a0194052802022c360943f072e1c52a00cec92801515e421883f08b650dc5d685a8a8ab042c2d48f41107e116c5d6545387de0c2c1d054518d761b7aa27c2550741513622c845b0039512e2cc8a8f01d951260858aaf07523f04a23c255073d2f6e39b84c317b550ee1d4943aa88b1a2c2ca54438cc2289aa20c765163550c6a098671286150fe00e84cb27b950f622d810d074150ee22d8107073d40565ae901516c150e62678046a86f044c9f0543592fa50ce90a89c0a863504c3378018a85f3f941d0933927c250b69f5941f00853f9622d8fe4a85710242385429a26e2e6aa13d0470e212ef635b8bbca84b1d945d05423970650863ba8ba0a83f133c38a541d98aa04449f5541b97ae15547c25415a82a2e6aa0cc019003a2712a0bc56303860c5400d5415a8222e52a09c1110b5550463b18b82a81f1ed43d992e2a81b233c443540b8eca2bf2a04c67102261c2c2d554078a2a4d52926d24d1381501626784d10032011aa01c25f0d86006c3dd8f60a8034e4c05087050b5535e61308d790b554ffe3958afaa7fb31ac1e593c58bde4302822c3f9208a4f1449453fb832a03ba9fcc76316f14fde9718459208e21129fac77517154fce3db8844a7e30d141d18c68a7df01cc9f6c4b30b294fae36186c100854fa6077806d045d4f9e39b8712a7cb46a42cb53e384c211641cc53e18f761ef497153df84561b929eecfc10b554cf62298844903f196499e42cd83be0bd4166881e9a6734cc34453db86960d244e247a58f4e1e929ecc0e506e94f5e12c839ca7ab357c04053d38bf617629e8c23704824a34593531f8bce17940ae850d00e543e620482ef08de0d840e9826f103f092c98f82148de71fe421c86f30d5e207a16ac4090ff224ac4f789fd24e211c46c282d523ee05f487c53cf88de34b41b053cd875a0eac0274f4388323d0a40ec62710394f2e4248f40a3bb1a848ee8698a79320244038b36a78f206c40c862f1ef1207e2048331105a27f44fd8a0311fe3814662887707020e0c6c281d306c628ac0c08529103d3a3e3cf8e8f1b654f166629398a7870c8c8d353c187e2086c1b953bfa33e406c5f94cd5940e1a9466a53bd90160fe42198c6b08e211bc2ff860105ae217c8fb53bb809e139a9bcc42d26f10afe15f801aa77328ec41052378d5a48da9dbc7bd10814ed6356938aa17710cc85d53b387da06ec0b453b1873a11929d7c3e707da115c0b453ad8e5e048a9d5c8212753106c9d3c41900e54e9627b8bfea747206c20c8a3a9c6b0dcc7118378936b20b467c89b485af0b6c71a406985ae01a29d0c33b047248c29cfc16900e606ec20c939d856e0f9a9cdc7eb191a48ba9ccc5b9150e31fa9cbc0dd0b2d49269248af90e462de2924c71b0e522bea030c061249149b6030926ca4670184919401380c2004a7bcc0611ef13b2e0308eca9d9301847644cf780c233da670c06119c135e60308d7898230184608401b80c2006a00cc06100310076030801c9f8301847e04ebd80c23af251dc06114753b360308ecc946f018451b4a1f80c2287a61fc061187d013e030804e975b01845d6407380c201ca033c3ed07ce06ec03353958af615f45e9539380c2019400c801d0036011c3894def875237ba9c8c0610c3e186c039538f81d24e360c88596a7170ccc91bd237178505164438145112508ce1738232a7130d34658865d0222044c42285a10ac24b8c9b3830f07de06240b45387875240d29c2c6bb0d7a27229a3c061268d4406030801d22014e0e420904707414e0621c8b9aa6ff1f7c1c2537d964a09045b6537b88720e0a9bcd1770fd5499e0309266a6ef0b9c4aac197084d03364a8895312aa223c42f8243019a21829bac42d22ed445e030801d222d4356030839d0e22435438753738eca2e129b8c55d26df17b464085e526db062c976536b8b4a4da605c8114a6cf11541f3830f10893d160e18f449a7734ec895536584821c74352820f0daa26344cb8be711c632941c0827908ce0d829b1c7e50e223e0c9b0c31304c546a603086250c5201ca7cac323234e2ba41d9872708de0fc40bd8ac9151a2924352824123522d141a3923506e62d5c102827911ba236c6928c4d17ce1b5437e83810eee1de423d88870fb63e528d4c6a51b2a11bc0bd8fc707ea243461686fd0df2152c3cc91a9179d4d7e7008a52853f1e5414f8d42a6bb186c2f5535b887220ca9acd35717421ff45b453578ff2200c5b3535397321fe45cd47f780c21fdc40c881b083a105c51d8a37166a4d4c59c53558ebe1d6418782c4a6a716b42d78b4319da2b5a9a8c5af15ad44a6030801b003200744b847f780c220649a4880b1036107451d8a3716922d6c3fb9128a69f1d649a7875ca697227445347f780c220649a483c11fba202c40d841d1ef214bc9a587f71086)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x194c2d689caab1b1ccc3e3558b8eba0f8c2f55299862a2f1c0444a77aa1a29dc36b95011ce64a640e1952ca533543453b86d72a0239cc95084d5265e3d9c02185a89ecf3d9c00c4a77aa1a29dc9989525253239cc998952cab13007400c804725c63202a92d5250bcd4a66739950d14ee0c545e3808909aa4a62ac3cb43173e2c647ce83332b0b44244fe55839a621fac4ea89d31a52322c41787db100a56061b18b089a632d1c5c68b9b163a2f0c199891894ef1094a7c954314ee17946988563252601c49a74a77884a29dc2f55543862a3f149a7550daa1a550c36b94852aff0f843f3557daa6e55ee7008fb4aa9f307caa785e4aaf300642ad9290aaef28ac87c5299a532165aabac7eb173d38961a58e24aae72e4c5988b8b1d3a2c0aaabd557174155c6aac8ba0a4f72cf493d8af0aadf1f140505551aaa22d12872d0e5163955b659e8795168155ae5a18b9f02522c62ab4cb7116da2dbc592953715ed559e5a18b1906660f2aab0cb45174255460948b1aaa875544739956108c6117ca8684d5094a550aab2c3451cb20e72aa8c6672aa1558e92689ccaac3023c71d94f8aabf0ccc1f983caaabb52a40949456aab700245a35559972a555e3b28b9a98e331c4512555596b22bac2d88b9eaaa7024422e5551aa1a1b5c73987e70bce1794061954eaa1b5434739948502ca0f843f3848f0d21553e71d848d011555361a28376aa974bec5845327a64e2c4aaa4c5a52a8f168497181110996011aaa2c0e30111550e2d38111011153de59d8b8316d62b7ca7b8f9caa832e4c3cf8b8aaa7f0ebc1ba550daa1a52140dd9525a9e2165aa86d525084a5434a51553d8bd654ee0b28690a4c31cd49305539a41e273290ad21512f954de1208bfaaa6b418c5bb5533801254c659f8b3b2a5f1d8c5a04a77803a006453b84b4aa5b1994a95c01d00321a42a92c4250bd6528c26a9524aa5306249765527aa4e20144008b3eaa4f2d1c4048b94aa4b169ca91d2ed2a43062441054f1817653c2a8fcfa7168a20245c9551da0f62e72a8dcb3526a22ce2a7ecb570b5a2dd2a69d4fd1699532e0378071084d39cea699331003639cca8e94cb2a35547635e86dd2a25546e739948507ae2084a51551988122c42a8bc7ed1efd54561a994b69ce7534c9988e73003553de80d902a9ce739cca65c6c72a0139ce0468e73003e53dca424e73a9a639cca6586bd0dba543ca89801b02c6070c2f48e3b05861d6c39787c6aa270d4c1889511857a080aa87c45508ae006aa65ce7329a610ac38b842513d613542f281c3282e006c22a844f1596532c39f950d1f333e64a7d8f7d098d532e0e1801b08aa532ca86c82107ae17aaa65c9eb0c7e10ac38b8f9b29963864a0a550b972e53fe8b98b7ea9f72be45bc8b7b164e3ed47008e9ca97352ec5c34f9ba97253fa7bdd06b160939ce011801f1ce61b5c25a842500de3e6c2f24e73a9a6135438b8f7b0dba1cbc39e873929f638eca80801b03865404739801aaa133e244028b44aa0f2d0c59a95058b622b5aa80c31523c953ee21594fb0bca18fc0e19417003602043ac830d04060cbc1a4834f0bd6062441086672a02541441789fd1a221fac5808b4304e22c62a82cb05171a2e7c8428b329ef7008c25a842529f201bc7bd5503a24a2e82a80cf8929ff53345d054fd8b5a2daa220c44116b153ee7bd94f9838606ec2f44f7b803e3deaa7bd4f10b2d53bea7794f580124bc2a79c775168153c60c38166a9df00245a254ed86662382a75cafb167a461c5894f2996a23ca45a954e99722539e3b28b9c81e304f409f818d01e153965d58b18a9c71ab437c54e196da2cf4589916d15c1537e5a08b1716e22eac57254dd96a21ab45a754db973a2e645c98b0316622e2ca6cc78d29af1ab467254d58eca2dba9bed37d15ed534e33294d189aa1682a67cba117263a3c5c550a5a14a2dd2a59d4b3169953363fc88011725532e5c88b7f0ed62e72888d11117215326a468b589f333e645d054c787620dcaa62cb8117162c0c5988b1b26cb0cc49b254c3a0364f0aa60cb9b170e3a3c5c7426984d2080aa5fcb7b16f252f64008e8ea9771d8c5c24e559caa2dec3568b78a9731fe43fd8b94a0f741ec5cb54b78d861f9aa5ac855103152ce3018b6aa9630dcc1bc83af01dd52be5fb8b6aa95b2d345a8876316a552ae58d94a9a62a2c5aa53c331210952964f594a39efa4012a50cb930ec62e0298dcb1726362c52a4fcb7f172e1dd45ce549d883601ca019c0330f2a1e3c54d8988a9370d1c8a554998eca4452907d20f12f9525e0df81b907dd52561888464a927187c2cb5491971617ec5af548f8e3635ac529548d8b5a2ddaa45c35507dd11062d6865316ed10fe21f8441179d522611f87a30df1521e32f865b2833006ca0c4a13868e284aa42d0c51c7617aaa41d3db06f1520615c875ea8ff1ec4422547d8fce0d241a58046a8f71f941bb54798d6e1c3438a873104c551de35f87b11a6951d611487310dc151ce5d780e90b2e14d451d8f7928e308941bd546f8b421694268946d82124b8aa35c76316592486490844ca6174c2c23a5469965a1dd459854678d6e1cc43874ff182963fc2a32cb2b0ec62c9a9f3c4c927cd518e21284e8a8bf19c4a2f546197ae3154338866f25c5517e3378064a75b1adc9d6545d82060efaa2dc351069e) (ReplayFast.packedGroup 6 0x2e7c58c95851cc15606ac095831a6210ccab655878f16561cac0cd310fd641344ea87db100a34a4ac0565bacae42d4a2684252cb3194c2f25657a16a513426a8d77103254943338854ac5f58bcaf0552faa5e2cfab2ac3bd14955786af090b4aca73bcc5a65651964e51aea358b2aac9f51a4593564d8eb20c3c3af564b96762f6459356319f32195c2f285e709be109434d81b12a4942d6a688669294658c4a6895bd216a527ab24d5950f2a2cb45638b40ab2b2cf45638b28a16b1cdc33295a709aa35dc256863f0e2e42d42cb93910bba59247e250b58cca569c85a95950c7e0ad43ad96498f16540cb23d5092099590e15a9643011142d6aca807301ce03ac07090b4ab2b1b1cb1050b5818e42d40449647069e5652b23d6151d36591a85ac01b2169591e044961d1f5e08143f589d51a520d949945603a5ca2c426bbcd772c0559163dc8fc4ac87093c101564186c62c5ab19d6332c7f1ee4b0e8088ac7b2d149178ba0ac7702343e3960eac23179428985972a4a5844b1cc08d0f8d4bbeb1b8a8325dd58de5a08cdd162d58d63dc82b50eb558ce88a920f8036483ab18d4a30e8258be26a86bf1eba168462a866925c6503c3ad8715056a2aaab16c7bd04ae1c52b15cbcd16d53d6e7ad94852c16165ab14c2e106f1589e21c8b1eac4b043c062562387fe0f3ab10c5a72c3f02e4348561d8d8e0afc3ad54818d8e5202b0dd6130b2d583e0ab81612c1e01caa2ec3a107325174021561980122d0c5a28b471f124132b0bce01245d58562d387e702221b1c02156138bca582c2f556118bce54943df80bb2c1f42bc043560d931225d44b889c9139e10b484252ff885a2cc274dce9b25fd58262218b20abc35134af084d5289a5824a4291232c1706f4a785609a89a580ab03c0bb2245581633286690b4e1f0497190dd0d21580e25a84250bd601bc97685a6ac032dcc57385af16a957fe2218b2eabfb2d142218b30abe7137c34c55ef968a2e2c5c98b310f3e2f62af0c5e51eb61092ad5c4331675567e2198b44aaff10cc59f5569841e2c6aa26c61d1aed49be00c81669f33184c6bb4f65968a2cc4216959e9eb71794a92808f1c7539ce5a885ad16dd218e9748b0e8acb218c25285649397272c3ca878f1709272e5c3879f171d159673988632b565134247848d0aca272c29a873f0e661c5c011957f1eb6528c71b841908ca0c1cab487e69eb710ac50f807302ba065c9378f9890c71594af995e1139614d42b28e7309aa12d430e939109be1ccc15d8f5b2bba1b1caf7875d062a56342b1886301153d6e22a84571eb63d92af0c5652bc257ce36b86dd233157864e585352b3612d2ab4c3472bc11596ab484a50ac90c1e186830705d155feaf9957eabf72d442d88ae2a4df113c1a6926e8acb39ccab485652b57123c246875f2a022f1c1f185ed038656aa2b2c9cb09be55a4245848d1ce65134a518a1f08321594afcca1f083257de30b95f48acb115400e866b0aca20e440d55f590aa206aaf9c4550cd60072abfd57f0bd957c615d875eabbf16b457b5569aad212c44e595692b7a39cc26a861d29464e44aef83151f8a57be2ee85a09ecb3d94ad055ed8dae57a2af5c465289b070ca2655e98fce579e1aa83530d21579636b87e6abc72e1457e94a7165557861a98230ab471f9436395a2abbf577c23281bf038616a2aefc4510b421994a96c01b2a593d6e33587b71eb5576633385a0a5330d1c94c5569939639cc29a87171aee1b5c26a872f0e7a56f4ab4861900e65764aeed50105761d6c3af95db8a261f1aaecc6170bde3e6c7318e372bb2536aab4d5692a02574caed851317fa1d7aaedd5010b5256ee0df92e2aad338dc21595692afb2e7c5c88b0117122e5cabe8b2eaad31fac4ed89d3185a322cab485ad2b75576683d87eb13aa3314aebcd852951575642a8012a45748ac50f55d38bba1d642b187c6aba3345c9e155cfa5f22c6aae6cb4319ba2c62ae5c7e71f1a0d2c04355c996ee571e82c8b58ab8b186403955c383861994040801d062a1c52adec66729a15436ade94569ce7534473986d709aa199ca8655c18cca006aadfc6530c7a47fcadc55bb96a256ec5ac55bd99ba52a2addcfb5169d56e60ca819706f150be59f942f168956de1d1954cab6b1d9459f55b3862a20faad8c203011156be59a8b5902522c2aad6c3a52a9956ae2b1801cab534bc45a24f658572006c3638f64ab4f006cad055a587e65662ad1c0c5010d568688a8019241d567e5a28b3117162e748a28b02aa8731ac59d4e739ce6272c26a94d103861774332954325c6169a86fd0df16e9567697685ec9ce7272c739959b8c3a528aacccb4516622e2c5cc8fe91605565e35187151ca9564e1a783510115513604781bb1c7617b2739c9cb0a6a109426a8d772526008473994a30bda5134a86c45f0fce0e542d3544d8046008441d866b289a206c6f9cf791be54e5ea5c8b789ce7062c0dd816694ef208420c841b07aa01cc296875e939754344e586d72a0229dc7399593038612949cb5299a4ce0de24e5c9cb266229dcac992991ce6128c9cbd5790d214a664e5933114ee5434739844f253213549cb85972b2b4da42d3559394ee54347399591a542563e60f958b808653e602385a8939729dca868e73084a53e494885e52532562c41e8563003a2744045958d2202)) (q (ReplayFast.packedGroup 6 0x5b6631f96d7ada65b561aa87e6ada7272401289c5139a00cc81556d197222dec58a8afd1656083c01b54358e5e137ca4281652a2a50d2b67c55f0ac61c52b66c2b707ce1064a51425d8d8649ec12e801aad932e0c5828b1d26ca2ccab62cb9b160a2cccb5fc33115155af67d787c2aad355a458156b38ec62702b57c0890116021cab7567197321e3c5d0566da7022cb2b35c43916515756aea8b52ac232e3c94d8afcac0b0b0c1f754fb964e10e4a7d5215a42a2a6aaf7c4b3253154463018b50a9df006c12d927aa6032d3c5798b5126022c8293dd511003540ae3fc904c9eb727ac04586dd8eb259343e344df8aca126436e95bd2cda137ca26881910421fb442683f120563b0c26a84b51eb61cfc39996112c0a3ef40048b3b15e22cf49b28b1ea057137cb36944d0dba208420f8f790a5a42d440c87ed0e7e1f9cb0996a528f535dead594fa89bf1b7439986dd0e7e56f426f966d29de56f426f86dd2cda35dc2f7873f10a634bc7cc94f724f640aaa7bcb8b17022e645818b3123bb1e54418502b9f3254247cb89fb198a214c67694f70eea57ba6bbd5bd09be1b7439f88531a5e3e64a848d772cda1c5c94291dd20563e5c93dc63f29a140aeab989fd140637fc43b927b20561dacb6251dd9aee165c26a8f8d2c413e66b578ba089bf1b7439984de8d4309841cc44dfad921b7439f84df1aee4744b368f992b7a1594a8191dd01c20634350869b0fda195432c95a701124374b5f51ddacda35dc8e88f992d7256f4b3686dd0e7e5b24a8195091aee12b426f91d11f321594b08966b2cca18fcad391dd1f2e5af44fe8e052d664bc28eed1dd2ce243743f296cbac3e49dab64cd7723a2038cb368f99095a56f4a51966b2cca3e34b63c0892b4d5afe74d96bd2d7e4bc26bbd66d09aa35dab62cb27088653eab61cb2d230e2bbab60cb47171a2e6c5828fe916655af674d8b4517162e645818b312bfa09043ca96bcad7f04a458b8b1315da2c1c120879508865af67048bd8ad771e5437f56b9ac26521471d96b7811e53c2b5ac12d0fe55ace0948b1315da5a6c58356b196562e147f48afc9c8759347598e42ad5f2d1c5c68b9b160a47b459951dd8fda0eb48ee56ad96f22bec5038b12ad572df457f8b17192f083c64b8a069f2b10b4702892b1f295aa68b18b86ad4f2be48f68b26aa9b0d141d3954d0fce5a960fb8a4aad471ee400d56a1885a2ca286fd0df16e159b639c86dcabab2e643018b70a48f0de41b983b301dd42d62f591531bf1249642592468dbb42d449286dd0e7a56f4b3695d52ad559b630b861d2baa56bc004966cabab185caea46dda16a1cbc36e5303a60631aa36ed5bd124a17bc36e8b89173e2e5c3ca8b9d2d3f2d0cb23cc6b1a5648ba36ed5bd124a1b7485a563d8f2a48baadfc78b2c791b7636e871709aa12c439e95bf0b4218fc32980092ab62cf45a087952c8d5a767c4881507f22d1c9128b08ab7f14d4adf94d0ad3709047585699902a0fe46c28b08ad2f0fe42048b08ad2b205475a87652bdf31ac5a04ecfa03648ba492d5bd124a2064af788209a3f59f43f589df10ee3b3c68f8af0ad27516c3f34ecf82523b3c5765691a18e1f9a68fcd1f163d57be26a952910a955ceab98e012bdd40ae59f8b9316de40ac571568f85f615240d6864ead1b0e6409683a0ad1705f423b5689969e5a1e2d68b6cace720bcb39957ead0b0194971839eace71e7cb0655ff959a29345a38b9b2ce62e82aaed55d2ac155f65a195ff2af95a0e5cd8b9f2d032e545c68b0529b22cca492c9252b7a42d438b872f29a218fcab889cb2c8e5472b3fc76515c559f65a08129162d59ee59f8129162959e605f8042acdf002459c50c9a1922d1ab31cb451672180c59a561988662d0ab06c433167957ce0dc85a4924b42d439789249ec704a45ec8b069d67144c7594925924a144c7b14925ab7a42d425787172cde1cf4af9963b2c1a1b7436b94d10c7e2494aad80092ada5862492d66306e60de41de80e501b601cc49282b52b610afe15f95b0abe756f442795f29d47144c7515677868a0e8c1b9566fab7a42d426a84df09621cf4b3b966f068a5852b3bc84f0ca61a62a94c6532a51583685a872f2c19598e1a4834b2b96598ab3ac07301d64f92b39d3791665598e0448924ac1b108cb3190b50dae1cf43f3832f06925832a94c5e72a5216a2b1dc08f2c7619a42f355f38ca657cab06c34b2c1959c6b3387e6acdf56bc004956b2cdb16b459c566bacca1964b1d85e6acd3194c2d05667a18e0d3c1a88971025226cab32c5130caa1792ad8c75b208e56c43e3566388460d1426a9614acc30f240d28152a76b20249da565f95b240b457949578646255c4ef565da5362beab2dc3cf07960bdc156562382ae01ca4aec7ff2c45056e00c815b2c6a01ca492d101003644a488a920b004a24944ae9378acaf199c4214fb7ab0e0fe43b28fb6a2ef2aa45148b3516a62c84ac29176ac632dbc5fd8b6cac5f2d0c5808b89172e47b459755e1a81a084aac3c42d165956162168b20ab070c8c57c558186722cba8f5c0a1159629ba85ad0b5289a560426f88192b7a215432c91eb0bcd246648c87eaab0342d4a2685650e2e5784b2b96312cb62084a9283f10c7e19548e880c72c26064c28680731ef20b84b1787412b0e58743ad961f0fca0a2c74d95811686) (q (ReplayFast.packedGroup 6 0x1d94b71532793963e6c38b93272e361f94904972f0c7e4134a8e5209a4124e12b97c165183e47bc1f485ed272257140cb852f0c79482635e86bb0fca1a8cb848025131201144ba83a119ca4822b8dc717264e0974b8d81630dca2794b85835307dd4c9e7cd93272a395c6eb95871704ba5c6c116835313ca0f9c8f8d1f107dd5cb69c88594ae3727947cd863705c60b9c110951d264e0f9c1aa834d04ce1fac18b89db185a12fc00e911711fa5c6c90544bf897e022ab95c25d0dc94c9e2159326ae172794b85822ca05718fc8159114ae5306fcb94510180324402b94c19501895c9e3c590aea4bb0d3492e5725aa023c7aae2c6152b895c4e1a3801f02ca307c07197130c365c8e1159298ae2b504cb8a5721a3de4e42b8fc25d2e3b184c2ca571b9d3a2702b8cc50f01155c5e287801ca5e701c49795715ae1216aa993c7eb13a634446459326ae2717b429792672e2338fc1f6830d058d4c9e41693272e223ed455c8a7d14720b545c55711957a2a0451e82d517255c3eb8487e6ae1b2e2c5818b9d1662529c58d570b85ce0faab84c6bb0d7a010ab83c72d29455c1600e81630bd95c0e2048b18ae0310cc864569f967e2d1c59e8d97163d56f6b4f8b9ea89b1454348425d84ba53429cbcaf304822c8297fcb95244a2c52949c2bb17e139be94c834705be56f26bbd2ff16891596af882bb0bc2144cb7291ef1cde0faa26fc2e10ebd0976a26825d0bbe177431f85350aca1c5c32986670cca19a426f84d50e721cfc39985a725264b8c36e97012a4e1f9ca99834529825bf4a9394c1139635dc9cb95b113fa37fc529876315fa09045955701a9462f0450f56fd971a2c145ca8b33168e54dcb70cc2f2d35530657f8b87165a0904a6044df84ba177c2b2939109465bf426f56d995fe2e645be8b412bcb2c5c1078bcaa89b579412e96e1289a185cb6c84a52e015bfeb7f94acae0352b4a8596ff8b5a2fde5b58bf716e15be6187830b0e292f0620c8bc0adc35794b70944cadb3128ca2655e5a89a123c12e85dd2c9a5be2a26c25d0bbe159426f96d9289a287caf296e528695b6629a863f0e2e5bfc25a95e50e5e0d541a986672db15bfe2ef93912dfb5b94a1a91eeadcb0d4c15b83ee84bb0974010848d091e5b94b7dc8210bd6454c3f383db13555be6332866900395bde2b187c4adeb195432c801cade72d5cb78d0d916e95b9612e848d091e0afcb70c4a529455446a888b6eac3355fcb068db3185a276c3f59618adb710b459d5673ace620aab6bcb0b041e2bca9d3c821094e4e9aae0c7eb13a6322c400904d105e1e7cb3555bda4ce0f9aad8c82f24aa372cb36558f88722cbaac6cd13164d533e13196cea4ab344c59542bfa2a63acc134d64d0039097692a84df04ba0afca6785e50bce553cb728c191c760f74a5b841905ce0244a5186d70e7609a2a67c2bf04ba495426f85650e924a442f5915307b60f74a6784191032211c3f38691296e07f431b866500360c5c39f832ca0ab200482a8b82a99f137c15f825d0e9217ac1ed95e529454e767cd94ce84d338dc13442bf84ba137c2b28821057e553cb72835327390afe3a49153057e1d249489562857f0d4cae0425da4aa137c2b2958f2b62307c2f285e7263e5b6c60c816307ba0b9c12e88450ea21f9a12ec51309be5634363825d057d563628980892b1a1d6c36b9538ab63563c26f85652de256c420d841900e614b4a9e55b1ab1e199c2b284df2de256c4b7b856509be5bc492a855b1cbe1ccc73787e6ab63159426f96f124aa1b5c3968eb31cde32faac7c4df0aca3c14410958f0cce56c21f2c3e50ebd56c62b284df1e0a56c4b7b85e32de556c62b284df1e0a495436b872d1c86178c1f4943586aa1a4292ad5bd286a137c2b2871724aa5b5cb7896f52b62397c94885eb22a6022404583dd0eba1f1c41b88192b4d56c6b70852d27525bc4b6395b12a715bd6b6b856509be56f492a96f12dea397c41096f7a52254e2b7ad4352dae159426f95bd24aa5bc475996f525221b743ac8837104654e2b7ad5bd2dae159426f92552de2178c41096f387d20d54a9c56f193d6178cb0256ef806e273a72fc7e50bc6397a782c3531e095b1eb7085e32c0a3acc31f8e6f07de0aec160807303265b64b639578adb327244c48025138a27343ca902a9cdf0d541ec80891cdd5b4e31f86dd0bc60fa41aa96d2adaf56f4b6c88210dae3acc92a863f286a137c2b287170cce1b742f196052dad5b862f583dd0ebd5b6636b92552b7a50d426f85650e2e12bc9d48eb30cce1b742f196d92c0b0d4cb0256c783820312ad8c66d06aa059493a9578a4ab56f4a1a84df0aca307c2f285e7263e5b6c289816305765b8492a83e706a65b1a92ac2bb02c6307c60c82e724aa56c43639538a4ab058c92a95a6adc3137cade931f0576307c2b296e107ce0d4cac556e1ab7a137c60c8cbeadbf093c18b55c187ce0af4ae056cd83fa5a32adec4df0aca5b84b6f95bd2d9a528c32994b4addb09441cc828f04055bae4e5882aad9b0d4cb6696e4add32d64b73c5b115d55b962f285e70a5a057403956e388722caab70c4df0dae4afcb6fd43509be1c5caa7863f0e924a444e489891382199c4e2879f2dbb2004826543589be1594a1a8f5d23ea5b741a982c30036058c1f756dda86a1afc26f96d50d215b6e26f8be1263d) (ReplayFast.packedGroup 6 0x535e39e94d6aafb187412e8594a9d348bc58454d7851e25c438b89cb2a4e578cb3d87eb2cfa41341f889db13a6277c4df8c2d191621dc8dc902b245e06b4b0c960d05f629a457886ad0dee0c8c8f3854908ee1494447867f239d39b614787171cda1cf4abe54198672557c6d681a301622f4a7b1cb2d20222bba736c28f0e7a39b273bd22f2d3d39b64e595270e2e1fac7b189d3191639b2631c8210a1a3de24b8c9712ae2318c35c825d2e6e5a42631c28f12e21c5caff8b9e9773183430588828b47194c2d1497184ba50646318e7712e2506435c8b89172e1e541478b43173a097458c922f177227ea631cc6328321ae44b8828f168604a44858b18a83325c4a8e4c6392e22e245cb8795051e2d0ca84825d0e2e2cbc2218bd913fa27ec6ff8cc5122a3c3463194190452426ca74541996862e745cb8ac5148a547458c95cd0efa1d0c35c94ed258214a40bb82a30eb61d7c445851311da1f1c17582ac98c725c4147962f173925c6a0c897118c61c5ca6b87eaab6b040c0215573868a1b941bb86bb0d7a5b2aa6bd3b113a6322c4e5922ea2c3242c8b09714a8330a3c5a28c6312e22d04ada93b18d72242a631c971051e542412e87170e7a318c3f595092762274c645941917162e6483e8b30a833274c64594192c9220a4a6b8b2d2abb1e5459454d78f160ce44e98be713aa245435c97370dca1d6c3ac822b04460a8c035850d07a2022403981430696037c06280f5200d50664e98c8b13b630b45ec882d10562bbc5968b29088a1df48d18b29165a2a845108a650d721decb9b86e50456088c9aa89cf0a1a029c039816f110e463c43086af0ded318e5a28b3d16822bc458f879519ca1fac3ef89db13a630b46458be718c54ec64e595731ec61fac4e589d3191650627b1cb3d16822bc459f94d7163d25c614795090e2e557435c873d2ac23d8c4b893b1001125c638b95090e7a09747b186b912e1563e3bd885e9ec759f474d87eb13b6274c6168c8b17ce318c09490e71ec5318e5348aa5167a2bc458f879519ca09047aa844b10561abc37f854918c555e610e86e4977334a45dc49718fce0d3c1a8973712e15576147873d2ab950665ec9216a763194c2d087e70982599a997c6b90dca1f9c4f281f506a22fc44e44bb997723142960c3ff06660f2292cc1cb17fd48ae84a93530ff22e2c598879526b54256417882b2cda1e54b35502b939620b2751d58f173d3a3e9c885e697bb55e460f49b3ae322f722b2c3e10a1e17b2147c25d1d460a3c35c86e52e6e159450f8821083601cc28692911eb5159635c82e72bba159441045e3a4562062147c73d0bc61af414786bb138a05943f28ea32bf252d402c8821183e106432a86592d06506492c45e3851e2e7c751825d0e2e1b941029327163a178c1138a1f1c6e20849608b328bc70a3c71b9682851f3a8c38b828f0fca1aec35e85e3270a1cf45c88b891366185c02c8b191602200430b8c1f0c7e195432c8e8f00323a7411b8b2f089e51722f1c73d051e3a8c12e87170bc626cea5a8a1f083257d22f1c6bd0d761f944e5861700b2208420d84190fd601cc4e98575191614dc4d9863f0bc640ac419842b24b126ce60f85e707ae4822147cea304ba1b9414789b3043a089c50f8819296a208420d8073212a5a144e449b3851e2e445c48ea304ba1b9431b8717136652d450f82e72be926ce580932713ca2c6430b8821083610641968073045a3a742ba81f1165e14dc28294f907a71144227801a851f3a8c12e86e5264e081438b96c7043a089c142828f143e2064a5a882107e2106c039909513660f4c3298c1f265e022402193b0936726ccb42c653183d26ce0458087011226ccb4296eea12b5ccc284868f21295b1e751825d0dca4c9c4e586370e2e2794b63822103e2287ca5a882107e2106c19680730fd615d44e989df0a6e322c43b850529f210ac73a8b8f20222bf2b63c6e5264e08b417395e3abee208292cc3ef24b25172815d5c12dc640aaa0cc44f28313a761208e9d066230bc91854f986a60fbc18b816300354a7e1aa929ea64f01641158a1ea057578c58a4ea384ba1c5c99386b929f25b4c8159737138a5ca475196c72a02070ca0c56d3ada63a8cb63950103864402a7cc6b906a627ac16194f90a1a144c3ad822100e61f1c0ae95012c095b4eb9b9729139140ae9938e67264e1ae438b97391d461b742ee85152d8e54040e188fd2af2006c012879520555b1e75186dd0a2a178c2ee850d2c0a5b1cb695739a64e097438b973d13b65ce461687d726a61fe45c587950df208dc35c97372e523d6c4e6850d0a260d4c161973b04055cf638b87eaae734c9c35c825d13a6322c84d97372e525ce44e68f5b17162e6416182210a1a1e5498f8073105a10ac50d573984ba4c9c84d89d5198a1ae4b9b97291eb65ce4286851305865cee110875b263e01cc3e3950114355ca61aa81652e5e307c2f695dd2a02143428980732e520062b9cc25d2e6e26cc04580890f8e1d6c15d931f0bde3612b9bc515092e1d642b086dca9f327ac16182030a261d6c18987c6a64f55c47cd93272e6e53e4a8e8f9b0c7e272c38b904ca9f354741a389cb0e2e1fac4e98c8b29f220b4215972eae6f398c99357358982125a993c73d264d53e635e86bb2e1253e2b99c5e70bca05742848072ae632e4c7148b98ae37)))) (q (q (ReplayFast.packedGroup 6 0x185c7bc85378aea14da2d1cde1019a1d042d18de110aa28ca6cbc8011b2e41329a4c57709cd375e1a28aaf251a40d43328669010128ce9a488188b471c5cb8f85a32d1e39522d1c6531cee185c2f39659084a375cae0968f14661fac551964313b6168c4008c2d096e27645c24a338fce0e8c2d08de709261b240fb8a32ad1f185c631cc632cb15706a668b529baf185c13683fb1bae5704b2180592a4d590e3b196e31d0e40aaae0cac1150a2e1c5c78d972b81375e3298e770c2e179cb2c850d1ef2375c3df953e9bc303346f09502aa272dc4a69c5b315c953362d88ae49f1f0b0c1014de1819a527c3a087171bc2534c7c78b7d16f22e043ca87f9209a1e545b58b8114f22ad451a87eb13aa274c6628c8b0efa590c7b94f8f9f1e4fd69fa8b869f1f3e3c5cc87951786276c4e98c2d191609744ec95db096e544ca668efb245620cc215834d2e6a5d4c34886c705865bb2a89cefb10553e3e38b87750ff22b045208a8516e2544c58b87eb13aa276c4e98d112e7e33143bf8c2d19160b542b787811e7e36d47c755138eea16cc12e8baf15c9534e6f080cd293e544ca6956838b5a2d32b21c77b0876599aa89ceed2a2653f2b1ec6c70405544e3ba85ad16e13786b8f8653019a4c7c6f0884f019a527ca89871717022c443f589d5198a58f491255138e2e0334b21884f2a25590e2f7949f0fd61a9433a85b913aa276c4e98cc5185a322cafa964326a630544ec5643ac862e64564879513b2350c416968f1055590e3ba881508122c5a6f0c0cd1bc24c7e5c393f516f1378642780cd263e37845be8b8116761e54b23963d8bde544aaedcb992c7a2d12adfc18d031e0dd26f0ceed263e213c066949f2a2616c46f05513ad061a6273bcef923fd3786066949f1bc25cf26ebc2252e6a47fc6eb801f0d8e520485796432bb53786ae285ef019a54243a089d513a63314645825d29620fec6f089cb1ced37861d782252e6a47fc6eb83731bc256fc85754b195ae31ac574531f819a1d04427825d29465cd4a588c1f0d3a179c98f96652a7206c420982252b4e1b1ca898f04a9630d1c30c86152b8a499c11282bb253e52c2bc6c0af01b136c66d88d84af1712dc6a25789846e523abc3c00b067e07841e49785879e10c40a9578385824a7abc0c35307d95dfe18683e8aefb0ccc463577b85660f9a6b9c3391ae542066928d292102253abbcc01f01dd5dde6f396d49e0f20047835775943e17742ef977388320aecaf887e507d95dc61f9846eaedf2ce41998b0eaedb05f46e652b5869e4ad2bb5cf9d16115da652982fb10595d9e2098225068e0dcabb2cb1507fe2cfabb1c08b0a31501e01186c5280d5d8610c82b905d1375eac591ff01b6375abafcc6b16795d7628689eaae5f14340ca8072a6230d54b97931100315d6e2d78ae6aeb318742ca575798c212eabaac6c513212ff65fe875caea705941aa972f19a60fbcba8c669058200627d5c6c71f555d3e51f8688ae9b0d54b97574b8ff227bc16a91b5887646d2ba4cf8d2b155d1e97685a4ae8b08dc1cc574388a2113c88041eb879a07ac1e557358d8a1454b9a574180960a02b9cd73916715cfe4ea89db13a633143bf8c2d19161e046da9666ae7716cc54a57398b662b5ab94c099013611d2b8cc0091675445e00c9116a93b5b4c7a1949caddf3de441056d387d20f9c0ae95f8abbf577c57956c7864a05ea8eac80523a95a7e85f8f7305e20bec13c5691955e2b724f3c6c513cd5a1655485ad15615a0e26c85a0accf1fe43238649179e217c304840d1029586611f87ab14a557fe2d88ae8abf30aec03952b193be21dc4ea8cc5081a4ac440a55f5807e00f437e55e3943e4c7aa6bc7ab1c3b10ec41645378a1a14da18fc31f1c3937562078dd486070b7c18151b59bd63e3a6cbc79f10021faca4789d513b6274c6168c8b18623ed46cb8549087606b403f889311b23184124916103ce253a8b0c549090a12ea736c25d175d380e00684ba999f2be46ec8b26986b0444260804692e32a5c5c5428f970e36cc5c740cd999e2e7c5c6897104ba2e6c06686b9051e1b945a382051a3e2c745e18c351b1d033639e80cc97c7038c2cd40cd999e2e540668ccf17362e343c68b05051e2d1c3568b9f15222b344b887172bc60fc47bc851f0c42206442a86752e7a276c4ef89bf185a21dc8f394891c52404429e856d08622f8a066cccf17362c145cf8b8d172a1ab43c68a91149a2b344b88717163a2f0c4ed89df137e30b443b91e71c522fec292853d0ed20a3caf18b472a4e556c1f8938b0666461c33a91ad090a2464218856d019a2d6268fd16129ad333e4b8825d051e39b435c86e51a3e2e245cb8795199e2c045a18b972bc648bc2199161140646d458c4d1f84ba25c473686b90dca0a3c68f8ccf843a089c9aa8a1f1042206442a850d00e6062450f8cce9a3f09744b88e6d0d721b9414787170d72578c1f882e722c208b47018d1ea2c30b9c35c82231ef214349aa4e6da2c22e441478b43172e2e2473689cb0e2e10cc91789fd140637fc43b8db3046e57d458c83452bf208a4adb890b187225a435d961eabf32e5c4b88b010646578c1f8846eabeb461c39e8b00a9af08ac50f8820a2c345844fe8d112e7945861479527205659cca6b8e6d13964582ae6d22f16694586b0687170fd618fc4ed8c2d22c1) (ReplayFast.packedGroup 6 0x5ea0eac1d51d023d8c4704fb7a9961462470c8e103aa5f2c740951f04ba1c5c7db9456a8bb1d94afd4fb7aa221fac4ea8cc5122a54342f785e50bce15740a1911d208e51741fc8e9b242e3edc1e5545da8ba1f9c372834f1bf201b4116545d8fca1aec35e945ca78b3ad4b5848e18146075474097cb2a3e23847b1cf590b4a39dc73e970e9d931d9458b48e18e2e515c7ac85a51dee39f40df83f90fd610ac76489d513b6277c22c88e1185a21dc7b18b1516262c5ca9b8aec91c30ccc66289152a1a4f14470579f8ac2157424b808aaa23023c04687c29d03028ca8887b903aa1ae46db8e80903f571440f85e4aa23028c0ea825d2f3d4826be797bd2f8e5f2488e97cb0f16075412e87170b4a39f490487eb13aa53f466295112f9a3be40214e7d817e39f42f6852f0bcd5f3ebde97c72f921f0c046825d01465ebcb4157cd8dca088ca8657cb8e7a0752be4d7bd01464dc62b09370af8f0754bde80a30f721edc740c25d0d725cd42d287e725c6043c7408042a43b2bc490e8b1eaf8b0b7c5f857c3ae6a16943f38599151e47fc9718109018203b2be0c22721355efe26295d8aa2357543b2951082b758740ad8088af3f5e7c42257bd9b12028abddc6b91ebd5ee61628842af2b0fcc48c4db78f6e3d7a0eac1d52f290b1618a978f0b4a2eb49b892e283ab1c5c3f581d517162e0435280a3168a0b144e98be713b630b45c587172bb2169425b80f50dee1e2c422842b2f1e445422c8db716610756b5494a301460b1438b81d50fd61ee43c589db185a1c5ca6897350b4a57649078113096e351c6f057b78eb60b842134de1946a2ad45be8b3b26f22c9a0eac0a310ae0b140ea884489b306d40df813e83ab10ac05187172f1e1694aec80f525c6136422c81d50bde1fac4ea89d3198a2f9c6f097b483ab179c34d92ed03aa2a8abdac81507f24bc2bd9d5f30bcd51b6a3685a4af631f0c42257af8c36187c6dfc5a52bb24bb42608dbeaf5b276c5e157478a1a583a907c019241d0b16a51851301461edc04887590eba1b1c16285ed00da5d1abced79d17115eae22b974d010d5ea63018b4eaf4f5614bd157a58a5e17b2bd1cb35272e3f1c59057a195da090458952c18ffe4b02bcfc6b92a021d6c03586e4af3b5a6c597579b81ea36b2bbec8092ef95e6600d801d12f95c862ef9720aa2354445c9526fa4de00746df5797ae2e1462bcad79101455e4e22c8840af23576433392eb0b495e3e3338ea6ae7f2be4b4d8b26addb3eac0445683ad06179a686c1531a1a0c92b41d4f10b35523605d8598857f1b1428a82be9837059460d929e9bc31f6c3ff8383163d34c6333883e938b041402145a38cce562c08285a48a6f039c2cb40cd857643045f889c48147028c0668b9f1bc20974a46975916b1033606680a317062e6c89b80a3019a2e7c6f0861704ba5c7429b8b592dde2c74b418aeb0b46034c5a383f31a615a0e5cd8b8d0c2e097429b96ef163a2f0c4ef887713a62f9c4ea8d292e3a2d6433a8b83149a2b3408b85a3168e0ccc83b923f0eee217c46083fb166636446d69087833a0742051c0cd1bc2028c5bf908716d65a0c12e85ad0b2a2d32b41c61d2d05421e5bc8b7d0f2a29e455a87170b7219d48438b7b10022f0c4ed89d3209a30b46458c311f6a15240d6843b0c9d421e5be8b790f2a2f0c4e98c8b245e2cec2d1c61704ba14dc9d540a381462e5c2d19172925f24bc7da4ef38b2e16548a594848147028c12e90871de65bb42ca9643aa52590c56c56edae3a57043b195fa9de7421c0518de10c3a185ca898ef30b62590e2d68adcaa5316cc2d88b4aa27f179c2d280bf1355435e89f8b0ea1830aec94f4fe3861607e41354e978ec62e1a6cbc1650115316e4028fe28147168c05185a3019a39543a0826d0e2e365ca5d8c5b10aa3a5c06687410b4639546f0826d13961c5c6cb8bc313a6322c91788190c424ea485dc763167d316e38b80cd0e8209b42d18e551b2e52ec0668e970e2e1d0413685a31caa365c4e5804d1bc21d8c5e189db13a630b46458c5b245e15d49d48b3e9b2f272c5608a85170e365c5c745a38b463784066874104da1d0c8438b89172e3a5c1f890bb10aa43043ca86a516322a245228b43100a10cc199922f13fa27ec47f8dff119224546a189d9090a559c1e480b703ca0bd443388d911da09246de8dcea1834ea43108818a177185c3ca825d0a6e4ea45a1922f13fa37fca944e979d2e215440d8de09d2f3a5c6f05087a10e215485d88191bc1421e86090d707e242ec2d18de10e2e16e412e853727525c74b218ab914fa2c4c5a7960d167a201419987eb123227544e980d51a522454645922f105e33e484356438fd6276c616952993b212dca9450c1a1ae42ec2d18de10e2e2c5c3f589d513a62454645825d218252d2afbc50d275143061f8853727522d04402843306663e741e5863f2181316e38b86a50f2a097462d50d79bc2208485dc5a31bc21c5c30e8a1f0c2e57dc1f884190fd6274c64596ed2e7e1e543ce879b21ce590c55c8a7d14722db45a78b3d0d461fac4028333217635b44ea9081129e078486b573f96e25c7e2d68b52abef57dc6f056eda45e5a3e59c85ad1669596616e83270eb61d7c2ae87c6ac871e2c3ca90e70eb62cf4151880507e60ccc85d45a38b462e5c6f091731466215430b825d1042)) (q (ReplayFast.packedGroup 6 0x537aa73d7d529ce5c64aad97d780122bc458f964b23ba5e62812cb3b16222e0c5a68b6b204a2b7abeacfb70b4a044416285a109221564023834f0fce1b1cbea564b80122cf2a73d64b1f6e539c2d282c50b4212442ac97d58a3201bc31092ed0bcd5f4e4268d2eaf8f42ec59d57c396762bc48ee8b1eaf832dac5bb8af723ba2c92bd9c73b074e1b6448557af86464f3a7dbc0c30e723edc98f49e193c242a27dbc0c30e723edc2d285a12f6653447ac84c10b2a1664bd7961f27221b1cb1a97c2a83310b4a0c50dd8412314a7dbcfb701865ecc86e873f0b4a1684975884b2b9e5694af2d5e52c1358245be55a5ab4a2d1286ed0dd2f655eee00c897ca1bb030c2d281110226168426284c125d64b8cac587ed08b24372af2c77516822bfcaea95e4af67592c7db978faf325584978978f23355e66b3e8b9aaf231314260851905895e3e3ba812916215d1e188826aadc32e643ca8ba0ad4f2df43ca8b82ac73023cb1c56838d7a3e2a937c08701160224937564b8e7e030ab07c7752c135a9c59d5349808e022c9a4559dac962e0aab9c9cb0f1a2e5236cc6d92ae537e60c58df8a47b088c91e551795ee47b4592532fa65e2cd29e2d3c5167d3ede06187391f6d4b261a492c89f6f030c39f8fb729ce528a7dbc0c30e7e030c2d285a11cee0b1426284c125d61f9c3f6950d0d8e3edca8b550dac3e292aa73c0c30b4213042628e770b4a534484f8f8d0fce0b14ace82672c3e1d443ab845f062e0cb4171c2e305ca0de2a65d6e11bb14e1628686150bc94db600c9798a65f2d4c57991ed164148763b28b7aa2e7345cb4d513f83e2011284fc3a71f1a0d14aa687e724ee1b14b0f4de7804204526dfd60916691e7e5a8879f16b1168e3db97ba83ab0b1469340c381862e5c2d18b9103aa539a162c5e526da17b20eac2c50e7a030c16280a30b460a2c5b9825d17122d0c5cb8b011b7e5444b418b5526e2169473e93850fce0cbc6f38b1903aa44fa6f3c32307e63fa4597810b15ce427c6cf4dbf858a168c6df47e390ee1f8a2d1c2c504ba030c5a18b9717121ae42d186e51a3e2c641f98de716023fa49978b2e9bcf1ae437297c1043a287c9aa850d1d01168e05180c30b461edc3dc910101862e7416280a32f1e210c42b8d2702261cf4b1745a381860b1435c80a30b464a845ef85e70bca14346f345a3858a030c35c80a3107e487442b95c51ebe58d488042c58186542c2d182c5014609743db87b92e8d0b16be380c30b46028c3dc87b722020b1458c4f15989a249a162c5a301862d0c05182c52f66169408493cb0c3a044c5738b7316aa2cbc470c42d1755168e0618b7f172e45cc2d188e09bcf583c0ad910091c3028cbc897c68b475f1c50f80c30146168c7af9635243a44022d1d7c7143e42bc31180c3014623845aa828b0e821b1442289c90856379c78a8b550d8a42bc2158b4316e62c645d585a315cd3c56051950d0e81379e1458b731686532c6f39593163244040ec8bab0a262b9c2f683a9020653c478a57c78186527a149c2210dc907569ef8a1e8187030c14997c703aa544489f57c78146075406197c705255f462ae8518af9f2e1cbe6cb2d2d362bfabe5cb8516565a6c57e57c996de073c57157bd845256da149c0a303aa030c14582931b7f36fca91c5e72a4616926dfc0a3243a3bdc31086230b4a4bb42f697bd2aa636fabdecef72b2604441ca97171872010ab41c61d2d050a4e06182932f92179c2f2855d2f795f26061829303aa028cbe3c6210c464dc46df57bd8b4a4bb403785a1098214626d3c42d1b4d0a4e0ea80a305265e4690e913fa27e2082aa9c08f2aa50a4e0ea86230c42030c0518293012236faac9c45910890a4e0ea86230c42030c051829324de4876bc78ef69bcf116c422429383aa188c051808f1b6e0a4c22e8ef69b6f023c010850f02ce17b2149c0c30e820754051883f102e023c12e8623143e564c3f38de70d92059c10081f70bda0ba496b85590526139a061c1d501861d0435c825d0dca347c4f2875f0a1a36dc740c8210bce0b9c0c480729b6f0754061874101461ae46db825d0dca347c4f2875b0f72287c110959c93572cf45a08af106464872061c1d50146030c145c61719ad030e74081d50516179c2f287510fce208406197b313550a2e0518e810f721edc12e828b2e8f3e34acec5a52b3a5cf608792e28517028c145979098a711bc23882ed0336314a145c1d50c3a3a041458e9b2d1e1c5c3f589d317ce169407a8dad1f673ecc592428b83aa028c41c825d0c460a2c3f3834f06a25676b9a958a85171f943a8959d051557ee59290191641549658886a516253a0605181d51d025434a65ca3328ae21145ef845908b6020497189689d03028c0ea973d13a62f9c4708e811d36169477b94cb01ea10ac5848d9b163d543651994d12e6a169477b8f8d25ee010c05f85e7143e205c1128306a9975344b9a85a51dee5e3c07a92f7085602441c18b2516422c1c5d58ad52c3a168a740c0a3108a116422d8e80a8af287c40b9209844a59da7b1c3f3162d3a06a6897350b4a0444971839522ba022a470c61d0bce549495097470bc9075638b92090cea3a04be581d5173229245468ac917162d145818b930f1a1ab419187eb13b6277c4df8c2d10ee479c71494890a4a1da429e856d12a2254c447885f0862) (q (ReplayFast.packedGroup 6 0xd1c933926d06ea08ac0728072a64f0d1c5198417308a6164c2d80590c42188c50f9327248e49b40b2929f0fda33bc15995eb0dcd616e20b8347074e4c9c1b958598d724c9cc2bc6e504ba1b82aeeca1f057657c4aee8d758bc20faa032c065003a4b8c905925d1ae96156203885eb0a747bc1635851881240b29a1d3430dbe1b9c27782e705be0a4c35d929f0081613e21a831d08e961361a68398b09744cc59857e587563cb2379c3310de65f92c24c66d08ae210ac23cb21272e2a7a4d7c88b110626bc42d8787066e3b5a6e4c34d1b91611642385e2b0874b9458d584188ae5eaab76d6ed06aa059493a57ab82c65814bd557bb88aa543c22b801d2f755eae046866d2e0a5eaac1fc73f154d5c1628a9704addb1ee416096ed0d8a60f628a876097fb19ac52385130f6e2ff2c1dc3e30eb960e61aa8f4523de4a040625207869a0e6c90383a0b06f20acc1ac78b1f555f963fc833108725f92c19c73b195960c63ff8805174160be3ea87770ad93f5e40283391fad0a7611497ef05390c1668f972b2df90a8650f85e6853b0a8414e830504d560b61d88f2cb0571dd45a2582986262102a23c3a9288d609e294981a8de71bcc9185825909a20624e8c019003a006c4e84ff79b9e0d8c1048ff6b0471e345a8582187e62bccb2f8d2d140d607e35c9500b03b00840118356b037220c42d80cf06c56066218955eafc31024bf0524f8efa493a822c3c120894fde08993f682db007c0b65817909a2532becc01f2fb11b6636b86d8a8071164a0158158cea0a92a2cc1c328b1570e26795c2aa6f1c84a9b55a38d8a568aa39c3af28e54f4e2bc93d2a87b0d44a1e533986a24ce2608cda1182133466688a3710315a563d8884b2b6320fc35f86611082070ca8080a0a36b1fe48da4fcd900e3f326f9d3a91be5493e3ff924ea73f2094ad8531182ca4c42379c03d0de547de04d91f6a69301049a44fa79f4e5a520b6d39f02d934ee38e8d3aa113201484457d986a25f6236cc6b70db15c461a39710ab4f0074ad354038f7a500aa2cc08d28b13f863378fe09b6b1c6c6da427186b209c2c06c6b13019586638e96189cdf01c473756b98b265ae2ae1c6c12b8553be1a794eea4f70d4c93d541b898a506aa44c6ad291132d64018cb4a7a71ff49e9536380464d8a9b7c66726dd4e262299388b0270cc46d645378c3e14da6ebc3a51bad5bb63dc96ecaae71ba4ab9495d86662572a76c7ff29d9370e3618dc2a8ab1974a2a53378d7a4cdab80c3c12e014a6e329929a85271af414954878cba521a99fc091267d54264129508942f123450b581190be220c5e7980d10b5603e04c809b08ed60363cc82430df1602e3cc82ef0df1548e3cb8bce984f1e8c12394e2871b02acb2d4291a4065a620f5c0c303d6548c8e382912dfa16943fa82c500c24b5c21284ee8523030c0f59523238e16942d087f50fde0b1426092d7071a109427793cd02620edc55182911d8a179c50f88172ec20ba4ac58757184d0e3635c91990fce03041c6979183ea0d5aa6fd4df16815bf635c8d1f0dc14226219922f2112557a7c9cb8d2dfa1c8458242cd859a3e4aa91d7912a4607aa785cf0b1ef130d62d28c350b41537e21994deaf2307ac31085a52f221682c04c433125d601e5758bab163960161b1977d11f5600e42387eeb00322c40a957ffa42e2cc2b87c1112e1d5ff60e7892e83d707ac06185a50b42131426082c52ffa39f471d97090dbd5ff635c87e70dc203040fa958aaff72cc4b4d8b02aff32c94b4d8af6afef53545b857f5a0b22ddabf9c5af15c95fc61149676afdf088c6b157e38a6a1b7abefc5af16715e3e71d86deaccb1c8472dc2411cb63762b1dc90d19b609e2b04c78b0fa9579647189c2ab331ae46565385ac9a01ac3af532faaa62112482c42d15a907ae48281eb2536168425b8b8117162d14907cba117325b84b0b89d89ca3212c3f741eb920a4a6c97887ff1ca228d45bc8b7d156a2d341fc8b832d4e56acb23922f0bde18343058f7d0eca1df44fd92a12cca4e1444589152c76483c2f388ed05d6050c0f5529b8b4a168442592ea9ca3267c48285a10b4a03d425b80c32fb6212c776929b0eea2e6c5208a8515822cb4ac38e5115ca4cbc58b951787661fd2997c3392fc539465608a8514824cbc58b90071a02243457f8c2d0e3a3942997c3f906665f8294dc7f507560e9cbc74905920a2d145c58b5716ea2e64bef929b16360e9c1d883b316622c0c574842d22e745cc9e1529b97322dd45a283f325362ba41da83ad2b314a6e1f98333039e2eac069842d06c62cc469483ab12524a6c5814905abca5f7c1d383b12d525824af297df07620e9c4828b392a2e2dc2482d5e52fbe0e9c1d8932f25e2180c3ff97b513ea21dc3ba83f912094cbe9978b4eafd71dd4b6c55e59db65794bf597ed95be16bc5b557eb9db61db45e655e5afbe5aa455783b52bc91db63b685af15bd1db62d7876cafd30ce48f9969aafcf2a8c2d257e591920b52bf1c2d51c0a36b2bf0c0d32213442416a57df81861fd2beec0bb030e03babedc0c30fdd53ae0049350a9cf53ac69696aca0eb083c9e74fb795fe2d045c38b7d162e41d4be640c3a9ce3edc06188472f7231daa6fd4df16a5539e061873929cd5f660889276af670974bd954e781863edc8e380c30e7e539abeacb532cda) (ReplayFast.packedGroup 6 0x3c544ec84b70b4e03d49bd9862a89b2d1c8648b59300e2dda8cfce9b25fa27f447f919f27d32ce45a58add161e0fcc6c1519fa5fa280c43b89fd233e50a49f48f14a85336fc56c8b0b22da2cd29f4c8ff1d3616bc56b8ad315c60fcc76b858706c54c9e4658214a33f1ae46228e43040a20841f8919ea5fb592497e519f9d3627f450188ff10ee0d84584919f15a54bf6730962710654b6e6cd8b0a9baf12dc2d38105008609744f3435180660d446008dd725fa0d141d38e1725b61f9cbec954d03ee4fa297ed55b2cde53ac5a78b5115b22c2c59a81cf07e660226ebc10b075a1fd475f8dd6a217442c62b52db874e5ecc3fa4dd79bae042c1d697d901e1442e0408cde86a300cc0f586651802442c84f955b180200cc0f586652216427cb378033180207ac332910b213e19a4661835129be409496d8b0b30422cd296dc03303d619a46618c0106a21994885909f29d50d4608583ad0b4e0d44bec84c104b60112885c6b90fce40dc36e834f28990d461ce839f0fca0d3c1a88463061a0c54c1e80889e2b58345708b1317562cf2777c2e71041293e16383ea93a30eac777479f95460cb62f692fd0bcd08064299012806700cc10088532026528a100c0330f3e5ddc019879f13a20804196863f0cd204542d384b7282a5e0c4fe8dff149e2d3c5a689d916a5293ebf692df13b25fcc5b8432d8b4a140c55181150bda179c04792fc840327443cf80330c6e0d3471b8c010402330c2278a4f0b3e5054661863f009e38dc1968df30fda178a527ca4f03fa0e826f9c4eb091e442a196c44f069a39543fa984d0e2e08dc18583e707e252fc19694bd1d2d0cb64e58b852f921be478a9610840338dc1a685a109261a440fe8201098a0f4ca7c83e705ca0cb2661c6650cd254b2634c34d089e31a260dd57b18612746019879f307e25f4c3289d1285218fc4be9865139651ac5ee8c1b1d2e20c496d4c1bb0ca272ca358bdd10021d8ca604bdd970a20c457e49d18b4213043488bdd13a2105c7bf4bdd87662746a14946b087216842d284b701ea27446cd97a1070d27464e5890d1c0a30b44fe92dd1cea2e123cfc033264e306c3f286bb0d7a1a44c3d8cc302ca2d3c5a58b0b16b22d443cf8df3100218fc3328669105627444fe8a031c0a21dc5ee9879308d2f760b28df30cca19a44e88ad90e762f743f78b212fea10e46e38f6cb0fb089c3734bdd82ca0eac08887c1018a113c22880f30c462f72661cc1b0d7a1aec3f2932700661a440b28df30cca19a400c8cc330f24d0cc3dc6bb0d7a1a440b28df30cca19a400c87e5020a03147b88739202604d4bfa92911c764b5c277587982ca25f4088844f018a0fa40c980f2998700cc60d86bb0d7a1a440b28df30cca19a400c863f0fca4c9c39d8f2d0fde0eac1da8cc32feb287c40b82b3253d330e0b29291104238ec1f8841b0dce03cc10280c501ea5fd4bc189fd1986618c1988b13161e2c5456997fd88725ff2c31d0191649330ec3c8cc2af07618cbc1966ab0f338149bd5783b0c63c1cb714cc3960e2cac5948ad51e0e330c7074df38b42169473e85590bd9306e60d8e37264e37cc9a1c3b71ee137ce9938e370fce0d4c1aa8df30cca5e0c31085770d221ce42529342af071f9c1aa83530d225beeb7d88210a124ea26f9c6910b42122c24886df0bca18846f9881b0fda3dc2721cf4b143d306e39d87e706aa0d4c71b8f2d0d220ed42818669022a169c4bac48b0dbd140e2d085a509222a8c2f6403380660d1c7c68cbf0fce3e1c86095392ea60594ae98cd30cd25d4400c8c6705824a7c933850d0eb900ce2818033169e2d345a98eeb16b21e54c3c8af312ea20c471b8b208067140c019880f21be180c72186c50d8e54e4ba9816519a65d44892978318363dac60f578382ca334c31f866921b200641f89782aea3113c22895a6abbb0b9c11a50d9901e1fe471c922a9c8700cc281880f1c864afcb6a95389c87203c7214d6182163582019c50330f600cc86f985f12fa436292ec2e72e4925f61a68aaf02160eb481a866507a649da019c03312eb178c3f2897502ca61f466983ed2ea2306a4bac6c70d8a1a42019d87f0fce38dcc3397f320b257741aa835324ba25d44c4897d006620c2c3fc5e32e6e1f9c7c386c70d2204140b2987d0b4a334cba8929eb0f7140cc1f987921b2437ac3cc5e330f261ec3f286c50d8e1a440b2987d253e306c1f482c10cd21192c3ec81727521434948587bae6e1f9ac3cc34d1c6e0eac7c386c72eea1f040b2811108a2334cc3bc08107395dd6021804507395cde1a983550d22577615f97751cb9140e2818853197e0d541a986b90fde1a4412e97368a07140c35c93a92bba20826bacd752be13826704882ca2d745ac40a587586060f9ac39c5130bd561c611494c6b0c32e84aa09860b0df5f24b08586d88a64ad2c35cc1f2e662702c34c37107d9619e5b697c116e161965bc8b7d17062be439094fab0c7272c41955d382ca306cae985ecb0c32e2c5c08ba1160620c4598585dadda006ca8797aaa5470c0c11782e7253d43061a3841730ba43047a180450112021c02192a2b0bf53dc5d055d38a1a499a721c5151c865cdcb2695d325a9617650f8058aac71af435d9562b0b7579413c584584561b827adc3b32bd5140e35c850d2c9a1b7472195d30a0617b40b28f5aabd7))))) (q (q (q (ReplayFast.packedGroup 6 0x42e45c144d389a61a6a4c8d88303d6509c39685652efe621c4c891f5003126464c887b52b4d26464c88a6ea84f1594bbf81eb284e621ebd096d5010d509ec3c94269caf059472b8c1eaea33dac2f34f6980de3da2939cb2521522c3a930d273105918f6979863d058e065c94f4565a4c215940f586c30d82022c0b285ed0ab20244047975128261192c42c713071e1fd2c33c51330cd620e1a994b703d5619e3d989928acb4afc2b257b38aba15646e157a5856e0fb22b2d75124c25b543f38565011549860f592610d7e619cbd981651caf5e9472b588190a61fbac3fd011160961e6bba8081175a1c3a930d75103d64afc9305869862a1f12930d6d530d21f9c71b83e10bda61e4b57849124c20c541888714b0f30f7c72e875b010e319ac34c0450fce0f842f68e5d09226132022c045008e1c425eac4cd17a9619e0f592158d6e4852bd9c1eb0d6e5ecaba8c1eb2ea261e4c33974d25aa61a4c3f8f5d310161fe0f598672e9a61a4ba892d530f261fcc40d2bf25e65abca1c84970a5e18f450d96f9058d61feba697ab23ea61ee00e801b2b15619e0f5987930ce13442d058678c42619c35f8e5730d1619e3108d751cae619ac3ccc1f30ce61a636086c32b15619e3f383532ba5618e5888331164d509eba697ab23ea007400d8047284d6136388870d06261f12a13d42723d55ece0f58c1f242949863e29260af3f1e3c5a8500fa01e2dda274c4391c11010660f85e52a9e011c02092d709d135d631093a9143e0aec6ba4c198fce306441052158d861b0490a57758e22411c386575183d61adc96187e706aa574ea1c85a0ab4315742ac870caac71c3c2b08710aa7312bc9d4531188ae1154a87801d2b4107aebba81ea9fd70ecc6234e978bda05941f097f30fcd39f62ae92c30bda0594bf9979e93c3115c22a842b1fd6543c032801d003223f488a911713c200924bec3ab18d107ae019865303d616942d0977f26220d1c3f38493098a34044be8e7d2c9e617ca9c8e972ae154e61a387e71f1a574ca9c4e7d8fce32fc73e9562a62300cc32981eb2efe16942d097b31dd64ca426284c1294603d44ba97512a72587cb27975306aa05940829311066210ac8cf838307e224246949821af9e6022bd9c6530b424b0c8ae84c1186a140cbd98046b01346445744e97b0ca272c5ee8e97300f1dd44188afe83533e6c5c58ba117322c0c5988b9303523804a9b57fdaefe528a4f0c409064609044f0517397162e845cc8b31163645cc58196e1066224343908241185a1be43eb8e08aff7467c94f83530111493600c924caff30cc47ea57f58d761af404457f38d761af404540ff86aa03fabf6c2c10d721d6abf0c2410f2a382204ac7f901295f66c158b40afaf1ae4af857d591f6373ab62cb952d8a2c72be7c3311b0546468c88ae4aea30d347c389752a720594ba685ed0a265d42be5ca3f08e106a64e581a8af930cc48b557b386aa32fabd5d7a102c65d34b028086af4302340479704aeff21342f1403380665dd633381eb2bb2169426284c125d6211cb8c92e308aa5bb4ba6958b2586528ab8cc08f1842115cbd59510ad831aec485436781a60d9a9cecb8b16062cc4120939cacdf28f45408abd17fd592e51a8a79156a2ffab24c2351f5d55ee58d8b3106622c6c7078ae8aa5b042c1d698772069546e5d094eb1c0e3e5aa7cd7f9167153aebfd8b44a7634ec484f54bf96a2520e5b785af15c54d0e1a387e712ea011c0b295d30cd2167c00c80c506de467a961c6bd257d467ebbf83eca2e72e2c58d8b0325862cc28aec5a50b4204142609709257e1a424bec3470fce25f41d397d91c2e07dcbba86bb2a9a0c0cbee98689e2b1a44781c1050b4d3bbe08992e29baf1a4408a8f0294672e2c5ba8ae916625ff45c9497586a645723cfcad916ae2c2c2048c408a0716842d28503098a1e7a1a8c3312fc10c164ba8046806700cc1a88f151bae0c14c338a33168e43245c68b9b16662c148b98aea94673c541a883051bae013c01981eb0cd2199431f92fd233e27f45018e0510ee3b04777879528522014219973f0eea3a44c2f84b70b4e14c408a93691afa007c52587ed14650c1678a835100664d0c7cc955b17360c147c953439e2a375c0278351006607ac332863f25fa27f45018e051bfe21dc9a18ec11dde1ce43f788532dfa546c21997cb2f4614c425b8c1b1a361c8456885af26f914c627684eb0a6215da777cb6d2c1a2bec9e18ae09baf3c541a880331bae2d1caad8b8d17362ccc58296c11f260ecc965969b0e420c8c12083f11f1a1fd45c1890d0d4a336c616825d0dfa09e4b9a84b7040a5884a414dd79e2a0d4401981eb0c7e4bf44fe8e051dde467c1d987f51bae3b06be78b409baf4bf4501887713fa37fc7028ec10f2a50a4b9f8dd70ec65f2a6ebcf8d1bad0a7e6df8b4d272e0a7a760d60d15f62ca459e8323200e11d407a81c51d81375e3ca94292e7e375c4ec542995e22cec4188b1ea33f5f5cb8c4eef806607ac31f835125fa27f46ff8f150e724b2c809979910a63bbc004967b2c962bc4a9b8b1e9ddf199435c8c450fce1b740fa822d0bba3bba182c6b906093c561a8803303d618fc6808e9b307e5f54a2692fd13fa280c47f8e051bfe21dc9f4919f1e2a40928cfc03306a23404c1f944d0e7e07ac31f9263233e214a78ace9b2852) (ReplayFast.packedGroup 6 0x2e645c586ad0f1a494c5818ce516620d3422991590fce5d3435d89cca4a7089c929562988ae058c8f7559bab3658a2ba8cb1b006e2cc2b96cb99162e0ffc5a0571989ae0a6ab8bc4c3092d5c1e58b872516215c167618820a5db006c97656fb8d821b0c0445629a94620849d48419095a5cb2726d8412201249685780910a262494045875d1c9a038c0359628ad6708ac84d56ad82c217b2b51c20518892f8630e8be0acaf1f841e54a4394861bf2a09c3a507354fe6039882105ce1b82905d3f9170d0af61a9801b057a543c1f342218442358a2f1c6670122134490594130bc5583e3d8883f00ca187442b55458d6e5684bc754e797321c945c054998d821b0c0435433a9464e364248da0a6db3ac45925311aabe2d12976d43326d929be20489188cd752142ca406580ca199c2d285a109a2133c33588fd0f62305ca3f80c10d223b4cb0e48fd858a1464196806f25d919ae03286670b42133c26895150cd6395c348466b80ca305c3d886bf12ea5bb41aa88fd14de19acb8252ef8d6e355e3f3872d2a2a0d546ab52d584ae1c4a94ec1cd08e1486e1a3929908260b7c1f64f8389223e0a905c7bb265d47b636087e6a3b75d64a514d579aae01122f1d2f52e2e5eccbb1406580ca211c2f18667186a45648af94a29ebf2c0c5c08b4523b62c6a74cc20f07e619b619993ce8cd719ac336801c8bc7178c03288470cce1694b8c8e990a064574a514d97965a2e3c6cb8b169d335bb44ba88fd25c5365e3fd8d3188125f2247ec66b0f6e144c7af85ed0d8a365a0c6c1d9031a4e322f1c6670186178c3fa85a50b420424082812d058a12447ac92e30086166429685190f7258722f1c66701860194423884b0b72169407a8aa30a06179c74785ef059240842f18b4517322dd45988ae9067210b40e783831c0a24ac9e18d911606326458d45e38b4a03d42f18b251672475c19c842d1d325ed22f1c74311fa340497789e913ea178c41e891310ee4bc44318d3123da10b491c51ed881250ac96094ed039a07840558c529a632b949738b2c91fb23f4b07916286af008401183571f0d278615a8327062d270612e87f491fb2b945968b7116823b0468b92e680cb303c032483d9d3627bc4fa88ff10ee486c43145e39d3627bc4fa88ff10ee4a7443140659382178c1be913123da61242298a4700c9178eb2b88fd138220f42f18d31107e1edc4f04d318cd6278247ec9c1107a5bb42f19849068e32fc47e8a472b4d23f669887b7262120f66d089c10fde030c336883d0cd62104b5188fc907b20f46d095cf2b4a10ac80992f11f6e583ca73483d9b4227047c6883d11f947b633397b9107d23f64218841148e19b43dc911511fa006488b801d2252482c8f68024907b27047c687ef018619b441e845d061a4b542ca8597178e551296ac5dd0eb927064e0866b108620fc6d0855d25aa3a5ca5152d5938219acbed49c1a5aa1f0c41f866d003a006400d89c1004a3684a4c55bfad5a2cf296acd31062a595a90dc40906c13b663da921a9c8f09641d590d51db136dead084912ee92f5628a92f4949f2d047e38b2c924b17b42f2818b1b6d13360f58047099a19b422b984928fe2494423951502c6115c336808d060a0d1c2f3975125e6293a266c0470cce1332381c847294518f635b94a28acb0ecc50544cd8aca011c0f595c30c7a133439687031c8e006a54dd5bf03b11c0e0f5872d0aca18f402395c317aa1b043818a9b004a022c63b949897ab159431e81eb008e570c5ea801d01424db401287b12d652f5602381eb0f76022c5ea8c7725a918f60f580472b86007c0b28c1f003217b43dd85130a0a31dc31e55c388aa4cd2266c1eb099a1b0c023801b0f7656844228e97099a006c0f580471c8f1eec63b8e46a49b2d2cb2f8b52899b011c0f584cd0d821adc54d80250112022c3b1936c899b01142669879266a0072266c7bb099a1c322b2c04703d65a544258657124a34dcbbf84552a1e445400e924c808f07ac2b280470d821b0c35f95c302c6070cab74df38d6e13246f985a70fea04c402755c3ab861ccc0f556f99c0a366aae1c1eb099207ac02386bf0d861b043f285652b8602442b1808b02ca0c14c428464ab87570c04098690e25570eae193930e26022418580feab875bdc18780ff011155be046808706aa0c1271cc7f91c7220aa5e0c4391661264654f8b1a8bbf157c2b1870c808f4afc02389910aca19a43f3973703d61594b6a96af2ade50e4ae196f90bbe2f041f58a1f2e0e4ea22efd6d50bbe5beab83c5090bd5011e0f5951503d6398c4c88565008e1cb4b8391f52b4e058cc1c80870a2a1d6412e870713cd5c1e023970703d5011e0239880b07307040e19838adeb20543ba9518860b614c1f7404783d626442b286592eea61e4b7a804730ce528c07f8304808f1ed4160876101fe145402356f58cb25bd400c8044b1071a3c3f7586786160c3c38757fd8d161fba723d86729452646332856583d6159435f86b72ff915960f5856513225dfc7239707310607ac2b289911c8e5dfcab181f10dc2528abcfd79f16a5620e0f589911c8e621cc4181eab10f07ac4c880912ac656842f68165011613343868557310e38dc131588789da0a243fa58838aca5dfcb834991b1061594bbf81eb13225c1c4c881eb309a395c023848b0dbe5ff6bfe8564a84f)) (q (ReplayFast.packedGroup 6 0x1e6497a4d7583f2098a60ccb4b161645b456c40a1a8fe1ec435f845b014126ae120827e89c319fc3ea40ffaa9626aa043c0ff22025e8422b808709c103fe3db9474810f058cb028c19010e1d4c07f4c199aea3062a3ac5132bc60aec3ae546797262e6438f94e2a8af036cbde543b8d86292a4d9c3a328ae26cc10d82512cee0ca414c530b82f64c2aa09c2291e1659da9fec22926db0ebc1b953498f86138488052f5848e294a083c345020d4bb65de825923ca50ec61f51e584b2519a083c10728253e0635b947498bf2cfc2168b2a983b5b6c59348df82a622d43b1858c897f10945cb934916f910967c08c5f1601007600e92ec8113199c012808903d64cd49fe80890cce00940f5808d0f7a133499a831126da0244a90415b8bda12fc2d0408991be199c046809102b6564c22c87b9208e4ce497a8089092216820adcc1d0f723bdcc0f86670b42199c0ad8b7311be2d0c60e91e5174a030c5bf802516aa12dc2d282c525ae109427794ff16020134bad54ff97122cbcbce8241121a30b46a251e58f72479477b4c1dab36237e0ad86672dda024472b88df25863be44e448df972e5bb4a7f415b804a581c3dc8ef727fa607c0ad8c1d0b5a2db446f8b6a983b2d3c5a688df8e361faa0adc025183a5a3cb0387b902b6199cac98ef708562754662891511be1ffcb1185ad17aa2c92b11c7ff004a2c845eac33917a9237e4e98be70f723bdc215959316620ce446f560f998a24545ea53fd8d7e54025eac3f927f9022604888fd02ce02220adc667183a581c3dc95932c1e030c0ad8ba51dee10acb14962317aa16c42d685a5020a2b72b11c7b92c4558a60128b3516420ce4b12c7eb13a62f9c46f4bd5811a2f540445623811a0244b0e560f8cce581c3dc933523cb1afc8f25607983a566e04886672b35569e59c842d1649566eaec85a5098223f295bc9db13a630b45f38e29070612dc95b552191fa1692a46c85710853076a90948d0b5a199cae196ed16e20a845b78c3d17861ab460e5521a91a199cae19686a91b009433395c32dda2d3c5a894dd16a62e9c5e1878d18390a76026829c85432db438f8b7082b7023404887b90d723d1cb1a940702b60a82a31c6a3202d50ce96b9462a71b0fd442f536d80421b0438a849125e94b561919740a57f1cb435b977492230fe448852a18d7e1cd476c526fae563112929d36d167146b6353977ca15f0fc46e750658e6e4b527b3c1bf1089329e043810f0b492a0e92487ea924b12fc2f6481f858e2ada270c4571089108e026829a87731154b72416788b2096c1a783a082572a748328a98804b04ac32b8ca7004a02ec8e84065ae7e2cea012c0250256195c30991ad271a4a845ef8065286658ca032c0250256195c65391ad271a184c5ef92a124a6059cad38087266206c4a3f869b09c204ac32b938d004a184c5ef9841194e06c4211869b0ace01948d6949f174a06e440f859722be031c8a58e9b027e1fac1dc89d513b634a44df90af0f165d8418c87d52e5a59020b3d71d0257009409584ad02ce199c541834b01c6187c95f926f124a0584b12492580323d9c3db8925272149be09584ad02ce0094333861f24dd2a0e09581670946009454194339f1a021a541c12b02ce199ca1984b1004a12b430f8a832b4d50ce01284a31506494e046963e82cf199c0b3802500ca50cc7ac85a5021e494c00c52bfadda4afaa19c66702ce1874b0385e6a6931ca457f4d9f96fa2dac56f95831b3d47ae59c8d9f15ad059e01286671506059a5d9cb8122562c0a541cbfd2865059e032812b0962199c5d98ba5095a00940b391eb30824d24036949f291a03b42d08d890b2e12dc3c585ef15061faaa46d1eb0cce4b429a4d6231d1d47ae0b3812b0962128cb19802497c31ee43ad41678cce18742f395f30cce18742f3812b095a54840398be102cd2ece25180252c1e51fc35f87b117be4cc4c3c84d523d504ae0958bb30256199c01297352e914c7e5c08d47171504ae3338595269204ac7ac973d0b494afe5fe9841003104ae095944a950727544ed8cc5185a4c7c37b86a516fa2cec5418b808257199c2ca9349004a583c30e861b257e50cc2bb812aa867023c28992f4a57f00945fe985d30824afa9a4c0250c3a49be03292538f7236228edc3bb053104ae061859909de04ac2d2511788b2513a73ec0bd0d21009601291ad2865187e30e96ee804b009430f84b12945009630f802513135ae4891461f8cce476c2ca861b004a3fec06186df0d7a187c35d926f291a17b425f92d709c912fe2ac849106590106a8881bb10890096333806524a6566cb89934900820094a8e404189620d1c9c8861b082658a4ba684bf057a4afa012c6672b36494c25893491cfa4674b8983470bca179c2cd8163004a01c4209974d097e5e5a012c1630f7e141491e973330d6273c0448989004a0104356878d0e7a339488b574d88aa5deaacdd4a324a64d2630e8058a4a7199c032959b0962165430e8e7d24a6547273ed19d096201946c4834d08a61f9c73e87c32e9a5fd2929c6672b3612c42cc9253097e059406e85ed25ae156427284e70e7a013a929d59b0962166406386670b2a494c30d8e57242e52a419897630d7a1aec9a457638dbe1b9438b8205194332843f552bf803a4d2225fc4b12fe64afc25f5253a33a18749c884b11726) (q (ReplayFast.packedGroup 6 0x9f408d8364a3f711ec25d428b96ee16cc1455195a5b22d9c5ba85f116ad45e642692329d4f042c1a683a5082e016440d928d06ea0dcc34580db03e23a9a884cd29129e474c1b4833710b6101c44151018d6a253a84bc409221141c625b9096a01347ec07488171ef212b42ce4e478d7e1cd47234f77ab42146277bc46f08e20c6c92c4ed18fca125a753c5a90982562a74bcb5d0eea2d8a742c66f0b4139fe5cb8b8917f62e4272bc5ad21bd028e00e80a29c9b155c2b1869e9bf312ac547414181d60ecc9c78140986f090461b8dd89be315e45b44cd1909a33426e2c62b1ef136b6082942c9b4f35bc78781ea9adf0eac6b783b1076a369a6b7c3b1163a2d641d58b3306620ed45758b690af2571c5bb8a1117424d642048d8311f635bc4634da7963a2ccc1988aeb16b2011c5a383f31b0623ec5f3981301ea349ca264d6f99320eac59983b50fde1f5c58e833116b22bac06995c716ee21345d084090bf645aa434c1ff10d134ae7cb8d2b2d3934de97585a08d2f1024191869708dd3206204835927325a7400e8b369813381416a4bfd8b42169c33786710182010c97187b91d09291e35c86e50456088c9aa852f00e5273e30e8627166e190c59c4657af8a501a2d1c43925161faa287c5ad174d075600e81d48883067c0ce838285174a1457541d58cca1324c264087803a110202bc595095a4eaa012c7eb191a4d6a00ec01d25360074043802500ae0a2c5ce8b970b463dda02bc1d5010e143c012801d1092195c5a18b2f067210b45ce89cf12125e6c02b4657804a021cb768e4c804b021c00e8657004a453401281d5803a195c7a08667249e06fc6934025810e00942898bfd003a195c0ea49cf8ffe291a012c087004a143e00e86570112015c089924e81131ee4ac94025803a21240438c810112143c00e88491902195c02b82c50a2a00945988b1f16521c7c69b92e30f7230246628c6b0bde179cb0e80bf139d34de00e865703721fac2f389d50bde41c2012c01d1092320402b80f51a6e00943ff8339085a36b45238908804b009400e88491902015c07a8d370e0e2cf438f8bc313a62f9c6b7832f0eea32fc6f04d6f81ea0e0c2158ef70f7244a408495049a6f2e2c5a28bc3190b0ce46d3450f96822e643ff850e99035bb4c2e98412b112f7e6f8837682e3066c0b88ed097ab2b5cbe78b08948f007432b960e93931dc43b9888682c3114c4214087810e007432b816101120104bdf924e93675e1c10a48fd83a211d23a8c323047a3b4423a4087803a195c0438667ab663d02043c01d1092021ca8e4161803a195c0ad4087810e00741fd80252b8200744248025010e05841fd945c82c300741fd80252bfe2d5a043c01d1092021ca8f81610cce143c3b28a3d157a2cfc5958b8526ea2f0a287c01d16822cb419c850f121236b407a8d268a1f2d04ac38cc5122a143a383ca2915522cd45908ba726f1199e048801d0cae39fc47e8d268a1f007432b8b4117aa2cb20b0cb93168a2cc45cc8339085a02245c5871f256e2f0a044c01d0cae2f5a043c025003a212432b84552b863bdc3c595d9096e021c0448b51147a2a0455e8b8f170a2f0c38f89d50142331469487d70d461f7c35786b11bd61df47318b150812609c6c24089803a195cae184552bb212dc77b878b01122e1c35680a1174a00945a9801d0cae16c48ae8ae4814335ac37b4089803a212432b95c32bb212dc3b2808797262e2c5cc871f0fd63214714401d810e199c01281eb003a51fc266808901424bdc2d240a19eba028200ec667010e00940f584cd02c21cb435b95450fce17942f68df9004a021c0f5801d02c21cb4aa286b70cce17942f692f302ae5f8c03943958e6a3712196d5b9248d0586a51801d804a021c0f58667108e31dc42187b129fe0584012808703d6199c63b87b1108e34dc0448019257e00720b0c025010e07ac3338c77108e1c1c3f74087865a05840438395004a291c3db8bde872b0e540b04505a012035a0b0d59b16e600945aa832d173a180c0438b430cce05849b88ef70856141464095cb18d6042c4fa919515cd14162628160865b021c19685050a2613149b74505865a0e56043959b16e602243339101205e44045a1802516aa2cbc1ca8c8126de04240df851515ce3bdc3a888e116310e565978b43085a44040128b55072a4b442608ae70ea253921cad1011d4e3bda196d59b010e2d0c0128b5516e602243338161011e4dc477b883f0856572c28280c3098a32046b79431072a042c28789c915ce30e45d59433163226cc0274161ab360224333910129fe3bdc3e18161022650246408ed5287a45e20b0d59b0cce022488094ff1dee1f0c5cb8b91010e1d8c5bf86b70fce168435b94ff1dee1c1c267832d0dc251f40b097908bc750247f24087ab36022433380871cae178c7264e57810e566ca8e4087ab360224333950b1d2e4b0c33380892b36021c72b95d32691542e043950a9b13058c1964bdf8a262f7a2f1c7b71b11141604784d10bc614146b755cba6e2554c77b4e978b4215842ac8e971ded566ebdf959aa0d341a457e52dba5b62c82acdc6670112493c01292d12c851d46ae58f8d0ea25ab4ac55521ad425382a7cd4f916d950061be9400a9ff06fc0dd8925190151d659295a70705493e00c987a97bf2f7c979934e97731df45dc924ea5eb) (ReplayFast.packedGroup 6 0xc643f381f7053544561988ba108722b245468a4916ce4d64a188bf3219e253c8638c41129602cc71e80f9080a101c45a8893110e05442f984f30bad08ce4ba8b3116360cc421c929f222a0fc47b4823308e224ac47f8e0506c6366c06380f50b32524c2d3825d09ae01cc172829aa53f3b4c33497aaa22b4a8c2628975222a0b0494f8dd693232cc45ba8cab15d22e8421c89911c0a24ac4fe8f6d17e63ed41f88b67172625d495184c1139a4a7cba982c11da61192951c5a10b4e19a43328aa325c635f48cf4df996622e8421c917317162cc4581824116ea2ba40e792a32a3606a435c8cbf23fe37e4a4c551b97162e04c30951b068e25d47c39589139a038c9a4c5990a6a165a951cba108721f6c7cd950926920e041a38e05197e3e1c49589cd08e20fc4951551b96061c7459882412a3653ac31f890d0b4230b4bc55589a4ce25d495189cc99572e845988b1b066254246554f098c4a3c22aa2cb590c062e82757ceaf168a0ce4598551f8b3e0704bba551d8bbe5dd40e085a697eb0c8c10784391a260cc470589fd279e08e447f88c9080a101c3bb83650d522fd222fc345069235f4a1c845ea6c30ecc1a28c0d206a06d454d53398eea2d9a99bc4c91c2a41bc2ab984c9dab1adc7fe869fa6c21c42022cbbd099e096439886b72ac6479499c8045069e3b5499b8eee83af14d41bc95b90b2618d20c8c6990d3e06440eb4cc999921faa26fc1970d8a137aa85c1970d8a1b9426fc535091a137c03954ff955a007456653d38ffa003405593d31a9a151428054e58ffa2ccc00e8b22a93337a4b418e630d2212ac52390f082eb07340ba8476a8bb2ca459987950c86200c415544d8c7e2f5a951c347003e038c95185990b2e00c429a943d80da18e2a19c6bf1cc54a8e9518e24a71b0fdc9c654319742190c5b353938e8a1742045c6c329325bec0459392a85b322c5f953bf96422b645ac8b35277e2d22a03c5af16ad49f693e8b30a7b70fb41f381bb18cd4e3e21583e721934324b809626a6e32d745b3876b16c14dbe21c8b22a69354244ba8f9a9d6f0eb45578eb702162f141a792f38abe3b4cc3b411b8662046a95bd35917425b8441544d58b2a13545e25281a3de4a041f45259831e06c40ec5137a4ce12b45d750c79a2610e4b7c89fc9d234adc69dcb250c862c8a655cba116ea2ba45988b1b168a02f48b7445f8382168200ccc0f108e213439f87f5154e0eac69d8018817b249c645892b1c0a3e5c7a7937a8033006425880bc86db272c08789fd1406381443b8caa817b1cfc2ca987d1475006639f87f5075632645538c0f109a211c00c85950b325d64a25862f1476031c8a5801f004202e405e96210b4a1f9c25b93410c7e1b24bb98e9b1d222ddc5758b1d16662d1c0e7811b87e642cc6c840198e7e2a9c64c87f50756303c423884d094612b400c85a70b4a12dc262863f06da19cc76981bd0236455422f9527282a44dc08e8e908237169c26288470b4a213425b836d0ce602343e381bd1da612b49a084a3218e031c08d9155a752579c1f4411b8b4a18fc2d384b71d22046a863d5a30eb1046e74d85a5037a2e6c5bb8b1d168e432408d83f324b2568c438892a86db18fc256884d108e448c8638669018e452c3a4836d1d363a445cd8b77163a2d1c86483f321664962748d2fd13fa280c6ff8877240a2014b80952122aa2c447488b16a40b2d0459d89d91679455697e89fd11fe3a6c8285049a6922c92655ce9b26dd0db6b9b93a92da603b68cf846480331cfc3fa83ab19322a9c00c91230c3a456c0e0936880331cfc5538c990fea0eac607836d003218c42cb8cab209203b222fce9b25e63f2c4e59371021f48bcb13882c81db18c44104019895a0db42d09341096e3d6455184a3108e01cc0768cab021e030400c938f102e467c22f40ed954603d4423884d0d2203b42cb881729024a2c72a952725e6272c9028e0513fa4554bc1538f8b4212dc7ac80f5108e213400f8cab021e030400c91ef0fce4bcc35186c91f963f143c592051c0a27f48aa9094a40b3a6c95f937b16522c9c38c920486db03d4423884d0c7e07049b481150ce6165c048881708ca0db474d92f325fa4dc64fe8a031c0a21dc9b7d2eb26f64d265838ad522de2c7a979cb9b16ee2c745998b472192604c68b9258a5d72c3c95b8b24a57f59b458b8d9b16594ade21c8d9aa53720044018b60a5170d4cbd25205a40a27f47028dff0dee59ac5898d9b165148164159155a45e273a89bcaeb15c22b7c5728ad72e023a42863d1230c3a455269dd20518aa2f5c05c810f224619cc7df856305124f9a601c77718050ff61158072850f0964632411b89461f9c9ed8b1d218e2ccc1978b4709622e0c24c8585050e1c5c39f8733160a2e3410782410d4a44ac69d811b1816265c0258909194a21f48e2836106ca227405483fd01b10a1e25187e727b62c74863832f168e12c45c187ef14221fd45bb90c917360fcc92c892b125223fc48a8361140e0d8c1028b05018e165c8918a3b102e3f741e482a305d20a1c6329659226d49661f9916d30fe60fc575524f91fe259408b8b592f9e360c0698b330fc20ccc1b48b47040a011c5b485af16ee3004582804f041e2e0c39c8a11174217ec2c8849909de1b8cc4192478d7a30d213ec53321f9046e198898d132e2f9c4718ca5238a)))) (q (q (ReplayFast.packedGroup 6 0x133431980670a422c2c5878e47b07e4382290c4cd0c66303c423826d1c8e407453a8b5b23b22ddc2bc8521307e2b74bc889fd140623fc7028877180234ec74883310872383c91880f71192074c7b782370d4631945b65791a03a13343198c0f108e1484853cb7716e22d6c8ec8c011a7610e4416878b201e1e548534521b07e14821afc35f0b21148672384cd203a2d6c2bc8633181e211c5bb8b7123b228c453a85ef15ba034c6008b250662431c689933b01ee27f44fd896111f623244a585911c1e078c2e8847d0d9e148280ece47099a60fcbd084cd0bde18cc6078e47307e211c82c9791142b15e42d78a59142a200c60095fb2f8a0cc486389fd13f6382c464894b03d217442ea8487034602c480e80fcaf8b344c80c57918c8641fa723d83f169613345a48633181e211c5ac864310062d4c2f797911302322c5f9882b16425e7c3ca834d1c8d5e4656c8b4b039e190c4018a29155229b47d1856b0ad23004590843917e6431c50180f910ee3db4bc88474af7f1d8c5ae57b987da0f9c0dd8464af670ed47874e479c8e2d3abd5c52f26815e967148b60af4341fc5ad53b79a724edcbcdc45708aa006a9dbcd3910864edc338801aaf2f1ee4b115791880e312a99dc3310872322c5f388c7105a42a4351878b0f2a08dc99d8b6caf1f4fbc2cb90f101c303843484e0f8662383a95bd2b717155e1e5c68b33160a5a6c5a3578185865e02222c7ab088a20b2827c6af209d55e62589578aeff128c27255bdab7a2e72bbbc6c1099e5dd62d0865b2a3f169ca8f85a0a7df46a49f757618dc21b7c11584b300e55d6e07586290b2d117e35b8de31bd2117aba9caeb0f1e2b8ab21d3cb29455806b219600a99f533c00d57498d6e1cbcb99c5df2ee9117e22f9732adf35be45ae57418c862d2ab9fcb8316d6190c5ae573d8f665cde3da801aae6b1c3cab187c4ae670d24a1c85a6ae572c8c2f88b24ae273f2c41556f98e4a2d8ab57c7e506920d2cb5756f38f1e2e5a0abc1570bd55bb65ac85fb16d15b965aa85fb16c958b6264962d28c15b6e6c28d7130a15b4e5ae872715e95ae65c0872716055ab633786710992419400d51db969a1c945a944238846476aa4dd613293617aab43c3a5206959663c58711046e3822b20d641158d3f7e19d833d10c213f47ef56419e9e401ab1fc0e9207558d69c89284ac671664b14c535032e18e27f7c2090016005c1b0817f1fdd37be51d805883b70134557810b1bde06dc0ed562782123152b11c6710cde006ab07c03b007a4714532554d90560bfc417527d8e7a2ec28a6c01b0cc2453293ccb3324fa432493c810ea8a31ce47b884b120260184277869521f94d1635c9344a6c314d467b52e1965a2c9c38c8b28a52b2bf41d58b2aa5231f2c23b51af88b6006a712d1af15e9019670288c90d4a019260fccd70eb61d7431586c50a2d0cb6c118b52850b554c42085631085037e7c98b9a80cf307c7128066817302442324067983e0cb46578067108e48d41a3841725225f7405c919f01be11947a285a481bf105c91a8caf109a019c5f180df183e4a4405c801f2fba4a541a386e9074e315c84f8373050a32620f9c83303e620ba60fd235082e0d1cc38804f183e2f8c033801f195e21343f38cbf252a056405d8375142601643f686db0c6a14cc2775295882e5c44036929481bf32bc4269235068e1f9c06f8c1f0d6e4b8206fc34700ce1f9c5f1801f195e213491a84171c4a4a44bee80df252a5c4435f92e0a52b01c431a8058a5232f8c033801f195e21341a38417006201c403686352ddd3896196806717c632bc423884d068e105c0718e2500323b4caa6830308ca0fb404880bf252943061d38374983f019c20b80e31c4a08ac51d859697c7019c010801f195e211c02395ff183e4a445f190c10e910cb6033801f068e105c67780bb1cde00c2033c06700b107ce401879516c5019e6578847246a0d1c20b95ff00ce07cc51d863105be0adc1b98691074e57643f38f45092616820f9c32d03e60b7c348945126c2581e35d87e6a8a31a44077807306ea00c429a87ed28a157fe30e8046a6c301b40ca8030a46b105c40d8347082e0ecc1ba80e5246a133406d93b306e607cc16f884726c2576404682c70d221b14039808f0a161d643e38f0f17460c0aaecc34702d2467c2328e3ea7670d1c20b93b2a6c32134a8b93612ba7042c75f53b3a7663c02ae5c4c90e662f5cad9cfbf0a61568ea8b9361021613742d4559b8c863e72333c65d0ccd564e12092ccab1715bc3d485490dfd56263ef8335066e218475588930f561be2a95c84919ae371440d49c7900e271a8bec6b922f9546e4249232a933082471e894ea897148c2ec52a392ee14a4441860f05b237ea94fc241105a38246b3c9fd0fbe359a938c82d203649c266ac33319a932ae7b8873919561fba88ad3c7076d14862908fe69fb310e419890969bf33814495847499571fb434784ec8037006ca954a33b07e0eb47f9883b1fb1273621c886f105a20cc07a87d70c7e3c9c0504233ade608cc6fc899190a637f2119c23307623a92119c23310a6498a119c23317161cd4c4042338466214c910423397021a943748b3116362dd45d0843915d2073c65583c1132208dc1228247222a08cc5c98a332eee3ed41f8944b14064a8c245825d10ee273423a835309ae) (ReplayFast.packedGroup 6 0x5861a6845302c221042b195110f864e0c1878ab707de106c05f81688ff7201c57a878d0ff62d9c0338b0d187641b274ed29b172a201c5b44e27962e2d8c57f8b8f0662271c1208e9d0d5a24244cd8b9b180e1be44238e26adab1d945b05699821216a27a0c84b1e81571e274812904822bc2274c79509d14a7e3748aed163a439c21c929ea98310ac421548b8cba20fa9dfc33108724f3a73dc94b1cf544fe0948b3ca14f576c5c54ea996c6201c5c74dd7950e5a626b1cadb197316bc5a44c0f900e2d9a470cae916622c6c5ba8b5711c22d1250acb2515ee2dbcb5f8b708fe31edc3dc801a86db501c5ba4309a5362d8c32194c085071cec55382830513008c010893f09820eac2d085a70382375a141d7e5142a3ff439d87f1104a24fc14182891ac65d1a144cea9142a24fc144873b14225f945539891098a0c2400c8ffd03d609ac348836d011a0c2ca4586732fcd1fc67fe97e50612285400c873b154e571c42387f105061b8435e826b2e8e60a2184d7e50e76284400c8ffd03d62d6c8ec8a15046e2a9c6808b25161e0cc4607852106122064b6a8847227e2ddc62289cb09d1303e5928b0f06624fa465c9252942b00647fe81eb0e762a9c5088a15180234046078e9b16e22ce49f48b0f16962d6c59288fb0af2202c99d98b09d531cec6b24c0f942a0db67fe8d011d5200640f5873b154e284449f836d0d72311436f828d270a12bc9a0989086db00646078847219262c40f58fcb1d360db4a41902b01ea280c2d288770c7e538476b85af31453aa639d8aa700323ff40f58a1116164efc6e4c8253161285600c8ffd03d61cec5538a110a42019c75486bd0d2220644238dc9061228545858ad916422d245ac843917e6371c620430980321cec50885211032211c7fe86a300ce07ac587830916962d6c5bb8b25214e15e4c244dc982223722853c73b14222ddc7fe801903d61af431f90a70b4a30d44fe80f51c0a4baa50ac01903d6019cbc8907f003217c4c598643142962d63218f06b167211c82c58b1981e211cbf94ea98e765b547548690b15f094c63253b7908e4eda7fec6b70992547c7fe56f7a8be5bdaa1cc345069650e434f53a589f64e92c56c81b1d86407ac55c42d23e55d06ba08b48b1532d7c2bc8b4eb14f2d742bc8b4cb14b2bd42bc8af2b1472b642bc8ada9b7f36fc5ac58a1963a2e0c5a38b05171a3f7466a589f9b4207aa9dfcb4b166a0fcc9df589d961a15e458553c988662cda062c0c50d2141268248b3297ab2c7c5ea8b34821b2d1c1998b1c808704340214df1a7922cfc4058b6089cb37c45ac44b5896a1392c4dcb2b16de2fcc5b040659d3623fc03295be93f32c1c59389f915dd4d869b08818aa3f1ccc2648bd70ac6547a9d9cdfd0e66132442988370fea16a4a1b93e102120eda8d3c347082e284c1f680bb030e4eca34fc69f0e19406e219959b2036469a9aac34926a9387e3988e1eb1331e3461b5897946e0162c4ac7170e421b9c1148b00a3831cbcc26453b8a764702746d15722623a3400d5877b0ee61eac49c847202544ee072913ab12356cc2d0588f8e723854264913d0aae14c2922d2450ba962366038af4b1175ac459f5889a70a568450b501f9032407c40d58878d7a08b2c42c04909cd291e0728a46b10728dc66b587f864630da523c3a506e9075e0eb88208cc700744248634802732bc40c881b0026065c52346618cc2198a8bdd17b07cd61f61d98ba287fb0ff41b95355868e0d2c9aa848d0d214f661d993d8b0f71ae440d8819032e01cc1739198a13b61ec35c84cd2752145c410855d0a424272c3dc6b90ebe4e144f293a90a422082c3bc8192ff7310c29a917c8cc7198c00d5435aff6467c0ff9434b0d7070400d4d719ae211dac33c6b90dbe1b849c289e51413285c2ae875a86ab1ae44ba8cbf0dbe0d542558690802f28241b2801706d20cdc203920ca1971c7444390cb24194426107871d0d4a349469486d514120d94293849b0fb61f848844cbd868a0eb481a928d197a568ac30c84d1fe5563e49589ef262e37acac7585d812a17ec74b40b9811e02e2c28c34707d947ce19c91f31f8d4d0e3ad855d0ebd3d863d98f6088c30d1c9a18c1708c14d0e1a382c1233e0f9c2278315154661441bc837501220d1c4ba87e70b4e08bc362934300e2145c7e25851868e467c05d8f8712ea1a42230c34708c20dcc1ba830307ce0fb40dd9851003511861a383a730ba0c0c16183790fce1b14348961f01760fa4c30846100356186047985308c961761f383ed2f7206ec551801b30a719bc2d258518176061c0b48665213e4daac24d7f91a2561060e1801a9bf710246fd5839a2960fa2c13d26706de4d22c11c5350b3136a62278da8b03f0c8c3938278afeb023c0488462afe75fcc00c8b58afe716146b7c73f1ade24fabf1c6a5093612740178dff0af2200c6a1879513b22324afa882b03ce27ec4a58d4d0ba202d42a18861128e1d8c28057db83ce1c6435285f90bfa1de4443920d11ae1b54af0835b03ce5784198980b04915f163ba8b5caf235e447238b1716222c7498285211b455e4672385212f22019c6d18b1caf231cec5538e47127e0eac1d88b1b163a5e44b6a8ea90d2213046eb86710b415e4635c94a8ae7f190cb9f901da6722d8a723c8251c8e019c748c853181d18ce99c8b5c8a43)) (q (ReplayFast.packedGroup 6 0x40c5968241101e25ac58b8409066242a44848cc51a52373c1b1820f018e2df439c91051ca257546c2496b818605c400e8b630ffa040c59680f115fe3c0c5c38ac1150a29041d992cb068e3fac3fa8b7d16e21c5c2fa896b24ce49b41ba93d9146525ae1a3801d00de147c4b583f106ea0dcc519c0db06064eba4b5c6a5048220544f789f51bfe21dc3c08dd91a8a11c4237854b039a415a418c3b3068e4b2c40791f901d24a149338a4b0a5e52920b8caff1e062e1c0818b2d0482030c5608a8514822e6cb3681710b6e4b2c58b45b7981242a20b8c1032cda030c4078b9b15fe3c0c5c38b2d01e21fa408b8ac1150a29045be88310f521eac5198b17068e0ecc3fa817116c63a9433a8bed1dda16dc1f8837506e64f6406d83032bb20234bdc45b78bf64364326888f12d616da5f6c347226e47e2519c33121b5040e07880c31e060eb4899834d020635247be44d98baa17440b9847d17d913561a683ad02165a1c93b845307a6357c75240f19e0603c45cd84d9075a135458b8c47068a042c94695a31466096c93b44d595fe2d040788b9b09b244cc5be83ad003a2d8c06187ff1e062e1c66a820f0af22f2c5a985ef09aa1fd226ccf0301e22e6c26c8b711fd6394439c8fb689b33c0c7608909198a03c45cd801d16c6030c5a083f9273105c673681ea81e3030c5a08129162e0ecc41283f90ffe203c78181172a2e3a9433a80f102160d14946839b1abe49dc12d8ebb221616a426e84d881e32d042198aff170e2b045428b2d1d820ce41208e09121238143d487ab122a24ac1e5817108e1030e7818b99307e2bfc0788b1719da545c91a8847109a2d0465e8b9b16e2201459683391c4e18fc32180c316c503c65cc983f06b2313c42397991732313c4268b71108e2e6cc1f8aff06b23c0c6828b631006190c790832f06622cb408583ad2266040c0ec839b073a03c43fa8b7d085608dc0248717041e33044174f219732313c4268b71108e2e6c7818d0516c6190c401983f15fe2e1c713810b075a44cc1a681d907361fd45be8b5308561c5c352820f210227ec4174e2797362e1c596966d212a381c60341d982160eb41a68bc503b213743fa4d0583d65d6465984ad2751313e5cc983f15fe0d647818b871fe61fcc3f79013165a1c5c5be8fb706620904352820f26ca41b424c8b63189e389c2bc8b53181616644cd812d18da3512627c331048208349b284991732083c352874327462d4c24e8d052086035440d8901189e4ea440c8cdb096e14ccc4291ba9a0b2b045208f20841b0b4c682820c8207007c08192769a930d346a487e6a2b7200cc2441d9873604fc09e84d901ce076286dc20f20e542ee198820f118e5f52725c4090662392a781c73318aa02fc082c10527d535566aa83608e0b48543828f02a0e70b542048f4ca0ab36148c68fd89b0f361c6c24f838e6637f469a8e51108e4eca7bbc7330992596469a4f0f838661e2779c49922553ade3998db79be602fa1bdc01931010d2e9c885950b2e521425687be836703a40d941d596da436c5bb41658c26194c5538c9922b503be21c8b1c817f547c69a408ba946011e0b2808b143e03bc0ea8047083a02fc11283b1298e0dec1a593fa9b4f1f941a4943883ab03bc045861702ca07ac39681d5083f013cc47404782ca107c0238c9f83d61cd45f1c01d1b4d011e045861701de00740b28047204a1f1485d808b0c2e03bc00e8165008e40943e284330ec62dbc5718b5117562c523e2d4df1735107e0458617003a0594023953283ab1adc721408b811603bec1f80bf82ca07ac3998bd71be60752045c16503d602fc928808b017e37a40b281eb0e6637ca05fc08b01de17ac05f841e8a130eac787441f82ca31540f540ef803a0594023808b00425c1428c855b0ab2179c05f85aa8117022c0778821031217aa077c08b02ca07ac00e8047216a03bc8f6869081df022c0b281eb003a011c85a94b6811700740b281eb01de022c28486910d8620840238ec32d5e1f9a077c01d304a05940f580470e6a1cb4a9988190fda05940f5872d0e6a208400e96ef083e142407796af28761f9a045c7c51f06022c7bb47c58aba1f14be8808d2df636da4c4c19305ce0dc4210416582ca2624bac41658c3a2f8c00e87fb02ca2c545ca90730b2a448c063982916f6006457e820f20aa2cacb718331193e433a0b2cbe31de60594aff8b7d003a2e6c5f18b170c3a1fec2ca912301ba006457f8eb70d22553c247848b0c7e38dc2d38b2d01ea431a75bc5950932545475b8b8726ca2cb2affc61d274f60a42ca507397c63bce30e8ef282cb18745f1801d0b2a448ca42914b3052059482a80190ec6619282ac3ad1381059630e8595290a05740b29515274e1a423fdc7fb003a3e6ca9395ff00ce13342ca91230932031cc14801929061f6c3eb9055171e2dec57e820f0e4e41cc36a582989664eaaa41cb1510022c72836cda109991fee6f88e9d181e4edc3fd4ea988ae006a607cfa1181e2e4a3fdce9d31261fec74e8b851be2211c0b08b2b00ce2c547548b7b20da2bf48bc87fb1d3a211cc148b512442520ac14cdf11d3a5f9e42393a2a0db0c8c12087210fb65f9a3fdcdf11d3a201c423816116462d7c754906d0ff55f9e1078c3b04f21e2c46d884117ce10ac603579187da467c16353a3a7462062836c2832f7d) (q (ReplayFast.packedGroup 6 0x307c22e905f0fde206c58f873f07e22bc485d8b091b8a2062210c537076a32ccbac91231312108412e82e520a54996a2d8cbe9fa30cc421c8241180e382448687d71fa13a065a0867506b22cf40198b3722522d1c7e5908113fa3a04c1f8b3b22662c7c74d95c6a2530d64865c847315942067e5864324a13a0659a8117167a2d0438c86a50d9628945528a69110a31cc47f8779307e2bc497d87772ada1b5486580d5002d37c6104908123a5253674d923688bb21244a688492796199c32e883f08ba2b5c6f8949116851176a2a955308ba57643e14df1aa5e409c59d4c1f9876307c631d5a31be130ee5a28c09003a2a1a60fcc63168e212482f87f716822c7c5848e8116862064b4a8c1f0c562cf43c5987b1676499461d8ad724422bc2740cc63168e212400e8e81146e18ac8948b3b0d72206c60f82e105ce1edc3af950b0a2d44a67408627166a318c5a3884916821fdc584905f163e1f6c3eb8a25154a29a49378bb513aa276c4ef8d29185a21dc821881b183e0fc43c587b10f721edc01b8919167a44a410480cf0dee602c0cc8c03111e12e442d4e81aa12318e7e58617304a2d0c4bb88211d02318c5844e8186b23b0c7404c1f803a2a1c5a2881b003a620c1709443183d542666b8b46a4df1c945a04e81900a3f2ca848617304a2d0c59a88252a4e2d047408b3b0e4a2ed44e98c8b17ce49bc2d88ad717ae0fec59e8b1f139b1e544e6526f8ca63f2a740c6170d7249bc3298e8092ef20145a088252a4e3f2ca8487db0c3a25dc59c88212c261ae493789892075584e30e882107e22cec3929123018e584c48c850d2dde2c224bbcfcb2a1220944bb54b58c3a52d24bbc61d0cea1fa4a5a4611911e25dc30856fb8a9a0bcc44756afa51a2abc12a8ecaad0f340470ac04f0d1f37f470a87330992624434785a0ad07427c023561596822c2433a85af15ae60fc67683b30aca3dc459e8b3b2c2a5966423982aac2b2d1c65e97c2abff089c51b55d98cbe042468e55d59bd61dc444191b50f4a20b2ad6c77f1b6a2ffa70ec79d1c39568e00e9526aadf0ea40ed556d866e033c1b250818fb21f743f09080a0bf212482f91310cc2210a125c8d9049538361918d951c19553e59387251659551681d95332a8a57a407a863f0ca6197c2cf97331f961c5c41290c9105e27f468887eb1632431c5975545a07654cc3f386270b2a607425393aaaa671b04361961eaa4312842c8551f81c6166aa86d03b0c4e039c87893ef04420372a75c1c1281d537e87880dca98f211c420533babea604226cc02b09b1391e33a8e469f13475499d40bd86fa02f2695cf891a55436641290d882c300740b04bfd803a2ff2a52d521167942564129094819b007406653f7a8b658529f4c71f31290a2e1458b9e808306f40205389aede4fa26b0d1ff2a1911164028444869f0d3c6b052f582be55ba72ece5d2bcd3fae1a48fea948f0d145234ee98e324bd26fbc01d271136a61a68da897b70d14b4346918f6237da0b4cbdb28b5038e071869082b30564348415f82be1a42088c1110d21037606e869081b7036c34840c181821a4205dc0bb0d21029e0538690804300840b4401f803e05a208ac01f02291f061a28ee90ce219bc040839b0f825c244854ee99dd252941a293f70735529622d80809dd350fc96485a502223ba4348545795ea17ec579543f868a5a1c085928d08b61164a1f945f1af25a0c13294570d2152462d88b34a8772e24a1ccb4f286316c4570469b8ace071434d53fb97861fac3918afea7d74d645d096e1178220b29d9c6b92a0221129d7d6e10f163c4442093658cba215a6c3cb6916662d642fd83311b0d4adea1892b6a6a7579c65f52b58e764082928c82b1f3a55b2927c0c315c948d692789eea42b2bd4bf08b5ea3db1ce48104bc197822e828a6c0ef160d44de05491c486a329045428ac117322e6c0618b1715ca2cb49c0835116a5436e5948afb24322cf27e0cfc10b410c5e1608316a14f2dd40e78ae8a0db27bc6398ddaa0bf44c422d914ca0af18a4bc75037885a411280dcb9916e22d045729587208a2d8a7f5c22304053f7e425884310821ee43304fb796ae2d2459a8ad9208a2d2a6f4cde91f0e1a427a0cb87167a2d7c57d8ae116da0c8c80d4f218c862d7a736caf70c862bd2713d491169d35265c594eb1c0e429a682d54516ed330681b915f0d21048e76c8122989f1f0495a8690988f14f437f4c09b0623e245a2412380361ecc0914a338fca0e740fe927692d700745cd8ac1150a29048e880c71fb22e644268da090632e643fe9353003a2d8a3d7c0e92b5905c6af8939082070cc4352871d20bd03c62bc8b52818760fc0618171003a2d8c4b5842b01e217d47a08b7081e32bfc7818b8714662df438e80c302062cb44b58435086e10ac0b8801d16c61ff407882410782392c58b83b3068e20c45a985790f5e29cc1f8987506e51ebe352842b003a2d8c4128ac1150a29044f789e91bfe23244988a531a8a1e2c2a5884510da224c31f89b71fbe1eba519c103165a25ac21a8437018605c400e8b630ffa2bfc07883c11e062e1c5608a8514821ce49658e51162e2dc420483310bea5f246c28d55018e27bc4f4820b040e441447f893116a615e482180cf11921abcc0d8861116a224c279925a92d7030c0b8801d16c61ff457f8f03170e) (ReplayFast.packedGroup 6 0x4bee1928474a5e35134689526f902611ba1cbcdc302220e5c3608714a4c7196c32f801aa3d7002407f5101867644028cbc68b0b2d04162d385a102120414b995129899e516a86ad0d50372007a86ad67903720082829c0af232d0dae2b787a906d535c686a83989a570cc42254c8188720b5241ec64d087a20ba308c40914e508464268dfc81ff03fc39980ff04222d1497882f18d6e02fa108c211166a0bc456b8a112fbd0bc678180fe842303fc8ce8d711612184407f90530e6a498c5a28c3b042239442848b47163e34ac7a78bee842335c49318b452d2e414c5848b3b22522b5c30880ff144a29a459c8c8113de27cc4fa88ff10f221dc8f58f6d05e2300458f8e9b107a10dc79a82111682460ca268fa2a4c700648294cc18d7e3302829caf116765f6489480ff0e662844829512981fe460407f97b315e235c45848611163e44a45a28c3b1c9634c48938b3aa25303fc6fe97b315e221344238b4116722d1c8648323233a2cec89487270ad21e6c73c8d4ea2532c7c21c80ff2f662bc45a083231ae22c2474d8a25154a29a459d954b277e0fc46598b371f962fcc3218a031c1621dc11e8e0c9ae344a4c0b8d70a25303fc6b88b4525e21cb435b86e12ec208ac1119056a17710dc0e384749ae335c403095cb01fd35c650580fe9acf0e9c505461181fe359c59a8d71168217bc3088b450eea2cec87890b3a8b6378a308cd67166a605c3084d718c22359c59a85ef144a2a945348b1f217621344258b45168e35c48598b089ae3184407f8d67166a5d6c6b8872d0d6e5d826b8c6111ae242ea865cf8d01c542ee6fe80fea167165c0638fd88c2318445a050af891a1652308cb39215e2d1c85985290c2142ce2f780ff0c1217dc0be818303022d1459b80470d7e1f9c15f832f28b647fc8648b09216611c2857cb390bde007459b85f51b462d12308c8251672359c59a80ff0e661fbc429861120a60dec578505381fe09b433cc04f2b95184607f8d67166a282c41297b30aca0eb45788b091d362c7c864832320a618442b4879b1a9e27fc4df87d50e4e467459d461181fe359c59a97b315e20c8c4078a25154a29a4308847508de19e41f884051966217c7e58bcf047a382a308c92b124e3814645923117e608f4308505381fe36544958e0522ca4dea6b3c5851ace19d42f8966320a62cda840cdc7277d414e07f8e81808e375e35f8733017d359e07f8b390e66359a6b8c84d2b51359e5088b450bf62cdc148c4c92cd103fe07f9053166a07ac59b8739052217ec2f88b4514222ce2148d053166a0a4456b97df168203fc39c8b3d183e39445a387951ace001458f90c9021e27f47028dff2cca32645784d6781fe1ce47288b47167a2d043ca8c1f05222b5c8298b35144a2a9458480d31ee228448408b4507565a5c6c28af11c7202548b589ef13ea1c84191843b0fbe37fc43b91e30efa1dec8c786f685232d04c1f8af101fe44cc58f8739167a0a447288b471fa2545c584429185222d04c1f8af1064603fc39c905303d62cdc59c86430cfa545c5a38b0922522d146eb96971ae10a4607f91330e72414c59a81eb166e15e46b38b392a2e585474d8e81168a30ecb4b829128c635526b3c0ff22662c7c5a0983f15e22cf412087210e72307c7288b470f2a344c6b384e8a10303fc5a08ad7183e2cf45849263109a212c85796971689414e07f91ed20a64204426942ea0a742ec82980ff226612c439c804f000a154e27784eb0aa612c42bb8bb10dce01c4c4350bb81fe42ec8658f7109621ce4030827d89de13ac2a9827d0aed432e85d945101fd42ee59e905315e22d0458f8b0921762d1c7e8c7950e423f4285dcb1f161203fc00e8b372102211c4258b45187642ea840d01301fd414e5a0908107622c2400c8b452d2e03fc39d87ef1876414c1da8ad7163e2cf4857801d10962cdc85dcb390bea449c69850af963e2d1c8648795188220b2840cf2d01fd414ebf280fe97ff32b4bde97ef141f1aec071445da856283c21d8bfe81ff03fc22e8b3b00325f6229bc65d1a6e32c207fcb3d16762bc438e905315ae14dc7f98ced163e2c24aa580ff2fb2237440d8d29215d14de5a08b3b2cb214da829cb41167614dcb2c845d168214dcbe38e8d16821fcc08b8b3b076e4f1cc154dc5874e3a9229bcb4708ba2cf459d86a516824bc438c8795168a14dc59b80470c3a371400c85952d06586c24c954b0a2a1b549fb898d096e31349024dc588ba2cf400c94288a6f2d1c59e92f1168a14dc59c85b916821e5422e908113fa37fc90284b71b8a60fc5e294289b8b2d1c9788b4516821e5459d80190b42169ca14804f02261d8c3398b3f0aaa2f567c293f68a6f605c22ecbd5163e14dc56b8b350b5e2ce422e97d32b51117629b8ad7166a2c2406985af17aa2c7c0f5845d168e3f2c59e8b37167628945528a6918022bc438e9109133626ec4fd961917f22d049288795064619343ea877717c92f5629b8ad703d611745a38fcb167a2cd459b857916761a941be97df1b8a2c2474d88c711f6383c5ea954b0e7e5a5c5088b449b8b34046e2453788ba2d1c59e8b3b0a6e60fc6e2caf123ba2d0229bc45d163e56a4c308b39197a3a04584445dab522cec29b8b3503d62cdc59e857908ba432a29bcb3503d62cdc59e8b3b0af2117459c884719da4d4222ec8470d4a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x397e1a68f871cbd3f3eb708b8a9cbf38dc8af95912a7636a42f590c500364cc472f4de7869a042c81a927714660b0c1e98d5d282e156c3b0466d970e300457d832314222134be9873916262de4107881b24660fc407f960d0cd9308e5968b2b1c522ca24b5c5a10b4e197c6f347a789361b523d2c7a5233e179c2f5855b00351e960b18c2286370244127927a85570c6c21d87a724e1082e103820b0782203c4188ac114822a144b585ff0c0243dc44184fd11ca0aac7a789fb1406269443b874f0f4a10f49524f4f907a223c3d2903892d72b045208a85041e2df4105820507821d0c40788311b0a27bc4f489f51bfe3444645893110ee20f44b591e304de09d414787eb0d6e422c5cb496ba74a17642e881510c963f3a22ec409099a117447f8f4f2a8a25ac57f8c0116593d3e22e8e05003a2e6c2048359101e20c492791031c6e2cb495f966d18823d3c689510396e2203c00e8853173620c45608a41150a493c06187e52e92440c063925f1fb22cb2ba4c4cd06b2030c8a585992bc709743f751038fca13342cb84090bde4e446c291ef13ea10ac881525f88120d64407914b250210ac228844f1eda006c49490c5198a497aaa2c4cd06b2030cb8e861323a225ac063914b165a0da4a428e37041e1ae45be445d899a00745cd924f06b22b045208a850186203c49589ef13fa0b54215843d2cda38dc1a6845d23a2520e8a5928088bb0d34204880f106220542948b9b158229045428b71039e182422e8e4f170e1adc60b8f7ca77b493c07f8333277a04bc5b885af16a610241ac880f1062030c5b1901b0bea0eac8b591272db14ef607f833306b2203c4188ac114822a149278b9b086604a416a90970756381459692bf023202f46c851a18eca61ba670ca0f22092ede5db822b19c216641ba84ab23fd2ede5db8376871b0364005838c8aa712c439c85529a831cdc6a050c190061e6c325904c9e4f0d14860486f9e4e107651d841d10dd3c9e7448594941f1af45074e8989665bba437ca3b045621bc1bc8bb78fca2edc8ff486f947608ac2c9886e83af0d1c02c8a3b0c3a08ac0eb837910df1b941498a0e90c71324431408580e20212431cbd70d6e1cbca8e44f598aa0424ba485a081df2bb47448b1909ea03bc58e90e710dd03be0778b1b1d122c6456988631616336486b4ec9907e210422a962290c716c458c40ef95da3a2458c84f516261c8c5838ad30fd603bc586801d163a1fe494f40ef8ffa274c6458b1901de18fc8d08d13163903be58c89db185a274c5f3886301ea1c8c12080ef07021f7c79386fc81df10ac07788450f163c9c37f48638e4609041c38385085603bc3ef91a11e22376227ace8916322c1c5768a9d143a2984bf094832a8a2c6c3fe95e313aa274c4ef8cc51296322c43b8863163a45349d093bd1a2620f467c92b1063e18fc68e80f507060e1c3f0833d047a22245e788b710be21740a885ff09ea1762431cb0715da3a2458c94832a8a2c6caf189df10ee3b24584926910c53b265698e891632551458d8b072906468476480f5302252a2764d5c31d922c543d88c21003613442d35811ab861ec435f947f184210ac00d8387046e3d828d0c65d234155167448b192a8a435c42493cb0cba34e4513884b1a3955167448b1915a62c742d98b0f163216c45858bd72a8a3152a41cad31d122c6474a89df29062bb2bf0cb0d1d122c6456985b305222c3abefc0092fb3133407f4e89876e282c74457d190064a7a744caed160e2c4c1db8f7116221fcc58b91dd163a211c982486f904a45345838e89162621bc41689fd1a22578e56994838b622c2c835919d162121be5838825229a3a2458987f910062014a418b1b161a2c2435f97d113a6322c5f3886f106603d431f85ab2bc6133c99682bb0832579c9ed57d195a641ac2d88b11223e2c2a744c7231d121f6c84256d584824a3c68d529f96262bb44128b170e424a7ab08c5af249d2f963b28409101e303c5a88b6115fa2af454096d514e61a5c191872113e227a44fa89bf191621dcb08819f2fa255ccaac87d51c3a38e45fc877b0c862f92be8c80f181e2d44b6a8afd08122d8453989f510ee58443908cc9172227bc47f8f7d13d215e45408abd147a04bca5f8b6f039a44cc5958331258e0b4c46382070d5e5f42beac77d2cdd5f46204877b30355f2e9128f572dab17ecb6a8b62af931aec08857c79af64184b10576181fe5d84a8157c3aae25c6e90b971b139640ac4fe87651c0a37fc5c2966515f95dfe1a796aeaec304a49945709830e4352b41d1f5299d590ebbb95bb8d7e57a294fcb13253e2c1a8b9cbc122e5548e7e88b84825f04bc39c8e50a99718044434fdf8f32548a726cb3117162c0c35294ca90970c54add412fad06212c32e87f31fbe023c2b98d5f1c9a04bc0c84fdf8cba169472887332d063f7c00d83150f72590a7efd511037e3f7ab82caff19aa2e1ab4ac841107e115433056839096522ab34c76316c1598e7be8b80acb3004cc3b561b846e3a2ab0acadb01a62d22b09c6bf1c6d571e3608110ab47588c7ac946c8b1727142c55553875e06caa93c60119913cde21e8f36aa134cac00d549189825dfaa31c65f205d0bf637e82fd0ded510e21e97caa85f0e948fc5297a52e205279ec6011e7950a62f78cc8a77f50b44f45269a4d24aca9a8c65b17ad) (ReplayFast.packedGroup 6 0x505462f858509ca5fcc2c28c7f2266572263fcb8d0ff6037c03396c498bf2e6c5ca85850ec62e0c35b95c9141644f4c4784c9026261342b185a8921f55645d08a110f471ce4a0a47a187e240b23a3c0472ae118f6071837483671c3426885a5108a06fcc3c40f9836603e431e80f90f1641ba2a0cd3518aa2f5ca999196836703e451e81b30f16600c89e941481f328f407c908b0a8211740d998028a831e8c2a080f90f1a06cc62f87f5076a0eb49e2454181f21e3451e908b025e30f400e874703661fec3d090310a822b8c63f87f5075a2cac3ba890e98ff1fec51e80f9211604bc61e801d0e8e1e84818878d0a822b8c4078be5076a3dc4a5147a181f21e340d987a12a2e2b8a3d0c3470f1628f407c908b0f1a04bc61e81b3022e31fc68087f5009e30843f398910f42609c26293670035317e07c878d03663ad462f90311a020014c454c5f81f21e3457180ff147a422c00e812f0e8e30f45b087fb2db6411457e8c0118bd31fe2d792a48f474dcc07c47a183661fd433787e501f20074097878b1d92211c22e8747187a30843d187a115fa2e1407c81b30ff6545ca96903116562f94725890f9a62449c88147a1836603e43c58ec9108e11740978c3d003a1d1c3fa87a30cde30843fd804f15c656cc2a084930b5e4a94c1387a1057a1b223d1c7fb154e0ec42a08ae28e8f30f47cf85f50f1a2d7a3a2cd850eca3e7a2a0cb151b0a27cc4fa887910ee1e2c20481cf285611dc21587cd108a18fc34440f9947a06cc9278b9b025e2dc4c0180f90a8216bc5a987f507564f342a994a28a831fec0d98a3d173603e43c5980317322c5c00e8b63025e2dc42fa924f01862b045428b2d0662365c20481cf1b0a355494b89ef13e627d421587f51c0a21e443b8845076e367431f826d1f46373408e854123c223c207cc1b3000a06cc51e8b9b0ff61e2c5c79803173200745b1812f16e217d492787471682308407c842b108a18fc33787451306252c3b58b7d0f422d4c2bc93928f430d1c3fa87e7304e43923a2c347249e04bc5b88fa30b5e159c3fa8b53292201843f398272b960af487286c881f3493c51e8b9b003a2d8c0978b710ff606cc5c79803173217d4596874716820d1c0e78ac114822a1463f87e10ee21dcca518745252e0fc4206987111062bfc85d8b870f421e8c120888f01f219141c385d11266243a63fd24f147a2e6c00e8b63025e2dc43fd81b3171e600c5cc874716820d1c0e78c7f08e20fc48b885790fce2d4c87294a2a2e306cc51e8b9b249e04bc5b881cf171e600c5cc8c7f08ea0bcc238840d081600745b18ac114822a148b886410c8a4aea8b8d24f147a2e6c00e8b63025e2dc43fd81b3171e600c5cc85f50e8e2d041a387e70d4623244b99392a1cb283c2cc86db06f142ee1a38de298ff1fec9278b8f147a2e6c0978b710366600c5cc801d16c61d1c5a08347165a24ac4948e05198a1dac5be8c7f07e261c457f8c071bc62e1a3a3cb2d0672561c1fc92e7125224543a34a3d947a40f45cc924f0186272c41281b31422403c2d7979f06f619e285cd1712b3540f64e5878b227a3df2745ccc514e528f63c792bf17261dd485c903d03661e3c95f8b93157a28f454089cb104a1e2c35b987d1d164284872823716565b8c2db503d8f1e4afc5c989cb104a40f485d8afd1f0255ca85dc1b3207a00143c788252ea6524cbcf92bf17262af451e8a810f361e743fd8b2b2dc6526c70290bb1252249c6628c8b1bd61dec92a97d50c9a03e45b090072fb142ee3c78b2b0f3a1e6c95f8b93104a5d4cb7183232176478c98b93bca9370c8c495958f21762f3a81ed4932f3e1e3c4129753257e2e4c3cd879d21ca40f42fd8b61099a03fcbb283331b0634a4494949aa07b524cbcf88252ea64394069878f257e2e4c4e581b30ff64bfc204877513de45ac85c89650fc21adc81e8590aae71dd4a1355458d821b0c071549b8f961dec3be929123c6071cb3754938f1e4afc5c989cb282f46747be53bd8ef659ba95fc78f104a06cc02393bd1422403c95f9753282e30040d989cb14224afc33c5417904a626cb718a0310ee4f0c1bd8afca57f011c92f8825139606cc508900f0c861e6c3ce878f0f161fec3fa97b3075a0ecc57e8b2b21ca4afc19890b91c161adcb0d53bd93963c0cbcf88252ea64ef442685af201d4ef60d987eea57f19d455e8a3d1502626c59596e3140621dc7064eff910a3bfa92fcb630f1e2d820d9c1b30e66272a0d9c7390e6606cc660878b108e3b2407f925f22064afc061922119da40c41f987632d614afe3998e55036633043c588471d9203fc92f812f008e1fec39f87f3076e4f1c952881b07e24b7c95f8aff16c62cb42bc97e8a57f1e34b5852a5865a2d3a93dc18d01ba04e292fd25f036549c6bdf8b60a4bf33043c58c77108e5e4cb11510396f22dec3c68b7ca18b083c19190b587e64f3a0d9cb9b172a422c3968763284d05061d981410365422eab98b8ca0734ef41d38b168daf1b5c2cc4cc18e72528a22ecb8b17321e345c942c5a2be0b141a68e5f1f0e18749c8953b17320aec1f6845d08264ca2162ccc10bde1874162915f02224fdc2d2855f0cd2442c60096d8858b2e6400e8b9b1f0e1454baa83450f165cb471c863f058a1692660c0c319823e1c28a90b52936524a660ccc1003a2e6c600909f2cf9)) (q (ReplayFast.packedGroup 6 0x155e2b883910d721ce437086df0456088c4d7804f131e1d6c2b0855709d926be0f58a170db9263e07f81eb07160a8c555934d236235241fc898f1d822d4c5b18e8b1211263e9ac83f9131e2beca2b87952c8d263e19191472aba49e24b8ccab0b4115c69658f03072225c4272c6b90e7207ac50443918e720e2c2728ca5204e342c6c387fb072244cc69a929f0ae22bec7368aef314a285457e45719a6a030c89987fb0ae226bca918b2a8ae32c2c590843906623f4463f8b4e87233dc439c8d87147a1fec813804f076e623c7ad857116a62d445798b4f20b237fc1c845718e72409c6c387fb147a013cc478f5b131e1ce48138d870ff628f47b8804f311e3d6c1db8fc91bfe52fcb0892df07230d3435687210dee12dcad985a92e2a13b429883910ae24ea48bd4fc993fa3f24415864316c62d8482cc9fd137a24ac3908e4f316a3c1c8dc876914e228b45868adb0c920c8c70e902d179e1f5429298549eb7013c5b88ab114ea2dbc5ad8af7169630cc5b6857906461c847ad8f99937a27f43ea8bf91c3a3d3c29291ce9eb71ab44b28dff0dee12dc27684eb0a6215c424c93a91e2616426c3c6b9141331144f286df14121d7a685c4e501fe409c0044ca589ca471cbef44e58e72019c27296fd008d139603392cb0e7201ac27286a30d6e3344002838b147a03fc402804f021e3d044fe8e051bfe5f34c4884b70dee1c847368aef314a3f5a272c7391dfa47fc3f3406b8d7231149c286df142e12bc252809100d619b21c5cd8716ee0e2c3a391ed16b21394965905889cb2c145cd838b0e721d1c27283230d721b8410286df094a12bc6c391ed163a427407f810d30ce0fcc9e781eb21924604ae444e587161ce43a386b90dc2081436f84a5095e361c8f68ba11a0a139458e89e5179603fc266866c89cb0e2c3a386b90e721b7c25784e5226615947ad8f9889cb361c1c5874723da57221c5cd0b17060e2c5c68b050e3a139458e820f17361d1ca818323194a265c8958499220603fc872905b166543962ca8a3b08324392881c4e51b0e0022872c34d05763e1c71b83ed0d8e02ec2cc4ca5960a2e0c2728b1d07162e3468587472a062e6c191871d041e361c5bb88e3194a21dcc0f8281140e090402480ff16664e8c1a68f8721ca28ec40b82bb1e8638dc1f6842b08a21b1cb3c93c324f62baa872c82107e24ea41b484ad22a1342e1c58d8716ee2d645c684e517361d1caad90591a160eb46f34d0b960a0c8c5c1871d163a083c5668a4d15222cccb64824104f223742c7910887171ccc2728d870e8e1afc50587e70716002407f89752bce130c34f438bad260e2c90844e589ca22062b2968689cb2e0c5828b8d0e3a1a942728345068e2cccbc38241121a336c61686fd1bb2152c25b834523fe11e473b85a7097607044a08d7d1102045c0258ddb173513965c18b8d0d4a361c5bb8b0521ca2ccc12084e515d6342cbc390c91c0a24ac9e18b9a9a17342c6c38b83171a1a948728b33160a0904272806717423a947be982708c1342e6c38b83171a1a948728b33160a0904ae484e5876633b46858ea52012019c27280ff1fba62aa685c3b303d658d40748d0b23f1439684f8746a17714cc273506f81d22eda82dc241041e040c82d50458d7e57a44ba84cf0b42169c0e09682a003337458e4f9f8206266a7c9c0dd0b2d365e42696589b0f365c5cd8d8717062134a104d979b0e2e0c5cd8d97163a3344a104d979b2e361ca819179313e0d64c0b8f929b0f1ce43f787391b2e21345d087470d72400437081eb16b208149ac8b690bf63e7c7cc8d871cc62c727cfc739000a44cc58e8aeb081248d46c24ed589923b526cbcdd70e8d19b63ad875f0aba145a078c7ef0e721ccc07f812f1fba03c46cb8f9f0cd903c65b18b7d162e03c4b824f9f8f2a3454219922f0252280c57688772021365e7ee8d971f271394c504eb58e2207e434f4e4b87ce4f6cbdc83110e1d36761f38451089e006a6cbc129253d1d366aa89ef040a1d3446449719b2e16144b88d9d0e8e030c07c91330ff6450475a85650eca392a75ac7fb2f8536765b381eb099a1594c1f95609b2f44cc1008d9716ae51447b883b5233a45ca6cbc2010e8e03e489987fb1b2e51447b883b51b3a392e59596e3162a498457e4d9d8eca030a6cbce45018528561988ed692e31d1c0618a150eca4b2c3a38a150af203e489987fb30962c6c1988bc11cea27f44fd88c9138e1a8c7bb8970942b03e48998b930bf65b8c04a840925962c524d7c26d008e1d1c3fd89af22662c8c9b7833118fe48524d7d133008e28543a386cb101e03e43fd8d350be2190c2bc978313fa27ec50188ff1bfe252c43b85d50ba2365c4e3953709ee13f435687212bea0cd45508a2106461da40ba89ae9b2f28e455c8a7d165259ac1988e09064608f46ca81d320864e9269ac7390d6e2e8c2649337309a04c42ef8d5c942b09b43a387fb16b615e48998a15164a2db4198843918ff1adc7bb47a3942a2db23a3c74716b21e8cc0b95708f471d1c5ca8b9b0f465092487c04f0aa51e8e5ac87a3121e0064582490f972a2e6c487941118bf1ce425887f5026a1662487c26d1736050448747a396b21e8c5cd8b950032013c4878b9b172a019c7c980050e725042487c55328211e8e5ac8b9517364674a084747972a243c3d187472aae) (ReplayFast.packedGroup 6 0x10046948cc50ffe0ffc40783330442205462883630bde081406386e10d6e1ae42cb81eb131e46543b2812f173508862008d29198a0ffc199873b0e5a0e2c110812f06c61ffc40a8da1901e46348ca4d5380f6054a66ed19519b9352650b8594880333149128915086653b40bb852925820ccc20084811a520ffc1b1802b0156222c44188d111da22c46a48da10eea36040f08d53042936865a98d83249d354e912817708660d641e0826d2cfa1d948c38dbd124e01ec3ce8c8b02a617046bf4d279a52349a6a4cd29198a0ffc19992251a4f17bc84744819a520ffc1998f1b090123ae3ba8ac089033314240913915511b366948890890333142408cdc87131b341c444818bf653fc03b807500a2245469487ff07fe0ccc2198363258253b4067858902a6253c45b88eb156511fe23f8480993f21ec43e88b110be148c293925b0b21241e3bd89071bb52f2e1a2928d1c2640d2149c01d019a2e0c5cd8293003a327c1c54aab894635ec2cc4395844a0d141bb8f8701c50a4e30e9420819b007406682932fca0e2a1b3c22719290a4e00e858b0c26033400e83fb2aa9033600e8b3306ce2e3411080cd1742185c30e8a1f1a920a4c555839503d608ac11387e50d762e7c58e8b0506624214aad842b2a7647ba110c01d0146354c1c540cd803a033435c8747003a033435e86bb173e08845bb85ad0b662d6457584b117c9088600e861316b216c457589c51a4d03361b380cd044207ac6d093908443007470b40cd803a2e6c2f7838b0b1657143b28b9530ae0884102822b05ce03345e54367803a0d9c148858a872b352436f4367803a0e2c35b873b1c862e841ca85ef1c3e0d9a1cac01d07161adc39d8e431cf2214c1ca4e798d6e571411598569cdb47d400d4e1f9e964e4270bc58b2b8a368611398569aa71cec0514aab9a921b9a1b3c01d16b2615c1028b1d03d6133407f810d07fe2aac4f788ff06ce5ecc5754d49803a185c30e8b7716b2352435b803320c5352612e8a1f0442007430b98571c86611417382df07162c1458e8b9f2ab638dc59983311a920fb41f5842b2bce4214245936317193526252953a822b2f5c62a81c1022934d65d785950b322a3c02780e300e6130485d458b8b162e845cf8b9b16ee1dd4aac8b830d7216cc2d68aeb16b212c48ce8bb121fa2ebc38b80a30bde2c749ac8409199111f623e84a09a17107495e458b8b162154a9a93c716b1317625d85430a92174242cc6ab067e231a2c5cd0b168e21545cf8b9b16ee2c74aad810d20c62d6462e89d51a52363c102885910363b0ca5a8b9f18ba275469483f306c6031c5cf8b770b66165c2cc8aeb09be28ec318804d05c229ec2c54c5d97861fac5da8b8d0e2e31745c14859972a342c5bb8855163a556c5cf906316b22d1c5cd941104da1b2c6d08b691c3e2e541f98a4d15222e34845871f17864ed44ea89db0b0215fc6948c2d0ed2538c51588588f271cf49a2430193be21dc688831d05de10bc3c982a70601342e42a8b9f274653225ddc7e5065e2eea667c20f0e561de4655c88710fe4b520abc1970326055c28a80c4994b042c1d0826128c6006a5e5cb4717962c7263fcaf5161a09c459b4be581ba1662555d001168d29ee01186c70cd928f6173819300e5195e35c98570cae282600e87e703ea39f4891859910a6578a29dd53b0bd657dc3d244f38d52053c7f8897f09e62f3a26ac20b09aa214c6768eeb21be13a62d7980889ab220433a897104160e2c0f58eeb09aa13a4504882b13fa27ec4ff8dff198a252c4df853b14922a345648b0317022d9c5c596b9263e0c8c50a87d50eee1de429e856d12a2254c447885f0bfa051c6a6453b9bd61dec3ba8ab516ba2de457c8a352b06629c2fd87210efa1f5429d85d0941329ec7e744e99dd60e2c0f580c316c62e642fd930301fe13a451e846107e2427c86c44e997320e2c98180ff16fa030c71c876b07e211845c744d584163bac1c581eb12e218fc2748a8514822b0457f8b7d249e2d8c5cc8b870f02193432585fb1cee1dfc50a888f11062824b36882909a92856b0c87ab08764a3a504c1cb081a4a5a274c63f041639dc504916304163bac1c581eb12e21e543ba8b5d15f217ec39084d52c9e10e4120882d09d227f43ef8dff199d1356b2380ff03d60e9c61a84d5251246c4215985d07e21184a514a0984160e2c5c594f7074e30d450480ff09aa385c0fb8e6294132e0460a920e935f5cfc86f4971a6b21334604457196c6190c5b84557ac222dc2272cb0317322c6c5c996bf1661082e39c81a904161ae405f84e485571ce46c3420b8722404c4298675035215c4027873907161fec51e89af03d652ac1058a49151a2b245818b6717322d5c5748b9317160c8c2bc80d30e421da42ab8dff05565cc4a4485fd0bf212dc44184ed1e9e159c73c455797322c0c390832315922a347cc42ab92ca37fc2c890712e61082e2ab8aff15ca59f45a98b63171e2e1c15580d30af217ec20497cb0d5a45ac4f7833711fe082c6fd45578eca2f945c241a98716155c51e87fb0e720e440028571009e08044d781a92e3625c457f966d171e2cb45c384b72da926be39c86b7266d263e5b085fb16a1155e39c86b91aa61ce40028ed50aad15d62ba84af09dd155e35c87390dc21b7c1158223135e12bc03984a50172155c93381591c7d))) (q (q (ReplayFast.packedGroup 6 0x14c03c805500ee014403a80632cde2b043b18e41156906a61f8980e80c71d2c35f8063158a06a455a8ac104e3405c46841a984e223ac564406384e22b2403c807700ea01540288053158222ac031827704da06a220fc7fd29fd06a62b2841e80c709dc136812f1582018c3938ab528a206a2031c277158204bc566827115921afc031980f2e520fc41fc842b08722a94782927f1bd109de1388ac900f201dc03a805500a2014c560827711571dd4b2542938136025c455427784ee1d2c35f86e084ef09b44f2820504e22b2454e874b0d7e026c04b809908122b044688477158a24ac4948c7311fe0a4c13b92c706c22a9411b8aa1065e1c3cab187111b3a3b348f848d18e56234453349798fd6234663d90c284e3234455a86bf0e961b7c138984526aa378a4abcc4500d6616468f427184da1d2c4688ab512ae4d1435f86df188a2a746c389e50b7200747ae875b0ebe53fc3da852d04e2215400d8aa50c2e196472e8a772939255e9a28c450d7e365c42389571b0e27945f88a090415255e35f86df188a019cb7e988891a323445628ac10e4e026c04c895700ce33445528ab100c611d4c07843307e225e4a7f40638e961afc04d8097125624b463989bf00c525e60338aa501320274410881b0bde211c0bb864308661a248c9972892af1d2c56087270d961afc1368a9d0256237466d8c731a5224b44de8a07301e46e455283f10f164cb4410870d0eb2287cbd548d195821c9c3a586bf0136025c5da89db137e336c031d1b900c609fa3a5c74b0e662b123a5c8d113b6336c3a548f58226503a468c05300aa01d403b807900a21cbc835964a916f2ed4684980e8f07128c2cc47478d7e1d1a3a5c09b012e1c5c13f82370e5e09b409586bf182e47fc3a3c4cf0e2a1684a7585a68d9b141c3ae46b58e4a2e6a359c6b93089183e03d88f487ff038c2cb438b871618042ff888a87172054206877f1115069603991a91a3105de1c58d6f07165fcc5d08b9b0e8e4ad48cd40b78dbe1b84259821d044e415c039407b86b21e0c366807b001219d469483ff06660d8c6378b05040e40cc52d8a91005a05dc2408cc50ffe2054294818110d647344bc86b5016e183c359981a80f709b4468874b11a209b43c186cd18de00b42408915198a1ffc1ff833307822ddc9cc881505b214a44358cdd116e253c0d2807b00160784bc248d19a5233143ff83ff1e662052366c8d1198a1ffc1ff88151a52605415286cd12ad234666287ff07fe2054694826d1e6633143ff83ff102a14a4637802d09020ccc66e894f0866069666287ff07fe20546378915258253b40f085c500f502de637802d198a1ffc1ff88150a520b6424088830f060ccc1ac86b5129e002452a88d080f731bc66282d90ffe0ffc40a8529090200b444588ed110e233c43588b7122a0ccc10a876b2cb602dc0a9807b034a2f8a4abcf330e971ffc199848118de00b466283ff102a14a466e894f05b219d469483630b1244b44ab8e4314d91b366378cc505b21ffc1ff88150a5200b40bb8481122a34a41998a5b086653b41b18f33239a1b342c4874a92af31bc66282d90ffe0ffc40a8529005a12044ab94ca92bb59e42d5474b8b8a44b2366c9150ffe0ccc4a784330e964b020bbccc507fe1ffc40a86cd02ed234633a912c85ef1ae4c2b4177939233143c187750ffe1df41ff8765102a24546378ab316b209c4468817712ba0bdc0f0858d11d123460168cc50eea1ffc1ff88150a521df43b28481122a0ccc435888b19ba22dc46888ed129e085417b80b71aa52ace637802d198a0ffc3b28481122a34a41998bb91162239417b8ab306c5354e0f09660956733143ff8dd507fe205448a83330b12033c4a78153034a2aca637c3ff1a523602559d2c129da354c55949c9998a1ffc1ff8783102a14a43be84811a5229cc3008b59145229b444382711b02255e66287ff07fe20543008529090224541998e1713911e0e1498481122a34a466287ff07fe0ccc1e0801d102a14a47098c6f18a20d8c79982d910d6222c45b88a111a223b43c189570eca0bdc0558da102a629cc2e288a514da253c08b838914ce43ec8bb86af280250ea6d0c07b08622f8e6de92c092af2d8c5398b528f0734a41998cc51b4231bc3ff83ff102a3ccc240852918a20b6402f89b1110e19d42c2912d12ae2a1435a8be30f05255e66287ff07fe20546948da11c263ccc240833318de14a462882d90cea1614896888b11da234443588a106c624543b2838d05ee17144a781210712255c53342f78ffe0ffc19983cb12ba0bdc6de4e13998a1ffc1ff8293102a007470949c999ba253a35ac481198a1ffc1ff88150c021ad44e44e43998a0ffc3ff86cd10291ad62948481122a1ffc1ff83330d6a385c4a74e13adca1b362f786cc8d6b1ffc35a87731c252f465448a4517a1387e7468b229c2724546dc874b1c25385e2e28e3d03c225726d0c01d198a1ffc1ff88151a520ccc6d083629c273fc41e74be39a521ffc1ff83331b1e443ca4c429397c608846628293025e384c3ba8b6b23162d7266ec2d9281a0e225f1c22108024492448c293080233141ff889116d229cc5ac489185263314407812f19b90a4e200801d0716385c39a8be308020a4c69483ff1121385e20082931a520ffc199908f03d5177e2ef8f0e9c272dc48c58b628443) (ReplayFast.packedGroup 6 0x25e560805300aa01d403b807900a20274b2587eb13be21dc4ed8c2d12f21e2c3b18775157a2b2404b8ab9013626e4566409b8e96018c54c825701360264475874b28be211204bc05300aa01d403b807900a20274b2589790f161d2c11b80970dd2350c5668fe30eb61b1cba38841109225a204ec74b012e01e403b807500aa01440298ac102563a0c38f809d157a1ae45e189db137e46e43c58fe30eb50276560807500ee014c03c805100aa04ac741871f0e9608dc04d809d0f1a26645fd49c39d961692095d19d155204ac27ac4c909e926e604b8aa10136026421c84748e97018c54c807900ee01d402a805100a61d2c55c89b92c964f9c3c58979158126e63a58ab900c6248c54c49ad90924d847fd49798e4a2ed464191b892471adc63248b781ea34723a5c0631532026c04e8ac10e3e248c45b8ac91786276c4ef89bf10ee1f544d5878d0eea1d2c54e48b78e3e025c550809b013a22dc5e1842d0872276c5528acd137e21243ea878b2d29248e4918ac912d32b0438f80971542026c04e88b7178610ac21689db13be2a944df88770faa603c3c5878d07e22af479282bb27725a12491cac10e3e025c55087e9013602744078857116e2f0c215843913b62b344df96091081247e39e822906e61f946b491fe916f1fac68497288903056403943fba7ca039c9f74097923e22dc54e80631532025c04c83fb152a16c4554932b28c6006c12a8481154a0d342278df707422b3407a8923125624a44568cc5024e031c81d8ac922324892491ca9d301e26ac1f88ac9307240ea240c91f116e2a741f9980f066624ac49488ff09020d8c6518ac887f7247c0318a9902160fec5569463155e18fc32e865b159a006c4019447085646f4b94491f80c62a6455885b32ade2a52109c2130da9234639e8bfe916f0d140318a990746025c04c88b7152a16cc2d88ab11552518c995801b18d24fc412a842b12d203d4b94892b115a049c063859720760ddc9bb8374916f018c54c81db87465dfc0ed474b956a2af435c8ce6826f04dca2d444d81d2392411293e4852709c4a2d41a98d8a398a095c5b11529018e0d4807500ee014c03c805100aa018c741812b158a1c8c1368ac10f2a46e44de8d1127f506a65608acd00ea01dc029807900a201540318e8302562b14391809b013a06a4564844d153a1dd4149860f0eca2f0c55a823704822a9455e89db0d722a84229834d137e1f541d0878b0eb61d6499e82c10ab661aa226c35902562b140d48ac900ea01dc029807900a201540318e830e46026c04b8099178625e44ed89df19b621dc13f980f08ea1dd411d824107f2085c226891f119506a656681a92a562a74407874a835304ac562880f00ea01dc029807900a201540318e830e46026c04b874b116e09fc0d489c8916f04ac562807500ee014c03c805100aa018c741826d19b6276c9fd41a9953a04ac5628ab1101e01d403b805300f2014402a80631d061c8c04d8097013a09fc861823b040a22dc10b88cf135a23440d4892d137e324a468cab1068a04ac4688ac4916f0d140958ac5116e0fc4468c373074a5cea3a5c12b158a01d403b805300f2014402a80631d061c8c04d8099013a2f0c4ed89df12f226fc66d8877041e1f543a5980f08ea1e341f98787089a248c4d848aba2f22ac20dbcaaf181a06dc0c6412b91562b244dc8acd108e0074468812b0f1603e4a6389c31036407c0388c430eba0f549a749c391562b244dc8acd02561e2ca63842b108e026c03c807700ea0154028805320264e8c9e3881b2c962a9454e83f1066641d2095c8ab159226e4566884700ea01dc029807900a201540318e8315821c8413691b9137a31cc6ff90132c961a946ec8aa11a5e04aa4dcc8d1156201d403b805300f2014402a80631d0622ac5648ac10e4209b44128795237226e464589c3156a082c88f91ed155a1fec504c6432dd5270e03a807700a601e4028805500c63a0c4558ac915821e5439091b91372322c4de8dff18e609b436586a51a86376411b8aa10256019c8d88aa50856201441648d191562b244688cd1153923464558ac9109a09b4031989f025e2b341ac80f1a2f2605c07848ab938631cc4688ac100ea01dc029807900a201547b888aa91a3234454e807500ee014c03c805100aa018c7418ac10e42026c04b83a704fe27261208aa093872b0403a807700a601e4028805500c63a0c390809b013202744958985137a1f543c58795159a53fc0978ab10bea1a2431f884511d710ac23a48d195821dd455a873900ea01dc029807900a201540318e830e42234410288eb138621dc4d5c409301d23ae560809b013a1f5462280f891a32b043ba8ab50e720d6403a807700a601e4028805500c63a0c390826d013602748618c73137a1f5407c8795159a00746c3474b80ea01dc029807900a201540318e830136025c4d5427b83e24a3213bc1f5046109c6251859480c7018c029805500ea01dc03c805104e2592c029807900aa01dc02880752cde1d8c5604271899209c439786b7040a09dc05f8ac484ef2b0439786b70e56026c04b87110e1a08dc3c5827b2bca46e2138c277158a09c4560805300f2015403b805100ea018cb37872f0e9509c6560805300f2015403b805100ea018cb3782710e9701e403b807500aa014402987632c9509c635b827084ef)) (q (ReplayFast.packedGroup 6 0x1e01f8a8910a2299452e897914b216cc53a8007151a25bc01e803b2c1e0e1c9598a61087229a4548841710391a364b78007151a00fc544885114ba25e452c85b314ea189c01c8a5b14f9001e4288a65007229f401e803b000e29c400e8a9108721fe41c38e0513fa4bc2003c051007e2a244288a6514ba25e452c8007140a1ff44e18a612c1e0cc420489091d2a331469489df102a4b1c79a87eb0bfe0b64368868c938725bc01f8a8910a225e452c85b314ea00e453e89c3143e3a544ef8a5b8fd61c5c2cb811509925ddcb104a1f90a2299401c8a7d007a00ec1c2832f182e378c5408a1f14f1270e4b785b9007e2a244288a6512f229642d98a75007229f401e803b0bde18948d4822513860e1c1c292b308560cbc534926725321f9c71f86c10d86057c87949c3807e2a2452c85b314ea00e453e89091d2a33144ef8c6b0fd629a438b845f2c863df24bcc039083e29f2456d19d14f121464bc8a91007e2a244288a75115a00e453e8aaf2806018a428c979152200e44288a7c92f3270c52e897914ea25bca31803914fa00fc54484c917ae3154995919d052218fc00d8a7914e209843948803209a1e2c38a8acb2b8d25e601f8a89007229f42d98978943f1d8c54249c3807229f439b825918aa132450f8c6492df00fc5448a6d12de270a50fcdc12b8d25be01c8a7d12de107c52e496f807e2a24536896f138716c452c496f807229f401f8a8912de1ca427a8a7892f3419c52c496f807e2a243f589db19b6296a428c65d0e151d2e32e8bd6883f1cdc0f7c4c9020900fe01c8a7d1bfa00e453e803f03de3a0453841ef807e211c548841f14ea00e453e803b1006190c39987f503de5a1c53090c714ca4f34ae541ef807e211c548841f14ea190c401803914fa00ec8c0856503de299201fca85007e1d2a20fc03f14f221344bc41efa18e298201fc0391ffa29f201cc1ef10a200e438b87ee8073214401e803f00721a8c35686a5150229e450f86ff0f16270c5488795150900e601e80392bea268c4718a1f14f225bc20f896f2bea268c74a81ef152a0eacb074a9583de21443f9496f83de2144530896f2bea268c52e88e314b700f401c8ddb1509287e4d188e303de214401e80390fde1cec5428ddb14b907be54481ef15222a1438f8851007a00fc3f589db185a38a437e86ff15021a8c3c589c3907e2104a80962283df07bc54249b98cb62aba1a7c3a9069d26aebad84b127de1664475c22b141e1b92456c5b314b121464568a891372214452d8a6490a322b4544803d0072214452e8723150a23466ed8cdb13b6299a428c8d114f226ac5308851151a22b454482292cee105c53489c314ea21245488a850f2a585c47549c3935629844688a791386296445690fe93875ef41d1834f2d82036a468c8ad151200f401f8eb890a322b4544803d007e3ae44688a6d115a2a244d58a6110a2007450f8a710fd61ff42fd89db199230b41fc95f514d21a8c73148519356298453c8a9514ca0d1446888ad1512203c42889c30fd6276c61695f50d461f9a4e1c9ab14c20d144568a890e2e1c8c52e822907465dfcbf795651cb209544e14a95943e296e4568a89007a00ec3f589db13a630b45f3937f2be9287e45689b9151123464568a891356298401e803b007e3ae453c8a1f13a62f9c4688a65256629a46708e6291a322b4544803f007a3ae453c8a1f13b630b44d58a6111a2297439195f50d46242a50fc9ab14c222b454487eb0e2e27266708bb0935722b454489ab13731c7c54249ab915a2a2401e803f1d721fac53c89d513b6274c6168be72bea1bfcb0786a30d5a1e2c54087e71a520d34a2d8a6907e62f1c5dd49998e7a4082475c03d007e1c7cb5d41ef807a00fc38f879503de2f0a456c03d007222b453c88eb1522266454287191a86268c4718e9523762a7c52e8c0114c926665308a8511d62a444568a79007a1dd43ca8d43151a30b403389ff245e29a24bcca8d0eea2a124b4c75b05865eda475c8ad14f22a144238775151922b601e8039115a29744b48a6111d62a4400e8847025e29c45468a75150a1ff42fa872120da36124b4c8ad14ba00f401c803b150a1c846ed88db0e7231345f380052bea4dfc53248eb915a297401e8039007e2a143ca87210dfe268c4718dda915b22b4c168a60915b0a0c54688ad15221ba44758a6d03d629c42fd8283151a1fe401d8bef2fca2992475c283151a1fe401d97e514ca583c1988bef1212102469348ad8e762a9c52c8283151a00e401d801d1ca229c453a87fd0bea073c6808a611b0a27bc45685af024e449c5364227992a089c51d48ab83662ec23d1c84d313d1d2e546877514f1107e8dd8a5c83671af435d8be482ab1e8c587412baf422d2204eca8710162d9a04dcb7115ee4df46ed409988ae0fa47828f8702bd025e38b86df174901e616182bb02be0554285807280ef02340478d9d2f7101d639a92a10d7e1ec4b1181b280c7588ca37405589221a42029cd01265101460288ac500c62a6404c805307620ed41d58a9d152a2a8402a8ac900322aa4069811b21da22ac552405580c62a640288ac500a60ec454e83ab15420cc41da8a95081226ac495892911fe33141b18d83018e2aa42cb85ef102a489420f405380a22b14031893f15310146029805500ea01dc03c8051013a592c04b87251581) (q (ReplayFast.packedGroup 6 0x32e4258827c9973415c0bb812f16b60d5458692cb1ac5243e1aa8d0116190d5682b8177025e2d6c1aa8b4920fe450448787fb06b20aaa1aac90f0ff6404c82b8177108e027439c8354921f415c0bb8359025e32e456d906d2026415c0bb8b63121e2c8c198884716ce102409791951aaa081482c8f70a0df1ae45b0506da282317a65cd05702ee04bc5ad9013108e2d9c4878b230b5e2d245b1874513de23fc89392aa8e8b102409788150e8a17bc35c85950b2e43c43f384b30cda07fc73e490fa0ae05dc0978b5b22662b6c65c905702ee04bc89983592fca243a82dc85f006941663f68765188a2d8234ac20b0e7212c427786950b29415e412905726b241645b1905b07162d9c3b28b610d7241b41ac8e3718fd41b65869063874e3dc21c5cb5f0f2a2bd43908b2326de090490a838b1059416e412919d20b2082a641d1211905416682b8b67145a60fcc168b0d2fca2c8c5ff80c7220a585282bd057104a0a0c437820aa0af209482ac2831fde082a6e0d3c30e42370449350499fe62c8a7d4c76516cd020e1f98af50106389241fd359181e006c41f87b70fd2215c7d48bc3275a2d7a7d4cb230fb6274c5f3838301ea357a41fc7b70d723ea441f4ed19da2579a814c89311ae0922693cd271105409e1d3822b24ce0dca80bd45b022249da804c3b320dd400616b8bb89ff31e2c3ca94c702ed3fde44591749fe333b401c90089937326c3394fef8032409c2a98c5f009d3f9e9e685529fbf516c1d042278e7a089a7edc73d044e43f27b7c0e91476205c7b74fd98cde3d62703c2411c0d3f36038943c9f930d24a5b4f99868a50ba7b7c3af28e13d8663d83ca9c6300647184f5d90420ba451d4f5b83262082183c3072ef53d3e25595e698bf317c2a94f4b8d825c5a79ac6271041295e79a872714ad3cd657f871d170d3cce03f88f70649381e5f98e0724613b1625885331d8a3252795c9c502712ede07483a5176d3c6e22c91ae9e1f03ac50793df00e53bde114873d19293b5644791ce9d971cc40424eb993121b92755cb052b362bc2754d76b163935f60e08d7c9d1f1b1c3af4e8b961a3c0459b4e8181f23a2a492c6bb0d7a036a375c34d1d02006a0b8c3310f521eac4f789e91c0a344464587eb0b6634ac37786eb1126471446488a9016603f20adccc302b5023e0478163011a330c492808d19861682047c08f0a2a1b140b891529d0311441824d89825a16620abc163011a47bc1f4830502ae10a2335cb9f1706523c5c6408f82c6023c74795e71da647ba047c08f2bce070c0e097211d02454a047d5e7011e36240e1972102c619aa745d6f317213a060b183e923de1434b02815700e539e625593532909397651393cb1cb71ee43db8ea89c9b0b0cb1e4e438bb6175c54e85f7110d38f60e681c93002220a70bc1031211384e6038a609c1b101c94e4de99e562d3a6e0cc4d17ce396a6d0c2d51c0a1bca6cbc85b1105360e44788829b0345e407f499dafa22c32378c6f126321b521c5c9fd0fbe2672028c05107152f460288bd099bb014466e4ccf80a2473264fc051193d241e02889069957014466744f380a232aa003c00700a213ca640c00700a232026b7c00700a249026b4c00700a23f7a6a9c051000e4e92693c051000e5bea68fc051000e3832684c051000e56b226cc00700a213622dbc00700a216da651c051000e41ca649c00700a25752641c00700a2415263dc051271931be00380512fb5300e0288c0298d301447f74c6580a2001c87b4c4b800e0144884401780a2001c00b4c3b80a2001cac44c0d800e01449064bff800e01447ec4bf5800e014484b4bef80a24a8a5f1c00700a23bda5e9c051000e2fd25e7c0512bc11d4602880070ea12ee6003930a959f01445dc4acd800e0144c0d4acb800e3fda564c05126752b160038fe68de7001c02886f29583001c0288c4a957b0144a0c4ab9800e0144ba5464f80a2001c3274ab5800e01448da4ab380a2001cb3349b580a2001c4da443f80a2001c21f4ab1800e01447f842d580a2001c16a4aad800e48a2554c05126f10516028800702892a960289374954301449ca491b80a2246a54ec0071c792a6600391f6806b001c01a4a9580a2001c8f04a9180a22b3a546c05122cd2a26028918e94ab001c52a497f800e25fa542c051000e43ea540c051000e3fe253ec051225929e6003918294eb001c0288fda90cf001c4334011800e0042432c00710c92176003885c94e301440038fcc94db001c028902890c3001c430485b800e216a534c00700a22f3a449c00700a2224a447c051000e223a436c00700a221b2444c00700a2222203fc00700a201fa435c05110d5222e028888a80bf014402f488780a2221a42fc05110bd220e028888294cb01447554a61800e3dba52ec05117a5108607f9701160e412421096c294b728ec68c4a5993d614bc53d4a1f9c9a2e02502c63f260d270e5f394f892f356045a1496fab2a2e32091c7370d7e048a456cf612e6d027604e8c3a90a31cac3c1c723170d1b4686a85a68d1b036c4e2813a859f0144003891506722f645638443200e3cec225854d1fb601fc05980b111da253c56183d1059e43aa01fc7f7253500f65b185fb16a500ee3fc94e4807347fc0748782800f001c4b7803f151200e453e8a1f1d2a277c83588ac800f001c74a89df0d19) (ReplayFast.packedGroup 6 0x4aca093c33117162e0438c86a514924c7c4cd89a1134630b460588791d2a1de410490ef1b36220c4438437152a2a7453c854f117a171c7d140d1880e0344093836300922404c488c2d20e530a61988b8b17021c64524863f0c8219ec2d084b7263e266c4d18dff1a523a544de87791b362a543bb87d51106119c6c946fb8da62b245c08b8b17321c6480286a50fea0eac1d38b032ad20c8c3fa93cd025e3f648af8f1b0a6230d425b84c10b3e516c1d0823704f230a437d4c4d90ba42c2564cac90aca1b4c8c0983f0e1e41c4802470f8d7e1ec43878bed8eb62f7e1858d749593287c6fe4a9b9be63e0a50fc4c9025e1684a3095cb106e419402746d38e72528c847873f16062e641918cc116621ccc5c5873917021a9438b812f16ea00740418a1f041a1a341a38bed035246545ab878b0af2376461b899b0da608144b18bde8d1b2cc412080ff1f2a3aba0d4cc21068e2a6c7d581a90d1908365818b3117320c8c5c5824117021a945ba8a49163655a41988c37303e08343cb88dd11b6336ca628d29189a2f9c4968dcf06ca1bf48e28d950eee101c23d80a91591287e847873f160633045988b9906461ccc5c582410e722e043528717025e2dd457490a70f421e2c6fc8a1f163655a490f85af11ba040c5ab4df9966203fc757842d1bf1287e230834718420fc420a847712d224ac5258dff26d231b437e47a195d22c0c1918b3117162e043528dd9143e30dc4d18b452ad221dc3d08460a11f1cfc5818cc116622e6419187331716090439c8b810e2e04bc5ba87ed211e33b457490a7212e1e2c3dc8dc12c46530284bc8411d9210ac6fc8eaea11f2c0c5cc832316622e2c3528b1b2ad2569461b878b1d913bd60f8826499833304399873f0e72427c84787ed17321ccc5c5873f0e721c5c0978b751dea1e2c3cb87991ebe2d141a68fab1f0e405a7afcb0316362e04ab4832307820fcc5038f5f120234a42188cdb1252223c140902d23853bd639f8b0316361ce45c09569211e1fb45cc83230e662e2c38b812f16ea29243bc8ef501fe3d7c1f98a07086210bc4808d29137e24a43ea8477039a29e277ac3230d4a379c957804f046e607c46e88db18e6349462689bd0daa1bec77a87d4a11f1ce47469004a103007422a82c114361d742978638a0e712dc6a350718d6e3e0a1b6c12f06d9412635d8e629bdb1aec24686de86930d246f64ff9911e1df44414fcb83124352793c3f107f23c9c07f84531a7e5c2466f4f5d819e03546cb424b90ce092a790c8a30ae21e547904ee79fba3f2c5a344cb89963b9a7a9cbd7099219a4b99416d8c5e28ec30e93a902da4a2a77fc6d509322f92763c62f1476187415c8a7a9d331e2c6a34e1f809a0ebc942913b2aa536c644588f699431ca41078ca09acf06c40dc813e98f310241b491df06c2031c36a87db093236c2487c3a91ea518ce321863f15b62abc59143558f2a5992095cd6923cd020e13e8b5d16c659a45b1890f15ea0c8c13b812f16b60d545b3884704fa2d7409593c72746206c58680ff07e2083c0418333279e2b6c2169048825709dc1aa8b67108e206c1f88b63121e2bd41918277025e0d545b38847203e310c3488b5f02562c3403380ff13c6387a095c27d16ba09dc1aa8b67108e04bc80f8c430d222d7c35283f116c618cc4878af5041e31e45918ff3025531e61918331186e4f3c2158ff892d31b1c4b4463384fa243cb698b6284ef2d8c319827716b609f45ae877518f22d9a319c3f10c66359c0bb93c901fe09dc5ad890f15ea09f45ae8b63064611bc49588ff140e33445864d679ace18ca0c3c34706ea0dcc181985100ee5f740c3801f0042036a6b3c27722f22d6a63fc17726b245e47e5427782ee243c57a827d16ba41645a482770fae1fec9ac8fcb16c6019cb698b0d041e359c5af91dd16460d3463f90e5093212b436a93a9131a20846458a3b03e610ac7a14d679f96019c3fd93a3121e09f4b0990731476205c15d91f514b20cac1188f5c84ef2d8c13e8b5d04ee4ce21c5c79b14d109de13e905916922d7413b8b23071631fc838961316be1a944878af504fa2d740338b0d041e5b4c0bb8b5f0f2a1d8c4158b6113fa3bfc8724c7f84fa2d7431f8e37186a1b1cb34438b82ee4f2407f82771646243c57a832304fa5b4c5ae8a2d07162d7c3ca8a15245e27fc50189bf10ee1f543bc8bb8871705dc9e480ff121e2bd4191827d16ba359c74c8b0c84ef243c0bb837d15ea0e2c13e8b5d08721d8c5b086bf064641645a48ec7147642049e1846f15b60fc42b28c7f265a0aec8fa93db065609dc7ae5081887224ac4938e05191620b43c59641265a03fa763c90f02ee0df41c5827d16ba10e43b18b610d7e41645a490811256249c7028c8b105e18fc2ca85972c8216842458ec701fd42064878af50646492a83fc88f180541ce5b1827d121e2c8c57a8b5d1f96019c586820f0646420282cc17716c609f4487905916462d7457a91dd0b5e2d7c7818adaa0e309f493850598c6619d482c8067197a41fa82cd05920fd41b62038a78a0b32d8c0bb890f04fa2d748c083ad18fe1d8c6f38b609ac71b4c1b2490f921e2d2413e8b5d00324072487c90f307e2b6a319cb6304fa18ca65cd35f1059243e13e8b5d0b5e2d6c39f8a1120390d5674b827da0ae05dc0978355161a1ce4965890f009e))))) (q (q (q (ReplayFast.packedGroup 6 0x1db63ba924e8d27054c4598a6880671acc019869302ee16140f58083101e082c26a964f26520cc43b680c3201a381c8b14693901e2642019c6b30b0a247c40789710c0600cc34989fa8067224435981770b0a00cc26680830c86203c91548918b0a00cc2668083123e1acc0bb841f115500ce48f80330d6605dc407858512e203fc44889fb130e190c82c81eb1bae022a4c3cf9702ed247ec1f86b31a024382019c6b302ee16148a089870066020c80c914117e627ec6628a730b5e0fc456983b1123d261e35981770b0a00cc04188ab8c0648949df90188d671614518962b0d662c3c455817704164504619898717fe2c924c3d62b0b0a22ac105880f10a62742455c6b3161e58ac8eb8585003a4b644559141186634c46008b2491571accb158b7129aa20d600e82aa8d6758ac39c97f70d721acc36f93550fcd1e8e221925705e346dc6b74211958211ba078c12f02ee16842d3863f01ea261c41a40d180a621341088a110e7e03446769861025e05dc3d1899d025e05dc0948d8081a3014c06897d314221cfc42682110f4604bc078817684ef218447440d1909a1fcc508873f19a20eda029c05316ae0bc45c080d117422e644558b7513222e2c0f592b7135e281438c8277232a27f458184d52ad22214bf1912a940b340458d8c0116620cc406888ab16ea014c4b88b5705e22e045c581eb256e1a9413b89fd0af22322455cabd18022af46808b1b0e7e014c5ab80d1052209dc2bc897105e22e045d08b3117820cc45648b8b09923ddc5eb88ab0d462812564c6a51faa4faa55ec0531d6e014c06884d516360bc45c0956917325ae45818b57052209dc2bc867512e22e845248b8b1f9e2a5469291d317662ab63bc877709363d746254a958d4a266c4dd89fb06d65864415864d111e0c8c4a8982e934344ac2c78c4a92b3057c1f448af8ef2217a455c78b197603e2128c2511c9921ce534877710bd05960b281d0847b1e7411e8e0884f7144c00d4115955a1b52029c27b01a2014c43987350a1262043f79777022a2f5c62a961f232d21ce029827b1c29059644488c280a7014c58180d105e22e045c5816504ee3f3c455887325b922ae5d08b8b26b228545cc83230e323f3c6168dff13fe26f495b8bf9107a1f544478777239d21ce0688ba105e209ec0298b0317320c8ca7b804f02ca4d645c08b8b0e323f3c25b85a10c7e20ac4ff89bf0faa528c2b38bd4846715b402f895880a703440b282f117022e645c587191f9e30040298b3117824fac4fe8e051bfe366c4398d4682cb03440b28e9101a20bc45c08b9917161c647e78b0304662c6cab085031662401404789751c6e1b143d0d53b1b521b4e669801a8a071a947cf8dd884670594068827b0a064ec4119450382ca03441788b8117322e2c38c827b1b8a4e7431f850282cb0bc480280d105e20594b8e84a30932184c8e890cb2ac2397ca6241658e7e059213dd83f0da609ec455834d0f4122ae06895608f431b4c1d68aaf178a042c97990348df7070c040427b8da60eb4178834501d21ebc13d8a4a8da71b4c17880d130bd1b4e598856516360cc458186d317320bc45c0956901a22e8480295510d7e57a437d88dd303e08dc3a346fb9a520d940638599178e1c243a346e381561752369cb3116060bc45c080d10fea2f041d98b1b0d1a3c0c5c5468d8662385c60344e590b6300a230c6b70e5a02da178c0d10e72404c42982f109622ec42cc94450d761af41b6d61f0b490bc6068901310a61ce43fa86cb174229245ab8971041609b48a083ab07622cc45e08b1b06620a4482b836d0af217f42fc82f1124e23ec0e9957b110e233c10a81e3261d0a4614881ea86db1ce43fa80d104160eac59883b116360cc45d08b5722822ba40698bc112e2415c2bc82f112c223ec2c8957b0932081437186a3261d0bc65d08bc11916231c9f5882d0d4641045c540338e720bc40194127896222aa068c12701a21b4c097801d0fea0db42588bb121fa2a4c2cc81b31d8a283c1db436d88c260fc1b6446181a21b4c00e836d2596361c00e808316ae15e40938ac917161fec272436d96ae04bcb78420d868e1af4111950f188a5af4422412781a21b4c0978b7522662ba43fa83ab279a0e9c2a9940682375ef493b40d1a00a2e045648b8b0da604bc5ba801d17321c64068878b0f2e1e6408d837d0fea0eac9e683a71ebe2d14229834d267a3f847df95b30582130455b8f69023b145c3ae411b82362ba45648b8b16622e6406887970f164014369801d010604bc52490a7023a326458d836d0662049c07f809d1b2224ac4948e05122a413c55e8eae824f04bc00e82891fb23084af3897500361154160812724e9047656486d30fea046c5748b8b16622e045cc8719200a04bc5ba8b03009e0edc12098910d1a12dc2308d4507e238cc4d1411b97022b245c58b990e321b4c097811a81a32e045648b8b17321c64369812f0df60344574811bb07e1fd41d9820c81a31bec5988b8115922e2c5cc8719200a1b4c0978b75003a020c08b87f50f420ec43f790a705122c6c1b680d101ea04742d2811b2c4620dc41d8b4505823eacaf383ef024f0f9c05d81591ed218e42cb40d196620cc408b8b8b17022e6438c8b751852153c5a295e7152a12dc98f89a1115e1ddc0688126952b16842d39623154649d22a7cd911a2e) (ReplayFast.packedGroup 6 0x43f2385d3a9104257fc622423993a62f9c64589d5259a08e41674629a906165c31485988d2b07ac56c8b212e823c7233dc80f007a3a4232dc01b0ce616949b48aa30b2e1664b14919e8c5314d431c818b184909ee13d875c84fb5f947f38f7084435f940978f7120264f3434a41cb85863c147b48a7a807b072cb54827d0442072c01e812f02ee04a407f8359265625d4314834d28c630d47c3801b2a5a4fdc6d4914b0b2e3564bfe46298ff2203cb2783310872196c86785ef198a489213ec12f02ee072c204803d0ff2203c600983f2c9e46441988439188220b43ca8a41190508867be81cb807a072c11080b78e761ae405b4221825e072cbf29141081205dc3fc827d15ca2cb4b36822084fb04bc0bb87f90812072c13691412fca3cb43b292952dc62b8c110cc412055072e01e867b044204bc0bb812901fe0e4c87e812f02ee40f409480ff0e1609f420487f906b217bc31491a9244a025471c82c913de27a44fa843b0c7e31cc64588770d66072c06185a518ea44120e5d40b0812341c191876508ee1dec557888303962b8a110c67b025e05dc5c38afb044203fc1c9937284430884690467b807a04bc0bb812901fe19ec385c6132e3a39e487892c32a7519ee0978177007a04a407f84090ff21c2c2f786252352489486c8cc50c7e168433d9341165a5f5cb8d470b82ee04a407f90f12bce196c5968765197e2caa32dc409066210e432d802d14825ebc50c465ba0f22ffa01ec03303d62d3c32d803d0e151e7e21c85b6807b00f43a6c12f041500f6019812f02ee1cec01e87950e9a5f94590474d80661fe41ac880f087220b4553879e8e1700cc76d46b3907a2fe4447465b8066203c776812f02ee48944f48c8b00662d3c3fc8b4d16a6082c3ca97e5105a135621c8b2086a32c540698ae2852321844a3428981520e0a0c8c01b0cb60642106c6c50eb500ce2c28033041a0a44041420d901e00cc097820d0b0a035c1058c0106a260fc2fd828909aa5a743b2935325fd1356019812f02ee203c2c28971041a082c60080d70bf660fc14484d506a21acc21c8033025e08342c2820b307e05dc40789711802035c14487390bf613544f788ff12ca15e456a80d31bf64b4c2c846b393d2322c4f788ff105e20b431f879517ae2ca457084092f9d13568a684d513d2322c417882d0c7e2f5c87344d5ad3a4d4ca54420d806604bc10680ff02ee1acc094820d0d6600cc2c282910106203c09780d72d2e135453946b380661614407812f01ae4ca2106c80f0b0a00cc0d484cd010617ec0978177041a4ca4912840909ab27bc47f84d48cf70cc421c90ce89ab3004c1f98212c9d08362c28eb7101e161401981a9099a020c2fd812f12e205dc33a9329244a27bc47f820d01862b945be8aff041e37ea106d22513d2322c4f889bf201a0c8c3ba869716f25a9c21e843b0e422fe444787d50ef6473a0d4c12f01af340426a40338d6658443a6803301ae18fc73b8d010d66007404187fd0c0606a440a89f510ee08349658cbf234108363598033003a020c0d4874d01ae3404106447d805e00ac2c8420d8c061ff440a89f510ee19f43ba958308ed06a63ba80330e1622ac3a680d707f203fc1f886b30c7e39dc9b3820d164e2de46808af904821c84ac185af0cf62b7c0d483b306e61f54102985a841b340496590490e72013cc4884c50036083465340d78d6616bc23e874d0eea2b7c06b83470eca32fc571447d8eea11f20d4c3b30f1606a407c447d88fa1d34a8b8717076633b406b8347006622ac385801d01061accc1f8a7f07e24f641b9830307ce614441d97bb21aa357253fcb2716f22be41209583146a0f043fe85790c0620544f789e913ea2594639893110ee09fc2ea877d009605d464f447da5961d3206bc6b30e9a0d64455870b0066007404187fd0c0603fc2d787750efa1dec53f951701ae4b2cbda40d78af227bc4f4888512ca24c467e85d10baa386c0a7886b110e228449b80d708fa164253fcad515c234041fc8fe915a1281681b8ad08e9b1d3453f8033162e2a6c8a08a0495371acc870874d953629fc3858033003a020c3fe85790d66180c2c287390e9a57ec55e89ef1b092af61988033003a020c3fe85790d6623fc46485af258e1ab41028c4515c51d3639c801d01061ff48a08835242e0cc46c284090e992a6e53f88ab0e1600cc00e80830ffa15e4359860316520cc46c2840913de355446482050d46466253fc6b300660074041870b1156580c53f87fd0af2180c5bc8a35164e618c4c38d310b5e27bc4f489f5019e3814464893110ee1abc358885d10c2229c45a8a9b0baa2af4220843728552af607e981311212a6e45386410c8a29a407e90ee94ff1acc3ba9610940b20d498a48ab806622ac03a8ffd1ef922ae33c80330b0a1594399841f15351c2e45580330e162746a0196228e1700cc38588aa933b1eec3de9437003650247f291290b550e5e26883970b55247e3d88ee09157247c4558c01133a26be84f8f7c933b00cc00e80830d66180c4c389f510ee584453f84090eea367a4c3c7fd102a36149729518923f0eb43fa810b1d7a3afc09e48aba26600cc35988ab0b5e5f9492788352cfd22ae2c28d01074e4b24274d6c1202d00ce4558033101e13a44298ff289d31acc4078585041613a2455cc0100652246055817302a1)) (q (ReplayFast.packedGroup 6 0x2bbc34f8b270e4e2cc459680d1164a209430f8b2328ba27f46ff9619140621dc50088791a760ed405f8ad5144221342f78a3b059213649e1902d1f46019c21e8a79080e2c1a426c6570e4e2cc459680d1164a209430f8b2328ba280c43b813515de02fc56a8dc72059187e3938b31076a04d405f9759095a187c1db89c08e4f18ec34fc3b5017e04d4275c04f0e723dc425884eb076e1304670947c8cf7203c068886f0aa5195e05f81350e661fd4b4383b689b32ccc09a8aef017e2b5458f90c92986398224ec61d057d04d626c8135166601d424e97fe826b209423084d90e6a0dec09a8b2088c30344596923909b2034401984611641136626c8b2501a2203cb27982d007a2c1a26cc675093a0ed4598893f0e7e3404583867b003a18ec87e84b11d8a2a4a24ec019076b2c8401980d1026b2c9480c80bf826a02fc5834135826a40247f8964e817f02fc09a83b50e762c9c596877500322cc21dac3b5017e1fb47b880bf164e1274a3440bf826a02fc3fa449d876a1fb45778b27041e2cb4191884716662134592813514162ca424e945d2afa020a24ec6a50f2a1c9c4fe89ff110a31cc6ff89bf0daa0a044ec87d50932012477843b5826a404c5968b270eea2cc49d181351bfa2ca48098b270d4a33b4583922115de083c3f78b2d0e2e2c7ca328a0706ae240440c8c131d8e3bfa09ac135076a1fca210c77715610ed61da8b27164200cc5988b2d01a22c9451088471666108459481eb25c21e54591972b1a7615e4401945d307e27f44fd89ff14062bbc4b28dff2fc6252c4df88770646468c3b1859113b217542e887770faa1de4055853d090605d45284421826a282a1dacf71026b2c840198b310842211c09a9013164d04d6590803316622cb41da8aef0e4e0ecc583820f0842211c09a8b230af20344b958323164a045c5108dfd16521a9426c849d0daa26544cb887511c6164414080d500961ddc457887c893b1c9c10783230936127455688dd12520a04025887b10fe216cab680cf12061de44438175039a101c0c244d9841e0cd411d981f1c5a2372210cb21026a2c8c2bc803301a25cac5988b2d076a2bbc19183b3160e28845998d3b07222c9c10787270842195c26c8405080e1a7c1b2858f164200cc59883b5076604d41c88b2713f21aac5968aef160e083c39389670da927e61d98b0716660ed45778b2100662cc406881351a760e44593820f0cae2884b958b230af22cb439383230842136420284070d3e0d94ab68c0d12ce1ddc36a86a91eb9259e5918b21006603445968b25131a322c781945c8d3f55b419a835d181a16444b3928289b32c1c5778b2100662cc41c88b27041e55b4599946b10062cb40688b2513f20da419a84d928ba60dc35f873309921a7a26cc727041e15e44fe89fb244e252c3bb877909b1195e590803301a204d41da8aef07662c1c59888fb19163342210cb07163e432474d90b4826b2c8401983b501a20ecc6838b06817f02fc59883b5165a1dd459381351ca233f209ac3b5076602fc5988b2d0eea2c9c2a98135220902fe50884210cae02fa210c61d084102fe59380bf0fde205c1f88b2d076a2bbc39383b3160e083cc018b331422165424c9227125627f48c48cc101fd02fec018b33142234ec59183b3160e0ed45778b2728d62cb4393820f164a208451d8ec7046202fc594945d19a61a944fd80ff18160aec19783072f7102fe35f80be8caf600c1da8cfc8843165c00e83b50766011c65983f1057e03744ba8e9b0842195c69689f89a0f00742668b33054a2c7a67ec1270415334e596951730062c1c8df8b3299a32c8c5928825165a51744808cdb1a5224a48c480ff0e6609b46688391164e1d8cc0f8b2b046e352a668cb23164a2094596945d198246745934cc1965a2c8c592882528ba09b43b19045165532ee1a28c16994f12cc6854a71900e23245384c9f96aa32562bc89c699072bd400e8b0492e71ff44b9944a98b3316454e4435848e10d41c04c3393be21dc4e98be7086e11042384c299786277c43b89db185a2754694871f006e0d848ef83353016092437c4c2594de16249214bd58f9635a40cfc46f033e11da2c6c77d0df2221c0ef858c976716344434ac981062d942d88b48957b274c645843919f2535c3c890851023224c19e88a901f91e4639182410fd62fa41c3402994ce0c8c4ef887724de0c8c53389df10ee2a6c39589db137e1dec66d80291e5e1e443be91e710be20444a9853f0ad920461918a6713be21dc4ed89bf0e562a6c3c8881308ee071440891e7101e4134b768567232a17bc9534a9b881a5a2a3c8c72b14ce276c3bd832319b600a44ef88770f22067c4098476931f2f6c5854029805200b4140479185fe10ac7fc880f232a1e5c3cd87911c4e5bb44c7865d28fd29fe0e8847694f72494a3d489f86622754694836313be21dc4e98be703a6366c7b688870152227a531c43913e219dc68949f1940621dc5314971807a0342279cb4f00662e2c4238117128e2de45c38ced24423fcc57d8a57165213cc4958323169e00cc5c58847025e00743b18b851036407c1f88ec308de3b24bcb94c089e72c4c1988afb16f2083c51c8c7311fe1ddc169904309e5251ec49812f003a2e2c0198b4f0e721fd487e84b1220a2ec45478fcd0c721af4507822d9d8a08b464a48aba352) (q (ReplayFast.packedGroup 6 0x2efe0418b65040a08ac58691b3220a2f0c5b380c713aa10245df4cd189623a4c5b091b31f510d9e39e8366924707cc5eb46f381ba038c1df43ff841e31e212bc27107fd07ce31f92630cba2da40f9935716c6095c4e98c8b1f3a372c417882b166e2d849b78795069a305c5af425796c6020c5b287eb14ce2f0c12b8922878f0d346ce82619f960fba0f9c08316ca19745b492630de618fc5b181f3166e3e740bc89fd161a3814688826116463ac411b89230fd509860418b6527e2299c57a41f396c6020c5b2865d16d2498c379863f03e62c8c1a6826112460e8445782c116c2497cb6e426181062d9411b826116be1e5438f8bc3209a276c3eb8ce283e70f0432e8b6924c61bcc31f843903e608dc1858e8b066242a47058e952536277c67041f38cba2da421c9263078e18fc4918c0b13a6322c9ad81f30582497a379c3c70c7e020c5b2842b24c60c44186865d16d2248c3798b231d0e07ce9ad81f324be3b845af480981062d949ab8e188de7020c5b2844f166e3a1c7ce43c78ac6334437983c716d219843dc8b6316c23ea4a9592330e132c340bc8b36878f1bcc3c5863f01062d941e38af50e122d8c3958825209a48cc773470981062d943c5863f26ae41343958b62878f020c5b2878b0c7e0f1c59b9713279227f45018d1110ee1c245b387eb07f211bc3e78b628e130f1c59b8179161a2094379870900263e0431b47098f1618fc1e3971313fa34440418b652df21faa1e3c78b0c7e0f1c591936f106627f46888c0b0e1220246708b6690131c5c31f878b01062d944198a0310ee27f468888ff19a62d7c40496f88e131bcc1e38b230c7e1e2c9b7883313fa34446058717140621dc47f870924662d9c9b888098dd228b436586b70b6e32b458645b7881216dc19895768e13209431b43c781062d94412878b0c7e0d344049357105641344fe8d110e12334c1e38b5e99a7020c5b28bc316c5202637992328e13020c5b28637008a5be2379c83719a64d645b4929b1dce1f6c2b1878b0c7e33844ea89d31a52322c9ad8b23069a202437987c700362bd435f81bd03823d1467796052e160e841f88b0d0e120d84370820f16b933865b1808316ca1fac53387172df22bd438586b91dc5334e3c5808316ca20dc5b4863f24c60c4c491904c99a30c54c20492396c6020c5b2872b0e3e5be457a892316bd19b6afc866c999b0c540e1856300352b265648ada9983401c92b80f714b932ce1988f3a98270bec3274c0b81061fac5b2448189b232fa03cc2c1057601e400d8507267e120212bcb5f04ae2bd25ddc77b1b052b3e5ae871b16bd2a4e0418b650e461ca45af919d16b929ee3bf885e94232d6c04185b316c9280643588c293f333341ff49cda36e223c56749c19c3e26ce2d98ada932f1a941b58d08932b2d944b9c5ad16b5259e1148a7b19cd24863308856921f1c7c4e6429d875e1cf414e49078482241a470c6a30d4a49f45ae48af87ce0fbc20d90d490130d3418783131b520f9c7e583a08de71e2c1a6863f0ac620ac74e83c70f8e0c3c6d4944f1f960f9a1e3c56304b21ed4c3583a0871b212482f969502c2210c3de866082f30f0445789d500f62d9c1e3842b27922da49e58b63078e10b459188e116c60f041e393c916d210b4591817901062d9439586f315e905e645789d5121e2d6c40483c7085a2c8c1e093c916d210bc218808316ca34a46c7833307e60d8c4ef887713b626fc48a8b63145a11dc0bc81cf12422bd41698a790faa0e34a008b5e871b0ccc16983f306c61e345ea889d11ce16b41c6492188ee073c56d81790d9628b413692ed16be0b6453c87d517aa22cc46689b2921f0f1c2168b23115e275469488df1c4920261e083c727922da42168b23115e275403d8b6707e6277c43b8b6318c6417c404847711c30c8c57a88df96b6020c5b285b32ade2b6a404c3c701062d9445789d51a5201ec5b383c127922da42168b2318c6417c5ad8d8f040a2024712909b0962420a404c8af13aa01ec5b383c1078e4f245b4842d1646318c82f8b5b039e2b6c0e2833307e634a41b180c7121d0f1e45789d51a52363c102833307e60d8c4ef8877122a2d8c1e0847108de461c57a88df063a202463183c716ba1cf462243c782f20fcc1998a2d11c236f41e3819b0156054c4588c0291c328b44728c0291bf0fcc45789df10ee11c419989d51a520d8c0bc8b63230e074c6c789150792557c0f0819b0156237c62948af96c6020c5b28bb51786299c5ae8b5f15ea46745a485b1083e2b6a349d19d16910be61f98333125624a447f891506c60f24aaf82f9034e02ac0b9869284eb0fcc19989fd13f6280c47f8d11122a21dc6c783630fd60f24aaf847103a611bc13a817905da066c0558d0c8de7020c5b2871f2df22d7c8ce92ed169216c456d4587990223fc70292ab0b0e1bca43dc3f90ffe020c5b28a2d0e560c8c66487eb0052277c2c288770efa1dec54d8a7c90eb2d7400e8b828bbf0d4c7c740a58d6e1cbc2ef913d014a06fc68e484d965e2c842d88ad48e4f3edc47080332c011a7e3af875b2c72157482346578d7a55e229dc5950b2e12b40708072893b187424e95e70a75187e03f892089b33d3c5dd43b58d4a351417e9028826b17fc4b940bf817e1c9c59840bf89b22ccc42383b50fe604d405f88472229136632b8b29026a) (ReplayFast.packedGroup 6 0x29a40d58a2783923654508c7d10d1112060418b6500522d6c3bb8b5d1042089c841412796d2049c45b8b61081205e459b899513aa34a42408e9694030cdc430499581062d94605871728ee40845674127916e020c5b2802916b61dac5ae8995181616cc38b812715b526564ea8cc51b0a22dc3b5910716b925ee8ce88b692e73c14af383e907ce057c1608fec92bb1be437f86af09752226444897a90f700a443d49238ece220a45bc83f169121ee4b98b4890d33be44e2483f810600a44ca4495889212523a9c6c70d8a1d5c2ad855912ba6142349c6c50eb101e603c87588cdb4a1456d453b95b600a4508438fa102588a178cab7267a0876160962282db18c40b6420384061b1c0148b5b01062d942d98adb2b461ee48d54203843a10ac1018b5f0d8e2da4178853b16ce0e3c4e98c8b306a3dca1c7c08316ca1fac38b871b071d14ee178821d0d8e3b1c53b8594843b08745ae901d0a761b1c763875f0eb615746a4453b8d8e394a10ec6c7043a2cdc0bc8f8b1619087629d820316be1b1c011808316ca0d4c7d582c31e0a58143dc87f107e20624a4b8b630cda1c7c52c84b306e21b945868205043a3bd401b83a1164514ee101853b166e3eac7829605031258e400f453b96d23f7429d8b670d261c2676382232dde12cc84d46938052195c004453b81062d9429d89d50fd61c5c810453b81062d941018b5f00522d6c5168cc50a761fac4e98c8b1ada393c222888f151a2d8a29dc20316be020c5b28a930e362bd432b8b5c871f2ec45ae43558312007a178cb371f1a22da101c20304a71ec44348c1684072f5c01486c7040619cc2b1855f2d9e1d6c6e1825317bd080e0e08c5483e72744178825915ea08dc0f98b3701062d945b181790e560c8c586834506aa276c4ef820319b621dc422827908560e3c1028da520210bc65b181f3166e0d5410188451e360bc455d85590d210d560148b5b01062d945da85ad0d262d72178c1f3166e05e458689df10ee080c422842b05e24a3456d42f180522d6c9e18af523ca4052101c02916b6020c5b28179161a1eec3de8f1b0036041c4d941f3ab860d3499e87bb00c7178c00d402980522c340bc8b3705e207cc10195c30a76018c56d420381062d945b18029161a05e459b82f114021fac4e98be703e60d54591853b15b61c245b3876516c2080c42292d10fe1080e1018029161a0d54591808316ca28045b187eb13aa34a40f98179166e274c5f382f10e122d9c95580cf0eea2d74963840906622d7c4ef8877198a10ac22a8457262e384c41f8c2510291c2672e93cb144e54442158bad1792366a29dc08316ca16c41014355840616140f98aaf15910bc60418b6503e6080c178870916450bc65b48b6306fa248c2568b5e8053020c5b28b63177e2bd453389db13a630b45f3802916460bc429d8b5f0ea62da49b783548ea70bc429d8bbf0052020c5b28af516c6299c4ed8c2d16462d7ca9b8b61068e1d4c5b38775197e2d72178c0291646020c5b28bbf15ea2d8c53389df10ee19d459b82f110f648645b383f1192114ee0148b2316c650cc5b0853b16d23ea43a9c417192114ee5b08a0101062d9492f85a280532efc57a8b630cea0d1429d8b6710f62cdc3b28b612866020c5b2820316c62bd4533858500521d945b0867510f62cdc4ed8c2d140207cc5168b5f19c22da499e878b0fe23f943a9823707e21be43eb8cc88ea7114c55b8f050ea63b7a670ca6713a6322c4ed89bf13aa33143fc877d0f2a1dec6f5882d1056387482d91e68a77020c5b28bbf15ea2d8c53389db185a54ac1788ce116ba338c5af853b1c6d338e6708de516b933865df8af52a560bc45b18ce116be50ccb344ce1977e2bd4a9582f1082e2da41a2808316ca2d8c53389db185a276425b876319c201645b0985100ee18b401093f685e32cdc0418b6516c6299c4ef887713a6322c191867516d23b9c9e482f1147e11d25dfc2030b0a07cc6718229177e0d141d18aaf1cb216925dfcb6312462d7c5df952b095a2da2671cbbf12462d7c500808316ca2d8c5ae8ce3166e1d8c5b08cfd16461fac4e98c8b20fa54ac5b44cfd96c6020c5b2905f16d23b9c9e48d2299c72efc66891a719c32d8c3b1805916c2334e15d8a3699a30894c4b4bbf96c62d9cbe28b6316ce1cf45df453b94022d8c0f986b90a7616825dfc76520de32b2500cb6303e6020c5b2871f228523865009086916f05e458647c7846e3f92384c5b1155e2b6a36bc42d07e60cc44ea89d31a5224545f3904330263ac41b18a2b0796033c0d18153129e22d42bd88608d3f22dc6cd453b896e5e921b8d26709661b941b8859a84072d244918b5f04062d8c0418b6516462f0c4e98be7095a2da429d878b03e632c4995884501ea06fc95992e308aa2cda29dc08316ca2f0c4ed8c2d0e3e07cc29d88e115ea090460a86fe8a77020c5b2871f03e63742256c08316ca2c8c11acbc313a62f9c645890e8407248c5a48b630dae49c40f6cb5d16c64ce45af8b6316ba07b48d4829319b209c45b488210d8e14ec59b80592752106c16189eb095a1d6c34f855d0b3a080c1e987c720c208d41e394468a77020c5b288050866348a0f6c0710eea2d9c0f688212dde1064384427184e214ea36bc92316c62d2445584b116be020c1b38cd1177e1b943f286bd0d761b5cb0f86f324ed)))) (q (q (ReplayFast.packedGroup 6 0x9240f2800f1b31102e1368723077e5d146d943d1869a38dc60b86c30d824bd40888d79074108e614489d3191601540418b6500522d6c2d98adb04722d7c5eb90670c7e4dbc41742398472020c5b2802916b616cc56d80550512274c6458f3713b630b40578b3707a22bd455e8b230c660d345e2810b1c6e20bc25b86a30856290a1e8c02916b601544e98c8b1e6e535c727888f11e2277c43b89d51a52061c586826d11be2c8c9b784ad0662344c0e9832519fd08e60148b5b01062d942d98adb0b5a08e45a4428981062d940148b5b0b5a16cc3f58b4915b608e65498af5083e3f6c567418781062d940148b5b136602bc59b834706b20154412808316ca00a45ad8117030e2c8c11c8417116e075c1fb8e3516ba0c0c57a906b1d164f6c03b89d3017252546458c9b1e6e2af45af8fc91b5a1692056c0ad051108e60418b6500522d6c841808316ca00a45ad8055030e4dbc5b38b23022e02bc59b8347145a03a49428baf0bde14d4933929907ee081457a8a931816202466489d513b6274c324840b198a336c6458abd2d3e2d7c559877128662d820c3c0af166e0d1c0418b65074a08e457a81872bd60f445b388b7285e03a454984b307e250a42cd43d1874a02bc59b818707a257aa0c3c239074a02bc59b834700aa209429d8417285e061a29dc23915ea020c5b2802916b62d7483589d319160e941be8117015e2cdc1a3805516ce22dc07486330ed6292cc1b8b60847300a446f40af815e2d9c0418b6500522d6c0bc8b0d00aa16b42d98b4915b6387c01c928515ea10743178b5d1ef241aca17823916450ff61d283451ef2291c1fe425f84be292c66580da859f33e419c82cf001629d227fc43313e219dc7ce40af80aa10cc0148b5b07f228bc41789f12605015645b805516ba02bc586808316ca00a45ad85b315b61216074910488ff283c36d95ee82371af435b89252b6a0e9408d43d181062d940148b5b194e420a117cbdb1e36042cc294127868e0e942298a471a7e43541cd405581062d940148b5b00aa420a059c0f5256501560418b650d9602bc586802900aa2d9c05983d115ea41ac4ea8d250a7603a423f83f107f22cdc1a3812706f22d7c102822f22563f346d5447f815e2c3429d808316ca01545b383d115ea1ca466485ef25090fde074953e87a302bc1e8412780aa2d9c0578b0d0d96049a1e8cb0d01062d9401489c116b5049ea198f7c81671b2c02a820326e101560418b650d962da40578b0d2df202cc35186a50d4e242c5af8b6116461f9ca1987eb23fe2cdc4e9842d17ce3f1c11b8055157502ce0418b650d9602bc5868b63176a275469280b316460d14485812707ee0f44adb43f781062d9436596f9040a07dc11286d5202a28ec24c8f872a3d049e1a2802916b6020c5b285b315b61ebc07483a52d4902ce5b480af161a02cc1978339166e049c21583d11cde37ba1e8c02916b6020c5b2829181d226ca093cb0d082e020c5b28b63176a277c43b89db185a00a45ad8a2d0ec6121402c8b6116be28ec04c8ee905765d348d38fed044a14e468f8af48167020c5b28b69015e2c345b18bb513a62f9c36596f900522d6c516876316c2080c0598b37068e121402c8b5f14760aec7a191a708560894c4640b3976a27544a789df10ee274c5f389151a4a16142168eb1256602cc09386d508fe0a4423883f70b06300a148c7770ef2073471e8c0307a2079442d4127976a274c5f392b3016603d4758842d13aa24542c2820503be0a4423c8126852347fc0718379217a0312093c011117502be5b4812716ce02bc5af829101062d940148b5b02f22cdc5b185ad169212163b18b610d7e1ec460b932d0eb60f649dc4291815e0a445af44818d6e1ec434891f50eb60b0ca3c85592682285c7658f46852325ec5ae40af824e2d9c0418b6500522d6c0bc8b3716d228b424086ad16c61c7c5e1878d0ed21d8c3b389d513b6274c5ae89a5137e30b45f38e2917f608dc1489237090a13fc5918c272a6e3c3445780b3015e366c48c8437080e119c53c87d4915f216c43388cb1106236410a8407185113fe229834d2e1e0e82148c179166e28b41978335066e0cc45918453074222bc151874f0a86120c14884fe92e7208479282bb147512060938b6916c6020c5b2802916b605e459b871f1786274c4ef8be710ee12044b9842b08aa115c2298f6d1c1a11bc2388fed16460c740e485390662366c53485ad123202a484c49738902020c5b28bc313b630b438f8b6116ce25cc546878b0fe2296419787df06621be43e38b2294b305e459b8b672752147c20c89d51a5228b41b08a5914b62d2252cc2d913aa34a44e9904311063fdc352820914b12a365b38b6112e62d9c0418b6500522d6c0bc8b3727523b2440b8d19210525ce0418b6500522d6c0bc8b37104225cc79282bb13ef28ec841497382f22cdc40d88370f6e3be44b9448181062d940148b5b1786274c5f389db137e1c7c5b08b6702f22cdc51683f1080a101c240881b151a1e2c41b87f103320264197834d164610d453c87d508ce27dc6cd4a8d87e205e459b8f25058229deb1188448903101c20283f101062d945e189df10ee277443c89d317ce2d9c0bc8b370856114c5918331210a366c21a8af51e26120252cca55118d120622a84571fda14e42298b2300522d6c516848110be) (ReplayFast.packedGroup 6 0xf5e0ba81d9069a0dc47c38da308a604bc7c98c17197e427c314437182ea0d341b887e707ae0444247859487af07640ba834d1b46114c0978cdf07360eb4314437183b2114c1a6823106e20e840b381fb240e0624020801e86e307646d1845302ea0d3419592af23620eb4a418596865707e413081fa84630d34a5b41d986e20764b0980d1069a0f5c3f386c1022216942d3945922d107661b8805301a20f5c3948175069a1f9c0338c01046200fc036832b0d920764555432b88320aec174830706551ca61b8805302ea019c7f743d7869a30e4a8a817506e2014c00c872902ea0d341b8805302da019c0688177005220245fb864307ad20262ef95dd10410f5e394837100a6019c40495dd0bbe0f5c40690688bbf1b1c2ef43d7869a106c1eb90d507412036394837100a6019c40686c72f0257742ef480d86e2014c068802902ee200c1a696eb17ee280c43b880907e220341f7842b1eda4044927480d869a374a404c175069a05b44104729869a07f43f346d994ae2df45bc872115f10f1e1a68f8712ea04421b8c175069a0dc41e3880f10a63fcc7be8f8727ee25d469784c5186a18a422886728cef0f5c06243c7901e08041b8c3710cee4bbc0ba4371807a0f1c1b8839329510dc60ba97e5069a0e9c00286d90e5246a4bc7822306e20dca394c34d00e2409a1e3c03d078e2c4460089ae8cef584c7be43c78d96203c3ba946301863004995804f00361a3c2278971265246c4885830b078d05d60ba8053006619dc0d48b0b0cda25c233bc17500a619dc0bb8c01006613348ca8809161648944fa88770e522d4a404c1751b8a19de0ba805300661334600812f08a646545a9867713ea21dc3948b0b131e3c9c926472980662d2c3ba8409169a44ccb2f4677806600a43fe8d85102a3c9c5854633806639122abc03d1615120602980331ead0aae2ab8b5282eb019c60084cd02ea0aac31993b7090118ce0ba806720a905d640780d118021334014866d0cee1fec07c8e55090205dc5fb86430e520774a5685f10c6615e441589fd13f6280c4b28dff1192252c43b847d2c2235342e880b502ea295c6a38543090631320bacb7b2b061da40ba80ae8e5319b433b8481101e034460084cd186a38dca2c86c9098219cc2478bc50aaa4eea33bc66d099a38dc4ba86c5186a04449fb84c50cee0234228815f240d19de40780d1003619cc42391308cdb1ccc2848db68c6700cc0688b6d170a16bc5709133241514ee0e4843d08e113de015802d06d112064238160880b41846bd8dba871f2b0423b984f080a360a144c0ff168508e6507818682f305dc5cf40af89fa13dc6cb40838b66107c575403f947609c2014c08316ca00a45ad80af16ce00fc5868179166e01542d68b4910aa4e8a0f9d7250ebe1d6cbdc855d1b3901565b181f316ba1d8c0f98b5d01062d943928825015e2d9c01f8b0d0512277c43b89dd10f2276c61689d51a5200a45ad817900aa1f6c3eb8a2d11f2203411c8b5f1806101c70681cd06c6602c23b8bd503021f4437b8a910d110a462038362847328b40418b6500aa1f6c01f8b0d015e2d9c14489d51a5207cc5ae882502f223e40bf823915e905fe1078ca106c205fc601423996c2080e39b947683e7209401f8b0d02f22cdc057805504061d0c47c880d16c608e45af81f3090108e635c829104722bd2148c0af16ce00fc586828913be21dc4ed8c2d137e2754694808316ca00a45ad8179166e01543ed87d7145a0b4c1918291104204ac20388830ad6479c3c5932d13ed04ae191871f301611dc0cf81cd14f204aa148c3f1275211dc28f81cd1105080e5b0897b16be080c11c8af516c6020c5b280af16ce00fc586828913b630b4391948913aa34a402a87db05a620944ef8877137e00a45ad8179166e28b4a9b878d17f60c8c59191e7046e2ee41a684530ad2187c1d0819f21aa3a7a11cc08316ca00a45ad9083015e2d9c01f8b0d02f22cdc9d380af044e2d9a101c0af16ce00fc586808316ca00a45ad8179166e01b420d89f7104100fe0418b6510f6020c5b2802916b60a440578b6700aa020c014820316d2215401f4203815e2d9c101841d16ba2d8cb3480af16ce080c51d802916b6020c5b285b30b322b6cad18fd9142e5912101c08316ca00a45ad92851365061e744859a815f0154543880f26b23e840418029015e1fc442b845702e35e5c42140af80aa2a1c40793591842015454380af161a203c9ac8fa100522d6c0418b65107e2d240b88fed08aa21142d9838f0cd905c602a8a87015e2c341a38fa11f0e080c071880f26b20244b11808316ca05c45af80af161a01547d08a871cce2d7438d8c0b13a62f9c1a3880f26b21f6c99e93f3164610ac1c180f50b5603142ac983a82e301547d086bf015e2c347318a86815f102402a880f26b23e8454387db00522d6c0418b650b5a16cc5a48adb132a568c4ea84550f7234a4a468363071e41e202ac23916ce01545b080af1d2d015611c88b70e8601542f790fd26e101560148b5b01062d942d98adb030e2c3411c8b67116e102402a8d8519922a4c57a88df083e2c8c29d817116bd160e41689f1012914ee0c38b0d04722d9c20480550052160c5ad40af830e2c3411c8b67081202bc59b805500522d6c35c853b1c6e160e591936f14c6025229dc05516c61e544bd8b5e895b)) (q (ReplayFast.packedGroup 6 0x2e04780f300a600cc08e8b53169628a426680290ffa46540ad80bf07821fa458583311b0a102469889ef13d227cc4fa8d551c0a37fc498887910ee01d45a7843502b205c421581d90c7e1904422889314d21e2c4678c611166224400582110fba15fc52e91610e01084646485d903c6121c430400b9c0a0cc43fe800b0b0202a446491c50d4a09043be821483b307642c086e283b308440ec8fa3039e15ac2b4838e83b3076406c4211839a05cc34484770baa15a43e687d30fba15fc52e86f883b322744b685b482e32c2c96d8e0d015a3db406c816da69603f20acc441086e4a5a03ac20500ea5b5c7208b4c823b03cc04780530066214c5a9877520262d32079c08f099a00a40b681771006056c05f815912ea019c08e80f31042148410889fd02e257a411891f503b108c626680671c0a00a40bb880302b602fc1e087e9253e00a40a88a9f0af24e5cc5441719c0a00a440186a30d7e4a7c19888c90af2611cc5440f3823a023c266802902da05dc401815b02b225d403383f1083605c411895e90d7e60fc84a89fb129627f426680291006056c07981431a9a1a5458540f39c0a579c0ad80f3018a03d497584cd0052200c0ad80bf0872431c72392da84634ea4362850b1bea1f9a0b8c3f1023a023c266802902da05dc401815b02b225d403381710423425441586bf23ea1e2caf48263283d05c6266815b017e0f043f48a0310ee0aac014843908de0c8c57698a502a105b64238ec91cb605c208ec7e90c7e05b408e817882db25d4033808f099a00a40ad80bf0ae2190c587816d1042148457b8fd116da1afc8fa95e903b3098c3a3416d82b602fc04784cd0052190c21c8067161e0cc4518864d0c9615c4ba0880307e24ea428f816d105a27f450188ff10ee410c108416d811e13340b6415980ce023c266802902b602fc2f7882110320fc49d488470a3e05dc401843902b220bc416816d8f163c8435f87e707b21d6a0acc43913fa280c47f8e0510ee05645a58b0f14624bacbe785fd0662074c470847082b3280c43b89fd1c0a23fc21c85f70be228a458592db0662074c62083630a76217c453912e82a3200c1988d13218e456c70589fd13f600040f488ff129617542e880b10346121c43088b511220a440a8411d98ee211c72d8842811f05b40478975023a07640ac832a83b3128c547411d92ea05b4047811d00e64d240ec82310657579c70895e8846304740398f87094e142c2608ed083b302ec7c386c50a160f9208ec975011e0aec08e85950b2e08c43f295e7091a57c208ec08f04e2106415d807102b604748f787e52bce57c45f884df092218e42d385a112d6362434587f2823b023c138841908260aec038897507b63e1c65f81d92b760472138c2bb07ce0fac3f295e72be22fc424886d082db05b413895e70fca0aec3ac8bc70a162a3c03942719f5605b415d8271011e0cac1f4816d0576065c03985350b3205b404782bb14760cac7c390cb25010cae0b68fab1f0e0aec0ac80bb00e6608c7d58f870176165a0b6c08f1f5605b40ec87e5307a579a0eccf872a760fba0b6c08f1f5605b40ec82319f0e02ec1f741d983b21f94af390af0ec107660b6808f03b23eac792875b24ce4ea43f286c501764a020b6c59702da0766297875c82db023c2cb8a1b02da57a45e3859882db023c0398e6f0fca1afc35c8f430b2e04761188638811f056c04783e107c606ec7c389752a7602ec0ba859702da5f9c31780b9023905b604783e312ea0f847c380bb02b606ec0ba859702b254ec0b680b9025e1b3431c416d82b6023c1f183e11f0e25d4a9d80bb037605d43ae80ed8a2e285c297859a811f25d40b6808f02b603b47c386c507be3b4c0ba8761091a12442888595151e16642d085a72f8e5e6c339868b2d6903b6af395e903b21d5c1f680ed27464ea440b852d0b2903b6af395e903b21d5c1f6816d011e03b47b484552c464d042d041d983b2115c22a8fd9003507660ec80ed2ee628ec41083d50eb903b60ad80b92bd21afc9a995e702da023c11880ed1da6196a076d5e702b603747c980c51f9a06fc1eb80ec8463072c02941d982b63b4c0ba416d868e3e1c0ad89751cc6399c86580c5037e05b40ba875d05760f5401841758fe2319a0b6c75730a2499c297852d0b35023e0ad801d011e11940b6830d30a2499c286935c82db25d424e8053011e00740ad846518ce05d42f5851526a657a47c986bf02da072e01e932882db25d424e801d02b605b20bac01d12ea12740ad861327225d547e285dd0b4a27140b6ce91076e3a920adc34d02ea05b4047815b1f0e457c3d0415b83b20eb41d3816d008e0d340ba87e7069601b455581cb0d7a4414a9d9483089e056a0eccf710397022c0b6c34d03b2114c0b683ab12fa61b41cd81cb060a43540368189103d072e0e581d908a60d340b683ab073605d4c36812f1f0e59e4b0f8d3f2c66165a0e5c1d92fce05d20b6c1d902ea5f9c0b681cb03b2114c097834d1f9a08c40cb83d72362337c86a83ef0616099460b83048463114c1a68ab71a7e062c86a83a10616099460b82c682db072c0ec8453025e05d41a6816d1f9a0dc4118832b07ae34fc020818b003d0f5e0cb842886570764229834d23620cac66f43719e0a1b1c1618c4883970764229834d1b460dc41eb8fab05861fc4a4b8cdf0395) (q (ReplayFast.packedGroup 6 0x3dc400580ff007a03440bb8433100a019c05e8af714622dac06b8b6d0e3a28545b888a3064648bc4fe89ff140637fc4df887713b21f5423a817b180614f40e3888e81af00f45b5800b01fe03440bb8433017a2bdc06b976f161e0fcc10793cf06462dc206bc067022e5a1a068c03d0fe6211c87a40bd927e02f40298dc900ce045c1d8800b007a02f40298019271223ec4898be719162dc407f8b0f07e65dbc1d580bf02ee201456387a31f12172c56140bd807a58ac033803d001603fc3f482830e76014c3ff803307f22d2cbf28c99017e569cbb78b0f00f6242449490cf1b2205e400e8b710e8a27bc47f83630232604a03ac07b13f5019e03a8067007a2b7400580ff2f660064910828316da07ac5a5884716d600a477381770d4a15e4451922f13fa232419c976f011f32f405f407580ce01d404780bd003a018205ec03d011e002c8f5408f807a2b742b2808e816f24ac4fe817b08ea33e441e8164811f01d403380e1007a002c033924f16da2b746768847197a5f0203ac067007a2b747f8803d15ba2bdc033924f001603fc3f48b0f00ea2db40288179108e3fcc05f95a70d1a4232028c051231101d6005803d15ba019c03a95a7007a2bdc033924f001603fc0478b6b0e5a600c004408f807a2c3c00580ff07e65dbc191907480eb002c07f8ff3108e0022033c03d15ba014c05b8075011e24a45b680bd017e0eb45d18066817b2bdc00580ff250e2dc205bc03d15ba014c8a08066811f00f456e80530dd2002c03a890929f20eb401e8f7100cd01d601e8add00662d2c00580ff00f62c3c80480678eda2daa030c847007a002cc56403d81a200cc01e806100ce2c2c0688033101e60b4775406780c20344019803d145225c45a9806715b2450476e406781a2002c07f812f02ee1004494890907f210cc23880670a121182033d00702322ffa030c0d1006600f400580ff15e60184585812f02ee1004494918916a5018601e80d1101e06a201ec03d1a02034400580ff025e05dc3ff80612fca3a6c86480bf219e100440780b72955018601e8d01001603fc06887ff025e01d46008735017e432474d87ef099215043c580f080a31e54767403d811e00f400580ff01a21ffc097817700c2282c3fa843300a220b4815882f0f1618fc2d085a529a213046b085950d8e42b48d4405181a204bc0bb803d00c2282c00580ff00ce2bfc5be8b870f021ffc50a86a51482493c1fc84330fea1c5c04789fd13f6280c7028dff198a245443b97cd0ed63df4bda8471058a07b429485ef038e014412b8be311da07743d482ad0dee0f3425c8ab080cf0fe4219900d0eea0c8c5bc846f2d4e3b3a030c0d7001603fc04783a7017e0ce409790c900c200f406887ff02ee493c5208aff16fa0fe434780bd219e2e1c238831f198a019c0e397b50f5214a45f140d7801603fc04783a7017e0ce401e80d10ffe04bc0bb80bd250e4032047c03d01a2203c097800b2ec101d6068880f039500f600580ff01a21ffc097817728a2467401e8221253d019e09780d1300e05da005c2070422035c00580f90416023c0298bf7008e01d436c815b017e019c0bb83090ec62f72033c20701ae002c07c820b011e014c03380750db205540ad80bf108e1fcc1db80c329764724281931a840f035c00580f90416023c0298067008e00a403a86d91caa1fec0ad80bf146a2dec5888b7d30c62be45bc98652b060904a9b8847186e266c4d187f31516081c6dc88e3076e160442d827f022e470a108c00b01ae3df406841558416035c03a800b02b6055409780d102ee6194019930082ab1334014800b0416035c03a87fb02b608b4a5685790066014c03383b702aa1fcc4238210845b002c061822d0c66014a116c0c30016035cb29820b02b601d400587fb00ce1334014857902aa035c36c80c301f2395405f821109e64c6c1988cb72395084626680290af201d410580d700ce002c72a87fb02b602fc0bb929f0c86456a105c20b0032014c047c0d7011d082e10580d7001652b2105c03300a6035c6e4815b017e00cc029800b00ce1334014857900ea1fec0bb8e5508724c6cbfc902a81af035c005820b05061202105cf710416035c005815b076e019c240420b81ae4504005848101c3624c1c840d781ae1aec2558ffe81af4b0c06b961f2209035e06b95e70016056c2d280c501c6038406e90131ee212c439c8fef288a082c1a5836709d5082e87e8fcd045a18e206bd2c30176441203ac0d70d6e355c03a40d780ea002c7be805301ae056c3998f031c6107661988aca823b3c0c50f40d780ce002c029941700e9023e0058f7c80eb035c03a8033011d035e03a803300a6035c0ad80bf02ee002c03384cd005215e41e087e9023a17c4321815104164c6a08ec0750066014c06882ab01ae002c1c894ae81af05dc03a803300a60a0c39a80750066002c0688bf7099a00cc029806702b602fc014857907821fa42f886430b5e05445538ad280eb002c03a805316a6035c08e82832ca5047610594ac81af01d4047d3b700a501d67ab800b811e002c03a811d0d720344019812f02ee133463f917902b602fc21c80d716160cc47bb411d823a023c005874d00e9047603a86b900160344019808f3066155a079cbdf0ec101d600580d10066023c8bc8eea8017002c04780f300a600cc5a98e671db9) (ReplayFast.packedGroup 6 0xe84a27830b1b3a0004c1383be800f001c5cd4031869a07f41e983a080332ddc0bc87eb1ef61c6c0418b8c8017105c0eb400780022bac5d0800b166600640038b830062162a019c0c71042164c0d997628063543431390f12bda165200cc0012c7e162a005c001069a2abc5e28e370926162c81d948701ba113cb66400780022c740bc872517420cc400386270b15001e0bc8597018e371c48c40058d56001a000c0050016006474d80bf01fe011c0308033085a023c3f99013076e030c0008b1316f2431457d4001800a00640308031011e1fcc1db80c3022e404c02380330016161400e80550002014c01e8d151f7900f600c80bf006200f4023800500c2023c3f983b72b4602340c682eb00a2030c08b90130fde002c07f842d0b0a007402a880b1d360fcc7f48a1915f21a9403280f50b4e12dc26e84c1027249ec06381dd06c6240447d8c2d1226231c96e83cb0f2e29b2032c6a507e610b44058d9b0a9e24240e68d29129e413c2c08aca8003006405f8051000a002c07f842d10163a6c3f496970bea4e6497c89d7252e3fa469889ef000202a40e68af911fe01942bf8aca811f00140308019017e011c0188033001603fc216801d00aa202c028803d108e014c04d95cf0bea030c62f8697201900ce08e8dfc80630184023801d00aa00c400c80bf001603fc216880b000a014401985f516a62c2c34b8af280c3002c07f8047003a01544058825000a006474d80bf00a262c402980332d2e17d49cc89ef13ea23fc702887700c25614585836302b205c2030c0510016011c41298b1000a014cb4b801d00aa4e644fa887713de381447f873f00323a6c05f80ff154e4ba46288363040a10b485498131f76031c11b80f506321664b8c85a6808f001401e800b01fe0024023803d0e7e0dea023c0190016432401e800501fe0024c1f804703d6018439390552049011e00c8005007a002c07f80bf02ee20148648e9b1eee132435186bf0b4e1684867894f01ea18fc04780471321023e863989c80c3002c01e80050f8a00640bb80ff100a432474d805103d600a432192fd140621dca528c190f2a1a942bc93068033001401e800b01fe300400480190b0a03440f580330063014c0028060803300c400c866d169d006600c94010032023c018800500a2002c07f8b13128e0fcc06b8ae1039e3004b2e8d2d2b7d0066018800b02ee0344b0680d7000a2c4c01e800b01fe5384495892911fe01ec0298019009e154cadf40d1a302300470a408f806200140058b871802023cb3e8176811f002c00e89d1133a16842d28c7709a2133c08980530036516c81c93e28063023c60080050062034400580532d2e014401e94f5003a01542fa939913ea21dc06b97eb1b3d035e01e90a12ba606da068c005007a09f2018c0051fde006401880190dd20df4002801d00aa211c7f98e8d0fe6206469e86311556516c202859909320344002800b2d5603fa068c005001603fc01e80d119e24a52068c6e91caa202c068931b06661f8c66a83f31b3d034698d85810afe0fcc64b8adf1b3e2dec49588ff0ece36bc542408f800a002c5a98c012b5e023cc0188470e723a34b29408f800a014c79488351db5022e55880bc8063002c07f803d0012001600280311fe203c2018c00511020ecc7b88ced00623954028803d001603fc0f58029011600cc2bc8053108e05dc3218fd7011d022e00283b31ee200c4b2980c280d7007402a4005800a3404831804f000a01ac33d80e080d701ac00e809b00a901ae01e8200800b00144408b79110200c4a5c400580d60014014406b8062022a002c03100d634bc00287170e0600c407c85b9110239543fd8051007a002c0bb864324a227f46ff86f90dee08dc25b8c5723625fd40df86730b4101ae680803120d202fc00580ff085a002c07f80bf067200c44408c07121a30b472a80f90db23762018c88100a2002c07f80d10062035c0358b4f15b22d4cac28d0115e65744bd1406b910200c40f580d101ae01ac05f800b01fe00a440580510af216bc6808ae115be241456886a51ae501ae005873900d5035e44083a7127e3dc484f4031a3da00c48f68d011102427a018c0d10062019e8ff8e77098235f42d340319f1a095c680803d1f0e432c2cc8a4b01ae00c47e6801d04ba019a018c00b12aa00c206bc00b01fe02fc19c80d11a02013c4408051007a4f1c30e88470fda00a477381773122190c7a084b724a2381c4fe8aff15f237fc4ec40d18766034406b87f3108e03c607483b30fea00f40a0800b0072138c8fc837726ee167206bc0d107663dc40618ced108e014c0198edc81a34b2cc1f800b01fe05dc402803d076622040288ced197a214c05f90c901863fc419c81eb0052190c7cb89fb122a252c06b85f10af217447eb84f10d461b743ac875f0ac639dc06840d7853e2d3a068c2a3060636941e440bd9c8617cc2eb409b80a601442fa80bf007a002c07f901b140a24446354067807a6202028c00b01fe1fa401e809b161e02f457b8b7101ae2db4028817900ce014c3ba97f7106a2daa033c0d701a202f4033811701360edc01e8b7115ee1fa400580ff161e2db40288179108e3a348098bf68137002c06883a7007a569c05e8af716e20c8c03380d716da53e4390890d1c0a336c495809b024a11d206bc03d00ce045c05e867881a3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b8141ed80025b420f5c001293d075e0009566839700047b241c38002541a0dcc0012c5d06de0008e3483530004ab5418d8002536a04fc001013d05de00088b882e30004711416580020ef20afc001077d056e000884e82b30004580415780022dca0aac001148905060008854827700045c8413180022cba097c001172d04960008b9c8243000442b411f80022d5208ec001163103fe0008ae681f300045c440f180022dfa076c0010e8103860008ba481af0b5c97d40d1800255bcb0040c39eb23c6a05fc4c509823c6c7ef40a3898a3be425a409d929e413c603858110b64802032d62310763c7a01ec03d250901460008dff1a221fac73f4041a946114c1a6809d074201440fd8ab7061601046f18264808302741a684530742014455b830b008234fa028c34d08a602741d0805103f20c2c1ee830480a30d3422983ef013a0e8402891170083096402080651ea2006a028c09d069a114c1f783a1003a02fc02880a30122461413240bf869a01042f18c20814700041a684530742411c9c1936526790276229834d003a027413083e6813b0274229834d003a028c048830f267a02fc1f481112092167c35d8f690a363d2205fc34d013a581cb3c40a3860a0b1c03690d4813b0d3461c409b80025802041c00120f501461f3835507dd00ee26b86e68047008c607801d1f35008e00087d7007600a49ac809d0ffa2e74028878b0fe21ec422b8b8b10621c7c011834d01060e8411b86f9185a5eb2041c03b26b201443f88113004700ec01487fd0146020c5c084a50002008c01d80290ffa2e74051935900a21ec404e8b8b10621c7c3f88457017e1ee43c587d70fd6276c61686f7096e026c24b4023800200ec01487fd16620fc49ac80510f72028c01187b104d6020c5c08b8b173a20c438f878b0fae030c58d832919ca00dc58182050e7a108a066c4b7190d030e00080a3007600a43fe809d00a24d643f88457017e020c5c087b117162e74418871f0f161f5c93384a90a16434405040a3807600a43fe935900a202743f8845701062e04af380c32c0a028c73392810189030e01d809d2bce4d6402887f10372057c000803b26b201443db809d00521ff43d887f108ae02fc0418b8113d6285c78283f117162e74418871f0dca08140f8822307425d4205fc6c70d8a057c195409b8eaa026c1f54087abce2562041c083000200ec01487fd26b201443d88b8b173a20c438f86cb0f1612dc04340a380760274af3935900a21fc4a4b82c32625026e0dc93dc811f00043c58b9d2f120e82043cd6b263d020e01d935900a25e5c2d0405180764d6404e808300a21b1410e875a80a30144041803b013a4d64af392752c4501460008083007600a43fe8051173a02749ac80790d8a02ec33796230cba0b043ae80ed29f901e603c875a8107000401d80290ffa4d6404e933d1662021c422842b173a1f6c0418b810d7e2e2c38d9624810f00ec9ac884500761d6404e875b05824d6422b801b0ab21682041c03b013a4d6435c875b0eb20b04610801b0ab23a12040c4532fda0196000884112422112030c00121c62484a3f405590da26da029c7db17d5014601d8fab013900ee00e8c090076014ca9d82c30d8e1d6c01d801d1812014ca9d95e702c6057402886c72eba3acc039801b24ba3eba029c03b00a20afa01dc01d181200ec28a8ca900a617ac3fc817925264e44043403b803a3024af3803b286a0fa41f6978105761e9436981c3037e17b4b9780c480770004030801d181201543fc803b0826499c20a850d12d254f4ae2858a8077007460480611f560074604806100aa3da4af380652b2261cc01d8da90036070c0e0815680770004c399591003a1fe458e817907e2579c2dc87db007602040398193018a03d40e0801b05820fbc2158d9b12123a5469489df06c255d410286b505ee21d2040c001007661cc00e87f9163a05e4af385b90fb60aec8f782e505ce1d6c215933101021afc35c80a3171a2e0c84286b5190629bc14c829b018e0eec09880c480cb007402a87f9163a3024030817907e2579c3ed83d7019a019415d91ef1706031c3ae842b0d6a031428987eb01ea525c4e9801b17ce36a46cd803a80ab00740308c090106104c93384150a1a25a402a953c8107018400e8c092bce020c6d4808f0136031494083d508a209ea04dc01d18120184088808f9326581428983d281072c6c1f88061003a3024af38bc11662020c7d5808f003a3024af380c501ea366c702892b08e204844e28ae8811f00045ce801d1812579c3ed891906c623ec6948be712520e046cd846f08e208dc07a8273038a047c5818ae9027604e414685df0189020e0008f6916362e741f887db018e064c51e9281123201cc4b483d50e2e0b943ad86bf2e8e108cb864061803a3024af380610a261d541f7884b199a1692032c01d02f2033458e8b830d6a2462030c5ed003a3024af38ccd07de0b046614053803a302428a85eb00a601560008b9d2b8a4e44a7e40538d8a57c2028c01d18121784029953b0d8a1d6400e8c0900a654ec36285e102c609a400e8c0900a654ec36285e102ba158402840538bc200744f58c0880a3279c29a95f100e5011e000859906ea0de424781f7044a271408883bc807b2ebc29a83f71c9251cc9339376806338dc1a68031018a057c00d844f0736) (ReplayFast.packedGroup 6 0x2c3c1db81f5023a16b45858fd92f3602720d7c4b707aa2c3c0fa811d076e14e4bcd91a5013b0e749d485a12f2e25ca034c3d5161e07d458b81a7162204745da89db185a26fc4ea83b716261c6ca928a1d00d6253c82785790b022c2c04e82b5096e06bc7ec85a12c4619c4bcb83b50f2e15a4a4791e72c3a08dc576820d007e2c1c4f0842b00d10ed625d893d12822174c06886c835f01ac1db857916160f5458781f5162e069c588811d176a277c0cc81c90c8a1fc40d78b0906ff3f641ce83b4856b01ac1db8579161616041ea8b0f03ea2c5c0d38b11023a2ed44ed8c2d13be2c4c38d9525143a351c17e878b1fb20e7415a837f0c8a06bc58483b5af364ea44b9437f83ea2c5c589811d034e2c4438d8bb513b630b46a387970f1635141db8a1d14ba29941da8b0703ba083215acd470f2e07240e6907e841b01ac7ec839d1e3600fc42296232c8a0ad4106850c813b01ac0d39525023a2c5c5888bb51626276c616871b143a03d42d384b71a8a08dc04e80bf160d02761bf8069976a27544a785810af2413c4ef887713a62f9c692871b0702091442d893500d21b543bb849e80d30e04122806901390f560fa8b17034e2c4408e8bb513a62f9c1db905f160e0f549348b0887ab546c1dbcb17034e4c920fad31b034f069c58d94a90ac22c240d38b1b00460f540fa8b0f023a2c5c16586cb1626287403587430a822c1c5e189d513b6258c662894b185a1df47868563161615e42fd8a731bd61dec1f88883110e19744a1893725860edc42287f1010e11e442d84052a410edebcd93530f6e2f1c1db45638cba16849a990f109225f5c8d44561962e069c58d9441162a287408e82cb15522c1c2a0c1f5161e15840448cb122b215022b0c1f50cba2c3a0d3c3d503ea2c5c1658b13161e158458a806b109248cc584880b10360fc408e8a1d19b2335c58585ef0af225341be857910162f0c180923713aa276c4ef833f0682252c4df8c2d10ee2fec71485630492235442e84fd097217442ec81a72051158e19191e70a42067c29e8ed48ac3212440d83f124662c2482f8b071fd21e4c57643d5a0621e2c0fa8b0f0cba21147ec8cb11e365e6c1ea92f689df1b7c372873d13c907d60fa82cb023a2c5c277804f15da012458988d1046e0904583810b0ab302fc2d344ef8cea013418641f5859604742ac84ef0fd62c5c1658b1313b626fc66d8c2d0ac2159c27384b7098a13047148b15162e2bb419186b915da01ac84d917d040a279428682790eb6021411b82410fe207d47f28b068ac32bb408e8b1723ce1e2c81886b914d513be08e86750e7a4524277853321fa46922acc11d096246922abc41f233a09a43f54553883e2c4a2a7cb0f023a16b47dc4541ac46044caa3453b8af2480c539452586666012290c5250fa90c46946831117b514769318aae8a3700bc5564005829a00121cac3a30729000e19a800280f33eac03c411b8d76046a1c6c4530719145e2dc86388a2b16e433945138b7218d200fc5b9003d00862dc80208a2316e428d450d8b72145a285c5b90a3905ae2dc816a805317ac01445098bca00a2281c5e7005113cea9d802889d7186c01444e38c4600a20aec15d0051058e0b1802889bf187401444dd8c4200a226bc6690051134632c8028899f195401444cd8ca600a2265c619005112fe30b8028896b185401444ab8c2600a2254c5130051129e3328028893b1454014448f8a1a00a2246c80f00463cfa243c80f00462052240c80f00463612232c02d0b19118638c97e288ab1a94378442989ee2fba212c4f71509108e3fc8582882b10e46d04003800631a211ec4490479102e3ef8e12802f00bc00b44058bf64f4a200cc632ce5019e01c806687cb200c35943e39ea640fa1f0d46702490f7e0119310860b37840784187860a3e42093c41d030d007600e812687bb00ac7ae43db874a2f2a1ecc80310790f563dc93b287a700b463243cd805e30321dfc02d179d0ef6038921a877700bc5624353a4c6552208dd1ff023509461a98250876f1b1426543b38d7e22b21d8c02d19b90eb61a68d9c8637023418d434f869e5aba189c3132ded0eae35f8ed8857f0ea415f43a7a14a04921cfc3af12cd0e763178d1887130b641c443918d6a05e21bdc6bd1fd50dde36198ae86e3553c0984355ab8204ba1a5d1db023d0caeb83811c85430a840ab4329ad1e0a2218fd4e702490c3686b811c861342440ab43059f6205e217bcf1701e10b965d3811e85972ea408e42c78fee008a162c4a521a50afe08582be85574e1c37d82aa858717a401442bf84b24f5c1cf87e528b6133ca0f8ccd0b550ab60858aaf178a498c12a944705560c3418a87e528b612443b042ab82160ea41ce429f8d761af408842998e3e1be2108c12f01f20564390821085231fac15085b30b5a2e9c25890fd036617bca58428d900a20ba145ce9b0512055c08e8131100a39841f990c71c1627ec501891510ee075c1e48e0d08de02c4165828383ca314a000c001081509fe000911084fb0004379427b8002327a135c001109909a600084be84cb0004335426380025952130c0010b1509760008978846300045e840978002025a116c001275d088e00093e884430004ade421d80020a2a108c0011cfd082e000948c840f0004212420180025d0a0fec0012f3907ee0008ea283ef)) (q (ReplayFast.packedGroup 6 0x1aec14f901709e60dbc28184a709ae0804a29436fa58638dc35d84f3069a0a7c062858b06de144c7b544e982b2209409881fb09d1162e1a68e372586162c8cf86eb09ae1314b8a459d9032160e40d851389ba4ea20e7c159027603e413f880100a2073c098844309d309047048130839f0394412808d01e200242c18345187213a2072c08d0276020c0e7859d01f203944fe8e0501fe049441285130bba157c14445dd824a03c42ee841d023a089c15245dd81e243c42cb945b18720372289c12501e2209409885dd05125a6c0ac82270a251776412855f02491676046919d01e1073e0418125011a03c408b81cf023a10742ce42238a3e088c85141cf827602340788083024a055c0e7882502824e8c144843307e624bc8ce80f88baf17bc289c141103103967da8f07087205da028c08d01e2014407285130b3a10741ad451787e2102441081248a27014428985d7023a0cc4098808d01e20024144815f092e145c71b45d78106144c04680f1024a03942af828904ba0ccc08e8229083a59dc9f68f788abf05049d1451380a20cbc04680f10a2604c412e8331023a157c1148083024a002c02c8417195e284cadc86632fba5de403897108abf0234289813106620474028806b01e2099c04d4517853e28ca289c051065e023407880e50a2604741998289008238dc229829f07363f6c0af451381ca0cbc04680f10a265ef450787e68a2701ac133c4b10b2a48f4547841d1a6a01c428b40e58136014604680f100a2047c0728267065e2f145db8aaf0216157c08e96231e360ccc1d082890616010455b8e37275212cc0d944978d6e38da072c051023e0cbc04680f102620974198811d01d21f9c23f859880a31f7c197808d01e204ec2c284f504ce0144098825d06620474072835b81060492028c157021655bc028943f023901460ac80f9065e04ec199828908a60e8409782370e420c8c3c6821100a2268c49589bd11c61f5413c868706b611da133c179011a03c427a827f01f21f7c19787db0276144c2dc863f105627f46ff8267058a271478a84b7098a346c24b81310662090408e839f02b1125eab7928d074200241008288858b13d407c86bb094a130416286df178a056438b8dd90261099e27a823704ce346c25b8f150d7612946f684968b7321a42d24267846e1c5c39e94bd221a099a289c08d01e21af4756422385464ea41f340e580d6105c02c9049003a4ff40988159025e088c07280db0a2614d491e42238646284c3f38de3040a1b6c07c8223313116d63b4892289d33794274459da1fa026a2c6c7e10fb6190c922882a8b17581c2794583874a026a2b8c60501aa005c2c84565882e3c0467797dd06ea0de41d183028ac3055c2a7c6430af23b5a208c41102ad15060aa8a690462217c10490e889af135c253801a84bf0d141d28bdb06224a340858ebb04bd14be833841088b3055c5d58a0701fe0afc0ac4455aade03fa208c5af01fd101612e930882d706f40b543d58b2e10141ea8594880b1424b05802887ab1d2471d96b70a050f1608e92a902610f0e3f295e7098239921dbc1cd0392360a061c94b122a386c0a59656811b1b2c077408b98ba2ac47b0893c80df022c04080c306220f0ca95806f01de2fdca6980ef076e0bda037c45927e20234048834500d61ee4b0e87e70d8a044480b83a106163c043ae850d00de14bc0b5882106de03121e1d4a31d1a022432e81208187022c0618080872f40bc3f840c3ac460e5c0618c2b0f85030eb1180c310890ede3b18b6f0b662b8a1cbd623068a457c3f386c50222169219ed02f00350c8678d87bb13a20e5a077c13b025e1d8c078408b81020d1404580631a723c6a045c0ef01150ad62fd8f5681df20e441d83971e35022e040834500c727448c28845266a018a040cb1701de2c44040808b014b2c6c0348731014a52a40fac3ab00c1022e034808b161e03bc58880810e62212435b923310363b0c67b408195da04740778b1101162c3c034806b14ce2754662919d0e5e2c2c0d78b1b29524c8c3d8870f01022c220d7c72f0d6e26b2082c65d26a23084ae1801a81df1b2c98d808b161e01a498287b1109256c2045c069020a047438b87eb13a62f9c39b808b0992500458380ef0e0a069e62a80f502120e149f08d5a820b01a433a84c9020a0c32045c06901161afc756409d962e04743f58a670b5a0cac5768fdb1615022e33a806926361adc397854e80d3047450e806b1626069c588871b162e2ed44ea89db129630b41ea8b0f00d21f6c04e87970c821ddc3bc948f1a8e079c0d785430972022c584409d813a01a41ea8b0f162e069c588811d176a277c43b89db185a26fc4ea894b076e203c589871b2a4a287403587770ef207d40e6885f111624740e481cd0fc21f6c5348d6930161f5420886850cfe0f120fac1f5162e069c5888069065e0f54587811d176a277c43b83b708ea11dc21583c307e22c247a188210b5a28ec585409d80d22c5c0d38b11023a2ed44ed8c2d13aa3494589871b143a0c8418e832315da1f2ca478d4703ce02744499029119e0cf452e847b08a9027603483d5161e07d408e83b703321fc42d6830d161655bc1bf8e9a80d301ac034880b16120f5458781f5162e069c588811d176a276c61683b716261c6c04e8d470f160dfc8d2409d80d6202c58484b707aa) (q (ReplayFast.packedGroup 6 0x11243d582471971144e03d930c89fb266405243ed8fca1b1427983ec89f70b045f044e9ac465e5c91d44cfac9a006c2688508877712a4beb83ba87171e741c544918d7e1ecc24844cb8eb2123c03944a7a4c651b2250c6a50f2a400a248c4a90eb10f5e039815d0a050eee13783758952133c284436f891e14221b3c595175e13245eb804f09ce14cc2aa857686b751346e543218e421c7c0ac429f895643f2052d19d01490a465988041168909ce8458b9a814b195c882873d17621aecb0f85a50c7e3f6c50784b10b2a17bc01180a5139620ac4fd8cc52bae084601181251716343c5cc40a59fb6195c882873d17621aecb0f85a5141e02ec3f280c70962165402883670dce46a41eb820504c20294bc89623222e3a6c1b28d2911fe27544f782908403216c2da408d897e1422028c051265603bc0418125011a0144100821104e509563508320842307940bc812f02761324260945b2d260a7ca3183a10b4a006c11b863f04aa08447008dca84e701440468083024a079407782730d6e4702139c08d0106014409281e50c6e0234077808300a204940f285a7053e38dc0bc8289086609ca190ceef07350806028808d010604940f2813b01de10ac1009869064209ce14481791d0204ec09787670ed203bc04680510cea055489e80f91f6a27f44ff8a031bfe26fc43b827318620c940ac83230faa14f42b6895302f6217a192c73d1aca169c14f8efd022109ce39087cf04e60562190c1e504020a242158179025e12dc26480f918363ed439087cf1406056443b8273864a11ba0f2cf1b279501f603e86ad0a9215146188d1b0e9e47a40f283f908660924139846e854f13cc281427783ce129a137c4b5099601ca0a2c7dd0afa15ec28484f10e9e47a40f28276811b04c40a2811d066209bc03581fb027605e4400808d023e01440aa8321024a12fc28b812f1d0249ac3b487671c1227f447f90b720860a9a190c11d066220040aa87730ee207dc16a879f17fe23fc85b8a2b01aa2b320a2c26f028a01441ad82eb897e0162137c145011a047c09880510cea04ec0aa857901060494077812f2466546c0bc81fb24d627f44b280f7023a01641a384170bde28dc315868b04564a6418380c72f72164415b84990dca1aec1b640f7a4d6280c43b8579100e27ec88089fd1c0a23fc3b3876906622a7c6cd894f1b72410c1ee85b510be0d9442d88c1076209bc07d80f711f90b462d4849122fd089e31f8502828b09741448c63011a047c0988051027605542168145023a0fcc0778083025e04943b48767044e05e4740926b1c1227f447f90b720ee0a9e5158acc844f1b2c144811d07e604c4216811f02aa01ac2bc81af01f21ab4bf4977d0a4a47cc47d80d5048a2ecc6e7414581de04c4144842d04ba318c046811f00a219d409d8083025e04943b487672a5605e493589fd13f6280c70290b7122a21dc0a28f8101f209ec25f84cd104242f4281414582620a24216825d02aa056419193a126f627b40bd847518f6220c460885b01ee421a072c4cd0b4902360778051010646cc09240518276023407880e502f2051407c86ad010604bc092878d00a212c41538131058a1aec0d98226858b12c409780f924fa1b9404b8159040a61fa113c15701fe43f4317822702b23704882842b085a0a2420e914b22a90a9e7ed81668487516c13e96ca82cf12c4035826722b22a3c0a4815f1556405a0a4cbc509822f92057c5af02ad017e08585b91aba059c3e18f1b108901460728179011a0144035813b100e051407c86ad025e1da43b38157023e17c42bc878d01060494078815504f6231c47788c91336258449989a70136017c2c880c7015e18fc32286410b7207740a485b501aa047491e8349095e3de20a4c5790f1a1ab440388b11276223c0a485d909fa0f7425d811d1c520e7c39081588293201c2e69223112102be063806b0be215e440381550ba235340a180ab02e602bc0ee85b9058a0a9c4e280c52bce0a2202fc13b01f204bc2bc86ad100e23bc49988c711f617c43c680f102aa12642c782d10ba2353427e84fb094224d449c893b00be12ec0a381490e02223c12183ba85a318fc2dc86bd247a1b9408e820506c90aa61ba837904520592153c06b0be215e4403863f2c4635342e88e1b05d605346a940638642018a021c6b70e6235948f28259177a1b7c3dd848b187e3c6ca2d80430741051604680f1233a09fa072c08d01e203940a2827f89ea026a110c2592e690516072805106de05141ad8825039f05042ce4145811a014407281cf06de09fc07c811f027613a4144813104da1ab4400882502ae0554110922f101e27f44fd8a03216e232448a8a2310ee175c0a283f102a7050440d41458886200456183c902a60a9c16882a90ece218471e81450c8e15a469944e985120234078805101ca073c1b7826d027603e4356827f104a047c400815702aa0df4917843313fa27ec50190b71192245443b857d0442203c19283c90796054c15382d105521d9c42e88611c7a051446a84730c8e09243e794bc864b0fc41f997f10239054e2be83c907960a9c16882a914aa218447889a9116a0c943c4847300ba07240a94221824a180c11044a7982a346a1b7c13b01f2158408f41cf84fe03e4072811f02762004028808d01e2055c0e7828909d2153c1a68e372586) (ReplayFast.packedGroup 6 0x154a061cb6b1672030c7ce4067900618fc3218bd72ede2dac59c8b0f00ce2db438d86a50fd6275448a894f0b96557a04ec0a912ee064c31f84df0b2e02a40b689fd11fe344400380570fd6031c26f8595094602a40de85b3013a39ac59d8ad720d61c6c06e8af106ee2cf20b6c4d70c7e137c2ca84a30b2e0f544178f9708564fdc149816d22be167ca278242837b5dbc5b58b39161e019c1f98f9d12321c9413a419389be165c05480070a0653c4968914a82db305ca2d80d9893a14ca061c9fd1a222ed45b840a980ae157a036c643051210cc08e83f310063e5c098806d217227f44fd8a03218e3814061887701520364811816c826f04dc3f340ef9c6e1b0c077412784122a72048c0910a2903be71b83d10d82113c2288111280a16aa075c48f2755039e8a58d7b22a901b61e28131285a23ea02bc62719ae46cc073806d0216189c2ca8bc50916516ca3189b9003640ec06e825b2d1a113c55782ab018e001c02b8c6303520754077406da36640ec07394632666001c07586270b2a031c093932b0526128c00d828f0c7e064c06380ef1006075463a811100da098c07081bc851f134c2d0426389920ddc36196491b85075662a85a501c218fc0dec7eb191a49420c9c179025e0474144833307e610cc1b188fb1a52322c4948ce9106503be58e8b83021a0752073c62719ae03bc0c980578c4e165c2ca84a301ba039c1ce807300ae1b1c15c875f0eb64d0c28684cd17ae140cb1c94f0832703bc31385970b2a128c06e80e7018e0e740de819307a906f603995e727520adc03b83e7099a02e428c8508824f189c02b40ef800e189c077813103f605e407f812f023a40ec0758803024e0a241f98c411f2e41f431f8bd701f103be0038627207643f407580c7024e3a6c86481bd13fa03bc58e8b8303ab2d1c1c8979481df200c07741bd9c0a34443f5832b06e203848b28d9a81df3a6c08780ef0c7e2f5c07090e70fd624644e983f317ce2c7c59e890f1681064e00390fd073a505498d880327563a6c8649531032627f447f905083274e7c0b5d44d2055049e41081930832418401f40ef92ee3e5a075c627207613348a5850280cf2ddc2198b38808f2e6c2198b4080730a3c5cd4019ab0e2d02003c295000e0064074803900d6208451d862f0b32128c7ec95a30a1a591201cd3c71042189c0a040199042001c0b58821083a28ec075800710423b1c07186c500ce1f9a005c34701321fc49964007800e002c00c80e900724ae44108a3b043e166425187e7008e1b2200cc00700160d640378019000e002c4108a3b01d7019c1314019800e002c4108a3b0c5e164c075801901de4f1a075c81d068a48243f3804f2a8a0db200cc06b2a8a3f243f380e3068e14cc288855b0aba4cba003c127101e03ac08b80e91f3200e479a83f7257221bc18182051042137c51d821f0b32126425181bd138a315492481d5064e2e0c003978717d20062193d2491caa32d46a894fa837b10ac78090c881d703ac79a886f064e137c51d8599094647fc1bc8263043e04442d385a5018a13140de8514864f165c075cf3510de03ac1ce807306ce48244108593009e0c9c1b6c0ed22910d9e79a882109be164c437812704c20c9c07089cb02e20752193c4c906ce551439b852480ef0adc9458077003d0b7e3ed87e10bb1098e1bc821f04c507565b78b7703aa0af62d18b2484c70de411282628563190c20042979672403c9174127824e0a561ce8f78824f049c7cc8051104205ae76384df0c6200c61a28f8721964fdc08884c5006203140b585a4849f27e4039412780a2049c31388211ef23e344fc4127825e01449e3812701e204c40aa8157028201ac12780e9250a28ec31788171ede0564134832300724ae460b8599040a0b7c07c84a30d4a30dc120878b0f321e5c13c875d19b61434496855b27e610ac68f424f80a24f1c1278a3b102e019c3f382950a2e08940b242959f0e432c1bc424f80a23e3412b42399a6e1692023c04718a908667ec974d2f36588ca3097b0808f55140234127883a0144410870913f23de2005c41d2a56049c11c800b2dde20842598eb882e3200c321904c81b302b406c41098c8a29a2081c9df10ee383444f40ef821219747ec839d0aee086407681712922093c2aa8103102e03ba081c081018e03843388fd9057a01443f5836d13aa2cec5788b3d02062c7a127c0e31ef23dfa10cc39d049e0ac47bc822500ce52442608f85052a0dca084c39d10923f642bb8bd70b4a1684260961f0212093c10c8e1f1ef259dc9b595111ecd042602885a50b421304b0f839d02120d6473b8f79043e01bc0db41098b4a1684260961f00da031c035808118ea0db408495a3003e0ee4a98424f80da158415885a518ea587c02695a3025a08641278327052d15862608aab009a3e121b6c33304d25e52158c8372c460c9cb56856105621552077c39d0a9e3f6403590fd0b2a165c41096ef0946031c1f893a9010214341b680ef2a620ccc48c80e104d22f5ca3087bd2d5903be1ce854f0b2e1654251806b1fb214341b690fd01dd0db6a40854506d91586b11883b106e5b7cb5685559cfa36ea2a7c07314763d6c2cb45458ce2588c7ec96452f2e587401f440582621014144453389463d2a254c4a90a111496a8e85a08a2f1f9436386c50c79112624e8692848f)))) (q (q (ReplayFast.packedGroup 6 0x39e052919d16822e1c57f833307e61c8c064d1271231030e0e9840a8067001c01f80090066467435c84b1012e426c10280810fd627546948cbf065e449c1b24033801200fc9d18007018628ec318862f102e02048828fd904325e6c197803301cd030e87e80088177274c64589d5122a2cf4b0688052abe3e740a18226810f0cd4500403f807e001c02b800904c2050460893a3014a272c04381292cfa59ec59e871f2dba273c40c408798c62c3c1658b13253e2c5458484330b66306c8258ad2807f4674004c03f0012021c054d15f041a5e5c1cb409f90160534c0c40878152014201fc0a9013e03e400380090102021c02b815701e201ac2c2813101c204bc02883570176266c01f40bb851210b435283f30666202c0aa8d29122a253c3bc836103ae082405d409f81520024097940100ae02a40ab8007001202040438289013e24a41f98131085a48647b680ff083e056204fc6e9000e002404080a9010e0a240788d29140e030c04f80510f621afc09b8aba818724540038009010202a4043828907e601ac4058333026210b41e482a3123e014205dc14b029e10b41f9857f0b96171455881d90ad645b48c98fa28153021c0038009010201ac02b8585101e02a405d8b6b16762de4405833307e6030c3a180e116fa1fac48c89d513b6274c4ef8d29209e26fc6168be710ee363c811814902320b643518d8f018e0fcc51a87e728b600440648adf02163f0a008c1e314c2004442e8323136235a4290878682332dac1f9880b146a4e2c2c0811905b204aa08cc1df02321bf2095c85d10b604ac9934149967634a46c78333146a307459380c103a602b420540c3817602a45bc805716f6030c0708b7d0fd6276c6168e29023312dc5e282f6818700242c28057000e01ac0408087017602a472a8b3b16f22dac51a8c1d032603061f98333101634a448a904f129e363c1b1955f079216040a581e10b662194450978c817702ec1be80a9000e015c0438009010201ac08c874301c21fac4ea8d251a52245467a8149037a202c19983f3018248fc35586a5170e56fc061814f0192557c570842b0752512462741bd800e015c0048087015202ec08c80e10fd6276c6168b3d22be00fc10684c10f723f020a4c7eb13be21dc4ed8c2d13aa2454694976f23b22ce45b68b71247e0fcc5038d8f0d4a413cc05938b0412160454e885d11d22354b2d8249029a35a4a4741198102318c72a8bf7029227546948c712a62030604083f311320ccc03585851a52253c91f8d8f06c616042bf8209153a219445081d5029223cc06383f313ba277c43c887720463734238842f112615a432091190d1102ee04380071d3602a402b8009010201ac2c281190e860d5c07087eb13aa276c4e989df1a4a34a448a8c2d17ce21dc67a923f037a02ec0ff87d90b0215fc06081ec81771f5c35286a9167a2ca4a5296a107e6045c70680ba83ff01ac4a7880b03db2cf401fc06b073a3f640f6850d007e1514b2285a52626006a0f6cfd900d60e7428686c70fce07fc5fe8761096e3a620ded1d916722c945b695a716e2494c1f98d8f086a1a941e4938b048a36f454e88e88233021c0038e9b0152015c004808100d6161472a8119037a05244ea8d2918e234a491f806b0afe16042c289df10ee54bc1f98d8f140e0d8c1048a9d10ca23cc45081d51b2243346e641d5839a414a0dece5518c6253c0c9c9d5029303843f5411998c628c459c8b6f164a2db4ad383f30e36246401b87eb041227544e989df122a253c6dc8be710ee557c2c0885b28ea36440a5889b02325e32054c009280202a2061c6a91016219c47680c281830fcc6c7891904122a7442d88e91136596c2d988a4815302a4003808700120d5c35f87e704a6030462a40c38842596a054c00700ae021c004940101522cec59382f718aa155c07a8c8481533a6c374808100d602a43ee85810afe030c2d981490e4a4174107876315c6107c57e41498b0a2b940a4855681872dc40618bb48153020474d8c6302da16cc0548725176a27544a786a30d4e2cfcb1683f303d902a60548ae513a6155a0b6cb6f16e24c845da414993aa34a463889df10ee2d0459680191ec638347b681d8818727546948c7113a62f9c59c8b6f24a62dc450383f3060228ac12540bbaabe053c0ec40a9968246b45c74087810e002204ecee9185e10d2043c39d1fb24ea4bcd809d27460dfc4ba88370fe216842608086813b0e749d48fd900d6153c28883c3043101b6444865080cf101c60140098012015c13040098152015c003858500120474078828902ae201421980670c8620bc4fe8a0311fe21dc503916f02b203fcab7806c80cf001c004811d01520a24219880509be165c06380670c7e20bc4fe88ff1cd5019e26f85950946165c1ea839d0a06050c05d87bf2e4e4222004c00700ae02a404e80670012200c2c280c3029227f44fd8a0311fe344448a887718e21fac2d9816d066610cc1f98d8f2abe5dc41b183c903c2053c17688a51136239442d8db91b7905b659d8ad720d61c6c578841f1679052600380570152027403380c3100620bc4158f971f3a56ac3c580dd05622cf438d915f0fd6275469285b315ae55bc0a48eab2a963bca06ecc5517ae1324833941d0226370c6c685150222013ca0d400996222c24754800913fa34443f5830d0e36) (ReplayFast.packedGroup 6 0x224c46b89db185a26fc0a7882d087259ac59086a51a8615e402b414fa26a20a43f589d31916200c70e8d110b621f2c05b405b802e039c40182190fd6274c64586bf2866016c1a681df0f164b3c0a741df8992453c0ec405b802e50cc073880304321fac4e98be71916016cac68b11164e18fc21c869e80b7005c0ea94330992015410c80070fd6274c64580e7100638741ec89d500b61e2c415882d087245345908a2103bd016e35f8bed0e2901565be8b9b002e08643f5805513a604ac0238c8b19f2016a10cc71701c201de26486bf2ee9016e5a0812b000e2d4c3a186750fd627544e989df19162f9c43b8f9d0c7e2f5c5c386a500b601dc1ec8a3f012e11c42d2849d1ec6057e7c6811080ef1a943f589d3191620b43d589df10ee27546928b531482203c6b78a690af2256c62d8859129e2c5c197834110ba126c36a82d7040a1e1428f8f79157e0d5202dcb4114822cb452783390896086202ac017000e039c401805b0fd601544e985390c96322c826882f0ade1e2c215966d170e419c03b8033069a04660af825480b703840ea826880ab01540038b53002e039c2bc880316fa1fac82689d513b6274c31f864d1a4a30b4645882d08564e04b36843b0066224c58b88d718c22f5c5c386a51a8e294c4a791fb1d42075a02acb7d000e2d4c52080170f1602343f5805b13aa276c4e98d2519b6322c08c8055170e0d541568aff1bce0e9458b8221841e268202ac0170f1602345be87430dd250cc03b8055162e2bfc10790be811b1c5c79180e080b72cb4b368b7d000e2d4c00b86750fd6276c4e989df185a322c5f38877023202345c387ab00fe223c47b88bf044216c406b81d100b65b1a110c791210a090407a87db1a8a425425b922c811b005c3a186e9011a50cc02a880319662c5a10ccaa1129d083640584bf12bd07fe18e82ef080e04da0b4c6bf0e6e09640b48d7080af253c83f81d700ba015a09bc521026d07be3ce879b20fd07b610789d513b6474c66d824d303d077e694877912c61c94374808d0af24304534886d1126250425e81df0fbe25fc821956d019e217c36785f90b21077e2bc89631a4a253c043849b09121b542de835e83af079c1244067976a2754694888f02fe40a40338a2a80732bccb6b981e802f001c00b80510072505203bc4c903bd00e6631803900ee2df45a695ab16762c4409485b11a462b7c20f8b7880ef075c03b81ed03de4e6c59f41ef8ec601da0f6c78b13961e3c264967b03bf41940ecd26317ad01de5a08077273500e601c8b4d284e2cec91789fd1a2216c456f87eb0e2e07bc07040398072075e070816b84d21c9420f83548073318c01c81d70ec62cfcabf87eb13a6322c0b58f9c83af2e3c5a08077245e168c4fe8b2d1a2216c48358ae5069e2bfa03bce8713962d04a268f9c80732d4cbcf95cd13fa34445da4017a82a19d40038077002e395407089cb00a252b498d87eb13b6274c6168c8b17ce00e40eb8b7b170a276448784b7165616c45e28ae283af1fac4ea8d2519ea274c64589db185a26fc40087630b465b7473a81d91c3a2de421e826d0df20dac3278893205215e44e3800f010d00e602880e10fd6274c64589db185a27544e58e55171e2df45c381d7007220042d18e751be2535c136836b087a40a2024c3352051005e33a84c903aa09a402894ad26361fac4ea89db13a6349469489bf19b6322c0eb81d916f62bf43bc87770646083cc0f8281046e012400b878b23ce159c27384990daa4a0c35586a907b9005e5bd87132b2e1c5436a870506a2005a0ecc8010f1e1d8c3b3926b1c3a560c21e87d5141a3b520ebcd291a4a09a45c78b7d15fe20043b786a7041e37c4ab686d5079a035400b41d589922f5c1bb87370cbe498cbbb85a720ca579cb3c8111061e319c1f74077868e105c0ec81d501c2272c028805905d648cc03b868b1006075cb2884390b46348c5c241d9882e0d1c0978b8f00b20bac91981d50d1601dc07089cb0b462cb40ebce370b42124c3644033868e00ca0eac05924661a2c5eb41bd868e105c02c8cd303e5064e25f8097091e5bba046c4cd0119059e04b849d24c9053e3da87b304aa006c652815f0226362a0a4d22f105a200c0548c1e826f08cc3ea408d897e1afc075932d011903ae3da87b30036058c07582c28257201460f408d897e0234247849d275201cc153815d2f0102a635c83bb097e02a4267848f275104661ec80e7897e03ac04b405580aa1eb2054c4bf1041029635b873123ca011418a8220812f13340464077904228dc316807680af15b48f3403f94ce0c8c86096dd13b6274c32689bf191614848f38e1d1da900ce5ed856480130e64085815e800f00fc01980570012001c08e80510d7212c4277875b0fe2426c0ab82050f16066404b80a90261025e097927d02b20c8c8ce84b1012e03e40aa8331058a090413c88dd11b631cc6948be7137a477c169843520da1f5201fc00900ae00fc0a08c10807f0144019c007007e02044128057001200cc258919d014a1ae484d927d09de025c102875b0fd61e2c3f889d513b6277c0cc8d29137e336c43b8c711b1e2cf459c8b4115e20c8c8f382790ad208fc120861f20010296004803f233a00cc003808100ae02940739105018e059c74d811907e60d8c48c8d290e3e24a486d4119967a2cfc57894d9163d)) (q (ReplayFast.packedGroup 6 0x27940f940559786274c6458d231c3a5b8c8a68893010e48da027c9cb16a22c8417285a2802f01540788007023e04bc0bc8155002e086433a80b306fa039407c87950d4a039c0958289245e27f44fd89ff1bfe26fc4ec8d43096e08dc3bc814f0af2316c464811d251a016c136832301da013c77287d480b70d042bc8795245e27f46ff8d4313b2280c43b89ff137e27ec4a5888518de016a073c0f101ca03e4352811f025e055410c80e7100615e4113811d026e232425088c713fa192c32688fb1c3a410c83f413790061a943ca8675066a04dc54a851b041e327209bc337066a15e4401837d02aa19d40ac82ad01fe034c09b8d43133630b44b189ff07b22fe470e907f046217f411f4137866e0cd42bc8795017627f44fd89ff140622144b28dff129626fc43b877913b231bc036859103fe40a432684608177200c1ec8bf91c3a40a2059c05501e2001c08f812f02f2005c0fd8131017604ac144825d016603e4352907d13fa38146ff88c9256627642bc80f5096e13342d440b384ba0a240bc812b026204dc4168e0913fa08dc70280b303bd04de264825d02f204ac098878b004e08dc77d8e0a8177015409881fb01e2001c08f812f02f2055400b821901ce200c2bc80bb105a27f44fd8a03110a37fc4a58877026e03e435291dd048e27646a18f0d1192288c6378779066201b40a5864d0ba23534241814709c9052e352888f076a232c24d8212826f01540fd8179002e039c4018219025e03c409880bb105a280c43b89fd1c0a23fc003811f0af2055433a81d52866056408e820f17a60cc48218a9f1c1e192c3268750817705e43c5879501f20754a19802702b2047411b8323041e58ec54f405b80da016c326814d1a9901b6401864b0a86174202dc341067e40a41da831d090604dc0a582de80af2fb40134055802e086400387eb13b630b402b805b16b22e0c05d80e5171a01541328d47096e01b40a7c4cd0b4101b611b89d50d4a2d1c4058579129e043494696e680ab016c00b80bb01ca2e3402b8b471706001c5ac805504321e2c0af880b0af21e643528b47149a1fac4e989d50cea053c42c894f163a0d040368199033a2bac5ed831108c5067621887eb13be21dc0e38d0282bf12fc266809728c612a42d2849d2c3a0442072c19d01ca057a05dc05700b62d1c5c1800716b2005c10c87eb13a62f9c4ed8c2d13aa2ccc19c92b31d6203d411b80bb03be2e343528d47096e16a498e84cc83bf347401380e58f6a498a05dc0170432001c3f589d317ce015c02d8b4716663ac411b92b321922e0c5ac89df10ee01543c58027171a1a9410680f5168e0ce44ea894f0af20392013c4c9004d016e02b8017000e015402d8219000e1fac4e98c8b0256276c61680bb245e20acae6863f02be481425b85a9021654120afc19d11ea347205dc219000e1fac4e98c8b0256387468886750f161e540ce91352c1a02ec2d880b715c20c8c1568afa81772cf44e98c8b1f3a18fc25f80970176169424e815f21cd067635f81de80b704ac10c87eb13a6322c8648f97021e18fc0958d2304321fac4e98c8b17ce27545eb8b3d226a2ca419c844b00b316c41674057802e086400387eb13b630b402a805716b22e0c02d8b8d00b206746a3824b896e2f14b7342338ae613b20cecb8d17062d6452680e704321fac4ed8cdb13aa34a41138b1d029e1f6c821819d160a312c3bb80d31955067615696e6829f1e643528579149a1fac4ef887713aa19d44a78df1066e01b42d88aeb055a2c141918c4b06ba067a02cc0571706016c5c686a5002e039c0038b59149a08643f589d317ce276c61689d51a5201545998ee900b2351c6ec8779096e2c140ce87db029e2c74821823320fe10dc0f742338fd6276c6168d47096e3c344e98be7137e2754694853d09721f543bb83dd06c6119c0f7ce2b0705053e0038b59068e053a0cecb0513aa1a942bc894f065e0cc42d88b1d15d6105c668936c80b3015c5c180170432001c3f589db185a015402d8b8d16663ba45ac8a4d01ce277c43b89d317ce2754694878b0f2e06743ed805920fe10dc2208d0280b31f6c0038b5920862c747d58059082e0b1c51b868b0b4a0aec2dc8aa330a106763f589db185a3ba43528579149a277c43b89d50cea253c511832f06620cec58e806d086e053c58283230f22067423a414f882e33441b983af2dcd01b63cb857913aa252c4b18d6900da41fc42e85fd093617540b9859080b7015c5c1800716b2005c10c87eb13b6336c02a84c90d7e50cc0ea8b1d160a083cc0f82370e2a0eccaec96e680af005c0738219000e1fac4e98c8b13b630b402a87430cea200c86083d91c3a224c630805b029e0d3402b8b4d16f25a9c691895d085608dc1d0810b2015015e1be87eb13aa349467a89d31916200c70e90c107b2223c4a8889311ae276c61689bf0cea07bc415882d085600cc125857904661a9402b8d4284971fac4ea8d2519ea224c63088d713b630b46f48b4f16160a644ec806723f638840eb41ef8fd627546928cf52182274c64588031c3a0f6453489451296258c3ca91350af208cc0f7805d0bfa17542e881730a0208fe24d8590846718fc5579430844f00cc228844f2a11053e3f589d317ce322c0a78b27121e2de20a7c0070fd6274c6458803212a27546928cf51c3a43041ec888f12a2) (q (ReplayFast.packedGroup 6 0x29600396fe80ab00040e7403f8f4e30ea01dc75f0a1a0b9ca85401782c613442814001802e000401d80510d72242c01f8e37035100fe35c890b02ce1cf40a68054807700040978179002e07ec098803b01f21e5401f811d06623f440ac873d00a21ae40a48c45033a27f410283f11e9900fe000812f02f200ec07c879503f6005c01f86b9029206f44fe828912ae38140fe873d02b100fe0008050807700fc00b4001802e001c000803b014a051405c86b902ce242cad797990af2037c5268b8d160a2d1c0868b1d17861c7c19183f3101624649c589d513b6035406786b10d5e34a448a89bf084a217404f8d690a41037e33a812b01be1c7c3ca93fb1a4643044ed89d3137e322ca74812915e210ec1f2832323ce254409b40df967a04a458940b9802e00ec0a280a50002001c07b95af2f3202e45ca8b8d160a2d1c139810d163a2f0c9da871f06460fcc48c89d513b615ec2be80d51a5226fc29084248173318c4e5967b01721c7c9fd904d01be276a0a2c72f2eee42ca07bc0a50076000400b8007068a378c054813d2dd2272c07b80b8827b0ff41ed84af247903de38f8c6327f6348c82689db2afe037e31f8c2d182a38a205ccc632c1a2bec8158c8d14cd02a65cd8b41170e272c9178c8d27f5029601d8001002e001c39e815f001e1ae40b38055988a0c940ce938509821314761850c801f318c0528055001e2d645ca8b8d021a48dc2d8857915d601662668aae801f016402a871f1396318c33a8d2317864134abf81ad13b6274c31f86ad185a322c557829906d6003c60940599396318cb068b3d162648bc02d83f3066627f408583a9009a21c409e405597362d4c02380a9162d00ee0008017219200ec02a80591d3602e4bcc80df16662e348428b0481bf04ac94f8d23227d02e602c8001002e00ec02a86b9000e1cf46b2819d188a4d1436f83f11d86205c4c48205094a4fe40c780b303865704135943917861c7c4e98037191641f458e40b3809a3caa02cc017000200ec02a90c9000e255c0c987170e7a1fac4ea89d319162f9cbc38ec10256043c9288d23226a193459480591679015635c913d0e5e13247fd87b3188a5ddc0a784af0a1a4e1201dc0012192005c365800718c600fc01d826d00aa3a6c0598a4d16b22e6c5998b95171a2d1c58e86ad246e2f0c2bc86d681673a6c63189cb105a27f44fd88ff1a2224543f582e5059602a46918b29167a38246c783f3059902a64e58c63105a27ec5c78b41170e1ab413a857918b500ee86480df18c6272c41689fd1c0a344476093fb0075015600b803f0002318c8648007073e015402d8b5917362ccc5ca8b8d168e15e419c923680b7272c41689fd1a221fac17285b106aa348c570405584520e7c39e8007097e13342818e772fba3c2c154403f8e5e132435b97748003005c00086b900b606f40599639007e38dc0ba403f829a02a401f8821146e18b4138403f8d724ea420d84af010a007cb02403b95f659ac6478a66801359b45968aff294e2e1a000c0b9002e00ec02a834d1bc6001c07b800116b22e6c5ca8b8d17861c7c4ed8c2d049638a2000c34d0cea272c4018001007e2f0c38f8d2313b64134860842b035a30b40a2823700120e820a2c95d128210ec436400193960d345c78aff170e1c8c9fd89db13a630b46458c311cea12dc2158bc5000103de05c8017007601541a68de30cea001c07b8b591d4e5b9a07bc41706b20df41e080071396200c07b803f0e3e348c826842b0c7e2f6c67797dd0692242cbe485a4807f200c5c28afb0e5600fa07bc80313962e3c5a98aff170e15e439193fb209a27544ed863f0c9619344e38c2d04ee5224618807f10da0d0c4a08e028173005c01d8055069a378c0038097001f5ba4136837d13960d54401943917861c7c69189db218210f421d8c2d10da25044ae9029001e07a425d86f6812f0d349c3844f0a390156266804fa48e38da01dc0b90076075401d80b90cea05144e581c717861c7c4ed89d3137e30b46458be72f06243c5958aef1846522493591e70646152421e85211da900ee01d80b9000e013c5ac8b9b16662e545c68273163a1ab45e1871f066202844ea84b7192a053a027c1450172272c136803b002e19d4003804f012e2f0c38f89db13a630b46458be72f06243c5108b2b184620045fd926b0a92387421e864f205215e40078054812f1cf433a8b85165228e4589966b100220b44fe8e051b3616c407a8ae1009a15d407b8096833b2084aff86e0812f13341688096828b02e44e5803b0782001c5208b8f16a659b45968b87162e2004356882d066227f44fd8a031c1223fc46489a510ee074c2bc84bf099a051205cc0170e5e3fecbbb84af2bce4ea40ce403b802e105c1758347033a00ec05c81d5ad022e6a05cc803139602e40e38bc30e3e348c4ea89db21825b8c9c7843d0876269461686ad1c520a8c449874f09065d5a0e3cb8516522bec39585a28173272c5c78b2d15fe2e1c39185a280770d1c20b80070e7a0e7c11482a92fba33bcc28919f017233ec16e8fe300360a6c0df803b0b51067639784c90d6e075475a8e4a82bf1cf4a09414d8d721cf4771870a828f1cf4b5141378a4215b2073c28912ae0e7c39781fd02b102ce35c932d0eb628dc27795391041016e00b86b9037a1cbc7fd8c45095e12949d4870b2bce) (ReplayFast.packedGroup 6 0x16b40b68b6a8067001ca564029874608a43e0928d2ac90096a958000802734945a58b0f16d62bdc1108b6c800b001418884d6800b4a3408582372f1616aa000c001000e09840a08087004a055c08f80050d72004c40d8819023a17bc01483c10b3a4ea42bc86430b5e310c29a815101fe27ac042956f026100a604380010282001400980250f2606a2002c025000a03e40198007023e04bc000815702aa021c3a1826101e200a401c88030be215e441584a113fa27ec2c680b512ca37fc230894b1a8627642c885d10eee1de40f3806d02e6120c528403980520094003811f0002055c04387430282098409b811d00aa0a240d48433175611541454029800a009407880f90066001c08f812f0002055c043814104c218fc32186470c9204dc08e8029051200e49d4800102a500e626e836e80531a944028433245e0ccc1f989fd13f6232447f8dff122a15ec2be87791a860f243bb82f50a810016000800704fe021c35f8007004a047c000814104c2001440180b90f6a03acb9e400580720094002811d01e2001c08f812f0002055c0aa8261005215e42d780ff083e05645e99067026100a601c802913fa23fc012800501e2001c08f8001010e1d0c0a0859d015d03ae26b92d1082102be08e8261051210cc22c828a8073009404386bf000e047c000814104c218fc20892d12e7a02e4000802502ae098432180af0052280c43b89fb122a27f447f8005023a03c4003811f010e1d0c0a0859d1c1a0a2401c833307e6557c1e281d306c20f2406790dc8053009404386bf006600040a0826101d620cc6bf842b03f60a241a6882b100602e43da87b30036058c1f483ef27521d5426e802881d7021c35f8033004a00040ab814104c218fc32180af105a201405c82890b0603aa057c001004a055c1308643028210cc2ce8288807304741448bab01fe0afc0d44005806600940788007023e04bc000815702aa021c0a0826110320b1c09b85ef0af2190c01c89fb129635342e880af01fe50cc20f828902b2097c098825d080a1de411e800480730004012815704c2050404381370c8635fca19828880670094003811f025e00040ab814104c21e2c3ca80f9006600e40a489fb129603cc29781fa81e700041308141010e009407c86bf0172001c08f8157025217c42bc85af0ba203fc27884c9004e363483380f28253009408e80870e8600040a08261025216741454149800209840a08087004a1e2c097879501f21afc05c8039029102e6401880501720a220a4c025025e0004130879501f2001c08f81571a2614bc0984129800e009408f800102ae05042ce82891756419c07f4039823a04bc3cd81570c86209c414859d05120fcc17c8ce88067021c012812f000209843ca80f90d7e1e2c003811f02ae050440c82c7026e17bc2bc8643006639ec4fd4033826e566c6578288804b00040a08087004a04343c593450e2e001c3f589d319161ae401c8261006605c4917859d0651043640c881b032e1ae43ad875905c2310c0394033a3aa228c917882d167210e471b8b24804b00e40708087000205041308007006604a40a4814d0b5a1fac4e98c8b13b630b45a68b4f2b9a0094a4789d9164208dc25b834d1df620cc215810d07410536b8f81288293001c0008261007200cc09485ad226904a607087eb13aa349467a89d31916276c6168b4b16e247545b688a316d62c3c70e8df10d4a523c691836b105610f421c864f20fe02ec06a8c4a806700e40708001028209840038137006616b489a8170806700040a08087058e00e413080071146037c4e98c8b245e20b459c842b087200cc5924039810e00040a080390e5e4d1205cd32d029100e605c8007025200e44fe8d110b5a2ed45a64039817216b401c402f805e00ac01692831439052626584e30836208a09bc81909ba4d1a01cc1290172021c000814104c2001c5a6834b007257340128b2102e204ae8fa849109ae0cf2012ca29087200943f5882d1a9e19244ed89df058e26fc43b8b0b0eee38341c78ac109c100e6003834b169a04a404386bf02562c8401c906b050e2bca01cc78b13b6336c35f8287004e08dc65d803882571e2c3f589db13a6336c5f380870d7e000413080070992009c7d68d8d046e2cd4a198038825302e4003971e8173021c000814104c202e4009881b268a20645878731054a2ce4bfd93a88173000413091d5000e2d2c09489d3191602e4416882b087218fc59285b12d2104a65b88bb516d502e63c5800116e22dac04380b90e4a1afc0138d41046e2bdc191906b13b6336c13c820f19762c3a05cc00116e209843c58b6b0e4a021c59284390fd6274c5f380b901ef08dc01340b98002494ca199272810f014400380010172021c06f850f010e1faa06fc2a10fd5021e4e98c8b13b630b400082610172272c0a08007245e021c06f80f70b3a318c928810f167e2cf431f871f1c5212dc2d5810d8216026a07bc8031411037e5c78b87168262d42ce40878002098405c89cb13a6322c91789db185a27544d28d290282001c5188b6f16962dc48ea8b6d054258c414b85a30ed239d46e58e1d1c521ab46578b25085610f42a48a91161e0d3444988e7044647a4544874f2086120c04340b981720004130800701be16c42d68b6f201e2b7420f906706120af206fcb4b0b6613d456c40b98002))))) (q (q (q (ReplayFast.packedGroup 6 0x142012c00300160004035884910360094761803b004a021a02ec00b00060004040806b000e017474d808b1f660ca421683f300ca014c04c85ad05ca02140a3803681330fcc405842d16e22d2c15080df16da15e448c803713aa274c4ef938b019e34a45f388770185019604d80650d6e1324397913d0e221eec82383132d31022e02e800300160004035884910363b0c01d805d010f021c00088492796522c142911c810f000c0d7800080bb002c00180010102001c012809b00ba0194036c6b909f6588c8ae40659f660cc404d806b1ce6018c2d68b4f05ca0cb4a6e805501421cf402684b71d0a14c2031c80716e22d2c5b68579246d01760038025013613d4001403b8d72043466b98830f6e0b8401d40438006002c00087b10086297a029c0030002004e3d8913c8007000400580070072000c009403394e224a433e8d908027055c08f809b01e20204097803301c2004c46e80532ade042c0ac820f064609e411b855880a7260c49480f90d4a01ac2f88579010204c41988053039a0354203904308ee23ec48188c7030a173c50840538ef20cc404e89bb1336260c484806b0be205540298a7920fe19043cb86891a8e1f5423584b703dd014e4c189290be21914513401381f2055c08f809b02aa020469280132ade08840ac401381f202043bc8d2912c61a9408f806b0be215e40aa8131001a0cc404e894f0276004c821880b02b20a240268053130a262c7028dff10ee017483f87971a8e3c343bb84b907ba358c2c8405d9a520cc4821894b0be215e432284371b2a0e0c1c08c030f96068c07d824510b6351c24185d280a701ac352857901020cc44a7880b1a52410c04e8779129617c4029907f14f214e432087970d125e6c0318777180622c402e4063838a02041f8846d08d23c143ea85b9137a588c70282c11b360fac07a8f190271017619885791b9e0d8c104889107ba13e42e9405380d617c40cc864503921fc434487c90fa23eac6ca85b91256588c6ff84fb1a8e1b1425b8f14806704bc035857901e20554a00841f099204c40ac82690662083c191801311ba09e411b8abb00a1004e1078d2512c634a43bb857105a60d94ab688830b1e0452006c0f902620cc413d4003807200040058081000e000c04d80d10216500492487eb13aa276c6928d2919b633d400985ad169a5b5c5798b531b1e607c19482371809000e00580390002020403580070066026c7d98331000615e42d691d916d62dc45da89d513a6253c5f386a500ca2db2001c081066254a404d806b14522d2c5a6834b16a61fac4ea89d313ba34a44a58be710f21de40328de9169e10d400685810afe014c036806300ba07340018c5910ba224c043809880a71f642dd85c50b8614a400180bc801b0d2c3f589d317ce0204198809b00ca2d3c21a8de913aa34a45a98b4d0ef2277443c8b4b145254a4035800d129e014c036806300ba05bc0e68407000600dc1b182052dae032c0458641013315a4344408b818e29a4449885d115211e489791c5046e177c2dc91fd016501b63f589df10ee277443c89d317ce01ac32281c9086e36543448d9b0f9a03d463680a080c71fac4e98be7066210d45a98779169628a43bb8a7913ba21e44ed89bf10be021c6b4868900c61f52029c7eb13aa34a4692877913be21dc4ed8c2d13ba274c03585290b92171c2df86830d0217dc42f8887000601b40cc84371b2a22343f88053063203d411b85a7098a5e6c18b801a80db24dc1c78d69112e294c25b84b9046e127c43086d5040a177c05386c509f63f02032c6bf0992069a031c46b08da040a019c00b00720004040806b000e39cc7d98807066200ca01cc001109214da012d51b000100366f48fa51669002e000806b000e0d64005811f0af20034365952b0136045c1cf803902b203e409e8131048201b435c812f1cc60c84191828901ce278c405890d07ea5fa466d86b11bb609e40258217119a21f2006c00700020094006401f80c60002006c00b01e200040358007023e15e40aa8359026254ac09781570be2029407c80e10d4a007c144825d101610b4bf488c711de22f4464898d1302249c4998c2d122e3ba43bb877900ca3c346a3808b001a12e4241814b0c8a1742045c80b011501963cb87cb0f920edc344847318f6021a00fc007000201b4a95809b00d6105c1a380990fe23b2403285b92f02007c0c58820814b001c000806d2a56026c3d886bf083e015a051d5111841021e320810880db0144005c001000e002c012c025045e026a012c00110924f2ca2a81e50cce116c2b981908017000400380252a56026c7d9800b073e00e435c8e630652255c21683390e2e02143f585ad1386274a005c007000254ac7d9809b00da03843f589d313be2f9c43b800b065210b419c92b301ea021ca7c85ad0109021e1d7804d215604fc33881c50b7239dc9e08470801701b40008007004a54ac04d8417068e02643f88ec900ca4d9c2dc801b0d8e5e044c9850700161efc96b953f01da028a036c001004a54ac0038fb30f6250cc013808d065208dc3f58be91d6100960008007004a54ac04d8fb3007201b2042cb4f210a2bca036c007000254ac04d839f1ce601542d68b6d15ee2dc43568c3d19c901565a78af316a653741968ce480730e7c3978da71bc500ce01c8032804b009405240398af2) (ReplayFast.packedGroup 6 0x30b4645806306d62e647e78d231a8641340d684390092019a02ec05d00ee002c9248007150627546928cc51a52021c1ff8b04810f01dc02e800b1506275466287812492349467a89d31916276c6168d290cea001c2c2899f0eea018c3bf8aff041e4894043808b80461fac4e98c8b07ca220c206952680ef0004011800b17161a945d0956916062c6c5249249150627544ed89d31a4a30b4645912b00c60dac5cc8fcf25ba348c6a18ce5209a11ec0d68c3b00cd002e005808b0f620034000802300ee002c5be806b170202345b585f5040e5464664408d80ee002c04587b1012202343f5409180022e043d8808113aa01ec0828b3a81170004b31807780ee1dd4005808b0406029a045c077001600043b18b930f621afc3ad940117be009a017c023000200bc5c940778016021403b8f7d0f62023203bc08b00ee0214005800701221c5c000806b1efa1a4435f87b10756048cad081f50e1a19840da84c31e121432048c0810fd6275403d876b171e2d043d8810480ef09a403b408b810a002c040806b0fd627546628b710bea120203bc085001602040458006805f27544e9894f2efa0cc4148400b800200bca11802f00ba001c03b800b0122029c35f80b3016a1c5c1f140b580462dac3f589d513a6331403d8c8b0efa2cec2468cf300462dac3f589d319160364af3944d2a9a20bcc1b842b09e60fa41f88cc90c0e592c0cc80ae816700bc3ba800b805e023c048800b000200bcaa88077011e001c06c95ba8123015403bc02f00ba01dc04880b30eea1d940058b7a8167008c10387eb13aa331479e877d0eea008c3f589dd10f2274c645877b146a2dac42f85f50c8605c41c587c92e9d02460008077005e001c5c0831f16ea2ed40b889d30f1659c46458b93001a000401186bf16ea190caa8983717ae315406e81c10122533a047c001294101de01780b30eea023c39b8077243902ce000808f0e6e00bc5c08bb513a6322c1ad80771725023e011802f00ba081c3f590c113aa274c4ef8cc5191621dc0478f3d0efa1dd4ac196f52a32067c2ff8e1d2c95023e0008023005e081c3f589d31916275469490c100ba1ba45248b81160638741ec8893111e235c0bf87e1066207b2017c08f005e002c05340af892239b2017c02f00a9029e00094a2814b3204592409d9916008c21c8d13105a33e40d58a74811f023c5be4099887216da047c00100ba001c1348b9901172bfc3f5820f13aa34946628d2918f1021e0368a7c805f2df45cd802f010e107ca8940878002021c3f582192945021e042802f00ba27544e98d11198a01ec64580230f023cf45208b4105aa0f647be877f085610ecb3691f510be29a412c834d0a723bbc1d0402f96fa2e6c02e808504d2008c3bf87810fd627544e989df1a2234946628d29129601ec64588771e7a00bc445885f110623dc46088b108120b5424083d9190210ac21d85f514d214e4325904d0a8e021c5778af11b9a0d340e881170231021e011820f1bbe0d8444887e10bb502160008b9880db06040c1836880bb000499440078002001c0f5403f8046510a003c0011dd6001c0008e56800f00047758001004600fc51a8b8116222df4a8c800701c22de466487eb0c1617ec30689d513b6274c688806b10ea33144df8c2d19160b5464096a729ae1df455a885f06d62834ac588d500a71ac48f38248800f00040118b8100a621d42fd80071991014e003800100462e0451a8cc90fd617ec4ea8d1100f632040298b3b02562c9a01fc67500da038401f806b01021fac4ea8cc50c22008c00087eb13a601ac2bc8b9917161a949c588c7168a0cbc19885b116622ba432e84530216023c99e403f8002038499487eb13aa276c4e98d111a4a30b46458cf5007e1dd40118781173601745c3403f8002008c07093290fd627546928cf513a6322c4ed8c2d1be23f3c5cc8ba117160844a47882d0d4a535c1b58439087a193c03380bb04da00fa036c74b00da02140b587eb13aa33143088054810b0004011806d14920c7c5cc8ba10fd627544e98d2919162f9c3bc8e1d010a2cc45e083311a5633e48218872810b00045cc876301ca2e4a036c001308501960118996800f16c4003826880c7008c3d5976880bf008c2078cc90302246201fc0010d4a29245819569007d0176352836b0efe2ae202ac4cd17ad014e0009662804700040114043918a2bca01dcf0d0b02080201cc055164100ce4498a9d0c9d00961888ef52519007e254850302c6006a006c7371e45002e39b86bf07c5001e20f8ade80072cb458b8b8706623f4a000c003000201ac003800d0072026ca00810b2ade002c35c801e801701440068003000201ac003800b20be1ae4021809b01a2042c00fc5a7098202fc2628edf03f207c4747909b0a5a1432005c00b00020204006806b000e007c01c809b1ce60ca4a00810b0666018c2d68b4f16a60b9419694dd178603342d3401f80020034001800b00d6001c1c6834d08a6026c00f810b00be05841d096230cde0c2c1d68e370b4e0fbc9d488170d763c6492c850b09b604e2006c0030002002c040806b000e01740978131004a00ec14483f3001a1ae402980f91fd2056439e8c450dbe4e1473884af1fb21432006c131085a0fcc035811f02ae17c4198857902aa04ec13f80f9001a1ab4019403b800e000404d800300da)) (q (ReplayFast.packedGroup 6 0x19240ce8118845b2c4c8a681c9162d024e049809b0006024c1148195a1fa44140ca8d7b20c2090a114c4fd0005024eab78261036607d404982cb21ce08b2049d5df10a21fac4ea89db1a2233144df80930efa1dec1148a3111462d2c8f3813d0a7e2ae2114c7eb13aa3314114822da21a04f20d9caaf0c7e06cc0d580008367000c87e84b10bde06cc5d88717027a061420490e681272dc40498b528453024c89a4227817e1dd40784223899a09bc1b783d684431d9409d4219817e085e1c9808282ef111c0bb411982322eea109d0c11775083e2d880b8805b1e2c4e597ed0d721d6c10782bb04dd00ae015802d18f905363be877b029a217a108ca6717862bea107c01706ea006a106c4fd06a9082e0d38f110d7213a2104c3930081081e5c38b4115fe1c8c3074203a9be165a100c0b503ff072404241fd998a38bc6b6806483cb331453981e483f317d45a541f5817207c62d680b283df13047a441e583ca2c2a00ac451002907b60458a690a4e148c45981210b2107ae819806683d300fc32741e782a239a44e989df0c16322c43b82d71f6a333a0e9c5ad01a22c2c05c8a29169e102459084390f3e074c21186ef0309079605c807b1669077e2d680b880b702fc03d89fb00b506be883818482ff16cc05d41778c9a0a32056d1571d925e6cbcb817e80b706bc05f8155066601ec91784331f3a2424494854d22da2fd40bb80ad14e9008e011805a80030004108407d804601f20eec0230a75075e00083a68083000402040618002018205bc023016d075601182ce83a7008c53141cf804608f20e6c00112d1072e01188588393008c69141c780463cea0e2c001098d070e0118d6e837f008c1b541bd8046393a0dac023142906be0118f36835b008ca6b41ab80023f3a0d3c00108b9068e0008d04833f008c6aa419d804638720ccc02324a1065e000980883270004116419180022f020c7c02319250636011904e8317008cac5418580463322087c023021d060e0009730830300041f0417f8002082a0b9c0012b5105be0118d3082db008c704416b80020c7a0b3c0012c9d058e0008eea82c3000486f415f800252c20adc0232f69054e00095da82a3008c958414f804642520a6c0231ba9052e000922a8293008cb754147800255020a0c00103d504fe00081ca827b008c8264137800255c2095c0012bf904a6000959e824f008c4da4125804648da091c00103190486011925a8233008c679411580464e2a086c023228d04260118dea820b008c54c41038046288a07dc023089503ce0118d4c81db008c67c40eb8046253a073c0231f2d03960118f3881bb008c50640d98002292206bc02310550356011882c819b00040ad40cb80460f2a061c001172503060008b30817f000409240bd8002048205dc00115d102e60008b56816b00045c540b380022dd2050c0011741024601183ce8103008c1e4407f8002109a036c0011701019e0008b02809300045a2401f8f0229ea005c19f14fd000e01180010016000c5bc8b8116fa2f0c4ef887716222754662877d146a038400f806b0ef63cf442f951917aa012403d8b3b13a62f9c6948cb10cba37dc2d080f5164e618c25b8385258e028412083b0809300040018b8116fa002c00f806b16f22f0c4ea8cc516d617d44c3401f8002008c0018b811622002c5bc8b7d1786275403d8b3b198a1df44ef887713a6322c69480e1146a001c2c28b832d4e1d944158b7b0c7e019c5b596f51c3a17bc3bd808b009229f400f8503093a2a6c03684f32b060814363831a80cf00040118d2317022f0c4e98c8b105606b44ea8cc50efa276c6168a351c9e12343bd964b110e0bec630895c809312ac28440038002002c9fa800100ce0204024800b000e1c6c35287eb13aa349467a800316ea029c090800100d6161474682392f2e3b245a28d770181000e38d800b00921fac4ea8d2519ea019c7be8bcd00461d0c040806b0e361fac4ea8cc51e7a1a943c0807b13a62f9c4ed8c2d0bea1dfc3ba9637102a221c44583f111da01fc0018b2d0fc22a7410482451e1a0e0444a82ff055d01fe1a682f10f161fc43e38a5280cf000400593f50046000400580e100921fac4ea8d2519ea277c43b89d31916276c616932921be0984352836b00c63cdc447889311ae01fcb708b99209a20b414c8c030c7e2f0421c8067080e2abc0eb902d301101fe6628781091a342202ec00100462e2c1b5889311ae21b44a48b932a8262d42568db28093008c0058007009201ac040805d0e361fac4ea8d25198a34a467a80911e7a01fc3c0877f110e37dc63c812700050246000802300160124040805d0e361fac4ea8d2519ea274c5f389db185a2454352806b1732197465885a101ea12dcb988d4705fa08b43cb842b037e366c5988df7011255245a283df03ba29b49c5407f80f653ca001c0230eea000a02ec00127e90126005805d04da012407087eb13aa349467a899f0eea01fc5cd408d84da01fe011871b0fd6274c64589db185a018c3bf878113be21dc03f8a3f087a4ac46d880d680ff008c38d86a506d6018c032807f081a23dcbb68cc8810f018c3bf8781011501de011871b0fd6274c64589db185a01dc201952680ef008c3c0871b0d4a0dac3bf8d0915023fd2024c0010046002c5c586a50e362e8458d8a4900ba09b43f589db13a6) (q (ReplayFast.packedGroup 6 0x2ca4a1c86110bf60cc44f7818502de067c0ee8e051a221c5c06385ad040a1a8c10880df009a19742dc8035167a0c6c01680a300361314119402d800201a419885df046e0e048e2842b01ea00b4b02813903621fc201ac00f000201a40158b29066210240358009169e17ec0cf81dd03c618444fa887713de381447f80030d965a8487c8eb08057000403484090012003c00186cb00d600d438f8bc30ef606144ea89db13a6277c2fd86011a5230b45f3887714522c843be92c725560cc4003802b031a0f4c1209136806b002400080690812003c0358a4116a62cb430885fb0b620cc44f7818502de077470280cf0d5e1ac4376885d07024714453843701f900260048085000201a405a8bc313b630b400780c1066201ac4ea818d0e3e0364001803507e6101c024805b034e030c01d802e806b003c00480c1016a00040348331010a1c7c06480028013000c02f8009006a1cac27e8afa806b0004034800f001200d4594402b87621192004c00f0012000c00080690812017c5e189d51a52136401589df10ee1c7c0c2806b0ef61df4003876513b630b430086cb00b61f9c59586a3006e3394232405f80062e1c02f872309fa2bfa02fc00100d2003c59680358662102402f4009801e000c004807b14722ca459e8aa5006901ee004800f1d36000403484090e3e017e0c2918d14dd00260018001001201a202dc56300a702f4056402dafda29da007c00f017e000401680830cba1684658811301121fc41a9801b0d8e3cc2016c00f025e02fc00080bd1d1a0882007c001005a021405a871f00d22f0c035800f017215e40178e8d017a197402983f107e60124229834d267a0fa4af987f080a700040168085016a1c7c5e1806b001e02e42bc802f1d1a02f432e89db185a000c029804908a60d3499e820b00b5014e000802d010a02d438f8069178601ac00780b90af200bc74680bd0e86276c4df89d5122a34a406c80030d960ccc08a8d8f013e06342d883630176033c15681eb002100be4ed8c2d016a000403481a70306060437a802e805b0004034800f00d6014c02f8b4f287218444f78d11005a084202fc053000201a4204800f00d61c7c5e1877b030a27544ed89df0bea17ec0f28c2d10ee2d2c514877d08a601041a6865d000e211402dc7f11fca044c11b8c6d0dfd014e0008069001e01ac5c38b530c2216c44f78ae51a224fec016d56f0cba2aba007c00100d2000c104800f016a0214024871f07e60ccc064400f800201a40018209001e00b459e807b13aa00d627e8210805b003c00080690812000c38f81ae801f000403480030412002627e82068003000405f8155023a07dc09780f902f205043ca8009026207ec198841517fe1e7c3b2851301aa02546518589046e04ec1448c410bde081408f80ff0bbe080a004c00102f204bc07c8795028200244fd922f0149002608e80bf00f6085c14440018002000c365800901422c745c68b9b149a2ccc38f8bc308120cc44ed89d313be30cc0c2803700be26fc6168be710ee1df421a877b000e221c42f8f0d119e29a410a8241188e479a004c02d00120004100822d00061b2c02d8675001e28e45a78b292cd60cc46408bff0b6223fc70280cf0132366c04e8926801f10243ca871f17861df40e4800f027a06144ea89db087210ec305860d1a5226fc6168a21110e217c54488cf006a1bdc8f3838923bd00b60048001040208b45c38a4116a6161c5964009801216140008201045a000c02d8675001e28e4594912717fd003e204871f17861df40e4818513b6274c4ef8439185a322c43b8a210ef60462004c001045a000c27e8008800300045c68b9b163a02845e189d52ab201ec5a383930005001e9488bd502fa217a000c093000e02d40d580b9000202140e48129069a2f0c4ed8c2d0c7e10ac38f85b10176042c1d08ceb0b51001e049837d000e28741658b13162e439c58587eb0efa072421d89d513b6274c66289bf185a322c3bd8109156a221c06e81bf0316235c02940078126016c0078007042227544ed89d313be344466289bf191621dc3be802d14722d3c57d82d5081200fc3bd814d06461cac55a838b01ba1f52016c9d5198a1df44ef887713a6322c4ed8c2d137e34a41be86750f2a1c7c0e48409090213dc2948119156a042406e81bf23ce00b2003c00f0126016c03e87eb17860b94003943080fb003c049805b13aa01ec03e8b3d012e50e203ec9d5198a1df44ef887713a6322c4ed8c2d1a5209b41be86750e3e0724204848109ee14a408c8ab5021206fc016c3b123bd003e049805b170e00b41aa93fb000f001c04b82ad001d00b6204809316a629045c380070d960df402d867513aa276c4e989df198a34a44d2807b185a322c43b81090c2212045a081ad007e01643058ae5005a37ec21480d705b2234c472888f00fa333a08cc409007e06743ca871f0116046453e8323153504660458a7d00be1f7c19a8299037e40a2049c003045206cc0ca405b84c2024c05f8155023a07dc09780f90f2a016c09881fb082a2ffc04a80c70b1217bc2cb811e80b70984049814102ae047402d80a584320a22049c261012608b410081191462037c68880a48233098404982010296074c08c4201832208020a5c22902330984049822d001208444ea89d31a2233146948c8b0efa00ac0a580a5091a) (ReplayFast.packedGroup 6 0x4da004c001000a008c0048a39167a2ca45c38a97154a08444cc829d2871002600080232192001436581c9168229040048f750e460b9457f829d2999008e002802300662a5a011c001000a1b2c02d804703922d0452080a900123dd41cf8022808f55fc3b2804680b700cc002403f8e2e00fa019c6b9006501664d58000808b1e0c57f403f9392000201bc001023600ca01ac267000100ce485800080230004258910500223c3a004c1c90fd639a44e989df0012322c43b8fb505ae14a4667400988660542002c005219200245bc8b8303922df2004c005006643240048035171a2d645a38b330d4a1c6c1fc833903ba1fac4ea89d313be054448a810317ce21dc3c0876b0102032c1418fc6806b001401990c9001205cc01a8a39006d00d6002803302e64324004871b0fd627544ed89d31a4a30b46458be719ea1e046da804503fa00d45908dbf067203ec0e14005800a00ce03680b50e3602843f589d31916054a002c001000a00240198b7917062cec51a95ab169a00fc924834f201500fe0e481e70fd500ce88d8009006628e459e960d006f2d3c070803587f21fac73489d313be05443058c8b10ee1e047ce922f007e349c2374033800a19d4352871b0fd627544ed89d313be34946168c8b10ee33d46da81bf006601dc0cc83f903d100ce38d87eb13b630b44e98c8b1b6a2754692878119ea1dfc0028009166a022c02c9504800b00240fa800900b6492454189d51a4a331467a8033006a00dc00089db185a0ca403b80050135016e00480d0806f2d1c0d18e68806b52ccaa1403396da5ea4baf402b82c216b40b14009801200cc9248035016a0124050806d00ce00ac060812b228900ae03380490056000405a86a501420364bad87eb13aa276c4e98c2d1916018c0df817711263e74917863f0f16051c2d085a5096e1bf411d8a9d01d60d04532847902221b1c85681a4806b00cc92487eb13a62f9c01b9787006e00cc92487eb13aa349467a89d317ce322c48a8cc50012039c02d8035008a2ca4baf83f90b822b0a02dc001021e1e2c073863f2eb612ac7be836f2cea095c73b81cd043e06da01bd125001200ac01992490fd627546928cf513be21dc4e98c8b006a0fe401b8e68806b49244ea8d2519ea274c64589db185a2cf40438b3a805712ac01585968067002401a80b5014201b4352871b0092036433a87eb13aa276c4e98c2d19162f9c22281bf00b6030419c8ac7259a03ec07582450065016e000806d0e361fac4ed8c2d0d4a274c64581bf009211144ef88772eb6016c136967707e204a403f803f039211bc1648f3280b70004112821b2352093a022c17700ee2fe4593959d0672110c96681d5031a330201ac173006a0384001826d0fd627544e98d25198a245467a8045171a2e0c352878107f231ac2f786010bfe165424c86d5077e0cfc0e581e10b8a0242022c9df10ee274c64589d5198a0fe46358037886611bc23886010bfe0b5c42f8104806b00240b980e10fd6274c4ef8c8b10ee00d488d8874806b19d41fc8f9d007e48bc219846f0a9a0bcc327402b899a518ca7885028013002401b8035150649244e98c8b008a00ac58f8b4717e62ce2022d249150627546928cf513a62f9c4ed8c2d198a011402d8b8d16662ddc43a8b05030e1a9419c877f1c5e1e046ec8c0710be152c21f405ba4922a0c4ea8d2519ea274c5f38c8b13b630b402d8b7915f2564c593405b998a1e0402d8b6d165225bc3bf8e2f1ada0ce40e386471b05016e3c081fd15ee564c5924045a4922a0c4ea8d2519ea274c64589db185a2cf458f8b4716722cec3c080e5037a3424304803b881a061201bc0b50092028403680b3018204ac38d87eb13aa274c6458be701aa35b42d981d4806b05cc01a80011c3e3c5c38d8b8d07f22db457084ff222500d600083f9001243243f58e6913aa274c4ef81510bde3494645887719ea11bc23882d70a52217c082821c80571fac4e98c8b00562e0c5b58b27088632d2015c7eb13aa349467a89d31916098403b8b6d0c8625ba008c4eb1a31002600480b5014201b405986a50e361fac4ed89d3185a322c0318011005e05fa008c0a100921fac4e98c8b1ada276c61689d5134a0df4136801100b900260159249005e0024b9c402f800200943d7402b9efa004600083a3068a3e1c3f3915f2196145c0888395018a062403f400980020fe40c285ef0b2e165425190cb1ef9000e1ac80018006002408f811d005e04c405f801102f201ac2fd816f01a603fc01584f500010026004802a805f000c008817928020002008c825000604740aa80bf002204c40fd82d51c0a366c07a8c55000100460158825000600440d4849700010046001811d017e00048f2804500221e2c215828900ea0352015c1410007000c4318000802347945de8ecd0089003e0ce821280134674000c00100d601a40078009017e07dc09780f902620cc4008811f0bf607740b786af0d621dec3be83dc8023000400480bf002200ac02d80828057003c00480bf09fa06e2008c141001300040078003005602d4042871f00d6002405c857900d22f0c01786b90d960304198812513aa0634075801107e6012427d80530b6202ec016cfd9094d00465e189db137e0cc438f80d9006e30cc48c80cf05b20042015c009001e000c000806900d610240158b87169e)))) (q (q (ReplayFast.packedGroup 6 0x7e070802f004a00ac000800501263b6c2fd80470c7606141f882db003e449432e93670059007e07087eb1912274c645801f07b2103401c4047814e00040028047009b1974040804d0b723eac3db87f12f36359cb024047a24a00bc0b38005014e038421c87eb13a6322c0a780d50c7e1e2c03240399eaa084a017c06300010096002800100d6024c05382230576024401281f2805700040028093013a03f402f85970b324f943128091018603dc18180a7019e031c0dd817509461d6c3ae81090a19000600084f5005e00ac00080bd000a029cb1580ad0d7e098420f826902e21e2c02b402f800a00040498de3000a0004b1380288057419c0004029815e029a000c0bd000a00bc03b80010052098405680390b5a5fda014c077000200bc08989fd1a220844b8f80de800300bc03d802900ee00ac0028093010e011c81a800104c210ac04c8de707e2272c04a407b805e00ac0358261006e045403b802f054216b403d41158fd6274c64581139f6610e406a91350b5a228a03bc107005500be03b802b805602f40028093013a001c01785970b3214d4053962b0c762a0c05480c3015a274c1818261191607cc5f980258d8e0fb2000c025000100c601880008223145c000410f85520002085c47f0001007600e800082131d4c0004107873e0002082d0cb0001040e492800081ff57ac00040fd889a000207cca0f000103de7cc800081e7398c00040e381c60002077c37b000103ae3d7800081b7036c00040e9a3fe0002073cbdb00010396bad800081bb117c00040d7820e0002069c2e30001033e1de80008197358400040c9aece0002063ce6f0001030e94c800081574a3400040038006246a054d267000102969368000814732b4000409f9c7e000204ec0e9000102661b98000812f0de40004093868e0002048c4130001022e115800081130e8c0004087874a0002040c3af000101fe00080e9175e0fec259972280fb07440d0819b01e501ee5798723169d01d600187eb13a6322c4ea894b198a258c6888117000a0f042bc85fb08fa29cc16d83d9021201bc076818f199e04d429385230b220484055850480df1fac4ea8cc50212274c64583d914e60b6c2bc85fb12c611f44a58005078210ecb358bf903d901a6000831109ae03ba032cfab0b71017e00084ab2509007e000811724922a0c02f89d513b6274c6928cdb185a322c5f38f7d19ea1d0c00f8af916f22c9c9e883d9092a2fe421c923110220e1a00fc18505b6045c1ec840d003e019443e966b15f6049c025909301a9018e002801580020e941a3928d206a042c00a93d480bf49242fd85ff14522bcc5a68b4f0f0206d4045405d869e000202ac001000a0d1c0034049899a142201ec00104360942013c1db0001006638f93fe801b16c40b14007807a0002002c001000a009c0028007001a029a003c0070142012400280190d6e1cbc02a80c102560ce4264913d0e221e2c11b816c80ab000402a80050032001c04280a100923e040338a6713a6322cacd81450165015600380050032467405c805503e10066003808500da2ed44e98be7191602840248005011e00640608bd9259a1e2c07b4019800e02140368bb50142274c645808f009246dc4ef887701b2001400c806702523e7419180ed08ea05ec0d0907e80870f6410940298bf607e2003c001000a001c013c4f508bd008e7c08000800f3df40038005001b1ec435f9401001a015a003cf7d000a1afc00390c909922f5c62a852503821c5cb9e83050fd6009c4e9823717ce1dd4527401980020e8c0b44007800a00041a2941d0fcd001600380190176012405a8023000a083c000865d010a32c47ec85a101ea5d6c25b81a50052441425888ea80531c7c0368bc30d4a276c4e98c2d17ce1bdc9598f111e36030200cc0010046001432e8007016a0124042806b00be39dc0608339003202e45e1813f0af227541cf80eb0d4a01b200cc001089a04fa003c001000a01ac03780192b82018c00380290e7a1c1c2fd804313de34445e1943080870004acc8fa6800f008c002865d00de01ac021805d042227544ed89df198a26fc43b80070bf616c40af400780ba1cac3bd806f00462d3c5148b3507f20c8c734877d000e11dc2f7869b23cd0176037800500d62e1c5a987230bf601a200cc00100c60e7c08b806f000a01ac02f8019042227546628075264601745a74075803208444ed8cdb13aa33140378b3d144a2cd458f8af10e3e04243bd8ddd0efa217c9094019970e2d0400c8aff228a2cb2037c063004613f4258806f0422275466290fd000217bc8d496b31f4d01be0008063170e2d047ba91071cd1018e00280e10fd6274c5f3802300c60c143ba8b4124d22cb2031c05b0009008e01181d70046018c04d40699cd22d02031c063000a01ac0708cc700d100d627e803480c70004002806b1dee099a02dc00300dd008e01180050166077c0008e1f00c5008e03a805b000a01dcb4493fb13a62f9c023802280ef1214000407580b600140358a8313aa3314034c15b0bea58aa02dc001000a01ac70f839f01c205cc3f589d5198a056c2fd805a80c704fc02fc22f000101765798b212b0a451202dd2c51695011ea1f8000804753e42d697a70651001600280b5014204a40ff400999ce0002002c00500122e345268b4717361c7c5548b330066) (ReplayFast.packedGroup 5 0x5c053801b000601b400e80050002024c3f38df71962001c36281051546033c8d4401d816a02145da89db185a001405081c91a8610ac0c88237038a024c1e383a08037000c00cc00103ad000e0018f7c802f00140498c16800700140498c1700050056300803a8007000c7be400781261f9c2cb86c50209000e0018007000a000404987e700a6016c36286c7196205940654007800e3df2006c0012dd1001e0008197001a000c00a8001032e001404985b302c203940d2800701220aec0b297b907ce0444a8040158002065c00680cd0002065c00285b302c212ac26685970d3a005c999400f800250e2003c00122be00c2001c003000200340cb4003800e1dd45bc8f7d000a000c0078167046a4492003cf7d000e003e00280010126016c3f386c5020a014c9f28cb11546033a003cb8716fa4494520808c8007024c044803d1c6e0f1c36281110736041433b400180020214001816b001e1cac0118066800700040038003002a001427a8093197e048a003c107000700040038067002a1fac4ef887713b630b403680c1010a001405387770ef2000c21581910036006405a401ba3ea018200cc6a503263762001c001010a0c8c06c8005078240440bd8002800f029c00a87eb0032006c00080050126001c05c85ad009a02ca00dc9d31916344400080c1010a045c0508191033a2fcc06a87cb016d006600080150fd6274c6458085000a01ac0508191011e072406a80b50f161afc049802908923eac03c810101b6031200ac0370002021406c800500da006400a80a1004e019c3f590c10646274c4ef8c8b10ee06741ec888f180605ec21580e68033029c00c8087000a01a46f34019803201740684019800a03ac07b809100aa4ab405540158126021c02084530736035c3f88fab14ee56d46d4801d03120082007c0e1020e002a000c01f09ea0094000800b80320112000c0050002007c005865d22b9002e0028001003e005400d811700fe009400581850fd6276c66d802b0af227544b1847d13be21dc4a582db0cea00b43bd800f081a221c435887f1186012c03e984f005e2e346ee8b04805f1fac4e98c8b0085003e3f589d319162ccc20683d9001d00b60028001003e00543658075173500ae16d8a2916a62c845798b4f081a241a005c0010cea045c2fd85ff0c02204c5148b5315e60b943f5877d0646277c43588771186002a012c107003d006e049806b099a033400d84b504de02a407f808b060e030cbdc812d02060adc2d486e50916036a00dc4cd0126012428180170d3a1a640ae852b0aa202a407f8073003604cc04582b301a60ba200fc01f0002001405391f503b1)) (q (ReplayFast.packedGroup 4 0x4ba003c00100a100160008154800702fc000c0050e2e001c000808502d61cac35b80a300cd0006003800101ba000a003c00d000a002c0038001001e1c7c106400d800e00fc002400781c2001600080150176083c00a8005001a001c0008093002201043f3801701f2043a00bc007000a024400088ab03ad0056002800d00d6001c0008093002a004402087eb13aa331400b83f1021e5f7404f84572f364da46af809a802f0ad42434015800a003400880410002001400380930fce042c07c859b021e17bc00b4011800a024c65f8006801b000400680bb041e000400380dd001a028405a8085002206440e44011800e0014008801500320074002809311560244045809701f2518c00d807126561444a7781ef04f9007604480c9115500660068018802b00340008007053e075a008c033000d0036003800101ba0044003826100b20032008c01d0fd6277c43b89d3191600440a7864d0c96008400f877b002a067401281c900de1352012d66b262e3a0a010c0070022016401a4011803a1fac4e98be7191600442c2801f0b0a00042d8800f121e2b5200fc00106a900460088b53169e13540e4401d800e00ccaac87eb000e00cc4e98c8b029218fc003804f0009006e038808b014900460088006802f0fc40c240078006000405d820f014e) (q (ReplayFast.packedGroup 2 0x249c1518e05198a245464593a1256648c456180ed01f603d411b8143016227340778231023e11e407480e3018900460058003001200043ba802301e100260008003010600240008003001e1ae400880f3037100460008003001e00cc0414009801e1ae4004400f80160004113400d800200cc0a0400b8002) (ReplayFast.packedGroup 1 0x7001200040498de3001d0006004800f0026002c001800500020a24007801102b205e4006813104ba110c1fc8323250e073c086892b1252))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471399 : (runProg 6 (evenMask 217) (s2471399,get4 s2471399 0) p2471399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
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
  have Z315 := (m.sepC 7 (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h32 h44 h54 h58 h59 h64 h96 h100 h105 h107 h120 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471399 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z3116 57),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z837 65),Z3885,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1490,Z2339⟩,⟨⟨(R u71 Z301 71),Z3359,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z977 u28 28),Z3969,(R Z977 u28 28),(R Z977 u28 28)⟩,(R u1 Z1650 1),(R u44 Z2446 44)⟩,⟨⟨Z501,Z3568,Z501,Z501⟩,⟨Z1132,Z4045,Z1132,Z1132⟩,(R Z1875 u5 5),(R Z2620 u59 59)⟩,⟨⟨(R u6 Z651 6),Z3758,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R Z1344 u28 28) u59 59),Z4151,(R (R Z1344 u28 28) u59 59),(R (R Z1344 u28 28) u59 59)⟩,(R u57 Z2083 57),(R u54 Z2771 54)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z3209 u118 118) u122 122) u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z878,Z3909,Z878,Z878⟩,(R Z1528 u96 96),Z2363⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3417,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1003,Z3985,Z1003,Z1003⟩,(R Z1716 u36 36),(R Z2487 u108 108)⟩,⟨⟨(R u44 Z540 44),Z3611,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u32 Z1178 32),Z4066,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u6 Z1912 6),Z2654⟩,⟨⟨(R u7 Z695 7),Z3791,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1374 u123 123),Z4167,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),Z2818⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3259 u123 123) u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z907,(R Z3931 u120 120),Z907,Z907⟩,Z1546,Z2384⟩,⟨⟨(R u65 Z408 65),Z3470,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1045,(R Z4007 u120 120),Z1045,Z1045⟩,(R u107 (R u100 Z1774 100) 107),(R u121 Z2528 121)⟩,⟨⟨(R Z579 u108 108),Z3651,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u57 Z1235 57),(R Z4086 u120 120),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1968 7),(R Z2695 u120 120)⟩,⟨⟨(R u71 Z730 71),Z3830,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1428,Z2280,(R Z2854 u120 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3321,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z942,Z3947,Z942,Z942⟩,(R Z1583 u96 96),Z2416⟩,⟨⟨Z454,Z3512,Z454,Z454⟩,⟨(R u70 Z1091 70),Z4026,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1838 100),(R (R Z2589 u118 118) u122 122)⟩,⟨⟨Z619,Z3707,Z619,Z619⟩,⟨(R (R Z1291 u28 28) u58 58),Z4135,(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,(R u71 Z2003 71),(R Z2752 u125 125)⟩,⟨⟨(R u1 Z798 1),Z3865,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1466,Z2311,(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u57 Z3123 57),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z854,Z3897,Z854,Z854⟩,(R u32 Z1494 32),Z2345⟩,⟨⟨(R u71 Z309 71),Z3376,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z985,Z3973,Z985,Z985⟩,Z1661,(R Z2459 u64 64)⟩,⟨⟨(R u107 Z507 107),Z3574,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u71 Z1146 71),Z4049,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1883,Z2627⟩,⟨⟨(R u70 Z667 70),Z3763,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1348 u59 59),Z4155,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2124,(R u54 Z2779 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3231,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z886,Z3917,Z886,Z886⟩,(R Z1533 u96 96),Z2368⟩,⟨⟨(R u1 Z370 1),Z3425,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1022,Z3993,Z1022,Z1022⟩,Z1725,(R u57 Z2496 57)⟩,⟨⟨Z554,Z3615,Z554,Z554⟩,⟨(R (R Z1213 u96 96) u120 120),Z4071,(R (R Z1213 u96 96) u120 120),(R (R Z1213 u96 96) u120 120)⟩,(R u54 (R u6 Z1925 6) 54),Z2662⟩,⟨⟨(R u7 Z703 7),Z3810,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1409,(R (R (R u107 Z2221 107) u108 108) u123 123),Z2823⟩⟩,⟨⟨⟨Z141,Z3293,Z141,Z141⟩,⟨Z919,Z3935,Z919,Z919⟩,Z1552,Z2392⟩,⟨⟨Z424,Z3483,Z424,Z424⟩,⟨Z1057,Z4011,Z1057,Z1057⟩,(R u107 (R u100 Z1780 100) 107),Z2537⟩,⟨⟨Z587,Z3670,Z587,Z587⟩,⟨(R u121 Z1251 121),Z4114,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u7 Z1976 7),(R u54 Z2706 54)⟩,⟨⟨(R u32 Z749 32),Z3837,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1450,Z2286,(R u54 Z2862 54)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3326,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z949,Z3951,Z949,Z949⟩,(R u32 Z1590 32),(R u107 Z2421 107)⟩,⟨⟨Z463,Z3521,Z463,Z463⟩,⟨(R Z1105 u118 118),Z4030,(R Z1105 u118 118),(R Z1105 u118 118)⟩,(R u100 Z1848 100),Z2594⟩,⟨⟨(R Z628 u69 69),Z3713,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1295 u28 28) u58 58),Z4139,(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,Z2019,(R u54 Z2757 54)⟩,⟨⟨(R u1 Z808 1),Z3873,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1477 u125 125),(R Z2326 u125 125),Z3052⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u54 Z3166 54),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z863,Z3901,Z863,Z863⟩,Z1506,Z2354⟩,⟨⟨(R u71 Z313 71),Z3384,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z994,Z3977,Z994,Z994⟩,(R u65 Z1679 65),Z2470⟩,⟨⟨(R u107 Z516 107),Z3579,(R u107 Z516 107),(R u107 Z516 107)⟩,⟨(R u71 Z1153 71),Z4056,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1890,(R Z2644 u123 123)⟩,⟨⟨(R u70 Z674 70),Z3778,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1354,Z4159,Z1354,Z1354⟩,(R Z2142 u58 58),Z2809⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3235 u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z895,Z3923,Z895,Z895⟩,(R u32 Z1537 32),Z2374⟩,⟨⟨(R u1 Z379 1),Z3441,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1031,Z3999,Z1031,Z1031⟩,(R u100 Z1733 100),(R u57 Z2503 57)⟩,⟨⟨Z561,Z3620,Z561,Z561⟩,⟨(R u57 Z1220 57),Z4075,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u70 Z1944 70),Z2677⟩,⟨⟨(R u71 Z714 71),Z3817,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1416,(R u44 Z2239 44),Z2843⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3313 u96 96),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z926,Z3939,Z926,Z926⟩,Z1572,(R Z2407 u43 43)⟩,⟨⟨Z433,Z3495,Z433,Z433⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4015,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,(R u107 Z1789 107),(R u54 Z2554 54)⟩,⟨⟨(R Z601 u5 5),Z3689,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1258 121),Z4118,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u71 Z1988 71),Z2738⟩,⟨⟨Z761,Z3854,Z761,Z761⟩,Z1454,Z2297,(R u54 Z2875 54)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3333,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z955,Z3961,Z955,Z955⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u107 Z2427 107)⟩,⟨⟨Z472,Z3545,Z472,Z472⟩,⟨(R u7 Z1118 7),Z4034,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1852,Z2604⟩,⟨⟨(R u6 Z635 6),Z3735,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1312,(R Z4143 u120 120),Z1312,Z1312⟩,(R u100 Z2038 100),(R u54 Z2761 54)⟩,⟨⟨(R u65 Z821 65),Z3877,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1481,Z2330,(R (R Z3100 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z3205 u118 118) u122 122) u125 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z872,Z3905,Z872,Z872⟩,Z1516,Z2359⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3390,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z999,Z3981,Z999,Z999⟩,Z1693,(R Z2482 u108 108)⟩,⟨⟨Z528,Z3596,Z528,Z528⟩,⟨Z1163,Z4060,Z1163,Z1163⟩,(R Z1901 u69 69),Z2648⟩,⟨⟨Z686,Z3784,Z686,Z686⟩,⟨(R Z1370 u123 123),(R Z4163 u120 120),(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2813⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3246,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z900,Z3927,Z900,Z900⟩,(R u32 Z1541 32),Z2379⟩,⟨⟨(R u65 Z396 65),Z3456,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1037,Z4003,Z1037,Z1037⟩,Z1758,(R u121 Z2519 121)⟩,⟨⟨(R Z575 u108 108),Z3641,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u57 Z1229 57),Z4082,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1958,(R u100 Z2687 100)⟩,⟨⟨(R u71 Z723 71),Z3826,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1423 u96 96),Z2276,Z2847⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3317,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z933,Z3943,Z933,Z933⟩,Z1578,Z2412⟩,⟨⟨Z443,Z3505,Z443,Z443⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4021,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,(R u100 Z1831 100),Z2571⟩,⟨⟨Z612,Z3696,Z612,Z612⟩,⟨Z1269,Z4122,Z1269,Z1269⟩,(R u71 Z1997 71),(R (R Z2747 u118 118) u125 125)⟩,⟨⟨(R Z789 u96 96),Z3861,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1459,Z2301,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3341,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z973 u28 28),Z3965,(R Z973 u28 28),(R Z973 u28 28)⟩,Z1640,Z2439⟩,⟨⟨Z480,Z3560,Z480,Z480⟩,⟨(R u7 Z1126 7),Z4041,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1863,(R Z2616 u59 59)⟩,⟨⟨(R u6 Z644 6),Z3746,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1320 u122 122),Z4147,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u57 Z2070 57),(R u54 Z2766 54)⟩,⟨⟨(R u65 Z830 65),Z3881,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1485 32),Z2334,(R u57 Z3106 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z3117 57),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z840,Z3886,Z840,Z840⟩,Z1491,Z2341⟩,⟨⟨(R u71 Z302 71),Z3372,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z979,Z3970,Z979,Z979⟩,(R u1 Z1653 1),(R u44 Z2448 44)⟩,⟨⟨Z503,Z3569,Z503,Z503⟩,⟨(R u71 Z1139 71),Z4046,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1879,Z2621⟩,⟨⟨(R u6 Z653 6),Z3759,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R Z1345 u28 28) u59 59),Z4152,(R (R Z1345 u28 28) u59 59),(R (R Z1345 u28 28) u59 59)⟩,(R Z2086 u43 43),(R u54 Z2776 54)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3210 u118 118) u122 122),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z880,Z3910,Z880,Z880⟩,(R Z1529 u96 96),Z2365⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3418,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1004,Z3986,Z1004,Z1004⟩,(R u100 Z1721 100),Z2488⟩,⟨⟨(R u44 Z542 44),Z3612,(R u44 Z542 44),(R u44 Z542 44)⟩,⟨(R u32 Z1181 32),Z4068,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u54 (R u6 Z1915 6) 54),Z2656⟩,⟨⟨(R u7 Z697 7),Z3792,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1403,(R (R u107 (R Z2218 u105 105) 107) u108 108),Z2819⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3260 u123 123) u125 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z911,(R Z3932 u120 120),Z911,Z911⟩,Z1547,Z2385⟩,⟨⟨(R u65 Z411 65),Z3472,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1048,(R Z4008 u120 120),Z1048,Z1048⟩,(R u100 Z1775 100),(R u121 Z2529 121)⟩,⟨⟨Z580,Z3661,Z580,Z580⟩,⟨Z1237,Z4087,Z1237,Z1237⟩,(R u7 Z1971 7),Z2700⟩,⟨⟨(R u71 Z732 71),Z3832,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1429,Z2281,(R Z2855 u120 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3322,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z945,Z3948,Z945,Z945⟩,(R Z1584 u96 96),Z2418⟩,⟨⟨Z457,Z3515,Z457,Z457⟩,⟨(R u70 Z1095 70),Z4027,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1841 100),(R Z2591 u122 122)⟩,⟨⟨Z622,Z3708,Z622,Z622⟩,⟨(R (R Z1292 u28 28) u58 58),(R Z4136 u120 120),(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,(R u71 Z2004 71),(R u54 Z2754 54)⟩,⟨⟨(R u1 Z802 1),Z3866,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1468,Z2317,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z3124 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z856,Z3898,Z856,Z856⟩,(R u32 Z1496 32),Z2346⟩,⟨⟨(R u71 Z310 71),Z3378,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z986,Z3974,Z986,Z986⟩,(R u65 Z1670 65),Z2464⟩,⟨⟨(R u107 Z510 107),Z3575,(R u107 Z510 107),(R u107 Z510 107)⟩,⟨(R u71 Z1148 71),Z4052,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1884,Z2639⟩,⟨⟨(R u70 Z668 70),Z3764,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1350,Z4156,Z1350,Z1350⟩,Z2126,Z2806⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3232 u59 59) u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z889,Z3918,Z889,Z889⟩,Z1534,Z2369⟩,⟨⟨(R u1 Z373 1),Z3427,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1025 u5 5),Z3994,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1727,(R u57 Z2497 57)⟩,⟨⟨Z555,Z3616,Z555,Z555⟩,⟨(R (R Z1214 u96 96) u120 120),Z4072,(R (R Z1214 u96 96) u120 120),(R (R Z1214 u96 96) u120 120)⟩,(R u70 Z1935 70),Z2665⟩,⟨⟨(R u7 Z704 7),Z3811,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1410,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z2824⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3296,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z921,Z3936,Z921,Z921⟩,Z1553,Z2396⟩,⟨⟨Z427,Z3488,Z427,Z427⟩,⟨(R u6 Z1060 6),Z4012,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u107 Z1783 107),Z2541⟩,⟨⟨Z590,Z3680,Z590,Z590⟩,⟨(R u121 Z1252 121),Z4115,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u7 Z1977 7),(R u54 Z2707 54)⟩,⟨⟨(R u32 Z751 32),Z3839,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1451,Z2289,(R u54 Z2863 54)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3327,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z950,Z3952,Z950,Z950⟩,(R u32 Z1595 32),Z2422⟩,⟨⟨Z466,Z3522,Z466,Z466⟩,⟨Z1110,Z4031,Z1110,Z1110⟩,(R (R u100 Z1849 100) u108 108),Z2595⟩,⟨⟨(R Z630 u69 69),Z3725,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1296,Z4140,Z1296,Z1296⟩,Z2025,(R u54 Z2758 54)⟩,⟨⟨(R u1 Z809 1),Z3874,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1478 u125 125),(R (R Z2327 u105 105) u125 125),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u54 Z3178 54),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z866,Z3902,Z866,Z866⟩,Z1512,Z2356⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3385,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z996,Z3978,Z996,Z996⟩,(R u65 Z1682 65),Z2471⟩,⟨⟨(R u107 Z519 107),Z3589,(R u107 Z519 107),(R u107 Z519 107)⟩,⟨(R u71 Z1155 71),Z4057,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1892,(R Z2645 u123 123)⟩,⟨⟨(R u70 Z676 70),Z3780,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1356,Z4160,Z1356,Z1356⟩,Z2161,Z2810⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3236 u59 59) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z896,Z3924,Z896,Z896⟩,(R u32 Z1538 32),Z2376⟩,⟨⟨(R u1 Z383 1),Z3443,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1032,Z4000,Z1032,Z1032⟩,Z1736,(R u57 Z2505 57)⟩,⟨⟨Z565,Z3623,Z565,Z565⟩,⟨(R u57 Z1223 57),Z4076,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1946 70),(R u100 Z2681 100)⟩,⟨⟨(R u71 Z717 71),Z3823,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1417,(R u44 Z2242 44),Z2844⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3314 u96 96) u120 120),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z928,Z3940,Z928,Z928⟩,Z1573,(R u107 Z2409 107)⟩,⟨⟨Z437,Z3498,Z437,Z437⟩,⟨(R u6 Z1069 6),Z4016,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1826 100),(R u54 Z2560 54)⟩,⟨⟨(R Z602 u5 5),Z3690,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 Z1260 121),(R Z4119 u120 120),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u71 Z1991 71),Z2739⟩,⟨⟨Z772,Z3858,Z772,Z772⟩,Z1455,Z2298,Z2878⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3335,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z958,Z3962,Z958,Z958⟩,(R (R u32 Z1611 32) u64 64),Z2432⟩,⟨⟨Z473,Z3547,Z473,Z473⟩,⟨(R u7 Z1120 7),Z4037,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1854,Z2607⟩,⟨⟨(R u6 Z638 6),Z3737,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1317 u122 122),Z4144,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u100 Z2042 100),(R u54 Z2762 54)⟩,⟨⟨(R u65 Z824 65),Z3878,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1482 32),Z2331,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z3206 u118 118) u122 122) u125 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z873,Z3906,Z873,Z873⟩,Z1517,Z2360⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3412,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1000,Z3982,Z1000,Z1000⟩,Z1701,(R Z2483 u108 108)⟩,⟨⟨Z529,Z3602,Z529,Z529⟩,⟨(R u32 Z1168 32),Z4061,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R Z1902 u69 69),Z2649⟩,⟨⟨(R u7 Z688 7),Z3786,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1371 u123 123),(R Z4164 u120 120),(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R (R Z2168 u105 105) u122 122),Z2814⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3247,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z902,Z3928,Z902,Z902⟩,(R u32 Z1543 32),Z2380⟩,⟨⟨(R u65 Z399 65),Z3465,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1039,Z4004,Z1039,Z1039⟩,(R (R Z1768 u36 36) u43 43),(R u121 Z2522 121)⟩,⟨⟨(R Z576 u108 108),Z3642,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u57 Z1231 57),Z4083,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u7 Z1962 7),Z2688⟩,⟨⟨(R u71 Z726 71),Z3827,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1424 u96 96),Z2277,Z2849⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3318,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z935,Z3944,Z935,Z935⟩,Z1579,(R u107 Z2413 107)⟩,⟨⟨Z450,Z3508,Z450,Z450⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4023,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,(R u100 Z1832 100),Z2577⟩,⟨⟨Z613,Z3697,Z613,Z613⟩,⟨Z1274,Z4132,Z1274,Z1274⟩,(R u71 Z1999 71),(R (R Z2748 u118 118) u125 125)⟩,⟨⟨(R Z790 u96 96),Z3862,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1460,Z2302,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3351,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z974,Z3966,Z974,Z974⟩,(R u1 Z1644 1),(R u44 Z2440 44)⟩,⟨⟨Z486,Z3563,Z486,Z486⟩,⟨(R u7 Z1127 7),Z4042,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1866,Z2617⟩,⟨⟨(R u6 Z647 6),Z3754,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1321 u122 122),Z4148,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u57 Z2072 57),(R u54 Z2767 54)⟩,⟨⟨(R u65 Z832 65),Z3882,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1486,Z2335,(R u57 Z3110 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u57 Z3118 57),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z845,Z3895,Z845,Z845⟩,(R u32 Z1492 32),Z2342⟩,⟨⟨(R u71 Z303 71),Z3373,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z981,(R Z3971 u120 120),Z981,Z981⟩,(R u1 Z1655 1),Z2450⟩,⟨⟨(R u107 Z504 107),Z3570,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u71 Z1142 71),Z4047,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1880,Z2623⟩,⟨⟨Z656,Z3760,Z656,Z656⟩,⟨(R (R Z1346 u28 28) u59 59),Z4153,(R (R Z1346 u28 28) u59 59),(R (R Z1346 u28 28) u59 59)⟩,Z2117,(R u54 Z2777 54)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3211,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z882,Z3911,Z882,Z882⟩,(R Z1530 u96 96),Z2366⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3422,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1013,Z3987,Z1013,Z1013⟩,(R u100 Z1722 100),(R u57 Z2490 57)⟩,⟨⟨(R u44 Z545 44),Z3613,(R u44 Z545 44),(R u44 Z545 44)⟩,⟨Z1186,Z4069,Z1186,Z1186⟩,(R u54 (R u6 Z1921 6) 54),Z2658⟩,⟨⟨(R u7 Z700 7),Z3803,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1404,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),Z2820⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3263 u123 123) u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z913,Z3933,Z913,Z913⟩,Z1549,Z2386⟩,⟨⟨(R Z417 u105 105),Z3473,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R Z1051 u69 69),Z4009,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u107 (R u100 Z1777 100) 107),(R u121 Z2531 121)⟩,⟨⟨Z583,Z3663,Z583,Z583⟩,⟨(R u121 Z1246 121),Z4088,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u7 Z1973 7),(R u54 Z2703 54)⟩,⟨⟨Z739,Z3833,Z739,Z739⟩,Z1434,Z2283,(R Z2856 u120 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3323,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z947,Z3949,Z947,Z947⟩,(R Z1585 u96 96),(R u107 Z2419 107)⟩,⟨⟨Z459,Z3517,Z459,Z459⟩,⟨(R u70 Z1097 70),(R Z4028 u120 120),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R u100 Z1846 100) u108 108),(R (R Z2592 u118 118) u122 122)⟩,⟨⟨Z625,Z3710,Z625,Z625⟩,⟨(R (R Z1293 u28 28) u58 58),Z4137,(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,Z2005,(R u54 Z2755 54)⟩,⟨⟨(R u1 Z804 1),Z3867,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1471,(R (R Z2323 u105 105) u125 125),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3129,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z858,Z3899,Z858,Z858⟩,(R u32 Z1497 32),Z2348⟩,⟨⟨(R u71 Z311 71),Z3380,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z991,Z3975,Z991,Z991⟩,(R u65 Z1673 65),Z2465⟩,⟨⟨Z512,Z3577,Z512,Z512⟩,⟨(R u71 Z1150 71),Z4054,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1886,(R Z2641 u123 123)⟩,⟨⟨(R u70 Z670 70),Z3775,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1351,Z4157,Z1351,Z1351⟩,(R u44 Z2130 44),Z2807⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3233 u59 59) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z892,Z3921,Z892,Z892⟩,(R u32 Z1535 32),Z2371⟩,⟨⟨(R u1 Z376 1),Z3434,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1027 u5 5),Z3997,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u100 Z1730 100),(R u57 Z2499 57)⟩,⟨⟨Z556,Z3617,Z556,Z556⟩,⟨(R (R Z1215 u96 96) u120 120),(R Z4073 u120 120),(R (R Z1215 u96 96) u120 120),(R (R Z1215 u96 96) u120 120)⟩,(R u70 Z1938 70),Z2675⟩,⟨⟨(R u7 Z706 7),Z3813,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1411,(R u44 Z2235 44),Z2829⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3302,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z924,Z3937,Z924,Z924⟩,Z1560,Z2398⟩,⟨⟨Z428,Z3489,Z428,Z428⟩,⟨(R u6 Z1063 6),Z4013,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1784,(R u54 Z2548 54)⟩,⟨⟨Z596,Z3684,Z596,Z596⟩,⟨(R u121 Z1255 121),Z4116,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u7 Z1978 7),Z2713⟩,⟨⟨(R u32 Z755 32),Z3840,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1452,Z2291,Z2869⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3328,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z951,Z3957,Z951,Z951⟩,(R u32 Z1601 32),Z2424⟩,⟨⟨Z468,Z3524,Z468,Z468⟩,⟨(R u7 Z1113 7),Z4032,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R (R u100 Z1850 100) u108 108),Z2598⟩,⟨⟨(R Z631 u69 69),Z3726,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1303,Z4141,Z1303,Z1303⟩,(R Z2033 u36 36),(R u54 Z2759 54)⟩,⟨⟨(R u1 Z811 1),Z3875,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1479 u125 125),(R (R Z2328 u105 105) u125 125),Z3096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3181 u58 58) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z868,Z3903,Z868,Z868⟩,Z1513,Z2357⟩,⟨⟨Z315,Z3386,Z315,Z315⟩,⟨Z997,Z3979,Z997,Z997⟩,(R u65 Z1685 65),Z2475⟩,⟨⟨Z521,Z3591,Z521,Z521⟩,⟨(R u71 Z1156 71),Z4058,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1895,(R Z2646 u123 123)⟩,⟨⟨(R u70 Z677 70),Z3782,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1360,Z4161,Z1360,Z1360⟩,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2811⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3237 u59 59),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z897,Z3925,Z897,Z897⟩,(R u32 Z1539 32),Z2377⟩,⟨⟨(R u1 Z385 1),Z3445,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1034,Z4001,Z1034,Z1034⟩,Z1744,(R u57 Z2506 57)⟩,⟨⟨Z567,Z3632,Z567,Z567⟩,⟨(R u57 Z1225 57),Z4079,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1949 70),Z2682⟩,⟨⟨(R u71 Z720 71),Z3824,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1421,(R u44 (R (R Z2247 u36 36) u43 43) 44),Z2845⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3315 u96 96) u120 120),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z929,Z3941,Z929,Z929⟩,Z1575,Z2410⟩,⟨⟨Z440,Z3500,Z440,Z440⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4017,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,(R u100 Z1828 100),(R Z2565 u58 58)⟩,⟨⟨Z609,Z3691,Z609,Z609⟩,⟨(R u121 Z1261 121),Z4120,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u71 Z1993 71),Z2742⟩,⟨⟨Z778,Z3859,Z778,Z778⟩,Z1456,Z2299,(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3337,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z964,Z3963,Z964,Z964⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2435⟩,⟨⟨Z474,Z3548,Z474,Z474⟩,⟨(R u7 Z1122 7),Z4039,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1857,Z2610⟩,⟨⟨(R u6 Z641 6),Z3739,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1318 u122 122),Z4145,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u100 Z2048 100),(R u54 Z2764 54)⟩,⟨⟨(R u65 Z826 65),Z3879,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1483 32),Z2332,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3207 u122 122) u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z875,Z3907,Z875,Z875⟩,Z1525,Z2361⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3413,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1001,Z3983,Z1001,Z1001⟩,Z1710,(R Z2484 u108 108)⟩,⟨⟨(R u44 Z531 44),Z3603,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R u32 Z1172 32),Z4062,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R Z1904 u69 69),Z2651⟩,⟨⟨(R u7 Z691 7),Z3787,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1372 u123 123),Z4165,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R (R Z2169 u108 108) u122 122),Z2815⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3257,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z903,Z3929,Z903,Z903⟩,(R u32 Z1544 32),Z2381⟩,⟨⟨(R u65 Z402 65),Z3467,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1041,Z4005,Z1041,Z1041⟩,(R (R Z1771 u36 36) u43 43),(R u121 Z2523 121)⟩,⟨⟨(R Z577 u108 108),Z3644,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u57 Z1232 57),Z4084,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u7 Z1965 7),(R u100 Z2689 100)⟩,⟨⟨(R u71 Z727 71),Z3828,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1426 u96 96),Z2278,Z2850⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3319,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z937,Z3945,Z937,Z937⟩,(R Z1581 u96 96),(R u107 Z2414 107)⟩,⟨⟨Z451,Z3509,Z451,Z451⟩,⟨(R u70 Z1086 70),Z4024,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1835 100),Z2583⟩,⟨⟨Z616,Z3701,Z616,Z616⟩,⟨Z1275,Z4133,Z1275,Z1275⟩,(R u71 Z2000 71),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨Z792,Z3863,Z792,Z792⟩,Z1462,Z2304,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3352,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z975 u28 28),Z3967,(R Z975 u28 28),(R Z975 u28 28)⟩,(R u1 Z1647 1),(R u44 Z2442 44)⟩,⟨⟨(R Z496 u43 43),Z3564,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R u7 Z1129 7),Z4043,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1869,(R Z2618 u59 59)⟩,⟨⟨(R u6 Z648 6),Z3756,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1322,(R Z4149 u120 120),Z1322,Z1322⟩,(R u57 Z2074 57),(R u54 Z2768 54)⟩,⟨⟨(R u65 Z834 65),Z3883,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1487,Z2336,(R u57 Z3111 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u57 Z3122 57),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z847,Z3896,Z847,Z847⟩,(R u32 Z1493 32),Z2343⟩,⟨⟨(R u71 Z308 71),Z3375,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z982,(R Z3972 u120 120),Z982,Z982⟩,(R u1 Z1659 1),(R u44 Z2453 44)⟩,⟨⟨Z506,Z3572,Z506,Z506⟩,⟨(R u71 Z1144 71),Z4048,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1881,Z2626⟩,⟨⟨(R u70 Z664 70),Z3762,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R Z1347 u28 28) u59 59),(R Z4154 u120 120),(R (R Z1347 u28 28) u59 59),(R (R Z1347 u28 28) u59 59)⟩,(R u44 Z2121 44),(R u54 Z2778 54)⟩⟩,⟨⟨⟨Z35,Z3225,Z35,Z35⟩,⟨Z884,Z3912,Z884,Z884⟩,(R Z1531 u96 96),Z2367⟩,⟨⟨Z368,Z3424,Z368,Z368⟩,⟨Z1019,Z3988,Z1019,Z1019⟩,Z1724,(R u57 Z2493 57)⟩,⟨⟨(R Z548 u28 28),Z3614,(R Z548 u28 28),(R Z548 u28 28)⟩,⟨Z1190,Z4070,Z1190,Z1190⟩,(R u54 (R u6 Z1924 6) 54),Z2660⟩,⟨⟨(R u7 Z701 7),Z3805,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1405,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z2821⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3291,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z916,Z3934,Z916,Z916⟩,Z1550,Z2390⟩,⟨⟨Z421,Z3479,Z421,Z421⟩,⟨(R Z1053 u69 69),Z4010,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u100 Z1778 100),(R u121 Z2532 121)⟩,⟨⟨Z584,Z3665,Z584,Z584⟩,⟨(R u121 Z1249 121),Z4089,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u7 Z1974 7),(R u54 Z2704 54)⟩,⟨⟨(R u32 Z745 32),Z3835,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1449,Z2284,(R Z2857 u120 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3325,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z948,Z3950,Z948,Z948⟩,(R u32 Z1589 32),(R u107 Z2420 107)⟩,⟨⟨Z460,Z3519,Z460,Z460⟩,⟨(R u70 Z1100 70),Z4029,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R u100 Z1847 100) u108 108),(R (R Z2593 u118 118) u122 122)⟩,⟨⟨(R Z627 u69 69),Z3712,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1294 u58 58),Z4138,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2011,(R u54 Z2756 54)⟩,⟨⟨(R u1 Z806 1),Z3868,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1476 u125 125),(R (R Z2325 u105 105) u125 125),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3158,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z860,Z3900,Z860,Z860⟩,Z1500,Z2351⟩,⟨⟨(R u71 Z312 71),Z3382,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z992,Z3976,Z992,Z992⟩,(R u65 Z1676 65),Z2469⟩,⟨⟨(R u107 Z513 107),Z3578,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R u71 Z1152 71),Z4055,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1889,(R Z2642 u123 123)⟩,⟨⟨(R u70 Z673 70),Z3776,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1353,(R Z4158 u120 120),Z1353,Z1353⟩,(R u44 Z2132 44),Z2808⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3234 u59 59) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z894,Z3922,Z894,Z894⟩,(R u32 Z1536 32),Z2372⟩,⟨⟨(R u1 Z377 1),Z3437,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1028 u5 5),Z3998,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u100 Z1731 100),(R u57 Z2502 57)⟩,⟨⟨Z559,Z3619,Z559,Z559⟩,⟨Z1216,Z4074,Z1216,Z1216⟩,(R u70 Z1940 70),(R u100 Z2676 100)⟩,⟨⟨Z709,Z3816,Z709,Z709⟩,Z1415,(R u44 Z2236 44),Z2830⟩⟩,⟨⟨⟨Z188,(R (R Z3312 u96 96) u120 120),Z188,Z188⟩,⟨Z925,Z3938,Z925,Z925⟩,Z1571,(R Z2404 u43 43)⟩,⟨⟨Z431,Z3491,Z431,Z431⟩,⟨(R u6 Z1065 6),Z4014,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u107 Z1786 107),Z2551⟩,⟨⟨Z599,Z3686,Z599,Z599⟩,⟨(R u121 Z1257 121),Z4117,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1979,Z2726⟩,⟨⟨(R u32 Z758 32),Z3841,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1453,Z2292,(R u54 Z2872 54)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3331,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z952,Z3958,Z952,Z952⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u107 Z2425 107)⟩,⟨⟨Z469,Z3539,Z469,Z469⟩,⟨(R u7 Z1116 7),Z4033,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R (R u100 Z1851 100) u108 108),Z2601⟩,⟨⟨Z633,Z3733,Z633,Z633⟩,⟨Z1307,Z4142,Z1307,Z1307⟩,(R Z2037 u36 36),(R u54 Z2760 54)⟩,⟨⟨Z814,Z3876,Z814,Z814⟩,(R Z1480 u125 125),Z2329,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3200,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z870,Z3904,Z870,Z870⟩,Z1514,Z2358⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3388,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z998,Z3980,Z998,Z998⟩,(R Z1687 u105 105),Z2477⟩,⟨⟨Z527,Z3593,Z527,Z527⟩,⟨Z1158,(R Z4059 u120 120),Z1158,Z1158⟩,(R Z1900 u69 69),Z2647⟩,⟨⟨(R u70 Z679 70),Z3783,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1365,(R Z4162 u120 120),Z1365,Z1365⟩,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2812⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3245,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z898,Z3926,Z898,Z898⟩,(R u32 Z1540 32),Z2378⟩,⟨⟨(R u1 Z386 1),Z3446,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1035,Z4002,Z1035,Z1035⟩,Z1746,(R u121 Z2516 121)⟩,⟨⟨Z574,Z3635,Z574,Z574⟩,⟨(R u57 Z1226 57),Z4081,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1952 u118 118),(R u100 Z2683 100)⟩,⟨⟨(R u71 Z721 71),Z3825,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1422 u96 96),(R u44 (R (R Z2248 u36 36) u43 43) 44),Z2846⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R Z3316 u96 96) u120 120),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z931,Z3942,Z931,Z931⟩,Z1576,Z2411⟩,⟨⟨Z442,Z3501,Z442,Z442⟩,⟨(R u6 Z1074 6),Z4018,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1829 100),Z2570⟩,⟨⟨Z610,Z3694,Z610,Z610⟩,⟨Z1263,Z4121,Z1263,Z1263⟩,(R u71 Z1994 71),Z2745⟩,⟨⟨(R Z786 u96 96),Z3860,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1457,Z2300,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3339,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z972 u28 28),Z3964,(R Z972 u28 28),(R Z972 u28 28)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u44 Z2436 44)⟩,⟨⟨Z477,Z3550,Z477,Z477⟩,⟨(R u7 Z1124 7),Z4040,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1860,(R Z2615 u59 59)⟩,⟨⟨(R u6 Z642 6),Z3742,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1319 u122 122),Z4146,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R Z2061 u120 120),(R u54 Z2765 54)⟩,⟨⟨(R u65 Z828 65),Z3880,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 Z1484 32),Z2333,(R (R Z3103 u108 108) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3208 u118 118) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z876,Z3908,Z876,Z876⟩,Z1526,Z2362⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3415,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1002,Z3984,Z1002,Z1002⟩,(R Z1715 u36 36),(R Z2486 u108 108)⟩,⟨⟨(R u44 Z534 44),Z3606,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨(R u32 Z1174 32),Z4063,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1905,Z2652⟩,⟨⟨(R u7 Z694 7),Z3789,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1373 u123 123),Z4166,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u107 Z2214 107),Z2817⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3258 u123 123) u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z905,Z3930,Z905,Z905⟩,Z1545,Z2382⟩,⟨⟨(R u65 Z405 65),Z3469,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1043,Z4006,Z1043,Z1043⟩,(R u100 Z1773 100),(R u121 Z2525 121)⟩,⟨⟨(R Z578 u108 108),Z3645,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u57 Z1234 57),Z4085,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1967 7),(R u100 Z2693 100)⟩,⟨⟨(R u71 Z729 71),Z3829,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1427 u96 96),Z2279,(R Z2853 u120 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3320,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z939,Z3946,Z939,Z939⟩,(R Z1582 u96 96),(R u107 Z2415 107)⟩,⟨⟨Z453,Z3510,Z453,Z453⟩,⟨(R u70 Z1089 70),Z4025,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1837 100),(R (R Z2588 u118 118) u122 122)⟩,⟨⟨Z618,Z3706,Z618,Z618⟩,⟨Z1277,Z4134,Z1277,Z1277⟩,(R u71 Z2002 71),(R (R Z2751 u118 118) u125 125)⟩,⟨⟨(R u1 Z795 1),Z3864,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1465,Z2306,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3353,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z976 u28 28),Z3968,(R Z976 u28 28),(R Z976 u28 28)⟩,(R u1 Z1649 1),Z2444⟩,⟨⟨(R Z500 u43 43),Z3566,(R Z500 u43 43),(R Z500 u43 43)⟩,⟨(R u7 Z1130 7),(R Z4044 u120 120),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1874 u5 5),(R Z2619 u59 59)⟩,⟨⟨(R u6 Z650 6),Z3757,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1339,Z4150,Z1339,Z1339⟩,(R u57 Z2081 57),(R u54 Z2770 54)⟩,⟨⟨(R u65 Z835 65),Z3884,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1488,Z2337,(R u57 Z3112 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471399 ok2471399)
