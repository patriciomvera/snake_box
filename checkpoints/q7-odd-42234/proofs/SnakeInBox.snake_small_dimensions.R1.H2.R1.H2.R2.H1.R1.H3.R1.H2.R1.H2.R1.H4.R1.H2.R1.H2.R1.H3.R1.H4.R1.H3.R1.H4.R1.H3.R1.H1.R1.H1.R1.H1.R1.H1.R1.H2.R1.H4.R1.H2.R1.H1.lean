import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2460512 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17249050845) (lf 155653) (lf 155653)) (node (lf 6644097059) (lf 14228168788) (lf 6644097059) (lf 6644097059)) (lf 17248542909) (lf 52232909905995)) (node (node (lf 918828892453732484) (lf 3195163) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104984289447) (lf 14228267092) (lf 128104984289447) (lf 128104984289447)) (lf 113812943986883) (lf 6376087583)) (node (node (lf 6641530511650192507012) (lf 3178821) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1450033) (lf 12214730806) (lf 1450033) (lf 1450033)) (lf 7315497029) (lf 130307766132901)) (node (node (lf 981871590655615122) (lf 3424615) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339772715033) (lf 51132995624981) (lf 139104127590573))) (node (node (node (lf 1597587) (lf 141304157634784) (lf 1597587) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 16912523388) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 6644342851) (lf 68725718605909)) (node (node (lf 1433759) (lf 3227943) (lf 1433759) (lf 1433759)) (node (lf 10994736874783114616866) (lf 16912621692) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1477224663142154248) (lf 53332690051153)) (node (node (lf 118207768879251) (lf 3260747) (lf 118207768879251) (lf 118207768879251)) (node (lf 3691405347) (lf 123158724870216) (lf 3691405347) (lf 3691405347)) (lf 5436465223) (lf 1612349146315407398)) (node (node (lf 14832345243) (lf 3457393) (lf 14832345243) (lf 14832345243)) (lf 34638576115739) (lf 990910679573102740) (lf 7449960527))) (node (node (node (lf 581639) (lf 3178761) (lf 581639) (lf 581639)) (node (lf 30239321546787) (lf 13422878792) (lf 30239321546787) (lf 30239321546787)) (lf 46734412161093) (lf 139103322218715)) (node (node (lf 3422724115) (lf 3244337) (lf 3422724115) (lf 3422724115)) (node (lf 4094042157) (lf 100066832859176) (lf 4094042157) (lf 4094042157)) (lf 8560226109437932765320) (lf 141302345490593)) (node (node (lf 18143619768329) (lf 3408215) (lf 18143619768329) (lf 18143619768329)) (node (lf 11363464596172608782356) (lf 125358687682646) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 8781650092566125297862) (lf 13355938164705535475786)) (node (node (lf 6375596055) (lf 3539321) (lf 6375596055) (lf 6375596055)) (lf 11658617006051033448476) (lf 122060220711062) (lf 811059))) (node (node (node (lf 630801) (lf 3522835) (lf 630801) (lf 630801)) (node (lf 26940786663461) (lf 16644104312) (lf 26940786663461) (lf 26940786663461)) (lf 125908377247941) (lf 9298167940976811344028)) (node (node (lf 46731190542357) (lf 3309881) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719399) (lf 117659824472116) (lf 3288719399) (lf 3288719399)) (lf 129206375243971) (lf 6778806307)) (node (node (lf 720660063086346376) (lf 3318163) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 34638307680279) (lf 128658162139236) (lf 34638307680279) (lf 34638307680279)) (lf 123709085556937) (lf 68727060930661)) (node (node (lf 10625473221738958618640) (lf 1187845) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 4228341815) (lf 136903762026649) (lf 140754200363224)))) (node (node (node (node (lf 548871) (lf 1153060608667254972) (lf 548871) (lf 548871)) (node (lf 11476967587) (lf 14630821978) (lf 11476967587) (lf 11476967587)) (lf 17248526497) (lf 12765561280206010400794)) (node (node (lf 253959) (lf 3178785) (lf 253959) (lf 253959)) (node (lf 128104984289417) (lf 14630920282) (lf 128104984289417) (lf 128104984289417)) (lf 927851487757353094) (lf 123710025195735)) (node (node (lf 30238247673875) (lf 3342661) (lf 30238247673875) (lf 30238247673875)) (node (lf 11215841098488869093392) (lf 116560715481146) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 13758980293) (lf 129757943210148)) (node (node (lf 4093878299) (lf 3359083) (lf 4093878299) (lf 4093878299)) (lf 66524279119913) (lf 1531274456545771540) (lf 1135037413930401964))) (node (node (node (lf 73733) (lf 3219847) (lf 73733) (lf 73733)) (node (lf 125905424130211) (lf 1187975) (lf 125905424130211) (lf 125905424130211)) (lf 6644392003) (lf 53332555767885)) (node (node (lf 1187857) (lf 3424553) (lf 1187857) (lf 1187857)) (node (lf 129205167038635) (lf 102264782405656) (lf 129205167038635) (lf 129205167038635)) (lf 119311039013063) (lf 1585320401457348688)) (node (node (lf 100615985488019) (lf 3178833) (lf 100615985488019) (lf 100615985488019)) (node (lf 1482805) (lf 136352864600136) (lf 1482805) (lf 1482805)) (lf 6375989323) (lf 136904835670185)) (node (node (lf 12684861589) (lf 3391859) (lf 12684861589) (lf 12684861589)) (lf 11584834534455803985946) (lf 52232641372183) (lf 16040935630))) (node (node (node (lf 1630343) (lf 3195149) (lf 1630343) (lf 1630343)) (node (lf 3154436131) (lf 14362402902) (lf 3154436131) (lf 3154436131)) (lf 97926090784102505085681668) (lf 121510733455517)) (node (node (lf 5570256915) (lf 3424565) (lf 5570256915) (lf 5570256915)) (node (lf 7315365933) (lf 117659019165736) (lf 7315365933) (lf 7315365933)) (lf 1663051) (lf 123709890896033)) (node (node (lf 10330320810210796666888) (lf 3539287) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 103915996881045) (lf 138552827412566) (lf 103915996881045) (lf 103915996881045)) (lf 62127843434569) (lf 15906726091)) (node (node (lf 12819112095) (lf 3391869) (lf 12819112095) (lf 12819112095)) (lf 16980091067) (lf 119311441764505) (lf 3080313))) (node (node (node (lf 630813) (lf 3277077) (lf 630813) (lf 630813)) (node (lf 31338833174537) (lf 10201735192) (lf 31338833174537) (lf 31338833174537)) (lf 8412670172895966150788) (lf 1826911)) (node (node (lf 83418980732527781374738436) (lf 3506491) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449468971) (lf 128654940913716) (lf 7449468971) (lf 7449468971)) (lf 129207314768067) (lf 7181459523)) (node (node (lf 972865490711117960) (lf 3440993) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 11437233557518980268054) (lf 15704391786) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 5839167571) (lf 68727060930605)) (node (node (lf 15100813471) (lf 10201636888) (lf 15100813471) (lf 15100813471)) (lf 4228309023) (lf 136903761928345) (lf 1925339)))) (node (node (node (node (lf 9518817198302440767492) (lf 770110) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29139809902627) (lf 15301910628) (lf 29139809902627) (lf 29139809902627)) (lf 140750240579744) (lf 14967070923)) (node (node (lf 647215) (lf 3293473) (lf 647215) (lf 647215)) (node (lf 1044931881915957384) (lf 15302008932) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 44535120453701) (lf 122610245099727)) (node (node (lf 47832447000599) (lf 3375433) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879702697) (lf 125356808634426) (lf 11879702697) (lf 11879702697)) (lf 14832771277) (lf 7449894983)) (node (node (lf 6241394717) (lf 3178861) (lf 6241394717) (lf 6241394717)) (lf 11511308765289750364184) (lf 121510599237829) (lf 925807))) (node (node (node (lf 1122437) (lf 3326211) (lf 1122437) (lf 1122437)) (node (lf 99517413531813) (lf 11275395112) (lf 99517413531813) (lf 99517413531813)) (lf 13624729795) (lf 68725987057693)) (node (node (lf 663569) (lf 3162411) (lf 663569) (lf 663569)) (node (lf 1053944579064430763) (lf 119856968712216) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 128107132035269) (lf 1585320401323032608)) (node (node (lf 6715326495144419672198) (lf 3277139) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 33538661834789) (lf 123159530176596) (lf 33538661834789) (lf 33538661834789)) (lf 7449862223) (lf 136355079848104)) (node (node (lf 2214846491) (lf 3539315) (lf 2214846491) (lf 2214846491)) (lf 1548349) (lf 1540282755446259734) (lf 62129722499121))) (node (node (node (lf 79791760533807327459983364) (lf 3326221) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 96218610196643) (lf 15033491552) (lf 96218610196643) (lf 96218610196643)) (lf 117111478853827) (lf 139103322218709)) (node (node (lf 10403111059) (lf 3359031) (lf 10403111059) (lf 10403111059)) (node (lf 15906218155) (lf 128654135607336) (lf 15906218155) (lf 15906218155)) (lf 58829979607107) (lf 8302034753247350751392)) (node (node (lf 10330428900450345582600) (lf 3490139) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12148048020) (lf 14630649946) (lf 12148048020) (lf 12148048020)) (lf 62128917192781) (lf 68727060930667)) (node (node (lf 14966579355) (lf 3506557) (lf 14966579355) (lf 14966579355)) (lf 12685058205) (lf 136903762043081) (lf 25233924152))) (node (node (node (lf 1417361) (lf 3277079) (lf 1417361) (lf 1417361)) (node (lf 10920724719606218145828) (lf 12080783412) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 47833655337027) (lf 6510338135)) (node (node (lf 117108257235091) (lf 3277117) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702699) (lf 102266795671606) (lf 11879702699) (lf 11879702699)) (lf 5436448843) (lf 59930162520101)) (node (node (lf 50031738740763) (lf 3375461) (lf 50031738740763) (lf 50031738740763)) (node (lf 12752183462) (lf 16912449648) (lf 12752183462) (lf 12752183462)) (lf 6107619411) (lf 110016824881924623630434348)) (node (node (lf 8264866511433774596240) (lf 12080685108) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 12819325087) (lf 9150562459341049888920) (lf 2072701)))) (node (node (node (node (lf 1204359) (lf 141304224751841) (lf 1204359) (lf 1204359)) (node (lf 55528357437477) (lf 1089648) (lf 55528357437477) (lf 55528357437477)) (lf 1597507) (lf 53332555817037)) (node (node (lf 1695889) (lf 3178789) (lf 1695889) (lf 1695889)) (node (lf 58827831877675) (lf 1187952) (lf 58827831877675) (lf 58827831877675)) (lf 1477224663142154308) (lf 1008928926708908190)) (node (node (lf 84023517438318590189256710) (lf 3490121) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959857203) (lf 138550948364346) (lf 3959857203) (lf 3959857203)) (lf 15906611405) (lf 196819964149830)) (node (node (lf 85837127663781805736280084) (lf 3285391) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 34638710399019) (lf 120960776315076) (lf 7584210991))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (node (lf 6641602578041397330052) (lf 12214919222) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 46734143692867) (lf 105181121531399715726917660)) (node (node (lf 1712273) (lf 3309867) (lf 1712273) (lf 1712273)) (node (lf 3020251173) (lf 10201464856) (lf 3020251173) (lf 3020251173)) (lf 128107132035209) (lf 141302345490649)) (node (node (lf 7896026205551422750854) (lf 3473749) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 33538930286613) (lf 136353669906516) (lf 33538930286613) (lf 33538930286613)) (lf 13893198023) (lf 59930565173323)) (node (node (lf 2080595991) (lf 3424633) (lf 2080595991) (lf 2080595991)) (lf 68723570860077) (lf 122060287959238) (lf 13577312605488510795824))) (node (node (node (lf 7379382255801213173892) (lf 3260687) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 783718705347707014) (lf 15704580202) (lf 783718705347707014) (lf 783718705347707014)) (lf 125908377182403) (lf 139103053717709)) (node (node (lf 29139004465171) (lf 3506487) (lf 29139004465171) (lf 29139004465171)) (node (lf 15906218149) (lf 100067638165556) (lf 15906218149) (lf 15906218149)) (lf 12175328519692063694914) (lf 9445746396616225063072)) (node (node (lf 119307817394327) (lf 3342685) (lf 119307817394327) (lf 119307817394327)) (node (lf 34638441930803) (lf 128657893703776) (lf 34638441930803) (lf 34638441930803)) (lf 101553901350691461298487312) (lf 59930565189709)) (node (node (lf 8191210140627843104918) (lf 1105925) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100905971885) (lf 136904298930389) (lf 17181909224))) (node (node (node (lf 1679493) (lf 3473689) (lf 1679493) (lf 1679493)) (node (lf 10920724719606218129416) (lf 12483436602) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 5839069255) (lf 52232909938767)) (node (node (lf 99516339658901) (lf 3309887) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226795) (lf 119858981978166) (lf 12819226795) (lf 12819226795)) (lf 5436448837) (lf 1603340847750594596)) (node (node (lf 120407194837147) (lf 3506533) (lf 120407194837147) (lf 120407194837147)) (lf 104465886920854) (lf 6107586579) (lf 130307900350637)) (node (node (lf 3422855203) (lf 12483338298) (lf 3422855203) (lf 3422855203)) (lf 105015911309471) (lf 52233044189267) (lf 208915598639164))))) (node (node (node (node (node (lf 548869) (lf 16980484317) (lf 548869) (lf 548869)) (node (lf 6644129827) (lf 14362001413) (lf 6644129827) (lf 6644129827)) (lf 17248542897) (lf 12765570287955625001034)) (node (node (lf 253969) (lf 3244315) (lf 253969) (lf 253969)) (node (lf 128104447402121) (lf 14362001425) (lf 128104447402121) (lf 128104447402121)) (lf 118210990497987) (lf 6376054863)) (node (node (lf 7822122132367603810436) (lf 3195205) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62125695688749) (lf 136351656640566) (lf 62125695688749) (lf 62125695688749)) (lf 7315628109) (lf 128108474179749)) (node (node (lf 1286173) (lf 3457383) (lf 1286173) (lf 1286173)) (lf 66524279136297) (lf 46734814781461) (lf 1135037413930598604))) (node (node (node (lf 1597603) (lf 3162371) (lf 1597603) (lf 1597603)) (node (lf 88255274414894044026257412) (lf 139271) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 5033746499) (lf 51133398294557)) (node (node (lf 1695903) (lf 3309863) (lf 1695903) (lf 1695903)) (node (lf 96218878664867) (lf 92369177608216) (lf 96218878664867) (lf 96218878664867)) (lf 1477224663142137864) (lf 53332690051105)) (node (node (lf 100615985504407) (lf 3293515) (lf 100615985504407) (lf 100615985504407)) (node (lf 3691405331) (lf 125357748158536) (lf 3691405331) (lf 3691405331)) (lf 6376005711) (lf 136904835899593)) (node (node (lf 10805813397) (lf 3482023) (lf 10805813397) (lf 10805813397)) (lf 34638576050203) (lf 1761367) (lf 7449960495))) (node (node (node (lf 1122439) (lf 3211529) (lf 1122439) (lf 1122439)) (node (lf 2751782947) (lf 14227767303) (lf 2751782947) (lf 2751782947)) (lf 55530505183301) (lf 123709890977949)) (node (node (lf 5570207763) (lf 3309873) (lf 5570207763) (lf 5570207763)) (node (lf 7315267629) (lf 102265856147496) (lf 7315267629) (lf 7315267629)) (lf 8560262138234951729288) (lf 123709890961617)) (node (node (lf 31338296188951) (lf 3424599) (lf 31338296188951) (lf 31338296188951)) (node (lf 11363446580124630417428) (lf 128657222615126) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1712209) (lf 13355938164705535475754)) (node (node (lf 6375858207) (lf 3187075) (lf 6375858207) (lf 6375858207)) (lf 12685107381) (lf 123709622509781) (lf 679987))) (node (node (node (lf 237573) (lf 3178773) (lf 237573) (lf 237573)) (node (lf 31338833174565) (lf 16912449543) (lf 31338833174565) (lf 31338833174565)) (lf 7822338331541218279556) (lf 9298167940976811278492)) (node (node (lf 46732801155093) (lf 3359035) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228259887) (lf 119858847760436) (lf 4228259887) (lf 4228259887)) (lf 129207314784459) (lf 876643)) (node (node (lf 972865490711134356) (lf 3342687) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 34638307581975) (lf 15301738596) (lf 34638307581975) (lf 34638307581975)) (lf 941365585509941392) (lf 62129722662989)) (node (node (lf 10625756950164884652048) (lf 1089553) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 4228341807) (lf 136904298930377) (lf 2072811)))) (node (node (node (node (lf 286739) (lf 7449862207) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 15033171973) (lf 11476983971) (lf 11476983971)) (lf 17248428193) (lf 12765570287405265141786)) (node (node (lf 385031) (lf 3211553) (lf 385031) (lf 385031)) (node (lf 792726454291169416) (lf 15033171985) (lf 792726454291169416) (lf 792726454291169416)) (lf 963883583378350214) (lf 123710025195679)) (node (node (lf 47830433718291) (lf 3211591) (lf 47830433718291) (lf 47830433718291)) (node (lf 11216124826914795126800) (lf 117660227125306) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 14832738507) (lf 127558718357668)) (node (node (lf 6241361947) (lf 3391851) (lf 6241361947) (lf 6241361947)) (lf 66524279119897) (lf 1531270608053633044) (lf 1957999))) (node (node (node (lf 172037) (lf 3227907) (lf 172037) (lf 172037)) (node (lf 99517413499043) (lf 10200743943) (lf 99517413499043) (lf 99517413499043)) (lf 97322144410151951708749891) (lf 68725987057749)) (node (node (lf 139273) (lf 3457321) (lf 139273) (lf 139273)) (node (lf 129204361715875) (lf 109961363914776) (lf 129204361715875) (lf 129204361715875)) (lf 128107132035271) (lf 1585320401457348640)) (node (node (lf 118208171532435) (lf 3211601) (lf 118208171532435) (lf 118208171532435)) (node (lf 33538930286643) (lf 138551887888456) (lf 33538930286643) (lf 33538930286643)) (lf 7449731147) (lf 136355080077512)) (node (node (lf 14832345237) (lf 3424627) (lf 14832345237) (lf 14832345237)) (lf 11584825526706189451290) (lf 1540282755446358086) (lf 16040935598))) (node (node (node (lf 1122313) (lf 3244301) (lf 1122313) (lf 1122313)) (node (lf 3691307043) (lf 14630469639) (lf 3691307043) (lf 3691307043)) (lf 97926681079912863791333380) (lf 139103053766861)) (node (node (lf 82814444134824463330082835) (lf 3473717) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 90673421238059478307651620) (lf 119858042454056) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 58829040083011) (lf 141302345474209)) (node (node (lf 10330428900450345598996) (lf 3359067) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 103366241058964) (lf 123159932829786) (lf 103366241058964) (lf 103366241058964)) (lf 62128917192783) (lf 1071986469458493610)) (node (node (lf 14966595743) (lf 3416479) (lf 14966595743) (lf 14966595743)) (lf 103916399665325) (lf 123709622509769) (lf 25233924152))) (node (node (node (lf 630829) (lf 3162391) (lf 630829) (lf 630829)) (node (lf 31339370061861) (lf 11274616849) (lf 31339370061861) (lf 31339370061861)) (lf 8412670172896167501956) (lf 53332690034775)) (node (node (lf 83418980840616371454885892) (lf 3522875) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4228243495) (lf 12080513076) (lf 4228243495) (lf 4228243495)) (lf 1053955576194228418) (lf 7181459491)) (node (node (lf 1269787) (lf 3473761) (lf 1269787) (lf 1269787)) (node (lf 11437260579666835849238) (lf 136355146301546) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 6107603027) (lf 68726792429645)) (node (node (lf 10805813401) (lf 11274616837) (lf 10805813401) (lf 10805813401)) (lf 11732412989545260630046) (lf 9150593986187843240136) (lf 1925307)))) (node (node (node (node (lf 1204357) (lf 7382745150) (lf 1204357) (lf 1204357)) (node (lf 55528088969251) (lf 15704342533) (lf 55528088969251) (lf 55528088969251)) (lf 1153025970829394080) (lf 999920078253801626)) (node (node (lf 9961593105864873607174) (lf 3359011) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1044931881915941000) (lf 15704342545) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 40136939708425) (lf 122610245099679)) (node (node (lf 47832446984211) (lf 3408201) (lf 47832446984211) (lf 47832446984211)) (node (lf 11879686313) (lf 128655343566906) (lf 11879686313) (lf 11879686313)) (lf 15906513101) (lf 7449894951)) (node (node (lf 4093878293) (lf 3244397) (lf 4093878293) (lf 4093878293)) (lf 11511308765289750265880) (lf 121510599237781) (lf 7584211023))) (node (node (node (lf 1220741) (lf 3350935) (lf 1220741) (lf 1220741)) (node (lf 125905692598437) (lf 12080021511) (lf 125905692598437) (lf 125905692598437)) (lf 111063963566275) (lf 68725718556749)) (node (node (lf 1187977) (lf 3195179) (lf 1187977) (lf 1187977)) (node (lf 1053944578930204834) (lf 123155503644696) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 128107668906181) (lf 123710025212113)) (node (node (lf 7895918115861830975622) (lf 3375445) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33538661834773) (lf 125358553464916) (lf 33538661834773) (lf 33538661834773)) (lf 14027448523) (lf 1925227)) (node (node (lf 2214846487) (lf 3252619) (lf 2214846487) (lf 2214846487)) (lf 33539064504365) (lf 12617996332616565440534) (lf 1657386792662171728))) (node (node (node (lf 79791760605864921497911300) (lf 3162383) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100616656707747) (lf 15301640199) (lf 100616656707747) (lf 100616656707747)) (lf 125907571876035) (lf 123709890928797)) (node (node (lf 1220629) (lf 3408183) (lf 1220629) (lf 1220629)) (node (lf 11879686309) (lf 11275206696) (lf 11879686309) (lf 11879686309)) (lf 12175256455500821782594) (lf 9445746397716005191840)) (node (node (lf 88520954929301) (lf 3178845) (lf 88520954929301) (lf 88520954929301)) (node (lf 103366241058964) (lf 136354072559706) (lf 103366241058964) (lf 103366241058964)) (lf 62128917192777) (lf 62129722712141)) (node (node (lf 12819095703) (lf 3539325) (lf 12819095703) (lf 12819095703)) (lf 16980091061) (lf 119311441666201) (lf 25233924152))) (node (node (node (lf 1679505) (lf 3375385) (lf 1679505) (lf 1679505)) (node (lf 10920688686960707141640) (lf 12214255633) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 4899528771) (lf 53332690001951)) (node (node (lf 99516339626131) (lf 3162431) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702695) (lf 109963377180726) (lf 11879702695) (lf 11879702695)) (lf 5167996997) (lf 55531981545509)) (node (node (lf 50031738707987) (lf 3391845) (lf 50031738707987) (lf 50031738707987)) (node (lf 12752183446) (lf 138555109113976) (lf 12752183446) (lf 12752183446)) (lf 5839151171) (lf 110016824868412175078228012)) (node (node (lf 1335331) (lf 12214255621) (lf 1335331) (lf 1335331)) (lf 12819292335) (lf 9150593986187843141784) (lf 68726792364093)))) (node (node (node (node (lf 1335431) (lf 17249050873) (lf 1335431) (lf 1335431)) (node (lf 55528894308389) (lf 16643981317) (lf 55528894308389) (lf 55528894308389)) (lf 4765294659) (lf 68725987057755)) (node (node (lf 1302663) (lf 3195173) (lf 1302663) (lf 1302663)) (node (lf 58827831894059) (lf 16643981329) (lf 58827831894059) (lf 58827831894059)) (lf 12101424440460528091144) (lf 1008928926440472734)) (node (node (lf 84023517546404981246148614) (lf 3162443) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3557187619) (lf 116561655005256) (lf 3557187619) (lf 3557187619)) (lf 8707854109071898132676) (lf 196819964149798)) (node (node (lf 10805813403) (lf 3375473) (lf 10805813403) (lf 10805813403)) (lf 34638710399003) (lf 120960776315028) (lf 909419))) (node (node (node (lf 73735) (lf 3514795) (lf 73735) (lf 73735)) (node (lf 8412490009117514285188) (lf 12482723847) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 46734412128323) (lf 105181121517887267174711324)) (node (node (lf 1204243) (lf 3457325) (lf 1204243) (lf 1204243)) (node (lf 4094009387) (lf 136349643374616) (lf 4094009387) (lf 4094009387)) (lf 128107668906121) (lf 123710025179297)) (node (node (lf 1253401) (lf 3490133) (lf 1253401) (lf 1253401)) (node (lf 31339638464533) (lf 138552693194836) (lf 31339638464533) (lf 31339638464533)) (lf 14966972619) (lf 59930565173291)) (node (node (lf 4228112411) (lf 3449251) (lf 4228112411) (lf 4228112411)) (lf 68723570860061) (lf 122060287959190) (lf 1657386792661942320))) (node (node (node (lf 7379454313395251101828) (lf 3293455) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 819750800968704134) (lf 917511) (lf 819750800968704134) (lf 819750800968704134)) (lf 117111747322053) (lf 139103053717661)) (node (node (lf 46731190509587) (lf 3522871) (lf 46731190509587) (lf 46731190509587)) (node (lf 15906349229) (lf 102266661453876) (lf 15906349229) (lf 15906349229)) (lf 113813212455107) (lf 827491)) (node (node (lf 119307280507017) (lf 3162463) (lf 119307280507017) (lf 119307280507017)) (node (lf 34638441930791) (lf 15033303136) (lf 34638441930791) (lf 34638441930791)) (lf 114912858317001) (lf 59930565189677)) (node (node (lf 1318945) (lf 1089543) (lf 1318945) (lf 1318945)) (lf 139100905971869) (lf 123709622493337) (lf 17181909208))) (node (node (node (lf 1417373) (lf 3490073) (lf 1417373) (lf 1417373)) (node (lf 97318121824421) (lf 13422362641) (lf 97318121824421) (lf 97318121824421)) (lf 5839052867) (lf 6376087639)) (node (node (lf 117108525703317) (lf 3350935) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226791) (lf 123157516910646) (lf 12819226791) (lf 12819226791)) (lf 6241787981) (lf 1603336999258325028)) (node (node (lf 120407060603027) (lf 3539301) (lf 120407060603027) (lf 120407060603027)) (lf 31339772813353) (lf 102157552558725185994768402) (lf 139104127639757)) (node (node (lf 6644080675) (lf 13422362629) (lf 6644080675) (lf 6644080675)) (lf 860289795624386718) (lf 52233044189259) (lf 1711436585126035516))))) (node (node (node (node (node (lf 155655) (lf 141304224653533) (lf 155655) (lf 155655)) (node (lf 87650737709102135901454371) (lf 14362386518) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 17248542881) (lf 12765570287955625000986)) (node (node (lf 385041) (lf 3277083) (lf 385041) (lf 385041)) (node (lf 128104984289445) (lf 14362484822) (lf 128104984289445) (lf 128104984289445)) (lf 118211393167559) (lf 6376054815)) (node (node (lf 7822230220957683957892) (lf 3227973) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62125695688745) (lf 138550679928886) (lf 62125695688745) (lf 62125695688745)) (lf 100344827939109294114947140) (lf 130307497435301)) (node (node (lf 2214830107) (lf 3506535) (lf 2214830107) (lf 2214830107)) (lf 66524279136281) (lf 51132995510293) (lf 1135037413930598572))) (node (node (node (lf 873787397950718084) (lf 3187075) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 95119098552483) (lf 1187847) (lf 95119098552483) (lf 95119098552483)) (lf 5570617411) (lf 68725718605901)) (node (node (lf 1695919) (lf 3375401) (lf 1695919) (lf 1695919)) (node (lf 102816082665643) (lf 98966247473176) (lf 102816082665643) (lf 102816082665643)) (lf 119310502125765) (lf 53332689952801)) (node (node (lf 118208171548823) (lf 3342667) (lf 118208171548823) (lf 118208171548823)) (node (lf 3959840803) (lf 128656283091016) (lf 3959840803) (lf 3959840803)) (lf 7449747535) (lf 136904835899561)) (node (node (lf 12684894365) (lf 3506545) (lf 12684894365) (lf 12684894365)) (lf 11584834534455804051498) (lf 52232641470535) (lf 909391))) (node (node (node (lf 1237127) (lf 3227913) (lf 1237127) (lf 1237127)) (node (lf 3154452519) (lf 14228185172) (lf 3154452519) (lf 3154452519)) (lf 55531042054213) (lf 121510733455565)) (node (node (lf 1812127763) (lf 3375413) (lf 1812127763) (lf 1812127763)) (node (lf 4094009381) (lf 109962437656616) (lf 4094009381) (lf 4094009381)) (lf 8560262142083443769480) (lf 141302345474265)) (node (node (lf 18143619751945) (lf 3473751) (lf 18143619751945) (lf 18143619751945)) (node (lf 11363464594523139899412) (lf 14362214486) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 62127843434573) (lf 13355938164705535279146)) (node (node (lf 10805829787) (lf 3219847) (lf 10805829787) (lf 10805829787)) (lf 12685107373) (lf 119311441764553) (lf 203416228479026))) (node (node (node (lf 368645) (lf 3195157) (lf 368645) (lf 368645)) (node (lf 22542605918217) (lf 16912539772) (lf 22542605918217) (lf 22542605918217)) (lf 8412634141899923931268) (lf 9298154428528259072156)) (node (node (lf 46732801187861) (lf 3391803) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449485359) (lf 123157382692916) (lf 7449485359) (lf 7449485359)) (lf 120410416439491) (lf 811075)) (node (node (lf 972861642219094152) (lf 3375457) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11437260579666835947558) (lf 136354743648356) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 1008921229322190992) (lf 62129722662957)) (node (node (lf 10805829785) (lf 1187973) (lf 10805829785) (lf 10805829785)) (lf 4228341791) (lf 123709622395033) (lf 2072795)))) (node (node (node (node (lf 548883) (lf 901214) (lf 548883) (lf 548883)) (node (lf 93469629776035) (lf 15033475168) (lf 93469629776035) (lf 93469629776035)) (lf 104466222547104) (lf 14967087323)) (node (node (lf 647175) (lf 3244321) (lf 647175) (lf 647175)) (node (lf 1044931881915957412) (lf 15033573472) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 963883583311200390) (lf 123710025162959)) (node (node (lf 30238650343447) (lf 3227975) (lf 30238650343447) (lf 30238650343447)) (node (lf 11216124826914660876304) (lf 119859250413626) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 15906480331) (lf 129757741613220)) (node (node (lf 2214830101) (lf 3441003) (lf 2214830101) (lf 2214830101)) (lf 66524279021593) (lf 12544200348022960848916) (lf 7584211051))) (node (node (node (lf 303109) (lf 3260675) (lf 303109) (lf 303109)) (node (lf 125905692565667) (lf 10201653272) (lf 125905692565667) (lf 125905692565667)) (lf 13356277955) (lf 53332555767837)) (node (node (lf 270353) (lf 3506473) (lf 270353) (lf 270353)) (node (lf 837765199746654370) (lf 116558433779736) (lf 837765199746654370) (lf 837765199746654370)) (lf 128107668906183) (lf 12986944728738600452128)) (node (node (lf 118209782145171) (lf 3342673) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339638579237) (lf 117661971955796) (lf 31339638579237) (lf 31339638579237)) (lf 6375989319) (lf 136355080077480)) (node (node (lf 14832607389) (lf 3473779) (lf 14832607389) (lf 14832607389)) (lf 11584834533905444192282) (lf 1540282755446358038) (lf 16040706222))) (node (node (node (lf 40134926082057) (lf 3260685) (lf 40134926082057) (lf 40134926082057)) (node (lf 3691372583) (lf 14630838362) (lf 3691372583) (lf 3691372583)) (lf 97926681115943859833552900) (lf 139103053766813)) (node (node (lf 10134659219) (lf 3506485) (lf 10134659219) (lf 10134659219)) (node (lf 11879686315) (lf 123156577386536) (lf 11879686315) (lf 11879686315)) (lf 58829979623499) (lf 141302345441441)) (node (node (lf 10330428896601853558792) (lf 3391835) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12617949348) (lf 125358956118106) (lf 12617949348) (lf 12617949348)) (lf 53331750395977) (lf 1941613)) (node (node (lf 10671579287) (lf 3441021) (lf 10671579287) (lf 10671579287)) (lf 103916399665309) (lf 136904298930391) (lf 25233924152))) (node (node (node (lf 9887797121271134814212) (lf 3211543) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 31338833158153) (lf 11275477032) (lf 31338833158153) (lf 31338833158153)) (lf 1630279) (lf 6510338139)) (node (node (lf 86321931657363) (lf 3178813) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449468967) (lf 136351522422836) (lf 7449468967) (lf 7449468967)) (lf 1053962173398221003) (lf 1876069)) (node (node (lf 32437539397651) (lf 3490145) (lf 32437539397651) (lf 32437539397651)) (node (lf 11437260579116744491030) (lf 138554169589866) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 5704933443) (lf 68726792429613)) (node (node (lf 15100813469) (lf 11275378728) (lf 15100813469) (lf 15100813469)) (lf 12819325111) (lf 8265118743802991411352) (lf 1794235)))) (node (node (node (node (lf 1335429) (lf 7382745150) (lf 1335429) (lf 1335429)) (node (lf 55528894275619) (lf 15704563818) (lf 55528894275619) (lf 55528894275619)) (lf 140750240481440) (lf 1810525)) (node (node (lf 1302673) (lf 3424547) (lf 1302673) (lf 1302673)) (node (lf 1400875) (lf 15704662122) (lf 1400875) (lf 1400875)) (lf 44535120453641) (lf 1008928926708973774)) (node (node (lf 47832447049751) (lf 3424585) (lf 47832447049751) (lf 47832447049751)) (node (lf 797232803100295312) (lf 12483166266) (lf 797232803100295312) (lf 797232803100295312)) (lf 14832738501) (lf 6644359207)) (node (node (lf 6241361941) (lf 3309933) (lf 6241361941) (lf 6241361941)) (lf 1531963) (lf 119311307415701) (lf 7584210991))) (node (node (node (lf 1351813) (lf 3416479) (lf 1351813) (lf 1351813)) (node (lf 125906229469349) (lf 12080701492) (lf 125906229469349) (lf 125906229469349)) (lf 1613893) (lf 68725718556701)) (node (node (lf 1319057) (lf 3244331) (lf 1319057) (lf 1319057)) (node (lf 1053944579064422562) (lf 125354526933016) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 128106595131529) (lf 141302345490653)) (node (node (lf 7896026202252887867526) (lf 3391829) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 29140480991253) (lf 128657088397396) (lf 29140480991253) (lf 29140480991253)) (lf 14027448519) (lf 61030211084363)) (node (node (lf 4228128799) (lf 3375481) (lf 4228128799) (lf 4228128799)) (lf 33539064504349) (lf 119311441649815) (lf 1657386792662171696))) (node (node (node (lf 110512261243017) (lf 3211535) (lf 110512261243017) (lf 110512261243017)) (node (lf 100617059377319) (lf 15301927012) (lf 100617059377319) (lf 100617059377319)) (lf 117111747289283) (lf 139103322218701)) (node (node (lf 29138736029715) (lf 3424567) (lf 29138736029715) (lf 29138736029715)) (node (lf 12685025453) (lf 136350717116456) (lf 12685025453) (lf 12685025453)) (lf 12175328513094859710530) (lf 9445746397716005126304)) (node (node (lf 84122774184073) (lf 3195229) (lf 84122774184073) (lf 84122774184073)) (node (lf 103366241058964) (lf 138553095848026) (lf 103366241058964) (lf 103366241058964)) (lf 101553310987325458780586000) (lf 62129722712109)) (node (node (lf 14966579351) (lf 3383707) (lf 14966579351) (lf 14966579351)) (lf 16980091053) (lf 136903762043033) (lf 141303956185305))) (node (node (node (lf 1286277) (lf 3408153) (lf 1286277) (lf 1286277)) (node (lf 10920724715757726105608) (lf 12215001142) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 47834058006599) (lf 6510338127)) (node (node (lf 117108525670547) (lf 3211583) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819243183) (lf 116560447045686) (lf 12819243183) (lf 12819243183)) (lf 6241755211) (lf 59930162274341)) (node (node (lf 10404224882845128286226) (lf 3424613) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12282282134) (lf 5839151123) (lf 139104127639781)) (node (node (lf 2617548835) (lf 12214902838) (lf 2617548835) (lf 2617548835)) (lf 12819292319) (lf 9150593986187708924056) (lf 208915598770268)))) (node (node (node (node (lf 1597575) (lf 17249050849) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 16644087928) (lf 55528894341157) (lf 55528894341157)) (lf 5033730115) (lf 53332555816989)) (node (node (lf 1433735) (lf 3227941) (lf 1433735) (lf 1433735)) (node (lf 58827831861283) (lf 16644186232) (lf 58827831861283) (lf 58827831861283)) (lf 12101424440460528091144) (lf 1004422578034032798)) (node (node (lf 84023517546408279781031942) (lf 3195211) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3557187603) (lf 117661166649416) (lf 3557187603) (lf 3557187603)) (lf 1695823) (lf 196819158614054)) (node (node (lf 10537361557) (lf 3408241) (lf 10537361557) (lf 10537361557)) (lf 33539064487963) (lf 118761551593620) (lf 7449960527))) (node (node (node (lf 188423) (lf 3547567) (lf 188423) (lf 188423)) (node (lf 8412526040113556504708) (lf 12483354682) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 55530505150531) (lf 123709890978005)) (node (node (lf 1543675923) (lf 3178801) (lf 1543675923) (lf 1543675923)) (node (lf 7315234859) (lf 138548666662936) (lf 7315234859) (lf 7315234859)) (lf 8560262142083443769540) (lf 141302345490641)) (node (node (lf 18143619768341) (lf 3539285) (lf 18143619768341) (lf 18143619768341)) (node (lf 33538661720085) (lf 119861129461846) (lf 33538661720085) (lf 33538661720085)) (lf 14966972615) (lf 61030076801099)) (node (node (lf 6375596059) (lf 3473785) (lf 6375596059) (lf 6375596059)) (lf 68723570810925) (lf 118761685827734) (lf 1657386792527724592))) (node (node (node (lf 237585) (lf 3326223) (lf 237585) (lf 237585)) (node (lf 819750800901554310) (lf 1106032) (lf 819750800901554310) (lf 819750800901554310)) (lf 125907840344261) (lf 9298167940976811344076)) (node (node (lf 46732801122323) (lf 3178809) (lf 46732801122323) (lf 46732801122323)) (node (lf 8707709976289488486564) (lf 109963242962996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 120410416455883) (lf 7181475939)) (node (node (lf 88520954912905) (lf 3211615) (lf 88520954912905) (lf 88520954912905)) (node (lf 34638441930775) (lf 136354475212896) (lf 34638441930775) (lf 34638441930775)) (lf 123709085573325) (lf 68726792478797)) (node (node (lf 53328528793625) (lf 1106053) (lf 53328528793625) (lf 53328528793625)) (lf 9298010295745849426076) (lf 136903762026697) (lf 16712007896))) (node (node (node (lf 1679517) (lf 3522841) (lf 1679517) (lf 1679517)) (node (lf 92919941079177) (lf 13422960712) (lf 92919941079177) (lf 92919941079177)) (lf 5839118407) (lf 52232909938719)) (node (node (lf 117110136316053) (lf 3547567) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452263) (lf 125356540198966) (lf 16040452263) (lf 16040452263)) (lf 7315529805) (lf 1603340847750348836)) (node (node (lf 120407194820755) (lf 3359079) (lf 120407194820755) (lf 120407194820755)) (lf 31339772813337) (lf 1744981) (lf 139104127639725)) (node (node (lf 2886000675) (lf 13422862408) (lf 2886000675) (lf 2886000675)) (lf 12819341489) (lf 52233044189211) (lf 1711436585126035516))))) (node (node (node (node (node (lf 286727) (lf 141304224522429) (lf 286727) (lf 286727)) (node (lf 11208532131) (lf 14630469637) (lf 11208532131) (lf 11208532131)) (lf 17248526513) (lf 12765570287955624935450)) (node (node (lf 647185) (lf 3522845) (lf 647185) (lf 647185)) (node (lf 128104447385737) (lf 14630469649) (lf 128104447385737) (lf 128104447385737)) (lf 118211393151171) (lf 105784551419033653416149022)) (node (node (lf 1237015) (lf 3260741) (lf 1237015) (lf 1237015)) (node (lf 62125695672361) (lf 109963645616186) (lf 62125695672361) (lf 62125695672361)) (lf 14027432139) (lf 129757943210180)) (node (node (lf 1946378261) (lf 3539303) (lf 1946378261) (lf 1946378261)) (lf 31339638497305) (lf 1531274456545771588) (lf 1067481769849749676))) (node (node (node (lf 1089541) (lf 3195139) (lf 1089541) (lf 1089541)) (node (lf 99517145063587) (lf 1105937) (lf 99517145063587) (lf 99517145063587)) (lf 6644359235) (lf 68725718605853)) (node (node (lf 927837191354318982) (lf 3408169) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102815948431523) (lf 100065759117336) (lf 102815948431523) (lf 102815948431523)) (lf 128106595147973) (lf 53332555735073)) (node (node (lf 118209782161559) (lf 3457357) (lf 118209782161559) (lf 118209782161559)) (node (lf 3959840787) (lf 13422690376) (lf 3959840787) (lf 3959840787)) (lf 5302214727) (lf 128108474212521)) (node (node (lf 14832378013) (lf 3359091) (lf 14832378013) (lf 14832378013)) (lf 11584834534455804051482) (lf 52232641470487) (lf 909359))) (node (node (node (lf 1368199) (lf 3178765) (lf 1368199) (lf 1368199)) (node (lf 3691323431) (lf 14362001415) (lf 3691323431) (lf 3691323431)) (lf 55531042086981) (lf 139103053766869)) (node (node (lf 5570224147) (lf 3391797) (lf 5570224147) (lf 5570224147)) (node (lf 7315234853) (lf 116559507521576) (lf 7315234853) (lf 7315234853)) (lf 8560262142083443753096) (lf 123709890961569)) (node (node (lf 31338296188949) (lf 3490135) (lf 31338296188949) (lf 31338296188949)) (node (lf 11363464596172608667668) (lf 136353804124246) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 53331750412361) (lf 13355938164155175485482)) (node (node (lf 10805829783) (lf 3375485) (lf 10805829783) (lf 10805829783)) (lf 12685107357) (lf 136903762043093) (lf 2039929))) (node (node (node (lf 368669) (lf 3227925) (lf 368669) (lf 368669)) (node (lf 31339370061863) (lf 10200743953) (lf 31339370061863) (lf 31339370061863)) (lf 8412670170696942895236) (lf 9298167940976408625308)) (node (node (lf 83417800140907063963435012) (lf 3440955) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228243499) (lf 125356405981236) (lf 4228243499) (lf 4228243499)) (lf 129206509461699) (lf 811043)) (node (node (lf 972865490711134344) (lf 3408225) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 11437260579666835947542) (lf 138553766936676) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 1008921229187940496) (lf 68727060930637)) (node (node (lf 123705863954585) (lf 10200743941) (lf 123705863954585) (lf 123705863954585)) (lf 4228309039) (lf 136904298930329) (lf 2072763)))) (node (node (node (node (lf 548899) (lf 901182) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 15301640197) (lf 1351717) (lf 1351717)) (lf 140750240579760) (lf 14832853195)) (node (node (lf 385055) (lf 3277089) (lf 385055) (lf 385055)) (node (lf 1044928033423917192) (lf 15301640209) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1646665) (lf 123710025162911)) (node (node (lf 47830836387863) (lf 3342663) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879702701) (lf 123157785346106) (lf 11879702701) (lf 11879702701)) (lf 14027432133) (lf 1062977070777794724)) (node (node (lf 4093911069) (lf 3457387) (lf 4093911069) (lf 4093911069)) (lf 11511025036863824265240) (lf 1531274456545656852) (lf 7584211051))) (node (node (node (lf 565253) (lf 3293443) (lf 565253) (lf 565253)) (node (lf 125906229436579) (lf 11274616839) (lf 125906229436579) (lf 125906229436579)) (lf 13624713411) (lf 68725987057741)) (node (node (lf 401425) (lf 3522857) (lf 401425) (lf 401425)) (node (lf 1053937981860438178) (lf 117657945423896) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 128106595147913) (lf 1585320401457250336)) (node (node (lf 118209782210711) (lf 3227987) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339638579221) (lf 119860995244116) (lf 31339638579221) (lf 31339638579221)) (lf 7449731143) (lf 128108407095464)) (node (node (lf 8117414157133615939732) (lf 3506547) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855787295844155546) (lf 1540278906820018198) (lf 62129856946257))) (node (node (node (lf 79790579942186610048679940) (lf 3293453) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88858040197222780681601030) (lf 15033171975) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 112713432342723) (lf 123709890928845)) (node (node (lf 10403094675) (lf 3522869) (lf 10403094675) (lf 10403094675)) (node (lf 11611234469) (lf 125355600674856) (lf 11611234469) (lf 11611234469)) (lf 58829979639883) (lf 9445746397716005191888)) (node (node (lf 10330428900450345598984) (lf 3440987) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12617949332) (lf 128657491050586) (lf 12617949332) (lf 12617949332)) (lf 62127843418185) (lf 62129722712165)) (node (node (lf 12819095707) (lf 3473789) (lf 12819095707) (lf 12819095707)) (lf 12685058221) (lf 123709622509721) (lf 25233924152))) (node (node (node (lf 1286289) (lf 3227927) (lf 1286289) (lf 1286289)) (node (lf 89462576903014139050622984) (lf 12080021521) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 43435608825923) (lf 53332690001999)) (node (node (lf 99516071190675) (lf 3195197) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449600047) (lf 138550545711156) (lf 7449600047) (lf 7449600047)) (lf 1679437) (lf 59930162520133)) (node (node (lf 50031738724379) (lf 3514795) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015642742935) (lf 16643981424) (lf 105015642742935) (lf 105015642742935)) (lf 5704933395) (lf 110016382146554406048989228)) (node (node (lf 15100813465) (lf 12080021509) (lf 15100813465) (lf 15100813465)) (lf 12819325103) (lf 9150593986187843240088) (lf 138554170359994)))) (node (node (node (node (lf 1597573) (lf 7382745150) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 917509) (lf 29140078370853) (lf 29140078370853)) (lf 140750106263712) (lf 53332555817045)) (node (node (lf 1433745) (lf 3457315) (lf 1433745) (lf 1433745)) (node (lf 32438613270563) (lf 917521) (lf 32438613270563) (lf 32438613270563)) (lf 44535120437257) (lf 1008928926708973726)) (node (node (lf 84022336846697872777953286) (lf 3457353) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691421747) (lf 136351925076026) (lf 3691421747) (lf 3691421747)) (lf 15906480325) (lf 7449665575)) (node (node (lf 6241624093) (lf 3342701) (lf 6241624093) (lf 6241624093)) (lf 34638710399027) (lf 121510330671253) (lf 7584211023))) (node (node (node (lf 1613957) (lf 3449251) (lf 1613957) (lf 1613957)) (node (lf 125906229502117) (lf 12214255623) (lf 125906229502117) (lf 125906229502117)) (lf 42336097181763) (lf 105180088500219139439820828)) (node (node (lf 1450129) (lf 3260715) (lf 1450129) (lf 1450129)) (node (lf 1417261) (lf 128653061865496) (lf 1417261) (lf 1417261)) (lf 128107668971721) (lf 123710025212065)) (node (node (lf 7896026205551489900678) (lf 3424597) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 33538930286629) (lf 14227996756) (lf 33538930286629) (lf 33538930286629)) (lf 14966989007) (lf 61030211084331)) (node (node (lf 6375612447) (lf 3408249) (lf 6375612447) (lf 6375612447)) (lf 68723570860085) (lf 122609976533143) (lf 13577312605488510795824))) (node (node (node (lf 6198790635083801870468) (lf 3244303) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100617059360931) (lf 15704342535) (lf 100617059360931) (lf 100617059360931)) (lf 125907840311491) (lf 139103322218653)) (node (node (lf 46730922074131) (lf 3473719) (lf 46730922074131) (lf 46730922074131)) (node (lf 12684992677) (lf 138549740404776) (lf 12684992677) (lf 12684992677)) (lf 12175328519692063703115) (lf 9445746397715736690848)) (node (node (lf 119307280507029) (lf 3277149) (lf 119307280507029) (lf 119307280507029)) (node (lf 1499191) (lf 125359358771296) (lf 1499191) (lf 1499191)) (lf 101553901283135817486237712) (lf 68726792478821)) (node (node (lf 14966841503) (lf 57349) (lf 14966841503) (lf 14966841503)) (lf 16980091037) (lf 123709622493385) (lf 140754200363224))) (node (node (node (lf 1417349) (lf 3424537) (lf 1417349) (lf 1417349)) (node (lf 10920724719606218145800) (lf 12482723857) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 5302198343) (lf 6510338079)) (node (node (lf 117110136283283) (lf 3277119) (lf 117110136283283) (lf 117110136283283)) (node (lf 11745452199) (lf 117659958689846) (lf 11745452199) (lf 11745452199)) (lf 7315497035) (lf 1603340847750594628)) (node (node (lf 10404368998033204142098) (lf 3457381) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104465886920854) (lf 6107586627) (lf 130307900350669)) (node (node (lf 2885984291) (lf 12482723845) (lf 2885984291) (lf 2885984291)) (lf 105015911309487) (lf 1794139) (lf 208915598770236)))) (node (node (node (node (lf 1335443) (lf 17249018081) (lf 1335443) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 16912449541) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 5570601027) (lf 51133398294605)) (node (node (lf 1695879) (lf 3309861) (lf 1695879) (lf 1695879)) (node (lf 10994520702001000833058) (lf 16912449553) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1477220814650114056) (lf 1843297)) (node (node (lf 100615582834835) (lf 3244363) (lf 100615582834835) (lf 100615582834835)) (node (lf 3959873587) (lf 119860189937736) (lf 3959873587) (lf 3959873587)) (lf 5436465227) (lf 196819963920422)) (node (node (lf 12684861595) (lf 3441009) (lf 12684861595) (lf 12684861595)) (lf 34638576115755) (lf 120960574849172) (lf 7449960495))) (node (node (node (lf 319495) (lf 3383707) (lf 319495) (lf 319495)) (node (lf 1368103) (lf 13422362631) (lf 1368103) (lf 1368103)) (lf 55531042021443) (lf 123709890977997)) (node (node (lf 1812111379) (lf 3211569) (lf 1812111379) (lf 1812111379)) (node (lf 3288703013) (lf 98967321215016) (lf 3288703013) (lf 3288703013)) (lf 7969930299079227113608) (lf 123710025113761)) (node (node (lf 31337759301653) (lf 3359063) (lf 31337759301653) (lf 31337759301653)) (node (lf 11363464596172608782372) (lf 123159664394326) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 16040714439) (lf 61030076801067)) (node (node (lf 4228112407) (lf 3506553) (lf 4228112407) (lf 4228112407)) (lf 68723570810909) (lf 999917878962077846) (lf 811091))) (node (node (node (lf 368657) (lf 3490067) (lf 368657) (lf 368657)) (node (lf 1384489) (lf 16643981319) (lf 1384489) (lf 1384489)) (lf 125908377215173) (lf 8265136760400524181660)) (node (node (lf 29139004497941) (lf 3211577) (lf 29139004497941) (lf 29139004497941)) (node (lf 1433647) (lf 116560312827956) (lf 1433647) (lf 1433647)) (lf 120410282221763) (lf 6778806339)) (node (node (lf 119307817394325) (lf 3277151) (lf 119307817394325) (lf 119307817394325)) (node (lf 34638307680295) (lf 138553498501216) (lf 34638307680295) (lf 34638307680295)) (lf 123709085573321) (lf 68726792478765)) (node (node (lf 53328528777241) (lf 139269) (lf 53328528777241) (lf 53328528777241)) (lf 1564735) (lf 119311307448473) (lf 140754200363224))) (node (node (node (lf 1679533) (lf 3162395) (lf 1679533) (lf 1679533)) (node (lf 128104447402149) (lf 14227767313) (lf 128104447402149) (lf 128104447402149)) (lf 98530627489893313900199942) (lf 6376087631)) (node (node (lf 117110136348821) (lf 3457347) (lf 117110136348821) (lf 117110136348821)) (node (lf 8781505959783715651750) (lf 128655075131446) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6241755205) (lf 130307766132933)) (node (node (lf 837756402579759250) (lf 3408231) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279136309) (lf 51132995625029) (lf 139104127590605)) (node (node (lf 3422871587) (lf 14227767301) (lf 3422871587) (lf 3422871587)) (lf 12819341473) (lf 51133398278171) (lf 17249050861))))))
set_option maxRecDepth 524288 in
private def p2460512 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aaa642c02f00522f7c2de86690fba11b464289fb0aa6127c3578d4399ee2452642c13b0e5227ac1c0838713e632144f74c33940630cc63dc5cd0b8e174450589ff13f631ec6a0c935106a338a63dc02f005631ea69fc8c7126a0d0c69ec7c30b15338e4898ce298671f6c5018107005e00ac0148d3d0b9a171c2e88a0b13fe27ec40d8a1f1866285a69ecd3d07be280c083802f005a00ac014881f1036282c50f8a171a5a27fc315858f126a24dc41a883710ea229c4e681510ff21fd40ed83b10ec2283c3ee840d0e4a0c0413c89ea9a5b34b450b4d3d9406041c017802b0052207c40d8a0b143e285c66b85c70ba227fc4fd8c338c56154c2c78935106a244c4b3849b18661aa269dc6690b81335e017802b005234ec4fd855319ae27fc315858f126a20d4489896709361aa423686690b7d34ee017802b19ae27fc315858f126e20dc4e687f50ec2283c69cc7230fb934de18b8342986719a46194d3593f634ce2a984a29a63041c6364d2f8cd21aba683c42d091122be6838d22907b20f44574d2d97be34ae3348cb4915326ec4544d298f4a2032693cd1d0ff134966258bea914b229413a4d23805e00b460b4d2188be1c1a68fc23f04e934765c088c89a372e0449b4d198fb21ca439289fb142e283c23c8d178f22345636d87189a271b6c38e4d118276244468789ef070e27ac5fe87d89a1f24441ba83730fb60fcc3ec8bfd198727640178029004e096400f8207069a0d441e88cc302052ff601780290e522ff2686cca913fd342e36d87910e3534261f683729a0f33744534d058f4e203a681c49b13f534063368cb499ff00b4015802902a20d1c67ecce710e933ee17d80a699f3163c2a989370d6233de41b896899eb1e5c3cc809299e724ec3fc883b13a133c643d8cef907626fc3e64ced8cea33ae3578ce98a4a2032656c02d00521ca46564ce79396231a672c6691019338e017802919c3128c2a98a1699bf1a242dd4cdd939625ca66dc9bf19b325bc43d4cd798d62f7a66ac79b0e41334e22d859899a320dc4dc487f938621fa667c729048e27aa666c83713721f2a665c7290fb93326049817710aa22064e28880998f0f7c65f4cc5805e00a465487db13fe330e2ee8bfc99831d845f44cbf8ce2204265ec4591977136c2194cb9942e32de3388cb58f222032659c3df102132c63cb880c995f0f4c2084cad84ea27aa655c67b102132a6017802b1945329e4de8bc90e3532962308080994715a42c548ab907222aa650c7c5118a27544d34c9f88aa166264ec7810101326e315858e99331e9464bc6751019325610482ae99271f3c3fc8c91936e323e4e589c8991b186c645c83513921fe2644c5cd103e1f5a643c5c70fb932164ec802706ea0dcc17d8259003e081c1a6835107a210040818c838b8e1f6a640c8c7106a229c13a4bf9805e00ac5fc4c7f8ba21f5a63ecb9d118931ee2c786170c56281c3f28a1e98f325cc38d8c77906a25fa63ac66d102131ce33485ba980b301413a4c718d261702637c9ff0b8631b62dd8c6b8cd22042634cbf5067d319e4078c6590aa1e9c0494c63907a233a630c93518bf20d462ec9b70f99316e1ea808098b300b40158c578f9e26dc4e588c7068531562c58c53907624ea628c9730df5313e40d87da989b1bec625c58b189325dc4d18938988f0d0c622c93b188725bc4664c41922630fe4e58934987b0d0c37d8c3b977e232a61cc7a5101d30de3718c358f361c62619c46d0b8130c63c8880e985f0f0c6164c238db6308a616c235069930ae3b08a0e98531f4c613c719184b2fb44da4c23805e00b437d8c2197a61f3a60fc7bb183b26e44dd899e9837186c3fc4c1988ee1c6260bc6db0df522864d988a0982b206c3ec4c13874a238e41f88e287ef27844ec83f907ee029a608c0930a3a029a607c83f181b26d43e74c0b86323026016802b0685301645588391809301e22f84c6980b26f43e74c0390762462600c47d0b5614c438c490d936624325ffc6e30f892ff64fd8479093d19e62b8867917f711f42d54bf98ad6162a5fbc5c50b792fd63e78bd197a2231a5f9c3d3082d22de4cc88b697e30c641db833e97df23145f6c9d512f92fae22286fa97d31b6c37c4be78bce1f6a5f2c7670ed201b25f1c3cf01012f862b587c497bf171c2dd4bdd883a13cc269844b17b7246c4e1890097b31c2c384851708c52f5e36e874f0e852f564e3898993aa26225e9c97317a3272c4db4bcf822a044c5c54bcd9566038c5724bcb91ae2f264d18982978f034c2c44bc5841e1c325e1c0d306852f0637b8bbf907225da5dec11106cd2eee1238364976f2edc49f4bb9906a231c1a04829905203744138010976f20fc4994bb58e1a1c1c3928238972720fc5c94ba1802208745d0464b8c9602025d9c5d30b792ec64e2888a975f21545d6c06d175720a44244ba98f1a1c6a5d3c82501ba2e964118010974700445d0c06d1046270c4234b9f8f9e0d944da8b9d93aa23425cdc0930aaa2e565ca8852973324fc5cbc83f136a1f225cac9c312512e4e4be87188ef71df43bd808097230f844074b8f8f962d725c6c44516412e2e125824d171300440498827138a21525c3c829170b21540494b838fea2e0641b89cc96ff1f143e589a713aa26d25bec1270b792dee07b859c96f3089c1a84b7781fa16725bac2350e15) (ReplayFast.packedGroup 6 0x86c538820f1b630f4c1a64daf8dba1d6422386f69b5b23444ea88729b57034c1a84da988f216ba6d3c7570fed369651289e10152035c0708ba29b47091c1b44da1863e1f12639cc730fed367e36e8d9d8e9e1bda6cdc5af09260532413c9c5104d2ebe5d780929b3304442d74b93952a1b7454c874f0f1a25cc10780b701661bdc5c98a9d0f9226d441f897d0e36365e11f828a9727365c53e84451502171c2ec8a85151a11e42a987b31726266a6cbc0b701661ca41494d958e8e1d0c27b84d29b27037c1a04ca381c6328a5cbcb9712f936463cd871a9b1f211c0364d8d816e02d41bf840d07da29d26c5cd690ff1362664887cc97072e0c4dc4d878f922a726c2c5691b07038c2c44d81888a1bda5c3cb8710912e961c587cc904b20945d24d7f8f9226d46bec83f127e35ee23c85aa9af31d5c3fa4d778f92038c6bac9bf18a616226b9c0e3068135c62228d6f8dee2e0c4ba4d6d8ea235ae3fa8d699a1a27226b3c4450dee31242c34d6585320a74302860302de05cc26884cd17452ece0938bb29237270c48d4d63885e14242344d61840e0d4262dc3d718b5357e0f686570da505e60bc86129abb14542314d5b96ae17345a04d599ab22c842e68b1c9ab317442f18b3e9aaf14542344d55816a02e45428a8d0b9a1b5a6a9c387009a05426a8c7e50c9b19b45a944a98b7612a42e0464b8c9a192a6a7c1ef02cd35361e9834e914f229c4634d4b8b9216f26a4cbd30f91315e1bf8c569a5b34b44ff4d41906a259c3554d3f84a20a3a69ac207069934ce12983749a5b34446544d198b16344649a8d0d906a340e4db87c899f333443e449179346245a41cc917107226f43e44cf18d1a338624285be99731d343834c7987c232fa1fbcc3f136d000650d800119c10e4611f837480030fdc50d8001020e00bc016802b00520e4440f881b1416287c50b8c7913e634244fb8319076e0d1446388cb106a20e4489897719f234d263cc37b18f227aa1c8c06313ce207c40d8a0b143e285c1c88a030ce233c43ee439180c6279c08dc5d50fb9000650d8cb907ee018c00089d71a06046c1c8886b13862372681ca1706ba30c267cc72318f50fde50d83f719c3018c4f38cf9140600bc01487db0bd2179c68189fb19c2282a681c5e11a1933e603189e719d317543ed43f7943632e41fb4ccf939a1fd2642c373115f0f7c61848a79396229a1fbca1b190a27bc03189e7020e280c2ea8d4907ee27fc6678835122600bc01487dd142e22bc69a4ccf805e00b40158d3e87ef00bc016802b00522f7c2de87dd08da14f445789fb093e244c41a88c706860fdc18b89f2915f22bc11f8ccf06ea27ca1fbcc0b13ee0fdc1b949439376250a656c235051d32166568c850fb6018c4f385e10bd2179c4ff89fb19d2282a671cbb70b55335e4ea893e990b32b403189e7020e27844ec8027103e206c5058a1f142e19c467887dd190a27cc66b89eb19c627ec02d816702ca076c07e8cf913fd33c62f085e913fe27ec654862b0aa624dc67b86a899d335046544ce3848e22ba66bc7251996283c4fd8d2319ba338a656ca0300c6279c2ea87db0fba041c40f881b1416287c50b8cd707be34b41b989ff13e6326c1b18935115e20d467189fa98f31c946188a0f06c61b6c3c88c791a452ff65f68970915f1c8c65688af141d018e083806302222ff44f948f781260fac42c899911ed23be4e288ee97632ec44aa4c5f8dc622b623c871880c7041c4568a1b00c633a44f9838b18be231c6058d0913ed33a64568a1b0716315e016802b062e315a637c22f04b130ce24384571975018e03189f3020e2ff61b983df101e1e4450b495b90d6270c44447d18a4633a2031c9ef0fa200a401588ad14360e145018107021a33c40a881db00c6277c3e689b7137a20d441c8935122e30cc40788110a622ff450581e3111220944ad868717f231ba619c3df07c227dc1e184108fa322b450d8a03020e30cc50f881d1416285c1c287d1005600a44db89bd137e20d441c883b126a245c43d815117fa32d267ac3110819330e01780291a65326e017802b193531ce1d8834c98a30f0c1a64c33805200ac4568a1b070a1f344df883b10f605444de8839122e0434083806313be00bc4eb8c331416078c4448a17104a214c628880f101a0f9c0498c730a5a148c2e58d0298a3277c4eb8cf4986722b43f8869f10412ff6017802b005219a435286a30b1e27fc2dd85c10b8a11b4681485d92c620ce049883310b922b661988ad1972330c4f7838713d600bc01687d917fa1c944898a0f106a1b6c6284cc3820e30cc08889f3115a32e4688883f0fb604ec6638a0b0bb227fc4be83731a320fcc1ba8ca9126a20d44898cc29a1f0edc1d34cc58aa61aba48cc97d13aa2442456c107186604444f98cb9115a27bc68489f7063200b40158343118e233441a883b122624ec66248ad986604444f9810719721f6c014813b005a0dcc1ba8d0f07e608fc41f897d1a3227ac13a88ad107624646614cb99972352640f8a0a998f331c1b94d4787be0dca642ccb306e531ee6918a0e9867280c0838c330286321463d87da99c324d441a891319c1321664285cd0b8e174450589ff13f633e6017802b1036287c50b862b19f1351649a89cb12cd3216017802b103e206c5058a1f142e32144ff862b0b1e24d441a896718e6)) (q (ReplayFast.packedGroup 6 0x2a4474387251d25396e3b08e5a9d272a64749872e9d6b1b8c74c4eb3939a3ac64dd89149d4f301c3e48aa10c2a26dc4e589c90ff20ec40d880b7016a10341ef8ea69ccf0f7c7334eab94ea06c475583e11d513abe0c786aa9d5b1b8c3cd8e289d573a9c0d84ea98fda29e2753c80f0f363a6246dc8fd11b53a963838a909d4708d41454ea18db61d846c04e9f8ec21fd274ec9cb13923a6e7358e998fd22a5274bc3df101d301e3f281b19c9202e405a806f00e606c4603865f0cca200436b4e8997922512614c5b908da30a2607cc0f12f9301e6038651151a2a2433687e31bc3378454a4e7d816e02d473e4c07980e2a440d88a891c9218545508a990ec21fd44e689bb13023a2454285b91d2b11b468b4e8f8ec235aa744ca991cf319ec65a4e5b8fea27344dd89811a2d393e3c88718980f06c473c806f00e6198c3328aa11d12392430a8e95153a301c5388e190f9626dc4e589c91cc629e47478a98980f18547248a9d154216e404b807101322a643d68c07004610c43e48d6d136e2a544e587eb13920ab43fa874d0e95301e4f28a290132122422f8c070b3a1c9c07b80fd14da0094534822f071a396c1a64e199c9e386453a4e95817202d440f86d69d27025c04a8a29013212243c88021004604c43ee8725101e0964748c3df06e13a3e7358e8a9d13392405c81b1016a01bc0398e790cc61b5c7448e8d903e2a72745c7eb15293a265428e7915122a842b8867b0c2a2a646b687c9152a26dc4e589c9129a1fe430288110fd60e6c53c4e878e46301a73cc8011cf13a1621a8e149cf306c45448e491cf22a62603c0b90166301a73cc0b9016a1b5c6808a8c9ce31eec70dc9a3134138563e483f70b0d310e336880c83632a24724806f00e606c434f86c51c2a2a146aa85c30b9e2a0470d8664927724ec62183409c372a745348e790ad6185470d8e709d0711e468a4e818e9e376270aca890cf6385273fc3630e3d215e42b8092984f309c3e44e7d87be105273cc38b1ce32fcc5384e1583621b147254ddd820e05820d8ca89016a02cc0378073151a197c3318ddd0362058454686151ce22a742ee85c714fa2a1433585711c2939d623c8e738b5625144d189830e3139c654686151ce2171453e866d1ce539c654687c714d22a142f9848f1ce226ec4b48cbf0cda20341778571144a02a435586a903ba1f44049885510a627144e1891d125239e44db89b5139627544a6893f0c0616ac27884230aae377c26a41b1820e39d43368a250152185409d85c9150a15c42d68941127e272c4ea894d12ca181435586a9197e20340c281b10fa20bbc73dc09310b2266444781e09ceb19b40838a691cea2a142b885ad127e27544da8e79153a02dc05a8cbf07be206c20a4e79816e02d465f8ba507be29c41e9840c9ceb17142e38e7514f939de40883df081939d654e8e738c2a38bc54c4e7193721f22737c3e1102139b64b486b092db25bc4b64e6b8ea21fd25eacbd50e8539a664887fc9ccf041c1b34e65816a02cc2f08e4c9cc70edc3fc4e6199ae259241fc97d107e271c3fa4e5f8e9a391a41ac83513921fd272ec7cb0ec22e0a72dc3b1192539665f689c69caf1f0438d4e5593aa266a729c3df1ca30ec42064e4f816a02cc1bf838514e229a42e48e4d81fa05a2725c0b7016a32cc20a4e499a562a62723cb830f9539161f68a789c87323c4b34e4192e62fa271fc78d1c7b1b8c38c4e2f9c5e389a71dc0d31c6d352e0938d4a9c730c742bc87c49c6f10d42ce4e3584362fa2719c5d514d138c63a686f69c5f33dc3e44e2d8ba21f72715c0e3068538a6123871a9c4f154c3544e25848e1f1438d8c7798ee26a2711ccb5153138864dd88d49c3f26ec4c04e1d816a02cc70b4e1b81c635d66ba87ce9c3302d4059838b14d2385e093816697e702dc05a8bf29c2b2a64709c4790aa616ac49f883f12ca1aa246cc94712de2362708c83f134e1f12707c941139626a26a0cd41126938362b48479088a16ac5db85869c1712fc23c8a7c99ef33dc4dc4e0987621fe241dc83b127637ba671cce31bdd381e21a821b182d381649f883f12ca1aaa701c38d0f9d380666b89b49bff31846f74dfd822216b2677c5ad19de251a6fdc4351b861fd26fcc4450b0d37de2b485869beb19ac3544df398fa0d9a6a4cd4917d537c63388dda9bdf15a42c44ded8aa61e343d94deb83ba1aba423c06d09a6246c4234de99a921be26f3c7d317a61be26f2c56916fd3776039806f1bb9378e3368dda9bc32a646efc78f101937762c9865e9bb71e6c4064dd98dba1be26ebcd81088a312a6eac37514e9374e4b886f89ba31e3c6e74837906e25d437c4dcf8ce220326e6cd1b0ff5343618f8bba97272a545c988351a1a2a744ce8dcd0fb2207c5468a990e9e1e3c3d9880d0aa619c453e85d11509373654a820f0dba2e4c41a897f1a1a2a746e68a6d043629c405b80b50faa105c1e98aa1172620d44ce897f152a2a643ab8a6d0dba1e3438d82610f69373605b80b3051608fc5d48a9897032e044ba4dcb8aa61eca6e4c5530f79371e05b80b3052534366868b929b8b0f2453c4dc38c2a167a6e0c0fd06a536fe22186f69b7b1f9c5504dbb951a36e631587f49b6f0f4c1a94db3848e1c725c9cb9314da086c53889c9041e2a546d98aa10eae31ca6dac56d0ade2e8a6d9cb9314da) (ReplayFast.packedGroup 6 0x172c2dd4f518a1a1e227a7caad1e322bd41c287910f9626dc4de89cb134627244d08f431e713d363948c7e9e972cbc6f18b349e8f155c5cacb9501253c26599828d041e1be43a78f0a92e73ca43f3882091831e4436d848f04be26dc4de8f351396268c3b1876512e626844c18d0b1a2e08fc126846d0516083c37d84350836112425f89050a8626cc3dd88c1061138e678c8af5165a097c5228a7f13fe290c5408a01020e3ccc3768727185e2b7c18b8e2d167238e41bf87cb136e26f44da89cb1346275446389a111a20d9c1b483e907ce08fc1258f09155a1f9c59d8f4706022cdc7a4c7910f6a1eec3b487d1012621544e2884911362f9411080df06853d1e207828d0762083c19f4f098e4e04942e9805502420a4414783110452029c01284851e1138e63938e2d16723c6457a8c2f15be0c5c0838f47155a0df43e589b7137a26d44e589a313aa26a44c188d106ce0da41f48b3715ea0c5c53f89ff14861e443f687eb165e2cd4371871917fe377c71c852d084a2e2a7a3cc2f15be1c9c2e980550fba2ce47a0c37f0f960c5c4db89b51396275446388d106d208fc148828f0816083c5e181689e7f114c3834f378762101c7a04f339e322bd45998f3316723cfc79b8aad070a1f2c4db89bd1396268c4e489a10fce2cec59b8f458f223d0e3b087b50fee0c041d8840e9e7f2ccc7998b2d1e6e3cfc59b4f41867e083c1464f3f96723c6457a8aad070a1f2c4de89a313061e4468b846d0fce2cec3f88821101a3cf62e58f3b8cd216e279bcb3716663ccc79b8f398fce2cea79bc79100aa2ce43b087c91e6b1b6c4db89bd1396268c4b989a113061be43da871b041e0c046cb4f339e3e2cb2798c1c5033607c2797c45d01013ca602a81ef0bca059a787cf0f0e313c8e21a8543097d3c667918b2d1e322ce477b8f2d1e522cda796c7250fb13ca61b8823f1e322ce47918b2d1dee2ccc685897f1396272479487d89e570ec43fb4f2996660dc4140840f1e4b0ec41e48b3b0ec21fda791ca4515022804684812706e208fc78c8b3904aa094c09780a7025a009478f8b1b090e3c8c2e68b311e4a1f6440d8b3716761e443f58b350dc63b6c72a871a9e4f1ecc72ace5512f93c963ea8281082a103c0d281f09e4716e43348f21996a2cda78fc7291c591f7e39487de9e3b0f0c1e381049e37121c2dc4f198f9226f44d1898306e208fc786871b0dc63c2a78bc4e708653c5639387069e271b8c59a4f118ae22cba787c7bf0b5d3c363cd8f0b8fd62cd2784c45309853c1e3f68b2e9e0b1ed4781c7f71e03323c4ce4eff847e041c1bb4efd86fe2b7c3c2c3c308191e0e3c1807f0f093bee18480931d8222f277cc6f90dfa1b7c2244ef7903e2cdc77accb716613bce3f18b349de30c7c1f083a69ddf01f403d87869ddb074c0eb8bde9dd711e4773cee70f913ba63e68ee79c0216c2757c9cd12d218c475787f89dcb0fa434288109dc7196c32c80809dc3195432b80809dbf19bc35785210b553b7620083709db7154c3c68ed98ea21eca76bc7cb184a1c7276ac351069a06a40814ed387ea048c1b94bd997b23b4601b870a9acf1b6c6b34ecf93521f12766c4910d5136861148708934f27544d38da099f7011c67d4ecb806600dc2ce4ec98ad637e2763ccfd06813b1618c831715e12f862e3859a978311145e08be09877086c61d8e349d8729840534e0f9b42383c6fe4c7788f21f1463b87189d83270c4294bc1978226b261dcc3b067d3afe21784ea9d7b2d4c2ee8b1e97fb1c645fe86f69d571f1470785aa9d4b00cc01b859e9d3b024c08b8859133221c2720c9cb1c813a6e18c833e9893161c62486fa926b06c43f289349883111424c8c410b0d382e3b286f898df04f46f74935953206c46378934927f08fc38e4935954206c430a89351d3a25fa49acc07126a29f423c8e9b036124d630a8c07154224d449f8e8715221b6c3b08e0b12ee10d46b74e0b95421d8436d8615107e1c624bbc0b9016611b4705493f954206c449a863d151a301c05b80b50c2a16442f085dd14d229f42a98479127e1efc4bb8c6f0e3225fc4e589c90ff20ec420b4977816e02cc3ea8977139a26ec48a898109421c74026823f1d5525de3fa874d0ec23a9249fc9350bba29f46038479036218f454685530bc229a430a893f08f23af249fc97d130627544d189651222251425085af02821ac249acaa1180e06c472480b9016a01bc03986151502199c2b4893f0dae179c2f18a6914fa11e44bb8a91153224d475ecc6f1d373ad438c483b81c620ec4e84c6f8f1a3a6249ac569012e28a44bf89831396268c49a89450b1216bc06980e3020e04445388a7506ea1f641a8872518dd25de22285871272268c4bb8ea1153124fe60385a3017202cc51480990c2a1b1454c893f14fa3a6c54886db0ec2396c3fa846d139a12fc4dd843512ea1bda74dc723098e1314229848c927f2a643c88c070ad206c430a8479127e27544e38e9a927f24fc4be85af0e3e203c083823f06c60f7c1bc8a749d0f17747434ebb8ec2111475cc7f51a36161a49bc9bb126d3ade2d484a09d570a445364d55937625d2603cc071aa93a9e4dd88769aab35547554e938f362e426aacea7153a3924749869f103e3552749caa1150a3a9c54e8e4900de01cc30a86670b8e2f7c2dc85c70fba387454c846d1cb6))) (q (q (ReplayFast.packedGroup 6 0x272c4c587450bf620327a2c1ab0da13cde3a6870c9def1d443fb499b8c362cba4bec9a1134625aa43bc8771dee1f6243bcef70fce2cec43b8b2d026a2c6c3928b33166e11e468b897f12fa272c4ea89c913363d1277bc8771dee2cb2783c31702220df41b488d90b612456647894091ab26ec48a84a090ef2cdc46a87d9026a3c6457a8b1b1e6a23543f38b3b1e5a2ccc6748aad1e0e2b7c43b8b3112eb17343ed48778aa60df436d87610f66267c4ce89bb139625d443b898113921be468587f70fea203c406833d0d460d8c0a54f0787863144142840e9e073c0c3d948d59e6a04d458d8f1915ea206c40f8b3716762cc42a98f0715be3cdc2ea8aad06fa235269dc10706d1235656f8af51636154c5228a8114023cdc2ea87d5155a016446a8edb1e15235618b8a7f13fe290c4cf899d1376272c46488d513022724407880d07ce0fa433a809310aa271469d8849047e0a3c1078343067e037c1de8be500da3d0631787f49e6f3cdc5998f3b8e4a1f7279bc7610f66267c4dd89811c713c1e40d8b3b103e2cc459b8c2f16661d843d9899d139627243fa861b1e0d3cd63c88b369e4b109438c4ef58db62cca71ccd171b2f11b479d880c904f209c0084d3b86d21c7c083846d1a76203263ec71f1823041c23685be9757186c7354905861201b45d588be918301b4224884b10f726cc482413785c60b841b241359e322bd46cb8c2f15be2304556837d062e1c9c09a8e391e5a2ce43e789b713962724463887b026e076c7ab841090f7123c12f8a7f148627fc4608aad1c72365c09a8f2d16723c6457a8c2f15be0df43e789bf12de21ec0888317136e272c4638727136a27544688369047e0a3c107833f076210440ed814f00a621044e1885306ce0bac63e8b37062229145408ef507d207a460841378f9e336c09b4f1d87623c260698340920727144814d97966604d44608b371b2e3d3c59c4d97826a25ca63ecf1915ea38e44608aad022204d4207841507620f0c0ed8adf062e0df44b98b390f9e26dc4da89bf139627544b788c711a221ec19f8369026e2e561078d9692e71ca43ec48c19c722cdc4608f291de9233e3a78b34918304d402a8e3914023bd42f281ef02d23c7420847178e523c2225dc0cf033a041225cc05502c109f60ed840c826b04d478c8af51c72097c53f89ff148609f41808b3709722ccc6178adf1dee2ce44b98aad1dea20747a48b3a897309f459b83011e322bd471c848f14fe290c77b8b390f9226f44d189a109722ab41c28ef50d3e207459d87611cba1ef43da8ee509f61f442aa8799172912e671c8ef7166e015425d428d8c361fd213ecf1915ea38e45408a0109721c9c6178adf062e23041d883c9078e10241e28b3b0102117479a83170e4e207c3ee8b310bd22ab4088837d18fa0a3411f827d06d21c3c469874d1e650a363388317051a083c19f88cf118e23f44e5894911a616c46e7871706d131f618b82930522083c11f833f18fa0da2460cf1915ea12e46178adf062e1c9c71c8a7f13fe2a04500840d03b63bdc59c837f0f9226dc4da89bf139627544b788c711a221ec09b82930522083c119823f067e0d0c1b481930222044c55680e903d6219c04089b309de212c03683bd1e7112e678c8af51c722ccc25c88c107620f0c1e4840915be2cec18b8f251e6b2ce477e87c9136e26d44e589d5118e234419f8f37041e08fc149836900aa04445564f259e322bd418b8b331e122cdc556876102220df43fb89cd1376232446a833f06d2083c11f828c91832ccc25c8f1915ea38e420681db11822ce43e489bf12de21ec09b8291166e08fc3e489bd1346260c68548c19dee38e225cc72916722cdc3e489b7139627247928f1915ea38e43948b390f9226fc4b7887b166e10340ed84bb026f012c02a8aad02220e140a741359e322bd425c8c2f15be1c9c0838e390b46291409b83110626101c59b8f35026a01547848b391e82179477a41379e322bd425c8c2f15be0c5c39381071c72168c52288c116720dfc3e589b7136a272c4ea88c711a20da411f82911e6e015420681c7026d230640f8b37166219c43f58ddf166912e646083110626101c5228e390b463c6479a813500aa2cdc59984b91e1212ea79ac01f01a20ebc3f582ae9e67272c4e487f69e3b033478e4f098bd21f72460cb3716661b6c25c8f191c72168c522879111822ce4797881d16761d847998135026e007c05087c904ba26f45df8f089e673c6457a805503de3cd477e87ca91831e4440f8f2e897338e43948b3709720a2425dcb390f223cbc3e4881d1e6a1d8459d44b98e522ce459b8f1915ea38e42d18a450f223cbc40e8b3b11821d845568137070a07540e387c91cba3cd430a84b909761b42460c72916722cdc78c8af514fe27fc02a81ef0bca3bf446087ca9e5f373c5984e39965a3c6457a825f14fe27fc5218a81140238e479986ed0e4e30bc7168adf16720c5c1bf8f530f9626dc4de89cb1346272446389a11eae103c208830106262cdc3c887bb0a863cbc5568f391e930dfc3e589bd1346260c3c88f59134226dc4e588c7062e203c1f483e71e913d6612586e70e353cbe39385d300aa07ac79784c69eaf2a0450083b107920f1c1e2833f16760204107845d0fee1d343874f538e4e2cdc71687e70f22208440686691ea53d562b086d09ea7) (ReplayFast.packedGroup 6 0x270c3fa49d988b2275627484329397177469c49c5859e08e24e1cb0f0c362c324ddc21917d1009650c8024936728144d949b1940226c24d7c9f5135d26b651089ac935728344d549a3943a268a4ccca15133125be4fe896e92c327c44b0495593d225524a8ca1112a125364f6894c929727e44a549479412251a053c9e5014d24c64f28930925f278c49740438062010a01cc9db007123ee01388fa80b700c402d40578062015a02cc03100b101460558050809f02ac02740538156014a028c03b00a1013e01d804e80a700ec02940a793ba029a00ec01d014d006e00d80a680330064053402594ba00924d9ca49004926c65228024935f28e401249ad94ca00924d5ca510049268e530802493332964012496f948200924b0ca3500492556516802492a32954012494d946200924a5ca3d0049251e5268024926328a4012492f944e009204ec09d0049026e04d8024809301240124047808e0092021c043004900e601c802491f72764012409f813e0092022c045004901b647d806c802323ec008409392c2024a417c961105d248e4b0892291232584448484d93322132418c999106120b64cc882c9243266449049079332241a42fc9b310bd20ae4d9882a913b26cc44e486f936621ba433c9b310cd21164d98844924f27144aa491d938a2472459c9c51165226e4e2889a90cb271443248f3938623ca458c9c3116121ae4e1886a910f26ec443485b9376216a47fc9cb1d9d23f64e5894c91cb272c472485993aa2162475c9d51295066647e8198819723f406548bb91fa23aa43ec8fd10f921464b78850912f25bc4a8489592de251a282c9a30a0910ae4d1842a8597268c1654205934608123e2c9b10f89224e4d787c4910f26ac3e24861935a1f122bdc9310af5217e497857a8a0b249c282442b91fe10aa165c8bb0595081644b820490b722541024859912608120ccc8870331032e43080ca90a3217c065409390b6024a426c859012501b6428806c9097212c0364831909a01b2008c831002120be4178010905b20b4008482b905600425e0c6dd17812ff636d8bfc979f00f45e74b8b807e2e2a411c02d10453b5e36d8ed69e171e3462f4cd58dc633526afc81d1abd046601e8118861702bc185430d815e0c320f0c0ad03c1078e05681e281d300ac07440eb805603aa184c0af0611088e0168222843f00b410f4221805a088208ec03d0239045e01e8116849f00fc127447f808211fa225c02f08952f760178bdc889300bc224455581621552028c02900a1013e014804e8ab302c42ac45578162155a029c02900a5039e01580e69c5b1c8c7164ec190362fca75fc5d51c39341e0248d069abb00dc6ae4d57806e355a246c0490919122e024848a891301242444467806e119a02dc04300b5159e05c85668acb02e42b245638172158a080c0330201040e0198102820b00cc0824315816e0c5202bc04300ad0166021805883e302d40f84131808a04c2099c0450265096e023825a8273011409c4463806e118a12ec04704b90966023825888d300dc2344465806e1192235c03708d508f601a823c847700d411d4239806a08e26b1c0b51e6112ee01984ba97ff142475f4be5806e358a411c6db0dca1b9c00882211046270c44c49c98cf6205a4dcc05502cd26a62ad84be9343272c4d48bfe826b04d41ef8f0d101d263e4d1898e909f213c3e6498b8b9616e24c1c05502d123264dd88c891a319ec59748c7936e21564e5898a90933d743d0809310aa27144248f570ebe1d74036487788a610ca427cf33136d09f62b88b2c826f03540a54135966e21dc59c8f1915ea04d458d8a7f13fe290c09b8adf06fe1f2c4db89bd1396268c4e488c713421e4413e83010f761ed42a48f3906fe0c5c40783e707d2024c42a89c510923c2c5f2427d8f223c6457a8877167204dc56f837f0f9626f44d18983134226dc4e588c713920c5c13e825f14fe27fc20783b107922cec7a187f71eb2213a09bc137166221dc59c827d078630bc2088b3303de3d3a09bc137166d214e7608092826f3c6457a8877167204d458d87c9136a275446889b9137625a44de89a3134226dc4e589c904fa29fc4ff8a430aa63d9456f831706fe1e443d987bb060204dc20784150792076c59d86af0cea3bf47ae88529ecb09f41e1840f06023d8e3c887ba9ec311e47874f5f858a2fa213ec27d166d113625084a3083611327aec6311eb70efc3fc4f578fee1fd41df83bd0c5e01b27a9c2ef05da0d9277ec3e9170f19dc4084853970e2f9214ac0df077e0d0213ecf1915ea21dc59c81351636097c53f89ff14860a5459687c9136e26f44dc89cb134626ec4e488c7134225a43c8827d103a2cec772880f101a0f9c341809310aa214c4e289c3109222f477e876117ca2ccc6178adf062e0dfc785c3bf13021fe213ecb311042154c33883c90f761abc180827c930306541a042959e720a543a88f0a852b21dc3f888210f222ce478c8af5052a0c043da899f137626044dc87cb101e0dfc1ad8adf185e342c599484f8ed21fe419f83410442065444f884f17c93d26036884f92c2213a77ec7f70f6a0b0418446cd8cf615c42d546c18f7e1bda14ac7eb166a1d4457a8295076210243fb8efd1b110a563f58b350ea21fb45978a45081a1b0436681ef03d216ec09880d10f9235b41d789b7052a)) (q (ReplayFast.packedGroup 6 0x3944904f95a0ae2cea61ecc3d16762d545b9866d1022416c6748abc987b0c647ca866d0cee19d45978a0714962a1c5a98c3d169a418c5c2885710a6240c4378ce915620e1c0718fcb20ca41646c18217127224f448b8c6306820ed46c787db0ba22c7c026844120d3153425150678f222e42832c0e3070e0c64351862d0c52363c1d98217068e23144668e1118a633642c58d5320c310842254fcb8cea19dc336866906321efc2b6856f1f96292c50388270422220454383190b460e1c071834320c2231446685d111c6314c66c8b1f0b1e354c026844103be05345d68177023a0ecc778506387c6203c3d18fa0a0c32a1c5258a070fae16ec2dc8723020e11b458f804d20661c7482ec14d10fa261a7e5ca871496281c33486a10d46160431686290afe417c7e5838720ba0d0c2e888cd163e33646a9505f8422085c6da505d8fae16ec2dc8723020e11b458f814b009a126c7dac91710f130f661e866d1f96086c18c838701c63ed41a14c3d8cda19a418c8c3d1f96086c1c380e30686232c4668bc918a6163c2228b1f0ba216e474a8b50987b1efc2c0857f187a3f2e6748ab0987b086c1c38c3c9f2b3f2c40883df072a3e5459c8f6b20b6408c55d4f95901a20441f183e50632415c2b5861720b61f6c2ea8f950fc625a44b38ab7110e23f439e8602a0b7185c2b58319070e038c6c18933127a23ac631860507360d0282cc387188f038c6238d82a0af20343cd8ef2a0ab15b42b78824a0a718a481550519c4e2ae2827cad7159619b47f9504d824e058a825c7e316b141263cd880ea08f15e4415504587c23432821c21b0db638d469486fb170a14045d650418fc62d8280fc5c70fad30a680f8fed1852293c5af8a0b15162b345a58b5d15ca1f8c1c4867f0d0240ee81d8b58a07f172481ec1270b7530a67f68669203e3fdc33686770cea2b2c5718b5516a60e243f18b4f207a17143cd86e3185140f63f18b4f07122c7c3e689b7137a26fc5e48cd919ce0c645438a4b140e1e6c3718d910e3223fc122824308da11cc42b882b018e030c2dc83430b9209940a68ab0a0771f2c4db8205137940e637490378aee23fa81ac1e10d6108165e483190dc623fc2bc857720661c6c3cf885710560a741088204a06709141218b88a0633fe45af4fed9fda3ffa817c79116e140b630c902b8a9a1aa2814c7e315a1409e1078708a04b1664404846118b5408e0938372a0430ecc10b833ea03f320c7fb501d96aa2d7c80dcd0116e140662bc857702e22e2280bcb690aa62c9280ac3b11011404e4b686a8a023335c2d587111019403e65a8b44a01b376c59a500b9cc2389a804ccb516a1401e65a8b5aa00b038c801c6170b11400665a8b269fef3e147fb8fff996a2dc27fec78f1ff71b8c73a4ff98fc6376c5ac4ff79f0a3fb27fac3e106cd3fce3f18ddb15a13fc62ee8fef8e461f827f6c80d1fd71e6c3c88fe98fc62da27f1cfe311fd3f9e5728ae30fc6378c5744fe588b210ca7f1c389101a1efc3e689b519ae1c442d54fe191fe340a7efc7e31fbb1e6c5a74fdb8dc62d827ecc3050f753f5e3cd8b608eb31be45c2875917593f561f283e3175d3f4e1c487ca9fa31f8c5b54fcf9bb62d0a7e6c13d0d553f2e3f18ddb169d3f26074882d10d13ed67da88c49f8f1d3437c4fc5820e0dca7e1c17317453f0643681169f7f17843ed4fbd8602076c20a4fbb8aa612827dcc0b1015a1aba7dbca89003a006400d89469f5f112c0088908884f109c2c4858701ba124427c8fae9f6b1b6c7084fb3863223fa7c7cf8f02e93ec63c885569f5f112c48086e710493eb61f18e9c9f5721bc42b4fa98db6221a4adc1b302de05cc0f0895b022d3e9e0f08fa59062223a490c1e109aa24844474fa3928235ea7d0c7e3169d3e7e3148f9d888e161a7cdcf97136d3e66597866b16593e5e36d88fe9f2b28ac5338ab31f222ac27c9c88903c13e462b586170d521aac3e8884d111e07840c2818d0c0a162449b894e9f1f22045c24f8d8ae216b27c5c6ab19da18a45d74f898f963e1e7c3838307122b627c3cabf06fe2b027c2cf83169619ec59f4f838cda19c459e4d519aa22d727c0c31f06c93dfe5ae861b16a53df629b853d09893dee50d8b5d14be2a6c5b78abb0d561aa40ef81dd1ef315442a58bae9eef03fc1e8834e9eeb3dd4560838d154d3dd61c2838315453dce57f875715f93dc61c6804d04f13dbe0e581f09edb11843864f6b960639bc58b4f698a7a14ec2194f67809201142de4f6595723b6c5554f578a7a12326c8c6e31b213d3e7378f439602377c57f4f398f1a1d02799c6db0eae1bda798c99912a23c6636e86f694a329445b4875716c53b4601a8ed09e1b154c02684a08f5b02843d64ecf81421a6a34bc03500660d4234ac69701461a52532c1d50265298622d84be94bb114425f4a598f1a2d6202dc0b300b529562ce859b0a2a198c0d38169096a016a528c7510ec22d82526ca1d153a020251ecad5162e2bb45188b649387270c51e87f4949329143318598948b16740d58598948304b41b94a3d8fee0edc572861b15c528e607e816293cb007c4f24a359cc61fd43b08ae694630edc3b08a27145b34743fb4a2980fa05fa4e2c2091389289e10d8bf09413387c4a184790b5616c43df81070e3a08fc12383771601279607b89dd86a20d3c16b823a9387) (ReplayFast.packedGroup 6 0x214c86d8b84811b023413790dea1d33de435450e78dba2ba2872cae90f1e2baa871c79115d54386222849ea1bf1f9457750dd90a62e1482b90dd21ae35d286ec0e101ae436e6c7843b104d434615e83aaa19f1b8436f8826a16719c4847426f811a09bc3f28b5ea0d737bc52cc4ff0b1521e652c8b5a84df023483590cf15ae09bc55e90b316e6038c1c38a1f153e298c18c88790682231446688e318a6434410882171ffe19dc33a90d9170a0f8c1d282e9101d436682b8d8321af15b42b78826a1a3038c18c83870bee42cc5b988790682233466c88c511c6232c4558a9f14c643441d383a5197e204440781bd05d22d243348675170a220486b8d5302962cac08385d10b75435e0de81df0d4605dc2b79058a1ab031408e50d187be0e1c3ed8859165601346a98fbd04f121662e8885890f3038c1d890d104362d9c43c8e70a1a710d43854e7198622dc243cc3df0fb2103c20887230602076c5958b711aa6154c3c88e7110f143461c380e306320d0c4668cd9119622ac1d890d1197e2d241c387db0ba22cac0268d5304f2076c1808416a1a30f7c1f08b05081e104418081db04e23bfc0a550b381c60e1c50f8a9f14c60c642fb8ba5136e339c83d8fdf0686084485942ad84160ab27d6c3e51f5909be56b826f07124342137c5f715ae09bc868d0d116e534c64698d3106cd43466748859969219c47ff426f8f9a26dc673813b143e2a7c53190b51d36287c54f87cd136e339c7ef8a63027642d486483e307ca26fc4b6907b1f1619d45c2905710a6363c4208c6507be26f44558c3f06320ec442c88ff081e0804180826f0b0e110402850b58f9a26dc6738fdf20f626fc4b68211105a42d41f283e310163e2a42cc56916921efc3e689b719ce3f7c83d89bf12da26d409d8a1f153e298c18c90c907be0f941f083e307323e2c5828675024e31941bb823f10b1433e3f2808ca19b17a47f7426591fe244c4bf84a104ca1c726e9ce111ba5432e567838b154619a43388ac9024e17042dd846d0ba62b1422287c9136e26f466e8c3f122e126435085870b1e1efc19d8beaa14f1b6c5f54f8ba14e07847c550c986321f344db8ce70686038c06e8fdf20f630244df896d137a22ac472880f102219dc33a90bd18ca214c5c28841111222f46c7888120ae07840bb86b1075a15342a881fd00a20c2c13750c7908a0142862c0ab015e09e2861c79116dd43061b38b02a17f11142c387bf17d542f617282ed04e142ee1748baea16742d4416880b07ca0f8c6948c658f9a26dc61f90b2905b1f3440886750cee203c4db8ce720f6239461f8211005a0c644168217005a415c632482da16220b42b685872173108447f482d905a20ac442885702ee42de17483aca16b1f344db8ce720f630fc406880f0cee19d41f190b390a6215c5c28d8f20ae10ec41590b18ade03746ba443b8ada10ec2c350af8632297c54d90af118a2e7447183671f5603141d350af863241ec1a080dd14be2a6c7d590af11a53eae1b38f531f560462857c8e5074e3f9c1d250ad910a22dc855c79b054142a62a68498a14f2224445885320ae42963e886a8a147424c1504ebf94ea29a475f8a84a1432d0c6748ab6a13f111437e509d942a1e3c50c509b8dba2d0a84cc4450b1d425e11f8d90a12b1ed43d983051ef1424e2b686e9110d424670d8938a11f15a42d6508d8ad2221a83dc319076a03941a0506b811a41ac3f2907aa117007400c8046a0f7420c792c6710cea19dc334907b1e4942261a08187074d41e602682769e4b2d2456b8b7316760e243e589b719ce40844de8bc911ca17dc50f8a9f14c60c644078b9107c62c145c2903f157a41e419f83410422035406f907f104e1ba479288fe828b051413b5079953e298c40783e3170a2b5c5b98ce72042287c1da839920f22eb2843c6e711fd41e683c88550dc642163a184f70e8d420e83d880ca10334a45c2507f910222cc15083ab20fb02fc0bb507b8f3641e63f48b6ca0ef1de43865075809a128a839c7630aa21eca3acc6dd0f461d62838c21b17ea3a6a837c21b0df941ae04687e516763ffc3388c8316913fe650f8a9f0d561abc27d806d12b218ea7f3c2e9199102360468fe715dd30a63918add1c4e2baa046c08d16be30a45ae8acd16960e245458a0b149e3fe433f868120771f8c81d5065936e23fc7fb904aa0c71b94818c6e717113fde340867f20721bac4139065170930a6614808d16622d2c2b58acd16be0c647fb9063206233a455980e320d6231470887e30dc62d62835c56b06321f8c5ac906b0b1224cc3718e10a0db1e3c5c8506b86320d041da86810cfe187c5458a0b149e0c641a18217175a1f8c5c28b5920cb0f8c3d1880ea0c70e1c3ed85d51565413e3c88b5a9f2b10d42c54c3d86021eea046cc291fee413c61e8389011a19b433b8675165e281c5258a8716aa1f344db89bf187e339c4b69063170a215c42988891f2a408482b8d830b0e16240728bad09f240d282bc62d0c522eb2810c3891fbf0c648104f95965e2a1c5258a0707120c642b6856f105608441a18e9b01ca038c2c083b303c22eb4358855116a1023682783891f2a1f344db89bf12da20340468fdf16a93f2e1a185838f7e160c37d408d90220f8c1f28fb9101a23f461f83190ad6185c82d8f9111fe180c2c385890d560024046873d09e6)))) (q (q (q (ReplayFast.packedGroup 6 0x18bc7ae83e307ca1f348999137901a44d64249120a1032eb4840513387c60f9433a8b85175a1d7c890511d91ce398c3178f5d07c60f9418c83b71d363f7c88f8211175a3d241d58b85117219d4150884910193166731862f1eba316488e8abb1456279c893c3e307ca449a62cc3190ce23ba48998c5914353ba6020803d1dd2297a899ce630c5e0edc3fb8f5d0bee44aa898c45f0b3144be74d8fdf225b08445d1512b8ce2239c1f183e5063244648658bad1fbe0af446283ab19ae05dc894c575018a16b288ece630c5e3d741f183e5223a2d1c5018a47224f1f344db8ce71fbe2eb45c28675219544761f083df224e44748118a36a24f408c4f9512588b21662891c71304e1447e18c8fdf068220c405f888502ed4476731861507c20c641db911f07ca0f8c7ae8e630c5e447440690cb10922eb47ef8c6313821f34890c7e916d5447e5818af51e131f342e489b719ce3c242cd457b8016003c2bd50cb92d2222c8658b84a23b0f8c1f286690cea40fc5c28b39175a446e5fa9020a23325a4442887f109a222433a90cb8fa207843574fa5811a3e948659117a09e203a88ac319139a271c464888711c60e9c1d282030e7e0a84033821702ee444e06e8344a22330e4886c319076e21344298885221a398c3fb86330c6a363c609cfdf057a304c462510d863227344e388c911c644341d3510b959a0c641db8b5d07122e3c4db8c8f11ca1fdc1d2880f0e6e43ee3f48b58a1970c641db862b1cc6271c47183a7074a203c40882e92196226287cc73f0541432e3158e63138e204433a8677101e0edc18c88e3074a0ba41d389d112da27344648937191e17dc64d8fad219629ac517884d170a22140bb80e5068a16240fb90d6a19724dc7d688110cea19dc334880f05d232fc46485f70632432c1bd838721f2299c515910aa1f343ec87c510f81ca0d1287dcfad0bee43ec87e8a83221721345c28885221543f62ea903ca1f733a452350cb926e3eb440886770cd2203c1748cbf119217dc18c8e9b20f63f7c1a0910d0422038c441888521f643f445b85d5054234c42dd9093024e28dc41548998cea19dc3158e63139a334446489370bee0c641db8fa914d628bc56a8853170a1f3444c88811f5a3e1c0bb90cb00ce0394376834503ee08827d4c5f71f51443618c907b068203740bb4fa98c56398c4e688c9126e0c641db8c9b1f520e2452f8a9b170a22047d6910b82ee44260729107868a1624877c21121ad3eb62b780dd0b113ea63158e63139a24dc64d89d112da33444648319076e1f3474d907b1fbe0d0452f8a9b0422037486d4fa5811a0f941f083e321de3eb45668fa5070e2acc6748fa8a2072f244304fa9967e15a45598a8b1416293c18c83b71f7a2d5c10d8fa90c6618d488189cd1192250c44383450dc21b7c06e882710da2e1408b91058d0616b2881cb3f1516282c52787f70eda363c88088529f530c647318fa913993e96566857d06320edc8818ab301c60d0446288cd18c6314c4e98e630fee18cc31a874d1f4a168c2b48e110b1610d43778b570e0e1f6c39185ec9f4b0edc18c8341119a336459f8fa516ae28c45ad4fa59516282c7168b211aa62d6c0f187691f49440e5668a8b1416293c1db8fbd16ae289c4628c6319ae274c73187f70c6618d43b68d8f10a633a459f856917f71a0c5fd50cd8a5e16aa7deca8b1416293c1db90cd19d22c8459f904f16b611e47de86330c6a44044298d8f0ed20c1c78251018d0634a27dec5690632398c4e689371286387c4438def0b0e16ac38f842101ba1a0c8194fad87c60f841f285f7076e18ac73189cd139e271c4e889371d4e23244a18e1b11c625b47d68fbd21ff28bc4f58a6b0f8e0c648528853170a215c46e888110de0e4c0718d83068a163c6f7856f21ae2b2408e81f7042a0eac56781771c5a077c56286b1092e05227deca2f13d629ac1f183e506323a6c83d834101ba038c5519101042a087486d4fada1fe0e1c3158e6313a225b44e78e1b139a232449b8d5507c60f941ef8319076e326c8528fad14ce28ac5c28fbd156a086c1a280dd22093ef63ec872315562ae42a987911f793eb64e389d112da42944e78e1b139a250c46489371aaa0f8418c9101043642fc1a280dd220619c42b485ad1f7200f47d65105a19e160c443510399d21f6c2f48b1ca203440433885690b5a1aa42d58e11007a109a880c3df0fb617542f4900f163a202c5a285531f7b1eec7de86b0a1ff18ac73189d112da27344a188c9126e0f8c1f28319076e302474d907b1fbe0d0410880dd01c643fc33885690b5a3ee401e90daa1ff43ec67490fd948e2a0c86d50fb94ce28ac86d50f999d22bda877d0ef159a2b5487bc62b21eb35a473150ef87c60f942fb90ef149e282c5458b5d07121f2c879c38906320edc4db89b5191e339c4728e630fee408474d907b0682140c10880dd0b02363c425882b1c2221fc45886e902ee43c615083aaa1df0f8c1f083e507be1fc41ca862b1cc627344e88e1f12da437c1c4838714be2a6c5818abb21da1496355880d0d52076c2928411082a214c16a888907ba060c0f050ed87be19a4338880b168e049c1bb85c121d708fc236871ea1bf18ac73189d112da273466888c9126e0f8c1f28319076e3a6c83d8fdf18120d0410880dd0f9a297c54d90db84de429633a90a484df) (ReplayFast.packedGroup 6 0x23244718e9b068203540bb83ab03ee0ae411082a1175a110c799516793d629ac1db8e630fee18bc8b18baca2cb19c469451638ed22b4a8b0c5f7026e0e2c1f083e307ca457e6b48ac715822a8c840880d145e27ac535884922ab1fa456850cb90da432c5c2894322a314bc8a4c5b10b56031c08b50818cd219c481f8ac8826f28bc4f58a6b07c60f9418c83b721021f344db89bf191e339c4728cd91cc63d743fb8e9b068218bc16380d5026e2eb44188d8f1e9220345c2888511622654424879702ee1dbc1d582150541420651789eb14d60edc3e689b7137e323c673896d1cc63d743fb8e9b0c5e0b1c8ad4ceb9f4a0234675915521020e1c88c83e307ca0f7c18c83b70fe20e543ed85e10bba453453389e7155619c48a489cd13a223244a1896d0a4a18bc318915b22a2085c432834522ba03a28a4c67113ce299c1f183e506320edc7318f5d0fee18bc8af8bad219623244a1880d1e9226545d68b850ce221243cb91490edd457e3b48ab8a10333ac1c38aad19d22cb43388a7f13fe0f8488c83e307ca0f7c18c83b70fe20e5484089cd13a223244a1896d101a1494317863122b6085c1a2915d01d2218c4358853022e14bc2d8515d817a15d42d6515b975a452c5c250818ce229fc4ff911907c60f941db8e631eba1fdc31790810ed22cda8acc0d30b35455e3cd8b6aa2ab02341ca8fa519d60e2459c83e116060e1c55d90a11536297c50d83e307ca0f7c18c83b70fe244dc6aa88c91d62250c89a89d112da149430a862f0c623b7c8aa913f9c6a44fa89ac389070e2ce41f08b031576428489a880c9dbf0e1c1c48abb1536297c50d8b391dbe45562ef8b2922a221945d6913d22a7085c1a2515191162e140f085470d5d3b7e1c4838715762a6c52f8a1b20462d1c89f821b0eda0d145d6883111162e1443481e101d215d476f513f87122ce454d8a5f14362d9489f913101a616645948345086a085c1368bad0946151c5c251359536297c50d83e307ca44d28a4c21b0eda0d145d68831170a21a429780e9017a16c289bc3e116062aec8508a9b14be286c1f183e5139a44da850c6690ce240fc5a34ceb99d611ba77fca3f1396294a675c3e107be33ac05680ab015e29fc53987db1f7e171c5338a830ce23ee44b48ea71152053c77f827699d70f7c2fb90a11d4e22a46759141007a00ec01f814f03b610541808276a2830edc18c88c90682035414a8e9b04223f7c60483e307ca45244e789c713a2263c471896d099620348a8911f1b1e0eac458914110a5454640683e307ca0c641db862f214a2e143cd907e89970f8c1f28319076e19d44058857170a20ac5d6907f09961d743748740a2930edc18c88c9052a289c7ef8c0907c60f9473187f70c5e363c7a48853132a19d440688490f2e1dba675c8c9076e0c641a083e10bee33ac4e8896d22324524318818d0d5619a43389147229f1f6c8a6c5c70bc22aba8a4cceb13a225b44e388e311923f7c18c8c0907c60f948a4914b8cea42943e8862f1f4e1aba8a4c3b711923a6c108831906823f7c4268b8510d241fc07480c30dc6221a675c3b711923a6c108831906823f7c60483e307ca398c7ae87f70c5e447c6c78bad106222c4445886903c203a400280c310a6221c33a9123075623a44b68ceaa2471cec15050a18bee239c4e68e630c2a316446588c5119a22ac66b8cd92142448c020803d0076290c0a6814f01a61a8c5f085b1148d448e8958e630c5e0edc3fb8f5d0bee04dc891512b805600a4031814ca24720342fb8d2910e30f8c1f2884d170a2214891413787c60f841f283190cea19c4351884d170a33fc4428871175a0af41d5817721aa04da850d0a12233290c7df8a2aa14317dc62c88cb115623144e68e630c5e0edc3fb8f5d11ce0f8c1f291192142432c406912b22463efc4f351239cc618bc1db87f71eba0f9418c8bad042e0af416183ab02ee03248918e10a25717dc4ff8aad225633a459650a187c60f9433a8671170a45245d6875f0fd242828a4c9e719d2280a8a3caf5155a43f45964c59939a398c3178615076e1fdc7ae88e707c60f9418c8c091d363f7c1a0911d223e08446c780d314860eac4588be10542291c39b8dce88df31644e68cd108de1f2c54d446f98b2273446489d112da271c47189cf131e334470f89431d6211ba8a2c45f0e1d450e0938164a2831e84150446f876e0c641a083e10f9a2c0c2378631052a063455d90ed0d5511be3e68b39076e3a6c108831906823f7c60485f722821854317846ea2830f845818a5f07c60f9418c83b7214a215c5c28bad20fe1d746ed8a5f0cd219c44058b47207e2aec06a882b0dd2132c3a04c599cc63d7430a862f227631644648eb112863344237513f8b362ce2237d13b063230247ef883110d20edc1a080d3175a289c1f183e50f9a2ce452f8b65170a19d42cd859f086a117c5948547227a0354026912f08de126a89ecb3901d22aec06180bd0b9216b45a3513b86320edc54d8a7f20e22a3c05580b10f9a26dc4de8ce7122e0d04069859f086a117c899c4a314f5316618c8c59226600ac0148063181244e64668cd9029944ce62c88e71cc618bc1db87f71eba0f8c1f285f7063244cc01e80070076297c3e689b7137e339c66c8fdf223e053c7a483ab0d4622e44068737054144ce2fb911d18c627041db87f71cc6)) (q (ReplayFast.packedGroup 6 0x2fd46758b310fb6171c7c2900699d70c641db86211cc627344648341144e038c5ab8fbd15652fd65ae8bf516ba36241db8e9b04220c641a08fdf16ba41c45a583e307ca2a2c5058a4f072a270c73185030c4e2eb47a48b851172265433f8c5d19d644bc81c8cb10edd33ae4728cea914f332404688a718ea281c54391610f962d4c63a8a871496281c39f8ebd22de2ac275ecc75197e33a459e48a7a3160e541f283e3231a1f1c8a088cb18c6245c4e989c31cc63d74281861b140e292c5438fbf15621f6c2e38ebd167a01344538bad22ed45068c5918d07c60f9418c83b718123a6c7ef83410422450430d866d1cc627344e389d1128623ac4b6919322da03543368fb90d56463c09e80410b6246566418a46a327398c4e8896d0afa44647c9cfb9214a1aac429818d1f2545062be8a4b150e31647df9141156146361f183e507be0c641db87f1072a333430d8e63139a271c4e888c919a223ac4b68c091d363f7c1a082110f96297c54d918d232345b406a918f8cda42943548b85175a209c27885770c05463654d8a5f0cda1492666cb531b122a1c5258a0717ea333488e518b86320edc8c58c75140e292c5438b2f0c56398c4e388e3074a203c4088c3905d219dc886464d8c56398c4e68cd10f9a1934408518ba3162cbc3368f20a3170c641db862b1cc627344e389d1119223ac4b68c091d3641ec7ef8341042203748c5866d0ad6203430188870a561cf4214918d09aa24940368a230021463627886a8a31703743158e6313a225b44e6893707c60f945258a8721b5462686f8b2f1672461e30d9180a30b14ac2148b88a30706e40628176a3033624731517f88f212828bdc2eb05c609da8bbcb8508eb151c23a84a0a23f06fc0da814e9f4b06ec88f4ceb817e030c1d588ff05ce448a664cfa50bee02346758acd166245dc8bd8a8b1416293c18c83b722fa27344e388c911c60d041d3880f102230e40c380bf0f4e06f4664517d86320edc73187f70a06304c8b9818b032a0e9c1a088c911cd45de598917722f70e241c38b5d1f7e2aca8bbc3e307ca2cc45458a0b149e0c648b48b5d0fb63efc2e385dd15662cfc590804d22ea27344648eb11fbe0a54803868316b62e1423c8bad0a9e12828bac319076e398c3fb8503114e45cc0c88195052a33f40a851738c6e20c44ab48a7842e3f7c16188a704f145a66c483b71516282c18c8e630fee37cc8a7c195203f2fd41a04df38a0618dc4ac911b00d933ae7d285f7011a33ac6f98ac7203e453c4085167803625328a7c671159244ec6418ad4a2773e1c1c590811545407e408873f145e29ac18c83b70cee19d480f89cd138e23244718341074e0e9440780bf1fcd407e3388ac90cea19dc334873f145e27ac5358319076e398c3fb86150c5e1a8485d87cd15aa171c5f0901f0b3216e4069843508da129c1a08ac51196245c24c50bb863226dc67388e51d360e9440782c7217537ce8b38df306f60e241c390a110213b0e54e903f20461a4c34883f31d8542b600d89a2a14319c48a78ec79606428455d4df3a2ce17dc18c83b70e7e00246f989cd138e23244718e9b1fbe0d041d383a5101e204410880bf05d219dc85681769be720445dcce630c2a1f1c18c83b70ce23b1c6f9908914e62a0c2e38be11a62034c5dc4df3800230246f989f2a11319dc1db87f71826398c317873f063245a44188005007a28dc442836702ee234c47283a69d8f398c35186710cd2185418c83b722ea42240558a83207e2f845ef8a6701a6041c763814ea113398c35186710cee19a41db87f7182618bc39f831922d220c4002803d0076291c442903f02ee28ac1d3814f1d4e239a39fc319076e4222004c5f706320edc8bb913b139a271c4648cd111c6302474d8fdf06820e9c1d28cbf101e204410880bf05d219dc0bb8883110a219c45b80e905421cfc443885f001245ac5d28a9aa27717dc7318615227620448b98a1b22f3315c4f951778bee0c641db835722ee27344e38ea71192238c6048e9b1fbe0d041d383a5197e203c4088211017e0ba433b817711062214433886f116e03a408e82a10e7e221c42f800922d602b4055814ea2ef17dc73186152276204473183b70cd219c4351917322eb33fc501903f13cd45ce8b091690f9a297a8b3d16322ce0e1c5568ce9197e2cb28b3c319076e459c57a917121133d744e689c71192238c84451719022290c53f89ff0bee0c64338916922d62cb46478aad0baa34c28b3ca4314fe27fc2fb831922ce45b48b7d16b102145b67ae8d1d052945ae33a867706320edc8b489cd138e23244718341074e0e9440780d51fcd45a633a8677076e398c3fb862f18262eb47a48b85132a203c18c83b70f460ba43cc83a50ede239c4648a2698270c646095167997e0d5c6359146a2c729fc4ff85f716720e243e5916186320edc4db8c8f19ce23947318f5d074e20443178677223d33ae7d285f7011a0f941f18ceb158e458456a87db1f7e171c2ee8aa315922b14338916922c618c47ae81df22cb27444b686aaa2c728bc5359165170a19c44f58319076e459c4e689cf13a223244a18e1b12da40ac5d6916322d60d1415f8dc915a545ae09f84790b6140ae317902aa2d319c45178a6b063245944268093170a221444f88b922d20a544648eaea2d327ac5358319076e459c4e689c71aaa) (ReplayFast.packedGroup 6 0x25a4338814300ca01ac5f78b47148e0e248934bef8cd23f6452f8abb024e16ec2e98bee9fb30e2488d4bef92d20f8c33a867710a622240f086b117de0e245948f8d8aa62dba5f7c06b00ca449c7ef8bef21d9050e1f186710cea19dc0a18a03148e214c7c68b449f633de481a4143828600bc0158a1b0b1e0e246228c0a9f1b3de4664c8892069050e4058143008200fc52f83890f9a0b2e4de8bc90e3d050e1f183df0cea19dc429888903c21ac47bc9023157102360a1808d05951cf61dc87f7057a0e921d4c7991fb105161f283e3170902360a1808d028a2b7c1d48ae50e7a376c85f4c298fa214bc25048a7863e3fd239ec67119062b821d4c14315da02345378a3313de2b9455f873d071a1f344db89bf19a2323c4b683a910223abc1f283e3173e18bc69488a6973f20441f183e50ff21fd435490a5077213f45d743a9957e0e343e689b711ca323c2fb8a6f146627bc33b8675173e18bc3188c29101e1e9c5c28881175a0ee43fb82bd074a0ea41938176985329bc51989ef07c6229e4538b84973f19d433b8abf071a1f344db8c8f14de28cc4f787f90fea0ee41dd8b9f22ee203a5cfc6750cee29bc51989ef07c6450239ecaed1ad21cf242dc5df22611cf65528aed028a2b7c5378a3313de2b9439e862f0c62216c7378811101a2b641ef83e507c6408c57090cb114f2eb41dc87f70ebe42fa39ecaed028a2b7c5378a3313de2b943fc87f507720eec453881107ca0f8c39e48a7954a216e55f86690ce22b8481f8ad91f0e149618f842987c20e8e1238b9e828b0514165cae304d32b943368149a1c620320a2c8a715da2afc0a2852515ca10a44e689cf13a2274c4b6918d0c56429470d893714de28cc4f783df07ca0f8c5c2814922de30a435583b915ce076c0a382190eda10542c4830121ae066614b82ca829328cc1f28a6f07c6215c4378b851d4e24dc6aa83810c5627bc338880b15c2445c7c683bb01c2077c2c481990f7e1f0c86b83a321aa0524136826910b510a65728cc908522042292cabf15ca229c2928ad907c20c7c5528aed0c5632fc407881115c219a42ea85bb020e3ec44e68e21048e0db27d8c7f90fea0ee41dd91848a4b2a945768525197e2044570866921f9149631587f1072a0f7c1f283e3199227444b68524914f05145728abf071a3ec4572862b14de28cc4f7880f102219dc3e489b7137e323c4b687f90fea0ee41dd88a69f6335a41f183e50c5629bc51989ef0ff21fd41dc83bb0e7b33e44b4873c828b2b9455f814515da3ec48c6d0e3101d462e5388019003a006c4b0518595ca19d433b8a6f146627bc8bbc7a722832e145d6875d217f1fa4574442995ca19d433b862b0fea1fe41dd83b914de28cc4f7842918cf2eb46334fb18c5629bc5198abf0fe20e541ef83e507c633244e689cf13a2274c6aa89371d4e386c4b68525214a214c4949141101a1aa48b78fb115ce30a661487d89f6301ac10c90bf1f6145be31586ab03be1aa45198a6f13de3de4575514194660f8c1f28a6f10ae21bc1f0862b0ce2202c57091171f1a0eec07081df033243540a55117a1422b9c7168add15d6154c18387baa14308643b68be89f1b28cc5378b8513de2eb4214909515d514965378a33154a33a457086710a4933261f183e50c5629bc51989ef0ff21fd41dc83bb085224865d68c99170910a63b38aea828b2b943158a6f146627bc3e689b7137a26fc61f8c8f179225b43fc87f5214a0ee41dd8429101e204433b89210f4e1f344df896d137a22ac4db8c3f0c562e1442990dd175a22f4005800f0ece13f4280830b0d62163c819814492431f344db8c3f137a2f244df896d0c56323c3fa90a50ff20ee41dd8429102219dc4078a6f146627bc453c7a70e7b4294429915b111213f481a44298c5629bc51989ef07ca0f8c5c28bad087613f428086a90b0e202c3df856f20661c6a0a1ccc9072a02343f888a708522b345358a2f1596186c3368c751cc60f7c1f283e3139a274449b894312da1cf4563892115aa3efc55187db0b8e1aac56481431f1924865668acb0cda28bc535838b0a491cf6336856b1b061492214c8a719920e241c3842912422d7439e8ab29f7b323c731492198ea2d4c558873d9f7a2042214c8a7070e0e24664842916ba2acc7de90068853229c1c3838906f6332404684290afa428439e91191242186c73189d112da0f8c1f283df0fe20e547dc852492433efc558473d914e0dec1c48387011a332421490a107c60f941ef83950fe23dfc52f8a9b1cc627444b6852488530f8c1f283df072a1fc4675899b1cc627344e389d111d625b488b866d101a10a453f8a430a4910a6336893707ca0c642b588870c061814295873d085205bc2c386ab0d5213e4490511794962a1c55885251f7b33a47c2499b8c56266a675c3e307ca0c6459c8b531efe297c54d856b0cda398c4e689c713a2221c475896d0c061814406852b0e7a10a40b78833109a249444784d503c213c435648a799920c6404683b7114e2b3453589eb145e2b2c30d866d18ea398c1f283e3139a271c4e888c912863344475896d1d360d0440687cd15aa33ac5638fbf0fb62a8c2e386ab159204f47c64ceb8ad60374443860303f64612453ccc9011a229c67591169d7b2d2c5ae8d89076e0c6473187cb136e23941d385fd102133ae5a583e507c6))) (q (q (ReplayFast.packedGroup 6 0x2b2c558903f07123f4c6868af89fcf19c433487e515ae2af45a483891fa640fc4da8b05173a4112736c0b1015a39b4535475984361d6267bcb01207e2d12032c06516be2d7467b90069f231e443d94cf796622b345458a0b149e0c643f28b4b0cfe1a045f78fd91fa633dc4db861f0bfa23945d68145170a42dc4074f8b87c240f457d4cf78ad62b341c48a8b1416293c18c8fd321624192292c31906820e9c1d280dd037a3f9a0a1c1451fea13ec5d6408b87c60f9461f826f109a257c3438569210d019618c80650116204440683e507c614945358a2f15962b54563856b0c2e2b4c6ef8797028a24746bb81428a4b20441f183e5101a14941c38cf713fe29fc5218b39165e2e947ec89b7137e2cdc673896d0f2e364c0a28bad1ef218643544cf79022416c8578b528a4b14947904cc990220f8c1f2880d0f2e21344478319206a3e4c1da83408a4b204467b86170c5a18a45038a4b150e2d4c1c48fd319a2449a0a1c56b1f2225a44b38937110e23f42c38603084213cc26a408b8cda19dc33a8a0714962a1c5658b2f16a6022c7ec8fd317de050c4df83e3028a25b44269057111e07845a88f790d610196032852522363e2c664880d218642be40883e307ca2e944df896d1f7234a486a4f8b901a3e2c79a5059876a260281ac1e11ef21aba7c5c80d0c5a430c40883e307ca20341c48fd91fa626dc4df8ce712da302c7dc8f8b105b1e4452d45258a4a1f9456b45258d4219d42928387105a27fc53f8a4316723f647e989b7137a339c70d8d93166e30c47fac80b028a1ecc2818bac905b0e1c35180e3105a02ac54d815119b63f4a416c5f7105914962928cc89ed722cc15045258bee3dac7fa8a9b0a4a29ca686c3e11a193fd633886750cee3fd450d8a5f16060f841bd8b91215e0ecc82b8b850f322dba7fac67506320e247ec8fd3136e26d46738b9d1816415c82c83e1146e05127b5c6a10ce219a48648fd31ed626f40558a671506245c09385bb0b82174c23684a114f53dee218853909113dae33886750cd217dc1c48fd91fa626dc6738c0b20ae3dac0a180411456291c09385bb0ba642d27b5c1450fca298a032c5f7072a01947fa8e6f1ed62b0457a8a731ef642fa7fac3190cee19d43388ff514d627ac5178ad5158e2b047c387cd07c22e4485889b7136a30fc6738b9d1f563e047a980e31b062e141a181f521ad3fd633a86770bee0c647fa8387206a29fc5218b3915ea2e947ec83e1172226dc4da8ce711ca2e746c983671f023d4c0848241170a2cdc44088b30f1e05dc86cc2a1075940d61c385f701c645bc86c808b8cea19dc86a83e301153fd67fa8b3915ea14961c485249a1b26d45ce8d0c9feb3fd42fb903521b32c0c8618b90a06b0c645f78fd3136a2e7481a9059828600f401f836d146d050e1c48fd3136e339c6058142a06b0e247e989b719ce302c4df896d19a219d433b83e107c628dc4299127160222242a8903480cb17dc18c8065228220441f283e31ef629ac4f58a2f15aa2b1c1c58ba501c626dc4df8ad319ce25b483d83410d520ecc7bc4f7b90220f8c1f283871ef627fc53f8a4316722e947ec89b7137e2cdc673896d1b2643a27bdc38710220f8c1f2880d0632038c8b791771436297c5b78797028a22047bd83b3042e3f7c82c88c50ade435c47182970756019c0bb4f7b94be286c1c380e322de04ec7bd8969126e232486c8211068545de1c380e322de2e9486a89bf12da42928a0c319228229ac4f58a2f15aa2b1c1c58ba501c626dc4de8c3f19ce386c2c7907b06820ecc5698c310cea19dc1f1880b028a214c7bc8bad117a140418487b8a28345046644d9386320ed46c95141870e17dc071916f105b450440790c30117038c1c386750cee0c645d290d5136e022c673882d068545be05880ad01561ac40a88ea712d145061f186750cee435486450db863230fc6738fad1fbe0d0c10890daa1ab038c1c38319174a3f644db89bf187e339c66c8c0b0686084486e803d00760532032c06515aa435488dc80d222f1e4456950d5954628bc53586690cee19d43388ac9024e16ec2e085d308da2b1486a880f15a6154c3cc87c910a626f44208917009e128286ac671159219a409385c108da0f7c405837705971f2411f82ca80cb01944068f3519ef435454d8cf71f71435640690c3217f20441f183e507123f645f78fd3136e26fc673896d18163e2c35586a903c2222c52d8551175901960328cc98fca2cea032c065101e33247fac0b1015a2a6c736c6b119ef33dc7e9406580ca3fd405880ad1cd93e3681e8aba999319c43348319217e23247588cd11fa62aec5a381270b7617042e9846d165233241da80e520f60d141368f8d0941332685f8cd11fa619c45a38abb0cd2049c2dd85d3165217042368a5f143624dc7d68eb10cea19dc2fb83191992259c4728b6f0f32154c5c28499110211040bb8bad07660e9a85fd0bf17de43263f28b72a17f17dc85f8abb13ce28ac0a150bf92d2332633885f719922d1c5018a470285332633a86770cd217dc09385bb0b82174c23690b514be2ca45b787990aa6214c66450b587123f4c4db89bd19ce245c6058143007628fc7dd8a5a82870e2485a90c880cb3fd40a180649feb387c6688fd321da2aea0a1c67117de2aec0a18b4697df0e243e68bd120f5050e1ef902280cb) (ReplayFast.packedGroup 6 0x35544438e350df615cc3b5844891330edc7318f5d0fee18bc3b68d8e90e32034416800900ca17dc4068791101a204418c838722da0edc50b8a9711322c9c026887111923ac45f883411852084406a8145104e333421b906891d30e1c5f882111fbe0edc18c834107c60f948b681451ef2333483f862f202623a262cc3e307ca0c641c3916d076e25a44e68fb91cc61fdc4298c590c5e1da44668d8f19b244aa438c8e7139a447446588c51156245c61488709133177469c879114b60edc18c8a17152e2d8c6948c3b028a1dac3b68bac80cb0194046800910362b5a032c009011a019440d88991675406e2b485aa97eb154c7c8489996e23ffc5fa8abd1132419c5824bf596e230c407183870ce22d2433a86770cd22dc450f8a9f14c60c641f1880b028a406c595855317e9406e71685d116ce16e410d846d0686232c5e48d169f53242c23f4edf824e17540b34ec38aa61eea5facec30aa6038c1c38969133e1eec18390570d62077c86d8bad12262fd2761c8c91d6233345fac44120e901960328bf51d7b406c5aa4ceb88f22d22666c3871b263f7c5d64bf5811a206c0044b8f8a6a1592032c0650fca39c2032c00900ca023244cc6690ce22262275c3190766454a032c3e109d60194334867110362c1455e8899a1fa2d22275c3e107be01943348671101613aa326c5c717be16e4096846e89d704ec40d8b71160a2d242e38bdf0b721f74096846d08de1924080859d094e2cac026855309420dc4488823f17da1c7a237c5c717c2166481a8101085a184c03e87e9026f14e42754065901a206c817400980ca04dc56a8b5d00120e1c1bd8b0308de2ce43268b5319d631d2326cb5d0c56398c4e8896d138e238c4e68e1f119224dc1db83190c9a204440783a7074a30e433b82e91f51193655d8a9b14be286c5ae831907ca0f8c8768f93214a0d142c490ef028911be09b8ad500ca00241bd838716ba0edc763846f1efe1932237c13715aa0194004837b16ba0e1c76383b708de193673189cd138e274446488e312da20441f183e5101a2a6c52f83191f2642943558345028a214c1088217116622240f0818521560eaa237c13700ca2b54004837b16060e1c55d86151d862d1c5ae86310c5e3b1c40883e307ca0f7c406857d1536297c50d83b7063244d489b90cb13a235544648eb1128621945d6896d042e3b7c1a2913d227d00265ae8ad5076e0c64004846f167219343158e63138e238c1d383a5101e226440840099536297c50d8b5d15aa0edc18c800916a63dfc3368c751cc60f941f189cd138e274446488eb12da2fc41a08fdf042246447c9413780ca04dc5278a0b15162b341c48bf50bee33345988b8f22160f941f190f297eb2fd475e4ccd8afa0e242fb9168826f019409b8389199a43dc563489985d22262666c137071201946668acb0c3643d2666c38922760e2c1bf881107c60f942be915e826f01946668137230e2b2a09bca2f13d629ac2fb8137102230e433b87cb0e7e0edc4db8c8f1cc61fdc31790ba999b01948218ccd08de31d48b18b2ea08718ac8c0446fa312437c2374ccd80ca410c3368009199a1f2c5038a8722c100262be846f0e7e15f42378008a08715f4408846f230e333281dc62d01ca37ba816cb6b0dba2d927f1c53d0d311a567e98b7280cb01945af8acd0d2a401a774c54f0ea61eca34ac7e516961a0433f8b5d07122a2c5058a4f207518ee0268d53029e035408e40658c76203403290c289e3135430540658c7639bc032857d09e2298c54f8a1f15ae2c147748abd0d2a40fc5a490871fc51a5655e8e6f160a2b5c40883df0d2a2af47378b0510220f7c2be85f71fc6408c5a44ff98f362db27f1c389153e298c40883e307ca203473787cd1fb226dc4da89bf19ce335c4b68d511ff20784444886b22a2214a774c4f115ae18ec032908316aa3f8c5a48b5507122e944db8ce71b2626fc4b68cdd1fb2287c54f8a6310220f8c1f28d29208605145b38bad09de40b459585c508be2922664c04d093d1d663d0875889e318ec40684f1222d1a56811869489e318ec278906507121f2c4db8ce72042302c4df896d10220f7c7378ee91f723322774ca2b146e408c77450658c7613c48325087871220441f183e51fa626dc4df8cd119ce25b46a891270c321aac8528e7aa0cb204452d838907c60f947e989b7137e3344673896d181635447dc91271a52213444781e120331abc27d86aa89e30e2440883e3174a3f644db89bf19ce23f44b68c0b1b263ee465a8a5b0fca2d446948145175a186435484f10c06181c1cd901904223a6a82dc04d1851416612b83709fc72e944db83190ae23f8a81ac19d019e0402774cee9148d3326406879710220f8c1f28cc89aa320441f183e506320ed47f38f9306813326664884d1fce223c81a463b8c7635445b94f2586320ecc1838fdf1196231470d88e321a21ed231dc0650c7619b45aa857d1e4918ee336863b1cdb1f945654d0d8aa61ecc3dd82c3061118ee686866d00ca18ec40787e50f222d424a9c24704ed18ee7ec838b0f9a26dc6738d93181626f470d86710cea19dc336857d07c2202c31d87e5149605145d68b51212a1d4c7d0463b87161f344df8cd9015a01840558e6d02a2053c31d80d512a621ac08e4d0d9a1a01927fac0e906853f9e18c90589a1b19b43348fe71f0a)) (q (ReplayFast.packedGroup 6 0xd0413583448a8b1d4487d44eb90162a2c5058a4f070e28c45ab89cb164213ac33f85fd0c4e18940a28f25175913ae0268387101615f45458a0b149e0c648ba89cd139e232470d82951fbe45cc0a185450a061eca237c065200d09b65c2878f1ed501960048065076e09b42378ac70c56398c4e689c713a224dc75388c911c625b4275831907ca0f841f18ac115a632d4334866d0ce22b2487e8aa301c643fc1a0446f84da11bc275cc3115a5132e3a8915488df09b41f08ac115a611bc5519081196911be136800915a60f8456083e307ca28bc4f68a6d14d6019409d911b0cd219b433a867110162b2c4298ac9117a171c2dc8bdf0fba11bc09686150c8a192473180810202273c15b859d1c360c2425387bb0aa62b12136c0650012132c1368c75076e0c6427588110cd219dc33a86710e7e18ac73189cd191e38844078d731aa2299c5418c590baa0dec6984d73807a00fc5158a4706da43f451b4d518632271c47183a505d20e9c4e688c919ee024c4268b851172221488a856f21ae05dc108910e8e7f13ac40886710cd231d4597914706f61cfc8b84a898e121c34391846289d70edc18c881109d618ac14b86ad9a3a398a275c3870d5a0c648b68c7513fe290c8b54297870e35ca136c3e104da19a433884eb1512451c62c8297145628dc87e8a4698b3299c53990fd15050a5e1f086690cda19c46a88319076e398c4e688c919ee271c47189370cea0f8c1f2814510ae220462c80dd01ca05dc1d58e3b052e435c41588870842161a71dc3191cc60edc1f280e50cea0f8c426888f139a232467b89d112da3ec26a8cb01157243f45a24c5999ee441a544c62b228d13ae1db8319070e1ab42758a430c56038c7318a559a3a0d02356ca7f0c56038c8b744eb86320e1c8b6866d076e13ac73189cd139e271c464898f11c633dc5f883411fbe3162275c319070e45b440586750c5e18ac35089ff21522cda136ca891aa220344168a5513a225b440689cd11920f8c1f2826d09d63e4c3158f3484db29544e8896d0d5a203418c83b7139a232467b8eb1126e38ec7908fa500d203941a2826d0422086c7dd9013214a0512809c9371206435c44390610b193eee614858921ae05127d2c319076e232467b83e307ca452c73d86aa9c7718c471d4d5194aa27444b686ad101a27344648fdf105a3542356ca7f0c561ab26a8c3b7063223241a08cf71aa220341f183e51f2638ee317862b1faa1e5c59b4a55876e398c7ae8a5495130edc18c8387151227344648341101a038c79a4a8986320e1c8b683b71cc629563fb862f0c5627fc53f8a43166e1da46588fd491d32fc47d290aa916f38ec1a2487188be1672326c5730b55132e0048065076e1fc418c88710cd219b42658f8515122d442e3864d15621f7481f8a5515f2034c1f0837b0682339c698464d8cda2a1c5258a070cea19dc18c838722da45ac40588e9028a27344e788c91c3633347ef87672129132e26588b7186219327bcc26b0f751936338914d0cda19a418c8a17152e2ae45a2864d207e0dec8448a09991e34c245bc671229a19a41f0880b0c9a282445b8e63139a273c6aa8e1b1ef21d447dd90130fd22bfa809cbdf024e1fa455b4fbb8fd22d0a7bcc671229a19a43d985531ef23eec81f8af31c5a38d457e4fbb963a34e471a8b409ef345345578aab0b7238b42368e5b15693bfe18387690f6933de015802d06892ee63b387b2941328ac51b903f148d22de1f083df0ce2420c35086310c5e19a445b880b0cea05147ea9069210d22de5338a73207e2a0a326ccf71571132e33b866d076e0c641c3916d1412132c5dc89cd138e2324471834117e23f7c1d383a501aa08440bb8885116e203c3cc878f0541132e1c38a31063245b41db864d1cc627344e789c711923ac470d898f11c630241a08bf11fbe035410884cb008200ec7dd8efe8997202c1f186770cda3de42658cff815e1eea326c80b07c20c641c3916d027619c433a8669076e185431786a30d4233fc80990a9146e193452350a9828a3f546669069860e1da44658e1b0f71404e539864d1505316606a8211099511be5ef8be1019a11ba504c319070e45b409d86710cea19b43348a5b142e2a5c54c8a19168a45ac2e385b917be0f840a2846d160204b43ee846f0c2a19143248e63020202044e6859d056e3ac421a84a7175a42a45934871996a21c2356c0b1015a1ab24e1ce27163d23a61ca8e631eba270c317861b0ed2281c5438fd490e30024032887111d2296c55c8b510c3631d473183df07c227345809023168a404c5048b2691d341a41c38a310afa20444068ddf0f2e23a45258eff0c36389c7218e6291d30f8c1f28319070e45b462c8ea7119244ac7ef8f7911d2186c857ce631c861aa2474ca8711d131664e68c590c36398a834c319070e45b41db8a5b142e2a5c5a8861b18ea398c1f283e3139a271c4e888c911d625b41a08bf11fbe0354108918e90e30024032887120d13de60588f78a0d32034416880d0f2241a2855c3ab04220a82843c6150c5e166c84180d309d62eb2841c9f31406408c4f3506990220f7c7378b01157241a48118b44a0d32ae440883e307ca0f7c4069013164e282454b8a17139a2124832c7e916d1404e2f08a97142e20441f183e50afa0c642478d3916c634a410d86db028a214c4818899139a) (ReplayFast.packedGroup 6 0x22c10d906f0dbe1b848628ba70a4b010401e85ae81170e243e589b7063215a447f8ce720f619ec61f890721fe022c3f28a4a81170e243e589b719ce408418c8c09137a386c045852522171e3c40750ff8fca2a1a292c67b0d061a141c487cb136e339c8108319181226d44de88ab1c36239461f808b101e1e64292405190820142483c56901c636142c5842109fe112c31c890712ad43be1c487cb136e339c18c90f721de43ee2eb86510fca2d3410d9159068543de83590ef8fca2cba835c5d720d5381e5b78b71071243a45a28c5d0632337470390ef166d43d613c827505c20c2a877c7e316d21f945a890ed8ad62682703c651216a22dc7038b62a1d319ec86847119442023465a8710a1bf0c641da910e974f0c647ef907b06862e9c6c7506f888e1d8c8374a598ca242d445b8fd116ca10d46cf471196de2dc44088a1915320f7c3888ab903de179420883d518b63b842b086d88e231d6467387108eb30e2462e471199ba30fc3888b45101a0e246c98fdf07ca2a5c50b8a5b06321e940a28fd50eb22cdc07183430422435c52c8d748eb32a5c50b8a5b216a3fa43ac8b628e230c647e989b519ae203486d85ab0e2223fa86dc57121a31f945a84a21811a2884868495f909a2e144af86870ad62eb4220861f0b0d43662e7903ca1a3016c18c881d14c62a7c5b98b710d2a2cac1c489b7137a26d467388e51c36245c5ce8fdf1ffe431c55e81ef0e7e2d242e78e17160a0f841b38f811722090461c81c105da1e3c0498fab1172031486c473f8712339c7ef8b71186219ec5aa8abd03de19a46738a1f153e298c18c869f07be202c0458b3b0bb618f40b486d101a6150c39f8340a18f0e247ef8a1f153e298c0268d932192431c61850c98fa214b42504eb79b2601347ef86850d06431c4078799109a2e144478ccd03c6153c75b814ea18f202c7ea854f0f66140483a4a21811a2884864452590ae431c29250b58b9641ae3289130944320745b98b710d2a26dc4de826184c230c2292cb85116622048108389063215a483d85251c222eb48358319067a037413a817704024362130ce1b0cd20f845828261157a1794510903d1691288655e85e503de202c1ef8ce720420e2450f8a9f14c619a434f867b16aa022c59d863d21a21b445b3854320e21cfe3dd83b106021032045c67b0d06339c61f831920f6050c7d6808a84c3202c1f183e519ce40845e48e1b187e33741c48aa1143e288454f8a6306321a7c6c98fc904c205140a188331faa258c27790b516ce436c5a486870b9608145b6873f1676435c6bb473f88be1cfc5228080a1b719ec5aa8d85167643562eb90d084c319fc3e886830a5a2d543dd8b491a2e1c7c2e58b6704c243441a180e31675434631e9130a193203440e902ea16b086c3b183430df203548674fa588f2052638c87bf0b5502368418fa500122b9455f808d15d60524334867115c242d456e90c91861432e3cc880ea193154c3388ae10cea19dc3348a6f146627bc1f083e310162b6442990fd154a013486189cd139e3ac470d907509421ecc21a846d0e9a1d842dc8ae70faa1c1a861d0892176363c85fc62f0ece1fd285dc631216f0eec3fc50b58ba216e42dd848509061e4440783df07c22b64097812d231641644b050ab8ed242a618387bca12b25a4757902b1b1d42261dc90878ed21fda637c943126e31bc8474fcd926e250c4b68def1f9a423a841cfa50fe22084046508184ee09d415f830aa0d31d7c3fb4141828209da809c5d320793e960048fa515dd3f2637382430e353eee217850908c93ec64818fb117593e960048ae51f4a052600481489f63086477c4fa58fca19b45714f8ba2ca398a7b5c5691af53c9635481b70d6138ee2b585869c6f1f947c24d7388e219325e1d15d1f9123a622f88b78b8a166239fc45f0b8a41dc2ce820f178513ae42a88fd0c161efc3a3400980ca2d6c0048c3081b3080c8914009811a0024032881b16b62d7c56683e115f603645988cb50cd2202c39f8ab311d227344e78e1b116e35cc46484eb167d35ce2ea8f8a89d7293c5058a8b166228c40a28937076e0c642b4888709d62d5c2378eff166215a45458a4f028a282c18c8b21220e161c698c0e508823f52518c6330c6a3bfc7ea48b78cd222da474c66907c22bec1db8a8b1416293c73187f70c6618d43b48fd5116f43f43418b3e8e7f0f841f283b71516282c5278319070e0a5c51888cd18c62d5c66c89d31cc61fdc31986350ed2212c4188fd510de223c34181e3167e38b431d8b2089d7086c88990ce88df17a469c42639e9222e41db831911d10366046800900ca206c1f18b5b16be0edc5668a8b149e0c642378669101613ac73189cd139e271c6aa88c91d62387c70d88e30e7e2acc2f08f8b1f0a2cfc77f85f70d06051406c826316ae086c3b088b720dd098e4598a0b149e0c644e58b2108f21c6438f86e50dce1b8c131882705420d1405f83aa81b33bfc1f283b71516282c527831914620d045f88b570422272c590854508f21c6438f80d918b31b94819473f90160edc5458a0b149e0c641c3829514620d047ef8b5701a6272c590804d0e7e3f542a78bb88e7f1a0c2968523167e12742e38e368a8b0f8c1f281451faa3ba483f44eb901619a41db83190c2a13ac55985e11f16166c7c280d30a8a1fdc78289cd1192))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17642e685e3157a2cec5a48b2b01c61a1434190c5170a2134447895f119a314c66c8d851aa606440f1495f81c60e1c83d8ccd03c6153c2208d531f6a41d2132cef31d0217342f3895f070e09924afcaaf0cf61f9455842658fc63a042e685d90bce0c6434f82651ab22abc5968a031506291c87b8b430ad619fc340878f0dc6384446290c512bd099674085e30bb2179c341867b1c7a1e3c7d2897f19ce09944074fa58fca317c58f4265a1fe38f43f2831918123f7c5588b1f165e292c6c9856901c61b8c23c8fd50686153c132485d90ba1a1a7cbd0cf1c213bce74085cd21d22d12740c81f0fb539b6026856901c60e1c18c89371d4e2324443858b029a0d0c6c98fdf08821084085912c9c0f1b4c36c85370ac536be70f89431f492fbe375882a9737086c7404a59988a162a510c81f0bc63fba39fce6f160109866ed8b688117022c5698ad513da29b456b808d103a098402d911b0cd21cfc5648a59158e1f244de8e1b136e339c61f8a2f13d629ac18c87e30fca2b44565878f0cfe15ac4078b9111fe2b047fb890701ba3eb4551862302860e2c1d9834084c3022c56b808d15a628bc53583190d3e123c7f986690e7e2b242e587e5159619fc3408261159e2884563856b0fc62b443c786dd0e9e23fc708899d12e21ecc8628daf1735288640e86510fc61b4c56881ef0f1e2e447798ac084c3172c85a87e3158e0984568473f95ae1a5633d8e6c8c7715ac7cb42058d1e1a348454173886a034c2c5408b8116016c510808d040a05cc5b9869516563ffc1c489b7137a26d46738e1b122e2e748638abd0e7e2d244839045160905ce02d808d196a19a431d8a1d153a2ca40b98b4714b22fbc59c4d5f8732203a62ccbbf10c12fbe3f187e516d62d4c2b586810cfe1e3c5a38e071536297c50d869f218a2e444298b031112241c55d80e312be23346298cd90b12354c31181e292bf2e147ef907b199a257c8488ee894b319442e18c591abe1b4c36790ef0b3207bc080850f00421192388ce1b0f6518ee334805b07121f2c4db89bd187e339c455891717de431431d902520821c443c7880f17220f9452c8b4115fa241c7798b2320422cca779c5c31abe43bc2dd812d020129661c487cb136e2154838839917ad1c461c487cb137a22ac31d9041204a431448b89b719ce30fc3888a590f22203c5c883e51de6408681083890632302434f907b12be1f4429690c9093201342228ab51682241c57e4ef387121f2c4db8ce70e223bca820c03b007e294c10d827494b30c646738c0919ba28fc5918b1b043641bc1a1858314b223fa388c38906321944820821b0686034c3f1859b0b862d0a31dc3890f9643144db8ce7204226f448b8e1b187e436c3c7880f17220f943888cff21f63ba431d87e5222543ee3f290fa99ff02c467f463b8cfe0e243e590c5136e339c8108319181226fc66c89bd1c3630fc34f911520f615ac4af8bad221e28dc436888b120e078c31d8a2aa22b2cb45218af5170a241c6668aaca22740841c4831918121a7c87b90ff14962be4597890720f62ac44af804d219143ee18c8c09147e29ec58e8b1f16362bcc33f907b0ad6241c0a18d7715551c462be90fb140a170c38850fb8ca21e3c33490fb063230243f28c591506291c58e8b3d1dd219fc7ea83b51b260d0455780d30bb6166a87dc0b50172301c36a50db8cd2436c18c8c090d3e1f8c71e8b2514ae2a4c59a867f0d0241ec4af50db8ca2436c05a80b90da9436e3f18b43142a3162862c3e3219531662e18c591abe32763bf8c9ca0b711146cf5025a18a086c5474bef8fca0e243e5867b0cd238f43c7880f21fe1a0c4db8ce720420c6460489bf19b226f448b8e1b0d3e2c7c5258ee91faa3adc5f78ab1165e07bc2ed86510da538f63f187e5169d381e1c3837b1576241c5814dd39806233262cc651204930d62208498974f392487d4711806600dc50086510b4108165b78b71040a1c4252cc6df0dc22e9a102c3890f9626dc4de8a97142e296c3f187e516d208145a8471196de0e2459387cb137e33644da8cd7137a245c4db8ce7152e296c02d869f102239bc40683e507c62c043888b45120e2ae46c9905b10a6215c444886f03c618ea483c1ef0b9e385a388cb2721b635ea045ca210632023438886691c0e022c5b98173168e241c5b2821b0fca2d4c52c8b390ad61f8c5b586dd0e9e374a52cc5cb0ca23f4452c86cf0f1e1d3c66e8543133a1eca483cb470b9641ac3f187e516722dac5a982618b7215ac23686e310c22f2461a41738cf61f945a9408b811a0e243e589b7137a0984046808b011a19a418c83890f9626dc4de8e1b19ce3024810890720f62f2471e856b221e172c47f86810cfe26fc3f185bb0b72041c23681730dc6295c549879118b21c7a0b9c56b063203740b98850a21f23fc33f88fd1506291c3f18b430f1e3fdc407817302863f5426686089c7b43dc2e58e3ca1f702d405c86d69c7b1f8c3f28b4f0f1e16e42368e3ca1ef1f9459e490787121f2c4de89b719ce337418c890704360d0c06990f70fc63a0459a50f78bae43be328859a920f241c18c8ce718122ccc5298a8f21f64104102c67f0d020812483c31919ce302487b867f0d0241ac3f18b3514fe290c102408b87120c643e589b719ce30244da8cd7137a22ac66e848f0d3e19ec877856911fe) (ReplayFast.packedGroup 6 0x289c10888cd18c633644e98fef007a00ec515826f81c60532108c3e307ca0edc18c829720f62fc41a08fdf1456084406e88bb1fde346c1374a278d0614b42918d59155e013414b8dd30941239e18c83b700522ab45218b2d163619ec0269175139a273c75388c91d62386c75b420386320edc4648cf7126e202c3d987d1028a28c4101856b11ce3c1477f826b21be2eb2473c4f90b0d080e1f283e31066258c42b8319076e232467b880b1462051449b86870ad2221c47384f90406163484986eb01ba20aa473c319076e33dc5188eff1fb1080e03582029053207c3674737a2e619fc7ea42e98a8a296c50b8a9710523a042f385d915722cdc1c383b706321cdc4e689c71192238c5f883411fbe0e941d3880f1872084406e81bd05d2215c049882b1172428a39bc3b70632398c3fb86330c6a304c7a48bad132a1cdc3b78a27118a238c1d283a7101e30e40de82e917091cde18c87371192424c1a080dd225d1cde473873692af207c7df4829952e285c52d8545076e0c6434f83e507c63a042f385d90b9a178c55c8b37168a2c9c14b80e30d0639b44668853139a33644448e631aa618d40f145459d02179c2ec85cd196a1512014c0ad14ce29fc51e8a7a800300ac0148001181244e44f345fd90fa25222a2c3b706322ae459b8b45052e15a446290111c2110de248858a84db207c88c426381160edc046906f1be6098c50d8a5f153609b42a285fd086e0e1c55d85cf0bb62d1c59c86850d0620a46a8880e9053398c84486350c6638f22fec2631536297c50d83b7063219ec76c8b47139a173c2e188c915760a5c59c443784c6151454d8a5f14360edc18c85fd139a271c46488e310522fc41a083a7218a30e459c8211037a10dc5c245fd84c6151454d8a5f14360edc18c869f22fa20a4462829712ae2aec34285cf168d151654d8a5f1436202c2fe8545070e2aec2f285cf0bb62ca45a38b390d063fbc4e689cf126e386c77f8a311bee34c46f7495f81ca3f522fec3e307ca2a6c52f8a1b0d3e19fc33d814510a62d1c44485cb0b9e170c5948abb1672257c68e8fee8a8b202c54d8a5f14360edc18c85fd139a273c4e388c91c36238c5f883411fbe08445268b39052e41ec55d85e50b9e2ca45a386830a8929362e18eb30d062d1a2fec3e51536297c50d83b706321a7c73187f721121d9c2fe8fef0c6a1a0c4188b47111e172c2e781e316522aec51ec0e3052e33f46a945fd9536286c34f8b390bae176c5948abb009a45d2136cdf304c619a42fe826d070e0dec55d8b03149a19ec51e4a4d9be6098c5a9880f0f1e4482136c5fd1be6098c54d8a5f14360edc18c8a4d0cfe1a0476c89cd138e23244718bf11fbe0e94862880f042209b276cc6810cfe398c84486250c4e38f65d68e3c949b37cc1318a9b14be286c1db831916a629344e689c7119220a41a08b3901a63bca526cdf304c62a6c52f8a1b076e0c6434f917d105223141a0829701a62aec0f78957037a1a140e083a7168e239c8268e212181255e862911090530edc18c88e3074e431461c81bd221917f66f982630cd20f8458185fd070e2aec4ab89cd207a23245a3867b1be6098c1c38abb12ae271c47189cf1c3627340f783e11606202c54d8a5f143619a41db831916a640f45a386831fa63b642b48e1110521ecc3b387691faa3de486f48298ad2297c54d814516a624dc1f183e514360c642a186d10c8618fc52682b71fb213e4101858d21261bac4144fd9828a0c648848fd48407220418c806909f2163406e907f02ee080c1d54ed9967218f476c4fd38c2a3b6636885431db13e363b087b29db31fa476c8b6a92af2a6c52f8a1b076e255a51ed03d168d17f66f982631536297c50d83b7072a28f42fe8c6313a6255e73187f721121d448908b530cfe1a522fec26307c22c0c4058a9b14be19a41db83190d3e2fc41a0821101a617f44e789c71c36255c33f867b028a2d1c7c68b39052e40927c6ca9b143640fc55d859d199a117c3b38b290a9e1eca4abc8e306320d040698fdf07c22c0c1f183e51536297c50d8b531de62ce414b907b01ba2aec0f7904d168e1a0c2b481451c2241fc37488268bfb3f7c1f08b031536297c50d8669076e0c6473187f71fce1d9c4188fd512ae19fc3418637168e0a5c7c64263876e0c641c487cb136e26f46478ce711ca386c73187f721120cfc86287670ea208446188fe706320edc67b880b19fe363c13188b10bfa43c26f9c3b706321a7c5b78a5b142e2a5c1c490711fa63f644db8c8f19ce239473187f71fce140c7a489950ede37cc39bc3a50e6e203a6f9c9b7191e398c1db87f70a06339c1c48fe707ca0f8c7ea867f21e637ca837c08b196a41ba759c3e307ca2a6c52f8145086f215c54d8a5f14360edc2eb85db16522aec06a8ccd10561d9c2a784370fee3acc83a506f876e2dbc52d8a17152e0e248388fd31fb226dc6478ce71cc61fdc408880d1fce140c7ea8f490f4226543b75025957640860f7904c9fe718547314fef9cc6422445dc6350c663f5234ac6250c4e3f52132c8bb13a5022e046808b04ca2b5c7f98fef0b9a1a545644ff798a6224a7f7c8190fb53ed6568906d15810996045808d04ca3fb271ed0c5170909961328e3d16e13e96253842d08c938f640f8e3d0fb53e5e7cb8b849de718f42cd4e3d943e2a7c531869f0bce)) (q (ReplayFast.packedGroup 6 0x465c4fa837f006e005c00a8013006a009472e8a110f9626dc6478f370fe9466672c8d90a32f462400b80150026464e3f389aca32328040098017002a251c2b586151aed44de01b8033226d463e37988fea31327d44fc8017002a004c1f09187986200928c2c5c71d9546060b281e5027145f63f18998a2ef18cc3fa495f806600c44af5175883a134a8b8c8db06d12dfe36e8b7ea2df00cc01883ff02c1045608a85aca087283400b80150026410c73189b122db1854752516b8c563a3a478c83111e20f028b4c47913f9458e1d8884e994f091c1c18ca70f9536de01980351b6d458634b89f0a2bf1e343718e24970f0f945c3515d87161cda8acc017002a004c30a8641128e45562b58588a2a713e427d8df6a2a3065c0c98deea297174c2dd4c978f2e325a658c6831961451e18085430f79450e1db884ea28309541f98376a27f35a43fb513d970a44ee1f38f53101d44e6852880d1022449e4f189db004e202c1778eaf224e1aaa89bc6470b3d44d664787f5187e23fc3778586a267077c358512d8fea26b2893c1b5175d448e0f784149bcf086c6f351218b9a3a0288ec6df0dc2209252cc21b14b12e862b7856d174129662228beb06861efc52c51198f223c1288bd10d004944560198031228517f62fe814c919711e402680e30ad2232c46288cd122e335c6298cd9094235ec2c48d530a8619a430a81db22271b543ea86d0945b28b41a05111a2720d0a887c5d91d9544360028a108f631ec413c4e138ad2384a5c7c037006201e42618b8f098d44261778baea20f1c740879032a1f7001401250f7888e10fc5d150f38c561fe2878ce11138d2ede2b48dfd176e360a874c6e31ce5436e3f28946a1930f6440482d90699431e2e1859a9bb308746ec50c18ef21ddc04050b581fa0d3a851c5af21233a2438e49199232128283fc47b08fa2e221edc3d907b60202837c5af11fe2502802c56b200941364e687f6927715a4071893b0b154096216848ca02325fc38d4fef8f6630743e54fdf846a1c227ecccdd1339316636e8c5917353ec62aa8fb112553f4e6aa88c91ef31be476cc7c1067d112627984489d67316437b4e91846a1de43bb834d06a206a40404e5b951a006c00c89aa974308545d04e559a16348e407823f1d21110e1de826d8eda1fda135c6e1063623fa002c7610db61e44407880d03863954221871917fa396c4bf89851c3e00bc27f8cdd191e33644cf8be90fee33fc3d987b5032e0b147a4884b00da363c3e886a11186219c496885306121554002803d007600fc5278e3504d611140758ed7029a09b452f44438f22203c72a83df101a1b6c3b08041088614b4759899f133a355470f8c8f17d21bdc6918d0b0fea1fdc20d823f09fe065c1628eb71ef2242c23f85a51db13de627f823f03ea0f7c4818827089215bc76cc88706be0dc45394eb780823ada759c791101a14b42218041101e39540e186db0ec233fc3d98853106624a44878eb30dee2efc4e787f509f61a842aa4eb38a5a106c27c847f0ce21552221c791101a11e423687910cd2110c67f8a83133e35546688ea114fe1f2454d88298b8e16e2221c66908f21e443b084430f663acc2a185531a46282c5018bbf137a273c3e487f5143618542e68828888701043c886db0ec2267c4ce8d55191e2fa437b8d230fea1fdc40782c50886065c72a8eb7975a37ca759c0410f221b6c3b087b30f6a153c24886f7177e273c40787f50fee39546f9819705822eb272ac7910ec20bac1718d0b1caa1ed2736cb9d1c220d9c1b286e5021204345c54c45876e18841a08c450b1138f60e681309be714b46e9c1c3170936261b382eb06d111c62b984710b5d354606a831d068132962cd859d035a32925f1cf7717c534c6393805509852ea63718ba89a3b116c45b4cfd803600740224cf78cfe34a25e8c57117a133be01980370b41304e2de853d1a0d2f4633d8d7a949b17643ed4a3d886a1662518c49f147d289e05880ab2265274e33f880c92bf07bc0b448e79342317245dc56b0c09080e0668100823b21b4445811d03c6052a045c08d011600a4569820318611cde0718ba517a20d02265c1f705720a82101cad3145e27ac53583b70632080c74085e70bb217345518ac71592038c65a880b0d063fbc4e68937119236141a288bb0ed20afc782420395a628bc4f58a6b15aa446c10184cb158e1cdc1c58aa30b9e1f2456489b70d06323c7f7473789962b1c51789eb14d60edc18c87cd136e323c6738fef06821a0c0718ac90b9e2a8a265ca2f13d629ac18c85c30bb62b24551868307162e944db89bd191e339c70d8e6321120a540a14203901619a41f08ac115a628bc4f58a6b076e080c1c58aa3207a2b24341867b1596132c5638d691fdd132e0f78ad30c7a1b442a184cb1e05151638889ce8997132c56942038d3e080c6c4866907c22b041f28a2f13d629ac73190891fde18cc31a8683175a2b24445903d0b76078c551810701c62e9466d814a8407362451789eb14d60edc34f8e630fee42243b382030e6d0ba60fd8220842315a467742038f962f447f340298116023413182e918620ba42a283b706321a7c4058e810bce17642e685e3005208441c38aad1456279c5138fef028a27344e789c7126e232470d88e314623bfc10191070ece257a108c319076e00a43e3800111ce) (ReplayFast.packedGroup 6 0x16b28e8c841009d473e0838d46a3971dac8b951858db61c6a4f6c5710cd616b2032c017002a004c03289b1230a268c34b8961071627a41c489ed0f9226f44df8bc912da472c8e7493f88f224fc14551cf8026005c00a8065136246144d1869712c20e2c4f4895f141a0904019803102d2445467781db140a185433886aaa39701dc50886db006200d42ef85c913fa1cac5028479127e0a3a4afc5db12bd461600b8015002600948e58a4d221b01dc5089185140a1b6c00a8013002e283476585dd13fa11e488689ad226e251c2b8866b0f2239ca886c0772219472e03b8a11002e0054009881b000a26b272ad1cb0481019600a8013002e01944e682411c3e01dc72a8a1080cb01dc5088241002e0054009806512fe395601287911ca9472e2ea9114a13b427450651938c5637da8b7c7e9128d019600a8013002e45bc50e869712c2472c4a6838713d246b450680651296464c8cbc077232e28428e5d16f143a01dc5088017002a004c8e58025000a30544d651cb80ee284400b8013002a1b6c66e8729004a27f4750844522fb26b437b874f22f945be3e489b7239628348e789e922de00540098017006a00cc1a58961187e337403b8a1113c6276c013909d23aa1f043e1831d06360cb41978be90df61624281843f0c5a20ac42587650049427600b801500260f7c408880f0cda251c3f4909ca2df473c4f48017002a004c8e88961071227b48e689ad079227e418c91d5048200c401a83fd22de0dbc14551d580ee28441208373024e1b6c50291d38ad223fa8e8c3b1002e00540098db721e626b28e7c033002e00540098035071627c46db834b135a47361d890f2a39726d466b87c70afa00cc00b8015002600d46ee89550716471a8e4c5690b5d471e1a889f09bbb0904018890712be17946ee51c58bca257a8e0c6e50dce20aa8b4c1b5036e20428b0c1271a11451e09385cf19bd3cde12c80a102653b4674485ae886f0bec12c4077802a004c00b8437143a1a5c4b08037006a3b44392894d0052252c03b870c80f30bf412c407780ee01e43f587e70f11200e0f7840c886f286400b8015002610dc4a691470d2e25843e589bd1c3600dc01a8791005245844018f371fdd458600b8015002610dc4a68037006a0c1479b87b4a28f0e248b0512d8f6a321667c899e900709041ab89e313b6203c3e8880d038623da21bc7c9136e323c21b80170026005401b80351d4a1854386874d100644b221bc241002a005c00980250f923b4439389b519ae1f1c50091471bba10dc0938c84886f005c00980150d2e258401287c9137a386c7688727140227f45e489b7187e00dc01a895501c60e2c21b4ddd940227f40198031140a17c42f5856908f207bc6ee85aea28f00540098017004a1f244da8cd7137a386c1208033006247044f4911502ca281408391470ad245a42d751c383d21b428e0c015002e004c34b8961174a26f470d8025228e27f45e489b7187e0e2c0718037006a10de3c88f37006200d48df828b047e1c6c7f7871f0f7e10da8dfc3010f221ed28a3c037006200d4393870f0526131c3a69146a37b0bac40751bb864615bc47f51b98db61bda8dbc6b10a46155a8dac439174546be2228d810f7e162a8cdc6210ff1462666f8946a24f15ac3108588a22f1fb44a5510f8c56398a798c5c90b39366e4258d7d913a08825ecc52d0e312e3e4088c3910b927d63f289ac9277052c0ed86d2919b038c2b4893b068223144668cd719b2366a4b2c7e71295090600b8015002646248c980150026005c8c48f31143a27d44b289b11d4a00540098017006a31444b0910f1d9617844aa837d141a171c5028671022217744fe83170c2a2e3c5ec894d048225a44e6902b214a1fe465f8dcf077a449a120c04d0ce204444f189db004e3a9c7108eb1128605348cf83691b1211d42d68471018609045c44bd98062005c00a8013006a0a3c012823f235e389a5c7c671002e00540098f0713da1c9488b4965802a004c00b803523123cc450e8c5112c227d418b9197142235f44aa837d01c625945068b8f13fa466c3348bd90e4a253402682471b5a041c08889b3236717342dd51b1891214d43674dad829a36b41b44bd9971e15f400b803517b1404612390109e0f091c23c8f06a337005c00a8013176f32d40124b8f806e00d4391870a92cb00540098017006a46247988a1d18a225846be895513ea0df48cb8a110d3e18ac5db89b3233625944b787230ba22e3a8cdd189002e0054009866d2341259631580150026005c01a8c5112c20c5c4f189db004e25945ce8efd101a3d4c7c98967191e21248cd49658c5625947c9ce2714312ede3388bb69afb465c5088f31143a27d44ed813b235a283431591b10bd217544fe8a050ad219c477e8cbf07ce35f449989651f2616228d8cf31143a46b450689f5002a004c00b8035231231444b08317006600c40b28169020e076c0f28139004a38b479d89fd129a154c1bd82470d6246be1b48b9d12c946b62f3895ea32f001450c4f31a31200cc01a919713e20f0c1a94a159422005c00a8013142a1d5c79851ab8f42214a8d4c7d10aa9469e1f48367038220428d2c4ff0fe9468e05f8174a3371fac4cc5197a336185475291972336462400b80150026280431091a18fda251a843c3bd210d467e1f4810d06cd467670085aea337))) (q (q (ReplayFast.packedGroup 6 0x192c40e89ab004a1f943f189471332268e3368dde8d5b1f9c833894a8c9727a41e986ad00261854024809d008624c41a6834f05a606ac18a864b1dc602041428235128e26c46ab851112a215ac26087d912de268c4f8c4451c291ab600989e907a6027440487e321920c541a682350d5927a60098047008a0dd400989e9013602744ed495f87a6257a4f4c3d3081d1ab6356895093c719ec40649db8fce0fea4ddc1a703e125863368e6e92bf068c1a7494d86fe0c5c634493b8a46374a356c0250dda1e0c00989990f1e203c1ef8047008a0ddc4d783e112c91a5e33886a884272fa44dd82128bd7043c34285ac84c71e9c38d42418432084e1098ba2823b1f9473c8946814f085418d834280ef10dc1b9403381c600ca03ac12f06e5019640f8a4c806f1ab45f840358cf6377a019c44518962962018c5e30fad00a623c80278ae219ac2d5401788f2111466440158d022042009d19700ca005c00a8013135a36dc4b08027182a268c3e689bd17921f9c4fc802904c62532014c077142200c400b8015002600d48f14027802a004c00b8db712c2009c1208033143a1ca440d894d0fb617442f48029221a252c79b8d08806700540098017004e01943e989b7136a323c66b811d0066283401b807507be461a03ac07503e2005c009801512aa36dc4b0824106e60dc409987e713f2029c4d885c51d95029e18c808d0e6e0a047284037802a004c00b8db712c209041fa8373020e04bc5028ff321662802019c81d00ca1f4c4da8cd7023a26fc66c89b700ee284400a8013002e36dc4b0824100660fd40f48371082210541d883c9050227e4838894c8067005c009801512aa339c61f8077142236dc4b0802700ca090401985d70b96280450281330ad2038c684858b13f20c648c783428067207400b8013002a25546db8961004e01941208033006e029c1b9810721de280407191591275029e40e80150026005c6db896104820fcc053855f0d9e19443209190806f19a46598241006e00c4009837306e204cc2db868d097e029c35f834b85e6105208ec027238a283400a8013002e090484e8373020e049c50291432166251c89b89b0804f01940198031002e005400989fd13ea268c3e989b519ae1a5c500811d140a0d2c50685eb004e27a48eb816486971a5c00b8015002627d44d180650fa626d466b8ddd0d2e280403b8a1113fa111400b8015002627d44d180650fa626dc61f811d140a15a42c58c8f006600d44aa80e313e236dc1a589ad07621fdc3b08a18823b27f434b8a01002e005400989f513460904019803512be44544aa8027238e28342d180771422111403287d3136e30fc00b80150026038c08e858b020e15ac8c4402780ee284422280650fa626dc61f8cdd13c6276c00b8015004e004c50a89ad1b6e258407191af0b1e162c281862d0f7e2e845f54a15991e30fc03b8a110066005c00a8013006a18ac8e690990696038c4b0495f93fa1a5c5008017002a004c4fa89a30482257c1b98107024e25542fa869f0b4600cc01a91c7023b01dc508844500ca1f4c4df8cd9136e30fc66e824106ae278c01380e3235e163c2c5814b0a061efc2b7916903222fac08e821d1759257e03b8a1113fa28042228065002e005400989a30fa626dc61f83df1022257c4d68db712c2436c2b5866d0b16283407185cf13d1257e03287d3136e337403b8017002a004c50a87e9128e15ac3108e148d2f019400b8015002627d44d187d3137e25b44db8c8f04821a5c4b0895f1d96170c5068cef07be0fb44fc88110cda251c89b9043135933be76585c3141a005c009801519de27f4120807506e604bc0f88ff5135a44dc75289470c2a19b47c94ff58fe239541d8916d0ff13956410841099df4774120495f848239544af8cef020e42741b94cef9caa005c00a801313ea268c502869712c201943e989bf12da26d466b89b719ce323c66889fd08e204ec2be806500ee28444f189db002e005401380132286251c89b89ad0886445c67785db141a19c47ae85ad212a40ac41887c30aea209443482151fe9445e0098015002e44dc4d680771422185431e87f5141a1dac33891389b87370c3fc4ff38026005400b9143128e3fcc88b4e55802e005400989f51346281403287d3136a335c4db8c8f12aa3954083917d228646828bec0150026005c34b896113f23fce00b80150026450c4a391371d4a3fcc4d651438ae2475272ac017002a004c4fa89a30d2e25842be80650fa626dc6738c8f00ee284412089e3004e34241b989f907be364c6558947197e44dc4d68443076e1fe48e5914293eb27f400b8015002645f44fa8e5513613cde00a80131e6d4436120801306e20dd4750c3f50265395600b80150026443401249f580ee28442228a0d002a004c00b80250db6154c75080771422111400a8013002e1a5c4b0897918a6300c24c8479136639544aa80e30b1e185c31589f5128d45f603b8a11002a004c00b869712c227f48d6881f12aa2934500844501c645f44bc8c530b1e162c30a856b0ad2251c4d986890b9a46c42dc517d802e004c00a881f149a280403b8a11088a009436d8ea19d4245f252cc21b14b21f045f551e5838e10528f1c28f047e342c01251e1847e0dc48efc3df209147762e49114a3b7121426051d982c2475e08390b28723041c1c851d58cf6) (ReplayFast.packedGroup 6 0x2e9a8ffd1e315421d9c54c51fd8c6a1fe28fcc6330882161a866c0b5016601bc0b48167019a0412725c13f012e025404c86850d022a146038fb70b9e47722f5c5691c290c0e89a844a827f2a6453483030ad2478c55091f9153a1f244da8cd70bd62fec4db8c8f187e15f409f8ba70b4617c4247869f017202d472586690daa18543fa87f90ece0b248a88791219947e609f80b9016a24d48fbcd2b0da904fe746813f0f9147d63cc83e7101d47b60718346827f26d466b89bd1c3626dc64787c723c62a8409f86330c6a0c0c2b48a690b4615f434f8a250152278454c913917f617c424791ed0f3217ac5c28853175a24a43b491a90fee0b043de51ed937a386c4db8c8f23c62a8434f880d0d0a43348d7c7690fee0b043da50cd937a386c51280a913c201b45d6892d170a46a417187ba9c9f14c48664bfb99ae2fea3d8c22f06a504fe54c813f0f923a3209fc3030ad229a48f18aa1015227844db89bd136a30fc64788ab122e2f2466b85890b0e36143fc87f501c210d42808a7105921d343b0806d15222424386820f046a29b47278479009a16bc250813f0f61393e22584210836393a724c4350e0d0c0e05c80b5150a301c1818a9d0b9a39243684cb98fea10d465c4da59a36449a181ca6906062a446818c8f187e33748f18aa1235e29f46d28761153146be8f18aa1180e2a1404b80950132172c8ee8a991f6e44263b091ac9b4b11146c091af0fee1fd437e86df0dc218cc1628da4860729a48fa91ed180e2a148f18aa1144a02e405a80a9012e02544f080990606172c36886690d123edc310856b0f9a35d44db80e1187e323c47e858723361fd445d8603101a20442799108860729a48fa91ed06062a6453e91f723c62a843e689bd1c3626dc6478095012e02647db8a25015227848fd884f0fea065c31987ed0fd229e454a83b90f1e377c5d6880f23de05128fbd1e3154215ac31087cd1aea26dc4de89b501c630fc64788ab14e2161c8cd87f5086a110421c82c90e1a3694107823514da013413a820103fe3842884c2c9037614ac88451f5980e2a148f18aa1017202d404b809501320ec48fa83b1150a478c550857d012e025404c91f723f21f344db8c8f23363edc54c91fb8ea23a628fcc3b123c6213c55051f794d20e2c1c6838514e229b453a82350802290450651f58daa1a247db8d6923350c0e1818a98a3e71fb47db51b1a36226da181c74d060632d28f8c7e91f6d47b6534838b071a29c46168a6c86071f244de8e1b23de26dc64791e315421a7c3fa86350c4218cc8f68302a3df148c29887b2a3db070c6184303944a02a44f0868712ba258c5d6883306061e643da51e3903a478a8f5c7991709478e05c80b523c6392436a51e98dc61d0a8f3c7190e3e1b9c12751dd817202d48ee86d0a3c719040d851dd8d1244e45424d3d86a20334506473787161cdc0718d3ca00715ac80151d583ba1aaa5e9c7c917a61bea8e6cd110b11472e3ab86f89d4702dc05a80b3012e058408f8a7504ba0e0c1bf8a6d1d4629c28e3c76b0fe92e0e3e4862b170547163018735101935be3b08d6ea37b18ac75cc7511d7146c664791ad8c421fd273ac5691ce946863158e6aa32f3b6c315899d2323323c735518f8aa611143d98fd90ded46263158d70a30f0c7c881517d91fe234c5de4e45862e0c647228a74a2db05a40b380cd027144e689c8e22a2b31e4454c51398f9226d45f68671151a025404b80990cf63edc05a866901721b4431e8a810ad2190455086150d061a1451280a913c21f2470a89b7086a30fc64789770b121fd43fc81930a020b245d68b850f4e44de8de871ea22f06fc42b51158fca3eda886c0fd0b35441e37d87c10685436e2629025098d432e0028a98a193024c451824ea1831f2c4de8bc91a162a623c2c0b7016a1e1264ac3ed00f60d3c0ce81a3075e10343f582f1192a0d3284ec74f0e81422e5788ead162501de03b8374a0e300840814ff386a20d340d48ff2a08f0d34821c3cb079a02027fac351069a1c2438581a90a2e3fce16d808085c70b8c8654f938fea1fe43b383bb1b1d3e3e5f68cd7029216ac2d887a50f7e15cc2ba910682932fb466b81489ecf171c2cc4f478a3206b40404f378aee411a771c6130fda07140cd817e9dc323f430188bb102214ac0dd80bf030e0bbc4268857170a221441590cf02ea0c9447f4ed98cda1f244db89bf1886385447e896d088e111445d8811214a1aa40dd82ef1e8d3b5630586030376062c7c74ecb9012167c38283529b7f1dac6df4ea5876e0ef41f588f31b1d3a4681586a90d56151c0c78bae9bbb29d400d8019003a26ba6e9c02f005a1bf26dbc06d132e1dba67ec6f11db133be3e58bd31b3d2556534801b003a00644aa46298aa218a434b4ca595ba32765758ae108f239cc3c68ae897c712cc6ae464d88361932009c01317c50f6e00983da840b004c1024c5b802633f25dac01319392e8e00990c09743004c7484a598026329250ec01321150276009809c8137004c04d40458026011204fc013013d011e00980469433004c7b340498026012250ac0131dc528460098ee0941b004c76a4a058026316a500c0131769020600980808ef7004c3bd48c1991e23fc3fa8f5d083e18bc31588c093fb2e5c78549f9934226da4fac6dd1fc127a64db8cdd2371067e0cf817e8c97)) (q (ReplayFast.packedGroup 6 0x388c09f8a8d012e025404c8ba78cda44523c2c13f19322a3211ec13f151a29e464c9159153a026404b80951726462c09f8a8d047a29a41c58d87136e323c3f38aa108863d7412f89bf12da33644da8b9d137a2f246738a25015227843c28bc30ed601b47a48bad125a228c5d38a7508ea0ec467e8dc5170a077433b86af1022155c88f8497092a2f4c38e8215049d37163d3880f05d646125d3c38b144a02a45d34bc3827e2a347ae838b144a02a44f0884f0fea0ec43178475175a29d45d3c317233e44f23c2d159153a026404b80951726462c09f8a8d0716361c4db8c8f1542110c7ae89b5173a289405b80b5015227843b08e8f1042213c31783b1175a11d42098a751c8a467c8fa8b8488eb02dc05a83ed081908f623a823d14ea456454e8099012e02545c9918b06fe11d43c28a85127e361c4da8b9d136e339c05b80b501663864107821b14da0a2c11f836506d20f7c083840d1e3a058211ec785150a2e4c8ac813f0dda02dc05a80b300e201bc70e812702c2174c684810514f2007c841823d0e560a4a49fce45062e408c53a47859502361c4da8cd70132025c04a8b93231604fc54686710ad2423c65f880d17f61e141b081bf05de0c645d347858ad23e6c6c344759b0e26d44de8bc90132025c04a8b932316456454e813f151a1bb405b80b300e2385c2e485df150a29f43388785071229b45e1847503e61b8411e893e9787335c2ba8d7a88eb456454e8099012e02545c9918b0f0a0e2409f8a8d1c2e172454286711b0e26d466b85df14fa35cc09d89bd122e28944f08825104e2104027847517862a8465f8a25016e02d405483df028a37142064bc39b0e26dc6478cd10132025c04a8b93231604fc54680a913c2110c84a4785827e2a3404c8097012a2e4c8c58d87136a385c2e48a850ce2335c2ef8a7d1ae639442be813b0f0a2f0c53a4e51827e2a343388cd7144a02a44f087c3063a0c6c65f880d17f616b441582ef222d2f0e09f8a8d0ce2361c4da8cd7136e339c04c8097012a2e4c8c586ed016e02d45e18e5314da002410d8a79067e0fb47284bc38132025c04a918b144a01c44f0820f047a0cfc1a181f303262f0a729d159153a02dc059828b047e43023c2cd87136a2e744db8ce70132025c04a8b932316456454e80b7016a02cc18b8e19041e086c536828b047e0d941b483df020e10340b083b10f09386618b80b7016a02cc4a683430762034c2068e6702c1385e6c389b5173a26dc6738099012e02545c9918b22b22a7405a80b322722a1470b8e1914ea0c5c05b80b50166059c0b481070f0a394c1b34b93a2b22a745c98d0284db0ee41364b93812a025c04c9207154204fc54691f10c363edc3f4920715422a543ab86dd24122a048f8861519ba456454e8de90dee2e4c51e51f1991e481c55087f91af20ec454a813f151a02dc05a8097012a026420683df23e22042904c0b7016a48241e1840d027e2a3404b809501320f7c408866d23e5482609f920715422a343158a79027e2a3451280a9012e02544f080991b0e26dc4df8c8f12da35e485d8a95173e47c633691f09b0f45646c35207a2b22a741e987e3152a2a641a686dd0e9e083c6f44e418f9239044db49e993d21f225f9c7ff17e5480e0108100a2b3432c550881b1cfa456440748358ce215a431588350b5548062238e14a3ff140c27e86b0a3f7310c7db51f78eae1b746d386f923c70ec4107834ca3bb081c11d4e8d8eca363a725c0b701660a4c1038290978b1e643dd4a718e9a2f123c2c0d3068203f453841b18bb639320a1c6270c4a2eb209fca99016a06c405c813f1502050c54285c31a561b420a1ca991862025404b80990f0a388c33d8fb70d0a1a0c40f8a9d0f92050c7544ba7944a02a447b4143937a386c4db8c8f23c62a8454c8a25015227841f1908910a63e4c0a1819723f61fda3c2c785153121ae3a68f2a8f0b02e405a91f7036304fc540863d036104fe3c2813f017202d404b8095013215a42b58a85180e3edc2e786890da11e1609f8ba70bce2a743e489b7187e392c09f8ba70bce2a742e78a8523c62a842f28a7d0f9226d45fd8cd7136e323c746857d015227848ee8635153247fc53a92011b1e21ac9018a790f0a36a409d80b5016601bc083811702c202ec0824e4b827e2e9c2f38a9d0f9226d466b85cf150a392c902c811037e16b2901c9e101522eb45128fd5218a20443428b84a403421c8448a7114f21e161f68784a3ff1f244da8bfb137a22ac70d89b7191e337451280a913c23b948fa8b85175a421c3b4908914e21fdc53c83b105820b143de909f152230bc1a78a6d01a6162c24b838304f1477609f8ba70b9e2a148ee86830d0a2a6409f85e7153a173c5428e8d23c62a8451280b7015227843e489b7191e1fd43fc82c9076245446c7885323ea431453a8a7907da200a8eed1e3154204fc5d385cf150a179c54e8e8d144a02a44f08a990f9232c44db89b5191e335c3fa87f9101a20442d682c922a21e640df8bae906b20d44a04ba7827e478c55080b50166025c04a8099174e207c54e9139180e47747db86211a22162406981689d1b478c550863323fe1fd44e689c7126e23ac8f18aa10c6604fc05c80b5012e025404c8e8d150a301c2e786d10cd21a247db856b0c0613cc2c34e8d827e478c550856923f229f42f291391d1a) (ReplayFast.packedGroup 6 0x2a4409f8a8d00de18ac3a68e491bed368e00f822f1419333e09f86711519204e069858e815302a409f8a8d012e025404c8a99199e2a543c78cfd1542206c73e87e51f6e19b44094cfd8ea201ba667c099012e2a643c8813f151a02543f491fa815302a454c4cc7a1763f52640c66d0c361aa2054c0a915392f1606a8342974f0b8c5e24a25990a1eca4f0c5530f1a3c9c78541b7847a2a443a68775036d27660938374927f007c0804835809a320471547fb8f7e1622326ca0d1a7a007c03b40a999f202a20dbc06f154102a66d1813f151a154c04b8095013206dc55087510ece1da454a87e91f6e19b409f8a8d192e25a451280a913c23abc357880d175a45a48f541b78fc604fc5468097012a026454a8ba71bbd06362e984c680df276454c806f031a29f2037c1b7150a01bc540813f151a18ac11e8a9108de29a43fa8671139a3f344e8418d827e2a340378a810c56333c09f8a8d0aa619346398a6d036e2a140378a810ad218ac51280a913c224dc4a1858923f2034c1a783b10ffa273c4e88e1b12da37243d98e270d620c1c1728e4f0ce606345d741b78c9a04fc546806f150218ac11e8a91144a02d405980a9127e2a746398a6d1c5a29f441a87fb139a273c4e88eb11c3625b454c85531b92389c35887b3060e0b9433491ef036e2e14663804d1c3229a2663c13f151a02a44f084a1094611b42208bad0b72077c719483581a601bc540813f151a08f4548893f153a38b453e8097012a02643fd8a99139a273c2a989371c361ecc893878f1d323eda326c64d00de2a0409f8a8d0c561fd44e8896d139a24dc6638099012e02548c5806f150204fc546862b19fa29d41be8a69219a17a42ea8a7d150a37dc3388ecd106933f64e689430132025c04a918b027e2a341ab8cfd14da02341c38a791d7e475c6844cfd847a2a4454c8357139a232449b813f151a18ac05b80b50e4a371c1078791101e373c1ef8ebf081a038c6c183b10f860d12663c099012e02548c58a9d1ad204fc546806f150218ac73190cb0ff919363268937139a1fea326c06f150204fc546862b0c9a333a3fdc06f150204fc6dd464d8ff629e404c8097012a462c4a18cc700de2a0409f8a8d0c562a146fb8569047a28944f087ed1f061fd441a864d138e27447288e1112da109c34b4cc78ff629e404c8097012a462c0378a81198e038c89391f2998f331c54e806f14d2175486647fb998e2a7404c8097012a462c0378a81027e2a3431580b501660edc18c87fb139a24dc464834101a6038c5348cfd0ad22a1470cc5d502d133f618c83b7068203745f8820f20f604fc546862b047a2a4451280a913c2161c21a870b0e461c9453e8a6d23f210e48974cc780de2a0409f8a8d145b18ac72349d9953a24fe0378cfd150124d61db8a2c91ab038c1be834080df04fc546823d1522276454e8e8714fa235404c8097012a31cc8c58725126a01bc5f08a8508f2167c22c86711c9624c466381070b6224fc4a0406f93b22a7446a806f047a2a446fdc72512ed01be46a89d9153a31cc0378101019a331e00f813f151a025c46a89d9153a08f45488725016e02cc79d82910b8e09746638a84927f323c3fa8f91127e29e2639c23d15221c9405b80b31f35276609f8a8d012e025404c8c73231627645348ba5136e323c1468fb71f223aa24ecc23d1522276446a8dfb045224c40788ea3041e026404b809518e6462c05a80b302c2047c3e68a75136e26d46738b9d1c3137ee04c8097012a31cc8c589d9027e2a3446a823d152202dc0598dfb01e224c4149828b0e4e094c54c8a7d14ea154c1bf87911fdd37ee09f8a8d016a02cc0b485c90bbe2a1453e87c9153211e44db89bd0aa6323c48b8dfb0931430607e835098e708f454888d5046a1f244db8c8f18e5276609f8a8d047a2a4422c89d90b46301c45b8a7d0f9226f470d8bf51531276611e8a9108b21f1c46a813f218216642cf89d9046a03f438587270be5276611e8a9108b243042cf8599027e2a345428021012e025403780990202177c53e848b1fca1f2426489b7137a23f45e48a991e162a544ec8fb70c3615c43358602a1970ec46c68a78a18318546b54f9b846a0a4a7c8c3b70fed25de2f087dc927f04fc5468097012a026430d91f291ab235454e8a6d0f9204fc54680a9012e02544f08099136e26f46478bc90fee1fd431786310c363edc3f687e914f22a546c883b90dc61e6c1228719101a3adc40748d594da25dc2e38a85027e2a3411e8a911d0e29f449f8a69009a11e454c855311aa368a732d171130d25de5368a99027e2a3411e8a911d0e29f449f8a69009a24d42a98da31d6241d4250843512ee3d9c5424da3827e2a342a9899f1f2124fe54c8099012e0254732918b0bc204ec11e8a911d0e29f409f8a8d016a02cc2a98167020e1e443d98dcf133e2a1475f8e21127e0dec6d14f798db6462278ec5e90e5d399e2ef859a8d8330fc66e86c09ca7094c1b84e45803e0412711c7c91c0227b270bc5df01fa260a6c3ccdd19ce3de267ec13f17062a325e1c01f040e2832360c6c10b0d2e4e18b8368913311143158d6e8f0b1b743a78de8847b026404b80951726462c09f823d001229e48658dbc847b361c4de8bc9136e323c04c8097012a2e4c8c5813f151a289405489e1047a2e1c3c28bc3154222646e288529787)))) (q (q (q (ReplayFast.packedGroup 6 0x336c0a64c05871a013460251f185a60c528f5c5db1d4a166a8ecc2371fe61c328ebc2f3062946ae3d191aa986b454c61a4ffb8f363fea8cec569233a1f22678c5e513b2049c8118ed319e202d2304c6210c11472e1e883cf0101468e2b586171ae93c763ec8f1d0fb5462639485dd0fb9459e12980469c6f2d043c880051692206c3ed8e370bb22cfa71bc69f1c6e20328acc2290e1544f6113834c8e2708bc38646958e2623fa0a1c9b7191e43140a1869513a71e5c4e9469587ca422434a88531f25050e86289b7191e42244088c390d02214c5c281431f2544e602b84bea23f094c3985117878e0f140405115899a2eba3d6c0a30f5943c63c68b44a19b0fb41b850cb88f219ec58f50ad91ca3bc27a3cb5d0c2e2d4a037c06f1e8d3fce0378ff2a08f01bc8234ff580de3fd2009c06f00250f6e03783da840b01bc1024c5b80de316a5dac06f17692e8e0378ba2974301bc5d04a5980de296200dc06f003500660378018803b01bc00e4a1580de2852508c06f142128160378a0480af01bc02b405980de0162040c06f01011dee037877aa13b0b2447850838ada15bc5c5507f8d6a197282fc06f0c921914040504386a2089c0225033834a42d2812c6dd23953f7e037801d21593f3603782351fbe1c2c28b8ff29f63091c57d4f9b8da61b5c28885629f0701bc8214f2785b60b641aa4ed981f20d3a766c7c9136a335c85989bf12da26dc6478c3f19a219c42b4862b1b9e1fd470a85890d563abc40887f90a0204f417782c922b535de3e489bf12da26dc64786710ad218ac6e78f5d0d5635dc852881122d20bbc23a4ec18b7217042e981309d7f01bc00e91669d6b16ec754c0cd0261151e23b854709413a96037864f0ca60202751c06f08be44c4383870b148a146416c80809ca32bac3ed8f3b103639420b6c4791e16036e74485b081972eb441380db02da032a74cc02102653a2e62186170ad61e4476c4cfb839a33ea743c75115d139f624285b8873b1fe41ce86049cf72bac728cae7000a2bba71ec38515b106f63048603037a468a095c12b013538761f0831f06d937ce2368c369bcf17342dc4de1888a2ff26ecc3e1102d375629e80b49b8f207c5724dbd88f236ee3cd8bfc9b1b11146b8c47917f934ee56d831f15b133f687887f499f703440bf4ccf80de006462d499b93362cc43108b4a98e704840828168988b14443334c078a66141c2b24aa1824a16ea54ed1031c7d2a6612a8370952b01bc00d801d003226b2548c48d151b130c262850f08d12a1602a829285fb0bf40594a81825e16ea059c06f016529a64cd87f4884f1efc21347ab8652022a3d4c56b14d1002619480088eb71d6c6ec46618f5202943d5465d8cba01f43304a7d81623ec253cc3bf1d49022e12f808a94eb1b6c6b84241805a0902536c04120fd29a618c8c44943b0ca4045493b805a417a498c03f206517be1c48de688eb02b473d44498dba427215ec0b112750ab60208df2847b170c8774239883a112206cc2bd01b106de17b82ac827f034471e40b7898614d426340b580de33ea059c01b143902a63158c9281332cec8598b48812f08e4386409580461232038c87d127901be11e8a91015229f40378a9d027e2a347168a85196e2a62037c0a914fa08f4548813f151a06dc536872700de2a0454a85ef1b8e2a12037c1b714da04fc546806f15422a6404c8097012a1e44621911480df04fc546823d152202a453e87270132025c04a8071231602dc05a80b300de18ac3a687c9136e26d461f8c8f19ce2e74498847514ea0c5c53c8a6905260a44107823f0686034c69d84b894f3026404b809500e2462c11e8a9101c638ac2c7820f086a1c3a23ac099012e0254038918b1cc629e47048474926304fc546862b0132025c04a807123161f244db8c8f1cc629e47048d8c8bdf02a453e823d1a422a420dbc07104be1f1c09f8a99210629e46de8cfd1d1502e622f859e80e32a6405c8a6d00e22a146678cb4817302a453e823d152202dc05982350e4e0a4a038c0b9153a01c40548a7d07060e3453a8a690ba6387205cc23d152202a453e87231c5a2a147608aa11b7624cc66b8ccf047a2a440548a7d1d0e2a047168a850ad231cc39180b90166025c2d5908f08da041c26285e914d2368c6fe82591ba901c611e8a91015229f40388e2d150a3b0455087231b7624cc66b8e87150206dc847810700de1d34384822f0e0e15a463980b90166025c04c902504b213142f48a691bfa37520dbc23d152202a453e80711c5a333c5424071953a01c43e989bd179208f454880a914fa1c9c5368a9d012a025c04c813f151a2a643c88c431f6e3ad4653871b1a4629d20b9ce9706e101c654e80a914fa08f45488071150a06dc22f8453150217bc2b489310f9a08bc1fb8172836f04fc5468071150a19c411e8a910e0e06dc6f045ef953a2a04542813f151a02d405991390f9a17bc4da80ef19ae476254ac5a3180e02a453e823d11d22a42038c23d152201c4384822f015229f4383845312623f7c536807314ea1f3c4de89b517922e741238a949c970c7c4d04a959b222a543f58a7917e70f847c04073825a01da038c07100e606dc5f987889c670ec470cc0d3069d36ee037874d015229f411e8a910e0e36ec22f8a809b8f06dc54c8dd1152905ce11e8a910e1605cc1a84dbb847a) (ReplayFast.packedGroup 6 0x295c5898b4316b244047578fd4a6b72c641f08b04a6ab3dcc1f09354a30305a44f29180a6b312cc25886cea6af2c645b68e9316094d569aa8b109ee73dcc57e53559e662c4a7b9caff1ee63c629a9d29f01ee01129a8c6130da20714965534f979236429a6d04916b14d2e9a58612a4eb2c5c58183e124e94d2e67d8372a69300640bf53458f224d129a3cb27168a317c5b453458f362da217cc2f905ea0b724bcc979268a2ccc59b8d9f16694d164bc924f260e17ac5b58d9f16dd4d0e9558979249e1bdc98353419aaa334437d87cb267f2bf41bf8ae6a67b2d0c3388b58a137426c5a0533b96d62ca45b78b4716e639ac99cce591e154cde57f875116012f8e2c88be2a66b373c5855333962e398c57643a387060e8a998c64301014cbe58e8b3f1686465c5a252d5a64e4b543fa532d8f924a9a995cb3b0ad22d22994c6892622199a993ce63264b2bac7358ae8a6474c6496f8a1d0bd62b7a988c1ab26214c86392808d16262c645878b15160e3c04735530b81464c2a98fcb6b16e62d745948b6f24363c067808edaa5174a2c575531d96da2cac5a48f0b16e14c6e8e5923ca6332c2493f8e14a62f4a0495e5315841a0272989cb09143a2b7a988c1ad06a531866308df6a61f0c7c8af530da3960d3a985c0a507f54c0e7ed930b1a064aac981530b96ca2dcc6b78b6ea613206c6745307966617ac5b2497992f22efc62989bd0f922ce46fb8b46a60b2cec5a485eb16e54c0e66e8c8f0fea3672980c7e925f54ade5b292b716e54bfe8248998a5fb176494d521b962e2dac5b98b6f24362bb297dc3df25f3203c824879116d14bde009834ca5bb4a1c2b492dca5eb2db45828ead15ad4bce3fc862b166a3bdc59b52bda5e64af457052f39d8a2874589927f15e22b0c8af8b14a57b2bac56d8ad915d22b7c95e8abea43b0c6490e52db96722dac96d8b729ff715a47fd508ba1162b0a953cb17254e2b52284c509085e118a977d2ef0f924bc658b8b6b16de2bb418c875124394bbe4db880f11ca4394687879116294bb6093812d008a17d421685b8a5d733ec30952e9a5021424973c351253a184a972cb5b16b22bec95f8acca5c7472c1a952e19632287457752df9616287457052dd8ea22d0a96dcb2916ba465c5b752d99a7a0dd296bd12b13cd4b565898751162905b659a8b2d15ea2c6c556816d166d4b4e3718de4a5a34a3c9678a1d16122c4c5838b15232e2c3a967caeb15ba2b94574919715bd302e60589f6a59b2c4c5858b0f1ba22c52965d2cb0c2536f65b28b6b16e62ca45a387571b794b2e94e859aa593007400c8a18a58f16ec2dc8ccf025a121c02452c596262c4458b8cef16294b0e00c8024a58343ec4d652bf848e2ea294ec0cf25394af618f856922bd49e67ed91bd0f9226dc66e9278a37b2ce45b98b470ad246f293ccc8f1b3a294493c52bba4ba00149334d9d96ce2db46ce8b70a57329443fb52b7800a2dba514c46708d6008451452b58962143c23552b39dc61b42958c4a7085a119a957c22b05b93c1e5698b2716022ae47838b4482db04440b652ad96562db45a489fd16e14aae5288b6716da1d3c5b852a99022203c3c89266a54f022c576526d996a49b2952d28f25470234950cb11000a2c5294fd28101fe08ac040529d833a05fa94dc7252533023494bcb0b252b2c3c65b8b14a5272b845728cb715d54a4688f920d06ea01640aa815b0b354a3e0468b18a41b1cc488f820d241a0a2a946cb67251a2dc2687c3191a1d4a366cf8b6ca5172b845748f0b15b94a26371871aa50f2cdc2b48b44a50b2dcc5b88b6d15ae2c143c692838dc6329a7d8cfb115994a068e5834ca4ff2c2c2b48b08a4f7008c231911f24f549f625984a70b7149ee106807f056149e637b87f524a7494c599527796c22d045918479186d49d68248b6aa4e73f5c4075271a4ca2dc2937ccb51b7729445b48b63168a49846dd526d96d21e6c40a526b969219c45af5269800a495692a8b40a4cf2d143388b5aa4cb2d2465b8b5ea4c72d14874cb6924c21e6c8744f659eca2ada930c479164d3f6e36d8fdaa4bf376c5b651bda37a2dba92ecb7116922db46e88b5ea37b2dac59c91bd16b9496e3308540a4b32d1c3388b5ca4af00145ab52558ce22d5a929c62b16ad49465cd8ac6a49f2d045a28d9f168549365798b0115fe3b6c57d524b95ca2bbc5768aeb15d22b7c924c62b1ad9491e18b915ea0c70b048b94e6d9cda38441f39062a48b0b245d750fba1f62542921c74f0dba3aca920c07d00fe0f7291fc1691e76016a607cc0f230948f611a8354a4771d443c686e30e321d0c42a897e8f3f09143cf871aa473143c28a86d8953b1b8c54e52378ec237a291ac31107e61052919c44f098248c62838432a45f0204916d1cb1db148ae28a91caa4530c9c70852278b924432912c23106a9488e0928ccea443210c0274f3181fa3cc27e1c16f1f85487e5f284c0a43b0edc7c88265074d486e1db8ef6a433171473e52178b3a291408046b98d72485a907d20f0e81485e35a8598a42b0c44145437987ea0de2909c04d0899484636c868d0ac5483e21a84c90865483618982b0a4170fd405a83f3199e0dd2904c89d109526ce00e8019003626ca903c4db0a82143c21951fb810211842cc51f380fa068c2b186d0941b2834081807b0475336e1c6804d0fa6)) (q (ReplayFast.packedGroup 6 0x362c58c8a63153e2dc45af8b2b0f2238bc2a986750cee1f244de8e1b0f76431477d4be397c6145430a8703086a129c22f87271ff64a442dc86690d12023465a8b14a5234ca493e4ffba5024c8a054c7e5015114e608888a688532c4c568842915fd118e811864c8337176c886415b82b61f245b58b2916723fec5a3415b936e30fc406879b02b32db45a18b5923262cd2054c0a90fd20404980815902b6066c231853918ae4c7c856d0ad0f91492e29e8488a15b4d144de8e1b26ae203c92683e116262c1c9c58b0e98af118438192808a731a242e192cb17fe14e42dc44638336056c38184350a12118c03e84ef0a1e1cc4948882125b64d148569241249639540f8813b081e0c446728c57241b2dc49ad8c3098af4d1433085a30bee184c0b593490a3a150423687c9101e26dc4de89bf241a323c70d891712da4bcc7ae924d144e4e9c1de8efd18ae0f9c51d915aa15b42b4973c6691e854a462d185f70d3e1a24309816b253a33ec1a885c108da122428e920d0f922c5c5b98b0307c24bc2906c9b7137a239448b8bc9144e4d149ab8f43101e070c3438963241a2c5458093a71de1483661b8a571626431441951999dee2c02856c50925cd3a1e3a887b483370a040adc15b0e4e117c22e8703262d05663f481010e064c040ac815b26b229049d090592521056e9b8927c82b31fa408087032602066c743935908c24bdc85691670b36466441085f302b2047c0ad9235241a4e828ccc4350bee0dc411f91990f9226dc4de8c8f17924c7494593871f220edc9c787690ebe2da29c7c57d0d3e176c9c7519996d6466490d538f8f9226dc4de89bf191e339c48b8bc919b2289c98e928b0ff21fdc2819387271e0e2c55c8751156d4e3e96b939aa70f364458953598a12118c03e9345101a4d2e334934aa3872c5450e8aeaa0c71d4477b8e6b0f1e1ed43d9819709f6418a8decb13143a2ba2743c19b0e61034606880448a773a1c575440b980626920cdc0a90fd20404381843508be1c9c22e866125024c4c97092a725be17ac3159345101a19a40cd82b5811a2c3a0cdc4b1094e12cc98082b526b2184c3688541270e066c204840b00320344040837705ee0b7215ac4b109662ffc052853b26b21b440f681ef0812102c04082dd056a007c105813306ed42b698083728be32c64587862b161102a63f480a317fe05e408093010152117c24482b186e631c4140d27502fb4d149c787c9137a2f245c88b13160e4e6458a417983aa05e2094c67115ed02a60518bff01421c0c21a812901521c9c244846300fe143c158817d27564d148de92a9271e0f8499a417d8146122434581e92386184c0b5817d039a026c10685c105020a0c2f88161081a034c1d892750f924e3c9d689b7215a49fa9d6c7c9271e34644db90ad16114eae34985c102f3073430940a98e6204a40518bff01421c0c25984b108ba096c8e18821015205e49d4c66924f74c0c40641798c2605e40be81c50102026c20982cd041904a6050870327521c9c93d809b02520dca9d4c7310e0612cc258845d23864a0498992e1254e023456d8b1315862c3c58a83890ea228b299ad335161d4e9650e93a4a74f0edc9d2cb9115b14e8e07d91ea88530c7c1c18428a74301140238376a73f2c3c3388b0aa73b00fc38f539b9fce45ca054c3b108be1c9c22e91cb2626023495392e115862c3c56d83890151470e34591c2a7333c2c5855397874a06ec0bb515fa2be2a8a9cac7bb05861eca9c9c3ab074e0b9c150539188f21c7a9c7caf316022bfc4fe8af6a71b0a04206538b9db62c529c4cd7b15e54e1e0bf807d0336118c9c2c4b309621b429c1d28916d94e065d48b589c031f24700908ea6ff3ee4545537d967e18ac59641018fca04029bdcbd30dee1d9410fd209043d4de668c81951c294dde18f8b02a6eb0c7c47f5373819a01127a1c8111e860f845898ddf162904063f48100a6bf2ccc9aad35516754d461bf838b154d4d065888b9115f94c0e3c88b011cde2c5287dc019152a006c87d52ef84a20832766cb0115d60dfc1a044b5962a398c57542258ec23e42080d301086a1cb49818ecd044a1cac259859b22ce4dc47ed845b096212d425992ab086a4d449ac86d109922ffc0f68409081607bc0528081054604049a29275003e0974145820f268226343a092cd901e316e9af8b12854708c41a642259d9a1cac25984a708b6166c96685b917ee1a4c3489367019a316c12883711d5203ec040822505460832966d2a9259a0f848b3935b25672bf40028b00a2cf0dcc1b880cd22cd3b3623384b308d201f49588be5086a3b349b886611fb612cc9588be5256a4aac21a93590da216e42a08613256607a4204934902d633ec0679141069e34ec93a92ef16ce2d2459d85691d654d560028b36a5df1f249aa92ee9d9b3b349b8c66926df32d4130536d86e60dc413f8253008e03341a8536b96ae00145ad4ecd8b72184c954925d237a4b3467d83e107ca0dcc4f98a73146e2bdc57a8ecd15f54c0e30a9302a55f03fc07b91cb01024abc04d5369876e0eaa9b3c5bd019a28629b2c247181d3b1694e83529a773b1469d425786e60dc40228257199d4d8e1f08af4a6c3333c1b95355936e33749aa535f87c22bfa9aecdbd1fb61f244db89bd19a2337448b8a27102220347eb8bd30dee00b41638ff91e66) (ReplayFast.packedGroup 6 0x4bb61c4838d1549156624f84a109f21562974c685102d4b9e31e819aa10b0ee41dd8399210a3f5296dcac307062bc295ec6ff015110a67c489bd1792422c2148ae915b23ab455f442988521e6c5c887ab15814aee1c3814c8e23154c38852af8cd24aba93ece1b1db549e642a8740a4831b8c3c68e6b101a33f44e689cf0ada15bc70f8e1b1b2247bc40783e91715444e5959069963618ac5904ceb99d62caa7efc4c90e8d3e9682f859e9edf120c2194dbd88da38fa638cb6d1c7e2dc241ac6cf08121b42362c0191fbd199e31f933089670fb41bb446b8c7a1662231c3bd20d110be2cc859f01fa17ca185c853117a0c2a1a5c79b1ce50a061bd8317048e20d20accc3716d502a63f2842f0152056428a828108d60d2c93e84b30fd24dbc7409112869702a414081590a2a11ac2178615086a1fa493e8fdb26850a063f282810e4a056428a80a90fda118c229842d00461c0c21793010d8a1fa4638866706964a04973434b903e1f6c1b886c706960962638c64326224b6a362cde70cce06ac0d683550fd24b6a140c7e50fda118c229842d00461c0c054842f02b2145430a9301086a1fa4398828126764c1498c87c9250226dc6479326850317042dc82810a2a190c36386c501020c4c20a4a299662154c58d4467a5121c7c23c8b24815302a40ac863d0c8e10bc28a843514523e9441487e90fda49e423340a982b216442178515015228a47d285b89513012402285be8153056431e86470c2a10d451487e90fda02a42288dbd201a1f244db89bd191e2f243fa92770ed61d5c99e935c9453116492040db98be11e406d44b1960e2c3c7098b08885f18340acd30124820084011842f085a05643f487e525c6184c3f68a8909623dbc514927d22264dba514ca2902f231c41b98f4322274aec92a4f6f8e06114c22b928125b53b165879197161112c63f686131dc6444c6f384b10a1e158c95a80a3014a1c0c3928ec504b20dc495e4a89885e1fb40108ee3085a10d422c8451105211547b785d915121b42158d2ab05622dc296dc72525a149e62288f6e9f772bec3158af485632db45958b3b16ce4ba45af419f9f762d620acd241260210d497187e90fca067c0ac845308a249f493c41598e56067c21787e500461fa43f680211dc610b421a845902b21704140d2ed215a4b6a0acce55076205620cfc021085e3b8c9c2842f0fd21fb4010842d0c263b8c0cf81790561067e398819f050217042dc85cf264604c2140c73105024c8e9c683709d8b067c762531b967215a45a352eb87062bd2974c6dd0f1e463a957cb6b1bbe2dba956cb4116c632dc5ab5291a5222d0a153c15b0f950836153820ca5232da465b8b5897ab1d445ea8ef68e8b26dc4de8c8f10aa386c77b8e6b0ea2065c3da87430e8a0b043748846a4df040459b526990aa1d0a920c7ed08cd459e1e190b4a01b4ab45b94fbb8c562cd2767cdc5175d056e9a789bc82b34b6c938815b0f92499c4db8c3f191e3bdc0ac44678fca119a6b1c179026511a60528ece88cf11a4054846708c64c0421a92af1f76119403e85151ac6490480685c70fd23dba806c72f0b361fa48b38f6f201a4bac349869121f6122418885bd02a610327b7d2711b7649a49374e37a4d2499a6b1cfbb08ca01f428a872f086a38dc2ca87d50bc20d4414284151ede358c3094e378e5e166c88687e926da4a449388dbb1c6e3d0c3389256a55f11a423180a90e524a94233845b01521ca423191cb13ca4abc2cb905f06aa08ac96052af88ce116c8e584b308d24c042cd910d01fe02041a682cf05a6103495781f09e9f28745734611a6e601da234c46700ca02a2233c4630152119c39484690c224a92234c0a908c6119c39484691aae4c04308843509de01fc97487e925563f6c9ab934526364ae43fa85f124a6065c1dc86f712e22fb45c88f4f101e4b944f98a73146e19d47ea532195fa49ce1f09272a63727346aa8e1f1ee62e4484552e997ca0dcc1b8817923ba4ba4971c66918af1fa49b746118152118c23384b31d01118e3f280a90e06118c23086110b2e4b8c62b5315943a2bac8338ad8a5971e4438f4c578c7a185439187e92641184623180a90e464c0462b87e92596166c98a931b0c22403407d937125d5403681a900d0c254c6e965859b2536207c4ab903526e2184c367853317fd4c56391806525360dcc52090230c2204bc81a86130d22095a97ecabf1c522b62965c5c725f918467bd86111051315e62b8462a5234bac806c6930d223aa424485bc9513158c05185372595118e05487230e4a1c0c9808a891aba142403e807f0fd2118c920929125a24034973c7252579232e46583b7052d4a46392837106e6475c67d840d081e184c40f929b20463dba806c5cd0d124baa231c07f00fa1c8c2848d5d0e4a1c0c1a6835108c64a443ea900d01de057c20a831505e20bcc98a5291a5224b9c975531787c24932975d2eb0b754a4602d9317201b040c06792e70c25118e231864d1da64ba494892f10cd249c48068569265d4c5e3ed840922da05e40b352f18bce3a02948ced325d219a465a92629ff73c1c5754be3a6fa2d22080cb710c562d6a054c7e5015214540808be31ff635742cb863d0e624c6c3f4931e9ff71c0c3939281254d2f8e054861502024c045f18d5d0e62417c31e825f056e2084189840f0762))) (q (q (ReplayFast.packedGroup 6 0x2a7c5318a1f0db60564395872d04be26dc4de8bc91a2e342c236852d1e7a07fa31cc06d12b218e20ffd3e30ad21a1423d93eb101e23fc17581ff21914fae8dd8b8aa7d32c145c887ed1631419683287c8a7bf116c23550658db64f7a806cc5702b24adc3e48005142e2a5c8069064a7cf32d45b153e5834606941a753e3968a00145a440c3818603a29f0c3f315314f7e4db8cdd1c6211aa9eec5df22194ef69de8080a45341549148824a7b711b468953d98632384289cc8db06d51aee35d81ef22714f5e2b48af4a7ab0f544044e5b803a396a7e5ccdd19ce3f2c47f53d3803e040a9e8c23105154f3e19a8d18a79b394c52093a0a7972c2c18c8ae0a7932c3c18c8ae4a78f2c743388b20a78b02c405686b0a7871db46f482c50fed45fe05880ab22fe2a0a9e0c215272536fe6df87bf23f14efe19a858a998f09b46634db58b1e161c0728db498cf19d433b90bb198e319a1e5c3cb05454ef61189280a7772c3c7318ae4a77307bc20b53b781de0d42799cf5d1d9d26ae4d8862b135528ee66f8a3a84271d5c36d8ead12fe337464791bb1e6647846bc843f0c6a084a6f5c06d175a24b46f553b58f4a11f438c4deb970a155c6f553b3847e0dc25c0d0a10eda2e029d8c76b23c22e065c08db8a75f13a47b74ebf80323afa9d6c5210e314eae35793a79252155a9cdc3bb1fa942de31a90b6a733472c208538f8cea19dc315885322b61fe4494818f0aae1ac29c6c7f92717063c3585387890a120c9058a4104ad4d2e12287a723094d0e28186f6a64718fc28d51a5991e33743b591a523714c1e020803f0e3947de6478c3f1666294c5478a0f23ee18cc98392af8a021fd28fec3bf23f9471e31791c6a51701b45d6892d170a155c8b486ae88d7175c2354e31886a38c405452838fce2c4a93acdb90c563abc5cf909d0ff147de3428b85175a479631a91510ff14786223876b0ded42b62949174a01b26dc4de8cdd191e2f248128f331af2369c61b8dc520920b1427f81971d6d337e66e8c8f23ed109629685a5084a11fa51dc97f23c236424ebc21b204910a65678e2915f905f6083814e82b31f943f687e9257a05f45b58b1702b21c9c56a9275143a2bb48ec87450852435482f88b724b24dba4e0c14d020e0dd2214cb7316d62dbc3a88b391b724d0c2148b5c8e8b1e6c233c9cd1c3e348c94444298b9633c43448cdf0b72368c0968397890601220acc7e502fa1fa43f692bd0bee1cc40ac92af046a1c3493a834d06a23fcc8ec83d100de14343098cfb253a0fd41b9417d8fca1fb43f492bd072e1c9c214823523b21c341a8834d0f1201bc3a681a90a1a05f43f687e925f24dbc1ef934a82fb119c2cc817d0b8642b2233c5f714761f24941935688531f241cb8727257a1f943f687e908521d142339345136e26f46478e1b17924be41ef8371047e09fc386874d138236449ac49c18c7a16642e1900d1f224a2a233c7c90fd24d144de8bc925f24dbc1ef81c307c6119a1cbd2bd0fca1fb43f483972646476439889c121aa4cec82f8821116e4d7497c83df06e60dc409991d723c927063f487ed0fca4c8c398848f0f924d144de8bc925f24dbc1ef837306e2041c11f9387270a26f470d8cff07c6070c5e489b7191e27045d4871b0e3e295c5098b6d166a1efc3e086e50dce0ab484489d70ece032a9c2cd9116d14df69058372a3b301fc8ec446786e208fc33487e90bee364438f84671526295c592846d08ee2d0c2dc885d20461a7c2fa536d8f362c4a9aec0f70b3d4d665b48b59202e1eca9a7cb1517222c029a4ccf913194c7e31a86331b1d05665948b6b16de1e4458b8a9b14be486c98f89cd0d3e387c0ac8f0b26de203c862847707ca21729a1cb47091e2dbc5b587510dc61e4454d8a5f14364dbc40790c51ba2440492c868521aa20cc59c892d0ad242144bf899d1f9205643d98a6d23520c9c3198cfca10b323c42a90851ded4cee2ef8b76974308d45d0870ca663047c022532d9506291c42e49d7936e323c84489bd1c3633fc3fb87f50f6647bc1dd84fb0d4246a4494892b10a6275c5d653298e021ddc7f953278dca1c62991d34526ae29dc94187c8a6334cdc1c18ad30ea22b42988d1ef0a5a267c70f8c36a5074d144db89bd191e215470d936f25f22e4457f8a3713e629cc58093370dc63bdc8f7908494ef2b0c589928315e128ee51d8a7716322c1c58a8af116121e443e489b7137a26d46478e1b1792335c6dc87b3101e20348fa854907d239fc42e53058b8212b42dd519999ce323c7c88a7117e139fe23c8e7f1ec11d169a285f713ee28ec53b8b19160e2c545898adb13fa2c2c3a2838b1552451c58787c9183a3b6a3a2c7510f9620347f7880f0aa6153c2a481c30e8a0b9c42e44298bee10a43e49345136e323c9ab93a71722466457f523b95ba0dfc5794a7995be0dfc57a4429a68a28ec53b8b19160e2c545898adb15e227f43a8837f1fde203440785530a920fa41f3885c872f4d1439891c325c246f4214875106ae29e450e808d157e43541cb85cb0d12451c2dc92ed08da48ec4078399109d0e5e98992e125be4cb42b489b7101e268464783971ded29e68de91c30ea24d144fb8a7715862b6c37183890f963fbc40689b7137a203c6478bc903863bdc735879f09f629e27d2c0ff1f491566419892d0ab14c061db83190749) (ReplayFast.packedGroup 6 0x4cd2744d1df06e5036e3a8934501b639ac2a289cd0aa6250c70f8f61167d036e371934517c6444c6e780db12fe282c5278a8b0d064fc2741cb45250e499c874473f961649fc5618af1155211e41238d991d121c7a109c1590e7e084c5b88b6716761e44741872916561fa49558de108da379c1584e8384262d9c36d8b710e7e1e4458c81590e5e2b5c3f485d1260a4aac2dc810708da34544bf898719ba236c37c820f27864f7c58242138e7e05642d192a104262d8c5998e830e522c8c3f48b61232e2d5c6ad8e809d07056439787e90ba24c1499085b9025e4e1a6ddd37313b9084e39f815904261ca43f492ab224235c60029355164e3de45ad42138fd235c40028b69142e296c54b8b3715a6084c5804d718fd228ea39fc73f1b762cec5a48b6716e22a7c50f869f02b217dc3c8863927da2caa31cc569088a3a0c6b8897f0eca1d8c31c4dbb8e7e05643f48fdb254236ec5078a5316c62a3c5b08b411fae207c9f7872924ee25fc65893f1a10a203a9f7c72f0bc61f6a6ddc7e902b24fbc394800526aa2c9c2228dbaa7df1cfc0ac872f27db178c74045458a8a1fd239fc73f24e140465698b01219240427d2c0191f494fae3b08f789b57083c6d5473fa5421fa49f58a3b0e7d4fae5b18b6116ae37445a04a3b800a28ec5b4473f800a499c39f518181fa17848c048cb8632232a89ccd9902220e0489c89489a4b11141a7834d01a6083c69253e9840e011a881cacd167e2cc457d84790ad2440a9efc2471c39095e90582569a8f041c6a38816a5ef22b466f897e9ac73efc97b86450c26358c0bf81cf06e54f0e87e864c88cf119c6dc875d1b721d7c6338ddaa71f4d0c9bdd3c7101918e661f86391bed4db601081309f8b3f149d990a2a6c74d8c58446398c72162a8c3cac5164a2c6c5838af30ad2461c75653438f362c92945c79b1669004e00982a28c73065431c527586f62bb2881c31f220636ca16ec23305b9499618c8a9ca11b42345a3522b846e1c32878c23506a111265a08b4521e2112290ac78d089147de27f9342a3a72c545838b0b13fa2c4a53bd36d14ed444e937911317c63c2c0cf4f398dc63ce24d3c9a7136946a69558d6aa26707240e98166a1bb0c7c8e950c9a50e4dd45805073862610324d3cb1916762d245828569134d41968bf8a7a9f4b006c00e8950833f067c5b64f3d80f63e92799c12100890b865e48e1b0f2a461417087b49e4b1d8c6c780a70686415437a858a9bd71e543d78f25170936d63b18db482b31f940ac4a418b4a2032495cadb07162aa2460c7c30b110b5616b82d505150f2e07d8ef2866b323c3fb8331118107fe793905e82b305640ff833516c61e441e5925510190f2e0ac92b70f92056419a8b630f2207fc395872d136e323c406880f0cd20f7c1e585c514810f2e5b38b57166636e43f48a50866b0564395848f256e07fc19a83cb000a49922abcf3d10290f2e54b8a1714b62dc45ad9267168a1b6c3e489b7137a26fc6688c8f234a2f244b68eaf27864ed46e2928a866b07fc0ac92b70e561cb449585a30796155c65a848f0db61e440028b5f157a2bbc33a867707162e9460789b7137a26fc5e48cd91a2e337454f8a6304be203c1758f3d10ae2114486805308fe10940a6841b11fe0cd437d492b82b21cb439592b703fe0f2c2ab8cb50ba6123c334903d000a298c54f8b5f15de2c1436d87910cea19dc1bf8317181e1f2c12689b7137a215c5e4890d1a2e109447f4557891e2d6c575892b0aae315a495cb710ba6315c52d8a17152e19a433a8677207a2c041bf87cb136e26f464791a51792110c79943cb879632d42478a97142e296c5b88b5b0db624ac55c87c9136e26f44df8cd1191e46945e4896d1d5e4f0c6e28d291bd524ae3e486db14b6285c54b8329136e26fc6688cdd191e46944b68e3124ea3cc459b43cb891e24ac2ab83290b46123c12f86db0f22001450f8a63153e2d7c55e86750cee1f244db89bd19ba30fc70d8bc91c6241cc68b8d0b047e05cc5828b9120ca2c6459d85c50796417c2cc50658db60e147ac824d21ba215c033890d26f610fc23f4557952e285c52d8b7116b62ae436d86750cee1f244db89bd137e323c8d28bc912da4f0c6e288531252363c2ab8631226524ae2e98669207a123c4958791000a4fa2495cb5b0f9226f44958bc91b89418e79893dd201b48ac85a492b8db62dc452d8a17152e04ec4db89bf19ba323c8d2896d1c623cc49aa93c3271d07fe0ac81ff16c61e4440681ff02b21cb439592b7201a2d045b38b630f222a3c507869f091e17dc8328ae721922ad41c587cb136e26f46478e1b20c60e2c3e589b7191e421c4de8e1b187e1a0c5478a0f166647dc8fe8d8505c618cc3dd8bad125646a2864cb670f222d043e485e500aa07bc0b48167019a2a3c507869f0bee26dc4de8c8f1c364324831c57d20c61fa45b050c995ce26dc6479087137a386c3418669020a47dc32182e30da2150c3dd506583fe0564396872b201a41942eb93df08d63bcc94f845101ee2542832cb63256e2d9c5a087c9136e323c34187ed1622431484491f6a01b172c3448b630f22203c1ef8a41a01a16e42418a411ca64b02806c7ed268107fe80681ff1ffd3cf61ef823f020e0d8c1bb8b0483ff056495b872b20ca056495b81ff0f912566128921483ff4d548068b710f22)) (q (ReplayFast.packedGroup 6 0x2cfc5238a8314061bb42fb85ed0fd2123c5a187510dc639ac4e789d1131e25b43a08743255242945ee829d028a435c75c40db9cb21fa49a28fc51b9e2d6458786e31516293c50580db255138267048b949feb2cdc797c7911e5e2cb2793c22f1fe9396694a8f270f223962793cf2716b520ee41d8e629f8b373c5ad4f4f96162d148338af69e7b2cdc9b18c309e4f19c49818dce9cb3373c8744e51841e0d526f0c20f21a500c640f80309ae3207c3ec41cf839e207c00987d880670e1c01941cf839e315e9b58b5e913322643df8eba839f315c00987dd0ba2073a62bcc5702fe373c5a04c57a7c619c462b4d6385ae02026afc0cf033a040a620c8a715812e563e18a3b978e0d3a258c6db09611cfe2b484790aa63102258c445056111ae573874f15d1004e3f2801285633fdc2c340cb86f60e1c553401382b2032c39292bd00260ac423585c717be3d9c2ce86150fd2033490b90fd26ae4d142588a1d25aa396484544b1a74a2b6a235c0130562056406587250e4644843f492d08563056406592bd00260ac461a929a85630564065872500264b84009815901961c94391805b056211ac51d84b1172a287458387910e7d2e5698a8ada9477207c2f381ef1f36028c8b6446b8026056406587230e4a0ac440f8be70fd24d142588a3b26264b7c2b4846b143a2c1c58986e318ed28ee56d8add15c22ba43a88d5e896312c457548cb8e4a2872235c319160e1e4423c846a89632c545a28b3715a62c9c4658ab88817102c250446b8f823f12158c08d23864b7c58785f10ce212c2065c1590196004c235815901960ac4414846d17be171c009872f0fd21e0c7ed92ab015216642ce861520be034c066921721fa055469d8e510626483495087f5076e27344648e1f068a2e5438e42b182b2032c00982b108d71ca423592a493cb2f2c5dd446b88d602a43f487828563056406582b116e22d9c5958b490db611e468b897f196e33745af8e3118690ac60ac80cb00264a843f48783255602a461a92ad25224a4c7c889cd1c3e00145a28b27268a317a065c2b10d3e05644f287290bee1fa489080cb25424aac9a28a3b16c22d8c5918d5f168128ee9f1800526aa2c9c9308de0856305644f28729039f1fa40e7926f0562001492949e58026470c97092a1000a3d3a0e7d2ab05621fd46b889cf16c62c8c5ab927d16c105fe3c88b628197287c54f8b7116ce2cec5958b490f2218e2009c1590196004c95e8f3d0e4a27943f48a3b26ba16643ea91d9010205fc286870d045e137c4a589af07c24bfa0bfcee30c2605fc05081cf062a105251dc01301964af48ec905e8c1f08dc793870c80270564307872901961fa43c180a9186a004c7ed92ad252249c49a2938f25ee4f8a307c0cb02b21cbc2ee89e50fd21e0c0548c350b32167407b93570c8a472c82f8fdb0c1e0d34107822b258210cc236848314764d1438c897f19ba33049a04a3ba4ce09824f2c0cb02b2279495e872523b2417c2cc87d523b2417c2cc85e126ba3d9c79e8081147608bc386850d1ac528ee03b8c67026527960ac80cb0fd21e0c0548a3b0bba462499d85990b3a2794322929f00ee319c09993871051319e05083f504b20dc251dc7e90f0602a461a872f1476004c9384c358c7a17642cc4a3b9476004e7b386450026417a51dca3b2559084e00d92c281971fa463393570fd2319c5b686e316e21e440ac82130e4a2b5c3918b2b01964af487e93c3157a368c11b804d00ee04b44d6912116be154c48c846d1869319e06587e902b2084c3918c671d8b44849a2934f1d8a27ec53d8b1b160e2c948348af30ea20c7c9204ec5a68a4d3c9668ec5268a425c8cb90e997222bea84bcb9115e940465c88afe98cf056406591210fd24d140ac82130e46119c6338b2520d23a0e3a28e6a98cf056410987230e4a1fa4065934508ce43f46d18077025a01149e18237257a319c3a887450fee1fd41d88615069e040c0ce86131ef630d2633d0fd1626284c52b8a9315a2067c5ac8ab7202e01342a287690ece30d423684a11226323c633880c986b16e421987d509ca137c905808123964f94208491992321c62233cb1516d2285c52d8a97166e119c5ad40cb8fd20564109872301962cec5a48b2b16da4c74938856908f2261444a85af020e3a245828d9925e22af2065c7e902b2084c3928723257a17dc0658c351d062c7459286e3230d3a0e9a28e8325e21cfa741d3451d061a7c84b90e908f2357c5688b3515fe091c2b492f107c2404284bc751266e2b4459a8b4307c2091c2b4847925e2404689c8ab69d072c545b486e3202130d6741934525221b8c3a8937b266a440c6af91971659032e9a29113019627ec51f8a7b160e2c7459286e3101e036e88083df210a0dc44bf90968197036c889934501961a7c61a8b0b21d32d0c406880f218a4c441f2932c986b11e461a8b1324fe43a261ac47925ba041c61a8d5f8dc63c2c4bf8c8f10aa3bdc6af8742986b284c52b8a93166a15a465885af1282251461f8c8f122e30d484487f72736203a96ec07725e2368a065d3450e9a1da43a887670e1a2c4c5098a5715262b4459a8b43045e4b7423c8cb100ee041c2d7894512922f247e488ad101e1f0437280cb0289444e9a28b4516d24a1c93090e98dc63f1674b8fc481b74d1474192911d12041c9bd934501b6) (ReplayFast.packedGroup 6 0x19bc08a87c9134e26da337cb5921ba340a170cb6916022bac1bf8bee822b18ac2b492ab0f9225e44db89bd136a337461f8c8f19ae37bc8d087fd0cde2bfc5b08193022a0b846608447058a284a882c31f0f9a37944db89b50dd21bac6478b9d19ae1fe43fa90bb022a0ee43ae9104a80b2bdc1bf8ae0a3932c041bf8aea97df18ac2b487cd1aea26dc4da89bf0056323c66b896d23424c943fa91c9278a2c0418b90b101ca1d743af8de510961ba45f753ff86fe4ffa882c84b1b1e20ac88281131b11500e0bb83aaa80310d411a870e908f2cc44238b3aa1933f6c8648d02859f0b3c157466f88fa19ba86ec6e321b94ffe18b8de4a7fb09348c25175841e45d28e4c041007a472452353fb8eaa0c1c3da510590a6209408991048cdf19bc80d50dd967e2c3c86e8afaa7f3111468c52f388822eba924cb29088a2d925c6cb31171a2d5a65cc0211971392e5848b0f16322c4c9248b149973120c76049a78ad232e45878b591c962bea339cb6d0dc6269c3e441158ce60452423cb3514fe27fc59b87c90ea21e344db89bd191e215470d8bc91cd64bcc79c87b50f6644e431786310582147c423521f980e487a292c03d1d3904f63158569136e26d44df8cd1187e335c4b68eaf1bde406c84785250d521aac290813c87bb103c20a911723960b6c0d283dca193432458a413d836604f423a4a2994522cda9fbcb2d166e3c2c58d53f595ae1d8456953f39a2a2d9a8acc72722b138f69a88e3d15494fc65b68f3916e108e611c8bdb1cb14fbe9558cdd191e1fd494653e388623d5a27fc4ff09f21aa283bc23720ed4f7e6838706a7af214c8614eab8dca3aaa9e8c89b170905f6236849502f94f0e1168708944b1d3c51253a583ca10329cdc78d1e053996078859c83ff178488680fd03fe17845bb80a90fb936ce6d984790f7e36626d9c479048e0e040888e651b65283650689dca71f1d3438392aa9f032c547c08b00a6f72d0c0cf8ce2a6d31e3c5eb5355a04a4d529aecd8315c14d5e00e801b25a94d5684f8b24a6772ccc5a0925520354cd69818abca65f2c4458a800516314cb61a780810346105a993ca350e0e1434040531da7ae2bda982c7670a9e151246ac31711a94c0e55c8005156928d638582d90e0d12d651a84b4a5ff301c21952f781c60d12509ca1314ae2a4c5d752e3941e294c5478baea5bb14643c452d5809201142e052d186fa38aa967c12724fa408a966c2550521429e8538b66a58704bc66752ad81c605422b2c4c50986143c2b2529b8e52046a94ac72517a9022e3f6808a82fb05f42e0446b88d62baa948cafd15fe1d3c5804d33824e34ca93ec0b506e94906022804706e9295652a87f8a47f1b6c692521b82fe373a907c67126dd47ce49b8d84a31f11e4671c56919c5461e03e807b0f113e0e7c19047069e08dc07c8080a2eb1c340548708a27311ec9934f0d88f23c32889c1df0d55440e23684bca1fb105c17a8410a1f74f8c5a050e9a5662c12869c7251f9942b63f492b8997318ac61f8c8f1972464a84bc7271f99022e971808a9c1330fc6478e0911fd390e7218e26a1171f7c50e5021a6be3cb498941038f1a040a4b7c019003a006c4b74ff78a261592755c57308f63aaa7fac31304662a127e2c98f10c1079e2f281e70da53e4e22e80809ecb1fa490d4f2581ca1622770c765043a2fa2424c56b1dc10cd601683348f471e8c4244c95a1123e4a039c01f00e518262b58608879b0f3464a4b9f9f722e7a77cc7651e493b860158ee09d233ee47484a7d9ba629f2213c041084d1afe6e98ef88d771afc35d430b815e0c2a7a8c01d21f53c060d591f29df711bc91f42498dce09223cfc6e30f3d37d630b8df4926b0c6449a43cb8bb60f2a762c31327a13a2618c93689d07173c81044f389e642b272cc4f322e901be16d806e97bb2eb46c78b85104a09263ca82490e35119e3c98b84839f02fc9c9408b8fca022a081c74f231d036e1a093d91189022e00980db1912036c0e780130fba38b43ec85d500b2022c79387e902062db49ab82931d124f0c03985b5008a08dc72c84078e0e3d442194103839e036c71680130fb21fa40458f270fba175402c840717ba2d6c5ac8293278601cc11b87451d063bdc30a83b1069e357c081861300fa14243c48706880f036c0e780130fb2022c79387dd0baa38b402c934517ba0a4c9e1807700e608dc2da804508ce101c3158e83202e15143a687071cb3142422b91cb01020d3c0ce81ab0c25101e5568b1b166a3c4c5638a290ea23b6c4cf899d1d6221549079074852708d41a6840705252f767168ec497ab3c9c11a840385260a3c188825c8117036c0e780130fb21f742ea8e2d00b21fa49a28bd51632298c54f8b5f15de2dc4595928f16da154c045935717ba4a2411f829108060dc25eed3451c3e267c9b78b87218a1eec9ca86751df52f5606d81cf002638b43f493450fba175472c92cf17ba282c5278b0f27922d6c5ac83b70ea21b8c77b8bd501163c144e6829d05360a64184888721ae22fa5eecbdd0c564b3c96a83b7063227344e789371192386c7b280e3068a37842c74e59839e036c7168b0916622b7c58d83b70fd22cdc59a8f0125e52f7658a8b13232e2c1a06dc0131ae2036c93845ed88de2af206dc013039e3fd406d8be316161f742f6846f0fd24cba2f6cb450f22)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x30fc66b8e61165a2cbc2d4802687f72ce45a98b471e8e39843358d4082af0484022805502ca03f406981571efa14f429b87270e52056425f843507f512364db89bf187e25b473086ab13362cea1fdd2b726be34642b58b55072f2d341b7c00516a1055e02289b903ca01540b280ef1a9e1a6c17c839700aa01144dc81e51a9e055a17cc22712b2006a0abc5bd0d35048609087e502ad05e61f7902482af01144dc805502ca03bc548864b03ca120400e91410906353c966412180aa01140b280ef1c022a4432583d31a9e048415180808243113c97f84be808b05e40908127024a0be4548804509063b040ab836f0e5205640bc8e0105f20484548804509060f4c092812700aa0fec6678699062220749dc43fb814a14dc12e84bf1d8a113c04042f9891a0be40bc81250242055c700812700aa0fec18882fb05163b141138081008a113c2708f6e87f71fac1fd42f9891a055c1b7872902f21c9c83181250242056402a878305f201144d48227086a4ad49588be512b2333c7ed92b70cc2150434687c9136e33749f7899b1b390be60ab8e0102f2049c831836f0e52056439380550046120c27684bf089e472c04082311d8a0be412e4e0181f2301e0f5898289db4ad421985070a6613b2246c179024a04840ab8055091a26a424184bf2462301a6facb6f17522daa603c157180e260c0f59408980f03e40a9941e935301141138959199e121425f855b250112360bc8125024e048402a848d02a607ac4d48ccf2812113c022822712b126a605290430046113c12e8ec5010112360bc906306de1c9c95884350e5204940ac815700aa260c06980f9283e113c9b981f3044e2564667935f256e12344108c5708221f241e18d190ffa33e44da87bf0ad615b44e68b5514962a1c5038b512452430a246c68d1c2d05e61b7872902b21c9c0ab805502f2048c6038df501a603e40a989a9091a388c700843526be4adca058d189c47157c2b08ccf07e6507a700c05502ae0dbc0bc8c071bea03e40a989a90e521c9c08384bf08da2a324d4c3d315220d349b98231050a0204206844f241612044d4448d980e0dbc39481590e4e041c2464df5980e0dbc39481590e4e055c0838055130635340ed81ef1001301e0ab8a6882f3055c0bc8a6981fa16749ee8515261905e61b7872902b21c9c0ab810700aa05e48b681db03de054c6a68801a80e20045968b391c462cba400d40710022d4c5a38f470cd638144f648018f9226dc4da8c8f19ae505ca0c880116921d8453448018f9226fc4b689b519ae26dc61f919d13da11b45aa899b23263c8c358448da6be4adc87d8f851c0105e61b787290e4e055c08380550146074c0f281d5130603e4a0f807f180e11b4255848d086205e44008a11151b4d7c95b919d21f5200640087ed0fce1972400c0130cba0f4c400841082f3074c0ea81070da205e454683d3081a0a141a64c0783a6507c0698c0726e6113c91884be980f074ca0f81d50e521c9c08380231522385ca0884bf0a86301c2888179280e37d43e489b7136a30fc66b8e61165a27b45974e61a816503c2c44df596722d4c5a389ed1cc237d2a08ca910046041c5f28d5702f244f41d89412a81715ac2b48b3ca80f2d745ad8b5f16ae266c7474e178ac212fc6ab86d09523089c6d84a8d90424adc20887c9076250521b7c15700aa2a340518125024607945ea8e1706de008c548436f951a055c0f2898326e6015407c836f098610c4051812521b6048c2018231010214440bc85611c2e2f540838ccb28224b363f390259f0a34fe3f18f42951b055c0838055151a260ca0590f103de07ac6658d3f199e12142408535280e131c00f811f1a9a100c118808108b6504269fc157281601541888a850522089c12a90250242120c2db92d4951b055c02a80fd01de03e40a98a8d26e60dbc26184810906333c09c831125992a3601182271e4e34fc00d9407090a2a321b7d373089e472c040831306dd507e8e59073010150762ad84c0a8275054a09941b8f922dcaa09c99b282627344a1941728323a3c5a98b4713da2d72a0ccb5116b627b45a25417969a2d5c4f68b40a82b26dc4da8c8f19ae504c5a48b5f13da2d52a09c99b0ff1055e0ab90f10ba6177c2f285e9020e504c1aa83b107a64d7c62b92b70f9226dc4da8c8f19ae43cc04c5413820e17a42f281570bbe174c11a8d4d282343ec9af8c57256e1f244da8cd72165503e4cd861716a90dbea068291081a0dbc12e540d814a02841888291016a1032a05c0551306131426181eb0a1e50268e592250101409612e80a501424092a03c045027250061138253051d4096246802102712f161c5831d17890cc666e9025042a1d6c64786dd1af2369c8fb8331077e23fc4258f3722e540ce07f85e1206605a29fec2d901014d5e2be808aa63f2c5c49a8aeca6332c343368b0ea493056495e8f67011545de0da81b306cd44169248b38a1bb08dc3844213803a084a864c75d0ebe212a4ccc01d0032006c4cc4c958aaa1eca5f7c76722ed269e3c68fee92f32cec59b8e8f1665211e48e8d948ffb2c545888b190be23a3a339c01926ad19be0bb81f707550b86844931f19290ac63ca93fc822b2a14103825c8203211c72585690ce6045458090c902022a5c5ad8b6914b6285c371831f05c2441467e82b10e9a500498c41158ce6) (ReplayFast.packedGroup 6 0x19b48b7433d8f9226dc6478c3f19ba1a7c00c801b003a26c44d584450ff238542c783b101a6160c107833d06aa462a711c59d0a2a2f8270bc113179e1c7c38e8795206138362ed91249c03193c7aa4d6197ca38ec5aa490981c21622424c849101922668f8840c8fbf206c6b04739965e2d2c5aa827b11310cce73487c88607133c3ce87408373207c2f187de82af323c61f856b23361fd42c382c9032614046c7883100da21a448489970e720c0c073833302ae06e447f4303801a03041814739987e15ac2c3850111fa111421c876f02ae039c06080bf11fe1ce43044157987e161c2808fad02ae20926d5cbe10b3a1184331440388063c326ced2bd186935862f0903303fe3cc488685150cc535067e9904c9a7f01ec3314ce18cda2d52506c9dd019a2832665cfbb160932b67589074988b2cc45c68586984b19ec80d4a85950a502c5964757969a2d543ab8b4e9827449c2c58be5965611145b34a91969a2cbc5a78b1f0dba375a542d40b1e2126a634791b2900340fc81181271a9614f4776927c8ec7091c23b87930e3d1ba60c4909c8d472bec3368af88d3713b475445a9962a345c58845859036320a2abc6151ecd149e2e38c1317bd13b605181d50983341c41444b98b3a485c0668021095b2f7c92585bc894b1784732448d8ec63a32202cedf080a408a201c91119ae00a21fec23701010fee239847717110de630e911285fb106c23f427b93362d545af8617167506e688e86e90edd055e135831b0ede1bac47f41178c2e19ac7068717164d0406335827b16e2186c0808717164e045c7068b36822f42d47df85e121821f7413f8edc820309ec3768101003e008c08b90b51f7e03f41a893e91db9045e011801f16e2186c3358b37022e034c1a893e919660dc208bcdef197e24cc1ef8cd702ad0406376827b16e2186c0808357027615c43358a1714b6277406980fd01de2cdc9208def083224cc47586030c0a37bc49c8bbf1266335c671908f2252149c0dc811710da247486791e109a909ee0808fe882f342d407e880707b6116c2d0415786e60dc408390b3166e03f46b089dc82431f9c58a41018e6619ac9b740999b56162a023cff51f25011602385d30bca17a40228099020235340ac83d302be0484188914102f21032090c15f07a604840ab834d02b23e14142840d07e234fa0abc15f07a60d3414289db081904861a6827f06e9040604c83d30806011c2e985e5008a01540908313062202046a680ef1522192c080834d04f60de43f292cc824302646a68403150a08c4040822700aa0a4404c83d3008e03bc0af93e9281a0fec08040998132034c02280470bd217942ef85d321e212e40ed8351041e04845b38b7316762d7c3e486db137e2f4c935896d0b0a1aaa090c09901a643c402385e90bca011425c81db0bbe174c9af92b721f6315c3e4862b136e26fc647896d0fea486c355876124cd0406227801d0902507204cd0970202011c2ef85e90ba617949af92b721f6315c2b487c9136e26f44da8c3f1792335c2c4926f0c561a8c5b3902f0132155c6854101808e174c2ef85e50bd20484236810121e2055a17cc7c9184a344a0abd35f256e43ec62b87c90ad226dc4da8c3f19ae162480d862b24d504060238121094a12b423685d30bbe17942f480ef02be0bf45ba82f9044e0d240248481003a055c2fb8821256e43ec20883f107ea04021fdc27b07fa097217cc5e90ba6177c2f28055051e08fc95b87c9137a26d45e48cd71a264cea090d097008e04840af85d30bbe17942f4805507f60be4542834902c3208420b41218806058409080a5008e174c2ef85e50bd2011402a90f109720fec17c811506e60ffc1a74403808a03e40f584b882c3425c022805503ca058405080470ba6177c2f285e907f60be4542811506920ff61fa93a485f30fec180935f256e43ec62b87c90ad226dc4de8d19187e386c21a8589098249bc3158543205e1eea08ac055022a0a42090c0470ba6177c2f285e9008a0484077801921e2450417c83fb82b2055a17cc1570bee1fb495b90fb02031fa4080412180aa011c2f4812105f2056417e80b3195a3d4217ec04500aa0584188940d06922a1217cc0470ba6177c2f285e905f21c9c0ab42f980aa011c2e985df0bca17a40228157046a2f545429141069a0ff49b0412180aa0be402385d30bbe17942f4815f21e250240908157a80e0fec3e489b7091a30fc7308f98824317942e9869b0bbe17a402a8159243e4b042278ee30a221302023c04500aa05946a789b901a603f407781db03ca04840ab804705f213b417e8403011605642b244038806159217ec04500aa059407781571372079402382f909da04840ed80fd01a638046a780490862200417e84038e5216a217ec045137201540b280ef1a9e380407e812102ae011c0f282f909da01242188801003a4504188846d01a6436c201829117aa08c417e82f70102144c3a58f8526be376c9bd4801811605647718c4521b513b62df84831511011e0ab804519c2055c02a804502ca03bc07e89b91c0213b40458159008e0c4c040855b09ba131c28a8ee2808f011402a816501fa022c0ac80ef1c020a445428207008e08c42409233010113b66658121008a26e40ed805502ca03f40698d4f0b523f3427645a98e4e13b6400940707f61f244db89b5091a)) (q (ReplayFast.packedGroup 6 0x467c9e8822284e7313c3ed89370fbe022c13d8b31178e1f6c77d8409069d09c670f82470e3e38a43e087bf189e1f6c247825f00b622a449b827107022acc3ef808b04f62cc4760820f04e6124c2c34ec198a22e445874271848e38844548bbb04e20f841078c51161d3afe2b591270b0e47e407080d723693aa63d383e3101d3a8657d8e6f161d3a4637290369d1b474c58b4b7b88be4562232c46516f6026a73acea523f539a63848707046e11840404e6581fe194c2cd4e5b8a261e1a70bc2d9047537763368b309b9b19b45904d9b96ae19b45a64d799ba6283a68dcd1b0b19351689386211b99333e1f8801897ab0a1420b465f8102197c18993b8819b03347504bcb96022ef61c28ab8813b1e145a8409b8136027204fcf772779027604f809d00312ede5238a8314062d245858b4502862cf254ac1971df11f862ea87e095132ce43108b52943308142e049b38cf62d524d8c14525d22e124d7c2471dad26b640e8a05082126ae166831493332c049b28ad292df2c2c18f8af692cb16642cd845b01fe02024aac5d7226125464db88fd2389252e1778e908b4f2e7473785a7114d251e0888bbd11b323648a1492f8ad633f247dd05f27b9233e886900d1e611b167568bcb00911a5641390d70836162a177c80d05de2042339c7271a41192e2a9861b0a8915962b88c76896719ec73a434b8cf60d2a23dc9e315ed0dae28b859884af111455542139cf22cda08ecf7d0ac902ce30b8e271a8a3b22021c761051900e6591874f164900764678b3280371d743fa40198036007400c8039135a25940218ebf0032007400d8039135a192c3d5918a8073010c75f8a190d8a007400d80190f9226d45ce80391296095c024c383208900e61b580391bb6084a01cc11d0036007400c80491362286436280431d7e1f244da8b9d137a2f244db8c3f125e23ec01c880b03863f2425980b30706091c2d58e2900a224c43e086e510660da44158963017a449c6ba862b0d0d02ce00e801b0032333c059847a8967006c00e8019199e02cc1f3847b896626ba08eca190d8a1f244de8bc90036007400c892f007211ec407881118721e9c33488570d0a047223dc0431d7e007400d8019125e00e41ef93a11bba091c1f383e91262215a1b5d0490425012650c86c500863afc3e489b5173a26f45e4801d0036006449788fb007219cc1c1824712621a543e08317063e0c8c1908e292316252c3d3916712aa0124415885707d204341b54049803a006400d86730d2a286436280431d7e091c3e489bd17921f0438e8049199e11cc23d896f17ee26ca34ac6950ce524c669487a50a5a1c7a34ac0431d7e286436287c9137a2f247568999003a006400d83a307c21fac4a542638f820c6c18e882b1262098c42b4673803a006400d825784ae26ba2d5c7c30f7e38a440583a280a326d45ce8247070626f45e4871b0f820da41b281bf0dca1c7c7e48cd7115639fc088811314da2094028917a867b15c433d8ed50b56108c26a42138fd6266208ec6731365010e00e801b00321a54021894b185e192c7a8404394321b1408e8e5b0032007400d86950c962a543e489b5176e37740218955070a3bf45ce89b7191e24bc47d8039063e2e447a987a510a6430c1094043823a396c50c86c50032007400d86950c962a545db8ddd008601144b7833d12962e441f08e93135631d44cc8fa5128e2e8495e8bd4867b1a54022896f0032007400d864b152a047472d8a190d8a30bc8b3833d12a11a5650c86c5003a006c00c918b0d2a0dfc5db89ae8d2b462c08e8e5b14321b1400e801b00321f344db89b5191e2e745448947176e377418b8695233e007400d8019125e23ec01c87e50fda1fa454a894b13321e8c5c84695a316047472d8a190d8a1f344da8bb71bba0c5c00c801b003a2a244a38b9d0fda469c34a83e112952ede08e8e5b003a006c00c93a107be35e234aca190d8a1f344da8b9d06ca0d9c4db801d003600644978039101e32fc61c8fab018e1a52544c11d1cb6007400d80190cda2eda356d0a508ea1aaa08ec213023a26cc50c86c50f9226f45e489b719ce323c3c8825f003a006c00c892f11f632d4407866907be2a249d085cf0b8637744aa89b1070a3d645c8894b0d5a2a54960800517de30bc8c58317052a38ac8438d9a8d5b007400c801b0d5919e633c85711af611e46d4867d1c2d047600e801b003239944d6811d0049399600d801d00321fc49608e691d1a1c9c50c86c50f9226f470d801b003a00644cc8e65060200943c78e869d1b1fa47db867b196a084a5cccb9917a139a64b78a190d8a007400d80190f9226f44da8bc919ae084c8808479125e23ec01c8791196a3d8489c880f0d0a385c1ef93a1135d399600e801b0032010c0598290943328647328e811cb5286650c89b30036007400c8e651cb61764012808b1cf23eda732ca191366006c00c801d196e009250cce650b9a396c00d801d00322864012808b1a023eda732c01b259136ce123837b062e04446d988d9172528662e38a189c7715845304d79803a006c00c8811197e19a496a89b293571f244de8bc90036007400c8dc50f4a26dc6478cdd125e23ec01c8efd135618bc3188b85175a1db47af87f693573bf400d801d00321f244df896d137a2f244db8c8f11f600e46bc87f50ff226641648dc51d22) (ReplayFast.packedGroup 6 0x49c4ec902300ee05c62008d34822f11bc08b83290bd2313c5b89211168a19ec0b892a3112f1fac13041718bd211bc194811724222d145698c4f16e22d8c54b8a5b142e207c4ab81ef166e05c495083ed023e0dc420a83c523ad05c6310867b0ae2086c36d83191f6640943e28e1112fe225c631897126964ed430290df214247840b88baea423313c0938d091d024a9208bc46f16c606e48c48b5b166e077408b51fb8fd64d128e9c7eb16d13f8e59b8b5116e22d6c30d8a9714b6285c61f81571cc11b2e2ea910d0fbe1b2c7264d279a4e0cfa1fcc3d10819077659b83f91572474c394872501162c9c5b186db16a2401430b856b18a6409458a87e703ba2dc21fcd29b166e022c5a8856b0c2e175479d8b630d3e3b044998c530db638448128317162a2c048118b7d207a0fe47f151d3966e1a7c55c8c1516e249bc78f8b2703ba022c5a841dd94b6285c3369005187e24dc4b389cd0d56466c0ee83bd1295045e08b8b44a38b1f749b791b58cd246ce3f68012a32f08dc1a65193a2be1cba8c5cb591b9e2d0a8afc08b0fca1e0c8c5872901521f9461a8c572556457c90790fb1ece18543fa89cd139e387c70d92ab268a4d648accddb22b230da8c5c7e50116462c62b8c87241e43ea8afc7e518ae4aac8af518b811645be2ec87dca2bf2d9c3f28fff24d61f945b88ff916da15f42fb8669262220a42368d1717fa25fc70f8855133e4fc43d9855304714566334846d105104a60948afa9377105c20781c913751ce62e68b3c89631a7c13d8ee30e7212c49f3511d963e44568cb8b4ea2271a7c04691c3188f34045864a71860a4bcc83a40338aa6360c61f89670d5219d433b8939122e386c4998bed150e292c5038387006601342509075169a106c21a879104c61ecc5388c46816719b40594f9b814607a43478f9aa1cf2a9450e8aa8a1b72bec5668b59248e2d6a861cb5716b21d3c5ad428195622cbc58f8ae315f20a045655091862e4242769caeb1da62b9a848c8ff1c2225fc4998e2925fa2a8c8028acaa09b2d6c5ac8ae5159a491c57d504596a219b41305043a4221b4a81bd15f156d36f66de84329d8b1c9408d8ec5252940c62679114a04b0c64449501b88f242446bd500d8cf62b2a7c9c5cd189d29961b983711f262992805c655140937766ee8b2e9fd32c7c2b58b1a9fa72b2c2b58ac69f9b2ab42b58ab09f6f1f9c5884f9995860c6455f4f8ba1ce2b9a769cadd20b62b7a491c529053e22e449180930d0213ca41bc837133d32be1b98caf038e0f6a4adc5710cd6186c7c58e63139a271c4a188eb13da256c30242cd957e3e1c1c58ad3143a2b0c7cc8aa320462b243f687eb159600d4568411f881a3e9403d82cd075e1fb47698d09023e06027d2d1d706e13e661f68a1d15853e4e00f82589edf07bc2f286d884af095c5564f6d87a63da640e88089ebf03343974f558ce22b82709c66b1c253d46383845701013d1e079809a9e47206c7964cad965e378c5984a958822105c17a83148e6f32b44b446f58bba3a8a075c14f02a202f4075434790322f9a053cba5136e339c61f80e307161d940538d190e6e1f0c54a40a781c60e2c05386f5178a0d1c0cb90f69e231e4c9d687b29df732ac5a2443d904e10f45d64ef98a2a1672768c0fb035a166a707c5e101fa059231cd00b005112ce0458f8482db1f9c58740cd8e4a03343f185a30bb2022c54285e702da2d8c5918ab516c22bf423c8f0b02223b420b6cfdb0bb2022c2f3869f1c1e1fc425985a31df205b2259c7f10966281c5438b51268a18e2259cfdb268a12ca707c5a3150a2c7c7078af2819b17642f3869f06ae3c4469e827f1df60332788c7250bb2022c34f87f106e60f7c3f19345102e3be633d9345140e2a1c5978b511df22c7a77dc08b0d3e1c943f8837107be1f8c936867b268a281c5438b2f16a23be631c8b4c819b1f542d18b2115e6179c1e98d4d069a0a1413f840f019a0dd2707caab0fce2c1c33d8e0e9ac325a44b38937191e304c719919a8dd3022c1ca87e71e3e1ba43928c2f023627bc5378ae315d62bbc56e8aa50ad619b4713896912ce24dc647858923f21fd48cd80e121391ba63f3808b072a3b8c39c8ed50dd2389c829937f142e2dc47608937139a3abc3fa909d23351ba62b5896912ce24dc64788fd1ac23b245fc91f90fea466c3028a8f0dd11ce63368d9b16a21ce458f4ee3964e2cac0028b229dab2d4439c8b4c9d8b3c7c02c4ec1964e3b245b14e218bb239d42cd912501ea026a5e3c31725a1275633b93d68bfb17f484747498fd64dba26dcb31165e28a464044938e0e3c9c11a8c6700ee08dc3ee87d90266026c2da84330ffe1d2420342739b4a46b2138c2710baa2acc02685d51566097c71088a900e62bec7d8838104ea083c6288bf3161d01ce2ea85c71b46022c3ea80730c9a319c03b809b046e1c0c2da843307b609cc1b88409a3ae10521edd3e503e109ce1f6920b07e6139c26d91f10fde0f6c9964271891e097c02d8e1f209e1f6c1388afb080a09cc11f837506e23b74905834d069e08bc3819373090e3da42dc427380e6413c9c0871f265211b4139822f0e06319c04d843313aa16e4273869884e719347b6928084e3387c7e483290dda123c12f805b1c4222a45458a4f048e1d8c71487bf0f8209c4182830704e62acc026838104ea))) (q (q (ReplayFast.packedGroup 6 0x24541464a099cf22cfa49acb510deb32dc59e43dd8e4a1bd2182cae3143a2c320d2cba3034a03cc03287eb2532171c52286ff0fb906963ba80f3034a1fac97041a58eea1fa407987770e9a06945758ae321c62b7c8d6880f139e0f7c70d87b5101a0c043368dc707b906963f4874d034a11bc1828935157228245a849358fd224d26c1c56b14431fac58649358f2224d2504c0e304e524d67168a211f0a2032182c0f30fd64c4a0d2c7e901e61de45d187770e9a069459b9313165e2c6c3c8864b1662207c0f691171529069602d81a50eea1fa45d1874d141224d46b991ad139a273c70f8e1b143a35ec18287eb158535ee0138ab8860b1e441ab8cff0f6a0c1467b8a1d101e20340e183eb11f2024c020939c9ae74bc455849358e9a1fa407980e304e62b2c1c387eb1269282613d87f5139a273c49b8e1b1412038c8938bf597ea2d42504c27b0fea27444b689cf1c36358c0138a0917eb2fd45a54d6395562acc24990509413273449b8a0903d605a4506c0d3224d282601385d50be33e1465a41a59412272c07981a51412288495485d108de17c2504c1a50eea1fa40798ba30eee1d346b1918d1ce2338c4078791004e2b4c5808b3716a228340658317235a17345044d63834a03cc0468d6310212fd65fa8b1e9ac71fa43f593189a6b27444b686ab200d069607987e90ef22e8c3ba874d0fd60f7c6b181a51a6a07b454a41a59ac60ec40d284150602470c88c920c9ac7207c69ac08d22262c3a3ebc7eb24f517c639187750e9a1f5c40f808d0fd617c45874ce3903e194c2ec8c4983da381a612cb5516be2d247098b2a926b2b8c49a8b0c979f4e242d68d7b02222aaa5e3c6531c4103ce3f58ba31eee03ca351cacd0cda2b2a249cab30cda2ac2079c7750fd21de45d187770e9a434c9948ff30fb21c148e5922f103e0d3c06980f30926483413d87f5139a387c49b927b1bba1a8c2c491270f7e3f4c5a887911c512de65b88b77969239e45aa413d882e04f42084a0d9df62d424c9c453275d25463158d828be34b842f8808d15e117c6046931321ce17c456d8db901c6273449b88c90b1e37845e348978f9232d44db8675191e43144ea4771996e2c2a0bdc17b01351b2e7a3834e8aff1d3489f434b8ad22fea0eec5e50ba62d6c0ee8b44824307bc2f286d0804b2dbc3e0812115d60f4c1a6820f004a1dc440e8f6d06961d34580857f0d951dc635c90d08d9737a45b146b996b61ade3f184b18cda4dba012c12115d60f4c1a6820f1a9a1fc45b787c30f82296c50b86150fce2c54193832509622d6c35b8659142a191c85a82a301ee4a7c15b823716a22ae4569802516c60e3420c87cd105637a45e989930cda14044a8877089633534069881d09611ade59b812115d6353430a80d316de34444604121863204822bfc3d30efe2ed411a81ed135a105c1f991f089630f4c1a686150ca2284459b82d3046208dc115841715a607bc36386b7157228341c685bb1bfe2d121a5c31f02410bd63df87f50afe1bda0eec69f0202177c5b885a3166e009c5b79267022e1f2209ec2f523e1045e177813c82032c9c930802716de1a7c2d1813b152e296c50b87c9136a335c933869f0b4635ec6b985b10f7e15d469487c9137a2f2438e92a905de2f3c0df8e9c804f04ec0808b27022e2cdc0458b510ad607742ea85e7168a2d6c23c80270cd6250469a8fe283bb313c08b808b16a20404593834b128207745e88b4483bb077408d434b987e045c0458b51166e2dc4310856b02762a5c52d8a170d7107765b8811701162d4459b8101164e04ec1a586cb168a049c6848b151d022d6c67481dd0e4a016c20241dd81162d443368b37164e2dc4310856b152e285c5b1872f1d8212c436d93b1088a3de412f81dd126e0c94624876d1d5e087a1a5cb01022e022c5a88b3716e20404593813b0d962d141a58b1507c2448463a8b5a8d97188454b8a5b142e11e433d8c2519c6055c4a0434b822e022c252834a8d73055c2c444a5903e33a21a5c34b16b511963f58b1486971fac822428988f215c4141c6e30695045e08b82830bc2255c8e18b5b0fd6471482241179bf6045a141c5e101fa1674080828302720a2407e85e1218242d45bc82310136115476880808513178400f8021094a4edc88682350a2a119209cc0fd00b640cc09c82892302118485a8d6306a10a263658ce88273383c2f08e4d038e129479881388507178435c828316ee2baa141c6b90bc2225c5a28fbf0512049c3ee8357189e34241418b150e4a002244bc3290bc21f747df85a3103e499c08b8725112e470a69ac7e324c51ae62f087dd022e1c0c8608aeb02021ae45a292bd16a215c4392867b143a2c543f592628d73049c29342898d7240f208bc5e10202256c4bb872f022e01ec07d81eb0b3605a43248ea5035a0a245a88b5b081a19b4659495b8bc2313a08bc1010e5e178408b80fd28123be4886411795d60a0c5b8810112ae2d6c4ad8117175f1fa45a8411792ae2d6c4b0811692b7464c8224283960201945ad8fbf02021cbc09d895b168a049c202828306e9256e5b8920f0fd21fac5a8895b162904062f4810116a2022c4e581ff00ca462462787ed254904062f48101160217dc69c8c4f1d022dc45ad866d208a39bc08bc7eb254104062f4846f16c6045c57587db0e2e3a045ad8101168a) (ReplayFast.packedGroup 6 0x66457187eb00660e1c49d80370ee1066694c80730e0e1fac3a687f50ee21ea494c85c70b9a17542e889cd139e274449b8eb112da4f1426d8c9b1ac60234622856d0ade3f4c2b58fe9170e42945a88a4b0aa643146e386b100e6214c5c284350882077c38587071b1e209c107874d060e0ee40cc4c458ba217342e392990ee2273449b89d112da136c04685890b0e034c21a834f00e64a8a5edc66d0c06320471384ff083a147c2258bdb09a91ea62e685c7255e17345ad8c450ea22d6456685d51566171c5988d5b15ca2f343f583870f521dc26adc5c70b9a2d6c622875116b2168c3b08d5b0ece1da43a68a4f14162a2c2ea8da30fd61dc482780770c9a041411b80730e0e115c67b880f0102060c7ea4c458b9a2d6c3c885cd0b8e4a645ad85a31ab22b342ea85d125363114957c08b169531163fa89cd126e2cc42b582730b0e31140698bcd086a0d3c13892a38e0e0f445d1529b8b9a2d6c2e392990fea168c6ac8545139a387c49b8b3116b24a6c5a5856b092230da94dc5c701154a662e385cd0116266a614cc29168a352c81f853d05ed30a6614810116b530a6593802716de2a5c52d869f0bb64a640838d4f00961f244de8917101a0bbc4088c29037e49842ac5299964e3bac5b752958bb649f45a242d5a4160064839825505a949f60938a81207e450434680189fef0f4c52cc13d0699130e1a8823714b20d3a0e7c0e90016073a1ecc45f0e46177426384c30a6a3fda1a9ca1507b20d4a66dccdb072230121a9ca15046e0d4c50a82370cb62ed42cb870ca4db2d446bd900515d524fe901893f26cd492e5b8936916d908166998204a48f189c42544678f2a119a920c46d153945f62b8917ca04b1b6c2228c5598aa40922b2cb1b165e3c4c56f83190ac948ce3f18b04a4634fdc59a40cb81962a941c08ad89d7f188475f4ca595d21b8c652521f9562038c59745578aae485e4bf91588aaf337464786f70fea10d42ab467d8ae219f408785aca4231214262520f8c62324a906c68d24312a063478a8085db1c741768718a40b14f40e592ce82cb02a461a40f181e205927adc35f11fd32863138f5a91ab0c5c65088d4a40306440a851ed813e4f841b98e53025e041400c848708aa32ea8eac69f0119055e3108156a3271a14902518d859e1fba894cb6116820a0e23c828285ef482c81142cf87860f341f68d0906e213c41d782f704160b3c62844f189e2073400f44f181a207340c0433d936a335c4db88fd0ae20cf4894800d09e1460608285baa2d3363c246821d0df92f6669487a517b1360622287bf17a6360410d821d042a41544208d8f0a0613f42c784a301c6013a889d16903c532463e48c9123f943be2e78b7ca1a30dfc18b91a6a1431e9460c4981862e0dfc1df89811925410e0df8810978f1c247348237045e2f1a7ffc1d3026501c62c580710299311e5dd87c11c511dc658a8c4716161dc404590a0988f3ffc623877180ca2c3c58a87710b8e410a850ce7916193fde7fb8d209c0b149c2ce466b8cd638140145085886a12e2828ce79162941162f48c4e988f022c62350438f22410c6218b0ca0871fa48e250338f821c541b44f11842a3c44135501ba3ee48023b2c7650432427a102c9d921b209541024fffa2422c3a7f9c0e11ae931863e689b7191e18cc9578c609d9f46947674fcd8cee45a43554fcb8cee47520abcc3f02ae449a790c31d01ba0d0a788c7bf0f863f2a21ed0cf0df21bdc10a843c9df72e8c73442659f2209949804ef98b8a3a8a768c5df1d453b06877865101f644945da8e9d9cea4f0c078464b8ea21e3c3254e618ac614d434685b89c433ce42fd87f4854b0a941d744918922161a709c6db2035383e5af855316e12f769838bdc9c0f1e3c84246e98d3e1ba2039d12100e537862be8e6086671b6c78843038c560cca081c6dd020504b68c9815881ef1b8c181409b81ee026a082c12d013503b6076809a81e303c404d40ef81de026a067c0cf013502ee05d809a8043008408241818042060200fc01f030104c600f81308267007c0994dc79fa63fa483a8fcc9a6b2b5c6028b2a984b2b2c3108ac68e2336948cd45ed890a174c2df42698ad6187c2208e148347194c86381a3208503d61348775174617b438886530b86431c732912501ea026c3f58e7125c24d6c1ef8e528e2309a42f6877501e62dc45d1874d184a2d7c5b98711148a117c5958c85990a372a388cb5f0b8a506c5958711137930963ba902e8bdb1dd43f4901d0eea03cc5b982691ce21dd481787e9174607b459d8b7116aa2a7c5318a1f03061d341ef85ed157a1f2465a89b7137a1a0433f8ce71c361ecc3da830105c62e145bb8bad057e0b041fc8aef071647b25bbc56b0c3e13e470a45ed8eea0f7c3f5902326b509a63ba8b710fd22dda079c7e90eea1d3407981a507ba09a42f885ec922b40bc4f145f1903e3cb22f6c27b122a35ec2f88b3b0bda30922f8cd7b0be211bc5588bf59cf22aba48acf8504f62a147ff87f51e423e144e68d35126e31bc9ae42698fd21dd448a901d034a1d343ba87e901e60f7448a827b0e4a046c3fa89cd139e274449b8e1b12da38b426d8d6317ea449c071826899c7310c5724915834a1c9464443dd834a1c9464381a507ba2e8c3bb8ce3034a0f743f487750e9a2de42f8c5f116a22c9c5a28b5b17a2)) (q (ReplayFast.packedGroup 6 0x28ac04482208757140c1e588e5076e0c641d586af11fd0eae375875f07551cee52f8a1b17110eae47290390e760eaa357c5ff1e6e07dc74443ab9f860eaa112c2c724120ba2004c00900ca1aba065c32901962b041be8aa28013323c1db80090dda089495c8b5b18362eba41cc08f02ed002664783b70ff23e44281874d0d5e15f41e58ce7063220e45058b5716b6421c0048725190e1c2459f820f068a065473c91729073220c41c49dfa68a2e42441c6af076e0e546478c1b0652220c5a891c30e4a321c93387e904c1220e1db8c8f18361abc77b80090e4a321c49a87e9196e2d0a41ccc8f076e306c8568b4c8d5f022c14bcce7191e0edc18c86af10722cbc5a68883103e4bc455882971e5a2b2a441c7f104f6398a41cc6af191e0edc194839510722ccc3f887f9262617c413d4839991e0edc8cd46af8632001436d88ff16a215ac59b43cb87962a6c4418a7f191e2a5c1db80651516306c77b8a870fd22a4a1e5cce7076e0c6435780d300c20174042808700be020c1e592e3068a085451189df11ca323c7c887f91b4e294437888ff0fd22a1c2ff8f37116a4e4a357c88314fe323c1db87f90c2a166c2cf843510721f3435789bd1516245c2eb8a269073166c1c58a671cce172453d883922fd1abe3e689bd137e245c4b68a271f7217143388a828797220c53f8ce7191e0edc18c8ccd150e3e443fc874d0c2a0f2c5458e0d0b3e10d47ca859b015a02c41c58a671cce172453d8a830ce21abc6a1917e9c1b034c8ba83448797323c1db8ccd0ff218547c8874d110629fc54387c71fd20e2c53381590bb638341e58e9d1de53ef623c879b123133364418a7f1f7a186c5458ccd1fd3220c53f9199086a3e5622f87cb137a245c5134ccd952e0e241bf838b14d629cc53385db0f22278c93e8a829107323c731857d0c422a1c441808b1535220e3108a870c562a2c67383b70632457453388830ad216045418341228e0dfc539488386320edc3108c8f1f221d343e38a8719ce30fc47f888301ba0d1410786f1151e05647ca870e91070c6447f8c8f1f220214041805d11ca333444188b502ee03647444ccd863223fc51189df23810ba637882e881130e1c1db8d511b26097c1948ccd225e222c8ea87cf011200f41c389bf19b2078c0a7441f883e42e27e9c6271925199603f807b0cc93b565d684f70a0206f42c6443793b210dc8114ecb8fd2457a72fc6151cbd204e21a88128b23165c2c884c29473177c51c4ebd82120da25edc5c51e6222dc2ce8a4500ae026c040848317b53ae61218368983b1f2460e87bc9c871c1c51a87889c13202476580ff1769371e3708db5864a3842360cc3f1b6a1b026c1c5cf1501356e0c7819302a1347e16b81a901012e060028b5492434fb4490436f86de2d52490c1a50116347c9af8c5704f6352c75e8cb514b6285c54b8ad316c635ec5a88b810ad61b6c9d88e0912ce25fc7e58379269624826a5cc571b3632bc0028ce09a3f206c82281c918ff0f4c7fb834d07b61b2e05091f0834b022c365881f034a38b463f4caf96a219b45ad4c7f9f0a4dba365c7230fb1069663f87231e4e06943848707046e117422991cb0d96020263fc7eb0ee21c8c39b87d898df158422e84c691a323445964c458e4631fa5edc511097d257e3f48f84929703f426148159a963b7c902903c8f5f0edc52a47a98fd61dc239bc81f01191a760028ace83e30294050869c8217043c0858b888393206c1e9840f082e07244af81f08cbb1f9c3b8454b8ce21a5c35587af18de27346dc451f860e1da46e4409999ba30fc04c86fa87eb32bc7fb83f507b5132630d87f50cda390a20ed32f172243a20ccc9bd17922e442d44033960238fc57f401195f621e45c8400da532171c0068b2f16a206647358011169e25a401941998ba2003458f8b510b8e2cbc3d489cf13a2386c4b68033006f3b6c5a74011801a2d442e88b1f15961ea42a985d51562013475884a3086a17343f885c71daa292c5438b2f06ae4a647358b4f006625ac70d83a90f2232640cc8cb5011a203c33b88f6801b1ea494c85c70b9a17542e8800d0022124c55c8aad1c4e25a44b3864b126e323c55b91270ff2034c1d8834f0fd6439a008c5c70ba217542e692990f5200340088ad3166e19b40268037126e22a4893926d01a60d3c1a883b1041e466c4e8896d10221aac1ef81471a3e0dc201bc969139a00da008cd010f5100363f8865d164e37347f48b1b15560034008896912ce24dc6479005224e1fe47198adc801b2c6c7f48b271d720032008c6a90a9615442a189fb147e10d428f8937200a449c56e80d301ae0d3c1a883b12396083c8cd89c711d6180c264851b0e9a377c20e851f1aaa2f6c26a86f9124a1b84008451f929e2734735804317b5003639b8a3f164e37344fd8a7b1fd22c6c5558587126630fc49b88eb12ce273475788bb0c061aa47e587f90fea2fbc28f87af0592363c40a887f12363f5426a800d02e91cde4a58aad14522b1c39b84da929715ac2c38c3f126e259c4e68d63006f1fe43fa82c91f9619b47138a5b142e252a019d2990baa17342e88d630f524f145658b51140e292c58f85531c4e19d4019907512263ac461f8c8f133e161c1d489d51b0500ce3d492990baa17342e88d6316a22c7c2a986b103be1fc42e38ed514962b2c9e284350882) (ReplayFast.packedGroup 6 0x126c4898cdd1e761f7497186db1c6117a60578a830bd22a5a441d0ff01672a5c0578e79150502be0568a9b0106021402f808700ba01840448a6b01662a7c05785f10bff4b8c0028a96815f02cc54f8a97151602b454d808914d602bc0028791151e38b479d8a7b0bfe25f476140b3811229ac0568a9b010e0214041806100ba017c79185850fca313c78f8a9725c629fc54385cd14f602cc545485f8bb63b0241cc74f1fdd20563e589bd1c363d8a3acc1ef0bca1c9c794805513063fd40918c6f010206a40d5940d0032157c7be81208de3001c62e45e3846a36c2201c77f1ed908c63a8939a82e703f4860823123d502260448a9b015b1f244de8e1b152e02bc0588f628113020c042805f010e0174030840301162a1c0b98a7b015a2a7c54b80ab0162340454587e32242284c0448a828807100c0328a8a880702b454f90ff02e629ec0568a9f152e256c53384030b0a2a0a24ec669207d05ce12f8173151e272c0d24173952e1e4467f899f1c3e1b6c6858e29047e05cc53941cb8bc6313a056c25f152e02b453781cb124200144e58a8e8397072c5418a9714f612742f4ccb71515127623c80ab01621e4467f89e3133e2a1c758808b186a10d424e41cba242072c7588a97015602c45458791000a33fc54789a51c5a25b453d880d190212843348a8708da20a404541cb952e02bc05881ca815b2a5c05780b1015a072e4cf8f62815b097c2f4805b14f622a475886f114e61d640568815011645fc81e84a51dbe2df429e81cb0d3120562f48eb114f645fc45486f114e602b42f4875904be016c40a40ad8bd21d647588ea714f60ca40568a67105e29fc513908520c920be0718d528eb33ac475380ab015a41942ea85c714ce29fc1c392ac8bd31fc43ac85d10bba17a42f185ff150629fc0458a6704f647cc4b44759952e1d6469c8a8e8eb302bc058821b0ec233047ec87bc8de302bc055837b12a51abe2b58d608cdf11442cc45ff95164dfc9e2867125322a0a2c0c80f101a070c2978581170a2a1c4f18a828b03292c4f18a468a5f1a0c33f8b3c8a070b8c18443cb96a21b345a243ab8fee2fa417a83bb0772371c10f43a78db648da19dc0070eb10ba67e482431a2614bc23f4225a36e1aaa0eec0071a05073e1898080831702047528cd282ef20643ec410181c6409206cc5db0b9e4c6a004c68f0031001e003800901922dba003cc8f1f220edc3fc850302ee036401680c90796339c18c832914b61eac0e78b5102022d6c0c5857d23fa001c112833b11fe3b348a39286831703245ad8b5114b60e5419491c3191e3e441db87f90a060364163874d005a0f2c4728ce706322cdc8b985db032a062c7668e89252a07dc0ee8b631c1a3bca0eec2c7005a23946478da70de24e4c47f88b90aea15cc417410181921eac52d81cf16a21fc40048c8f1f220edc3fc850301b20b1c0bb802d07960c6434f910f1eba49bc425822511fe040437690ac820322745a882c70e9a083c5b1822102b2002c00791450202217a0bbc0d9005a032400483cb11ca339c64783b706322dbc52d8ab90f563e443fc81cf0716457414a8d51058e140c418884b22e605dc442889d1b4e08845c3866e82ef323c7c883b70ff2140c06c82c7005a03241e588e519ce0c641c5829510623d248b98db7110a22e410a9393170e05da044c6e31f79001e18c83cb01b200b464783b70ff23e44281822511fe0b1c7a488b90d3e239467383410b0245cc0e785ff000e290c0449392839f03646478f91058e0edc3fc8503005a0f2c357924681b303241db8ce71d3600245b7838b15720dfc5808319068a323c3f887f90c2a296c1ca83292386034c01580d924de2cdc0f78e830b0203745a288ff039e2c9c93086e70dca35fc8ce88270d0a3f020e7c1dd130503662cd85df0b92176c9338c28819300241e588e519ce323c1db83191f221fe477b90870a0603242be80d90bee189c1748e9b068a00ac0698bad10623d2443488b9039e0e2c52f8f7f07562d1c658814519550ba606c88e5191e0edc77b90870ff23e4428183cb0c4e00b47a488b9074e17fc44f831911fe1eac17440d9819215f464783b70ff23e4428190870796339c19480d9107200b4441825f071202347f3869f22e5220e06c8839191e3e443b083b70ff2421c77b88e5116903661ca83290fe2323c0048f6516a5032664783cb0012288c50d8b3905c222c443f91fd11060edc3fc8f9111ca339c18c87ab019203641a24a239106323c7c88761210e0edc77b87f911ca20e43d588b58192062c74483a703ee35f445a40c9805a323c7c88761076e1fe428190871dee0f2c472831910623d241128885113e22e447f8221074e03240fb93969073323c1db87f91f22140c8438ef70796239467383191d360d141c5802b032a20c47a4888510d222e40e780d98b02037447f883907c60f9406c940290734c04687883901b1220e64783b700121fe47c88503210e3bdc1e588e519ce0c642fb919b0c4e2a244ff8a4310623d24425886911721eac3578e9b068a0e2c0e746af991e0edc3fc86271f22140c1e588e506321abc44143a7876e0c641d38e8905ce132a441c22511fd0eae30a90c7151102266478f910afa1d7c1db8da70ff21854281869f0796339c18c8c0917e20d047f3917301a6432481c859b113a176c1d580070076)))) (q (q (q (ReplayFast.packedGroup 6 0x64c893468f82de02cc582868f15f218842c88af48d1f05bc30a803f01662c143e589bd1c36011456092e715ea18d4319868f0d122272347c03b00ba2c044f98af7196a1a0c34286690242150c1d48b850ccf42ac5d6416f816605bc30a93dd199505be0598b05007e324c1d88afb01662c14022803f0f8e42d457a8ccb0f9a26dc4df8c3f191e25b458091a1105a2bfc57c88db03b628b4355876102522bf40ac868e81670f4c01f87e515f2353485a80d315ea468c24d8afa807f02cc1c1816f15f600fc2ef85d315ea199c57b8129116a2be43e48117116100fe059838302de011401f87e1116a2be446dc7c70fca208452c48b581660e0c0b78afb216a2bd430b856b0f9226dc61f8589105a2c140698d4c8fc302cc1c187e1160a3534069816f15f600fc85a8af50f9226dc61f88b520062be245ac0b307061f84458c7e516091f860ed80b3070605bc57d803f216a2bd43e38fbb0f9226dc4df8c3f12da1aac0948b01105a2be40ac87e0905b386489347e181660e0c85a816f15f61f244db8c8f15ea468457f8fbb1d1e2bf4347cf270fc100fe059838302de2bec1d891cb07a60f3c582866720c603f422d88fb007e04a42d08af903b618548b28c1a8ccf02cc1c183d3160a05bc1d88ccb1b1500fe059838307a62c141e783b102de2bec8318a3911f62bdc0838af9007e27b20b7c1ef0bca1a3c0b790b51c02472a0b7c03b00ba1a3c05983831602179424d8b0503de27cc0228af5105a05bc57c88832396227457b87c90d061a144db89bd191e386c33381210a860ea442982e10fda4b6a333c6150cce3a3c8cb8afc913b07bc2f288832396126c41e90e89107158431f86d082df20b4059838315ea126c58286210cfe19ec3408af721d200ec02e868f01660e0c580849b160a1a7c4f98045091e20f41d891cb07861fe427792db139a273c4e38e1f1c36238c75487911066024c5c28fc91dfe24b445c8bad0aaa1ecc0b787bb0ea2099c72b9392907b17940f7834d069e08dc11780ef245e113c24185610866142c368482d81660e0c65a8b008fc30d3c4c980ee8d1f02cc1c18d2b160117a665984108b2303f485a83cf23d512f63328a9483cf07bc36981e71ede1a342b08019239643f2004c68d0011126e0f78045103a3fda17ccacf000a2b4a059c04505f202cc1a6820f159e1b6c6f48ad327ea1d3c81442f9808a02cc0588ac70f8e0d341a7822f01a603e40778ad30f9226dc4de8c3f17920be496d849b02b22b2c89387e715ad126e2298707264e2e8c6de8ad085f32b4c8338ac0816702c405991cb008a0f4c56b83b10f8e35a422e8ac70fee1fe43a686150c563094566815903de15842f293230da212f434493e2816701141e98ad707622b3c3e489b7191e4fd43fb40b18bbe29a2020c45b0b3900fe6468940807b08dc2c8870c807700fc020803b0db6294c34782f88077126c2f480b3148e4c1c4bf898719ba20f4347803d007628bc0589041070e1f84515403ba60e1a3c52989851806126c2f480b3148e3d3451f80b3148e126c2f4803b008220b201ed3070d1e294c4c28c030166291c24d85e90076010401e8f4d147e20b664190e1148500f624d8a33260e1a3c529897f19ba261c2f480b3148e28bc01e8a370fb6220c64185d1041e290c5f58a3e807b17a40598a47093633a451588db107a00fc01d803d07020da413a831f041e2272347c98711b620f40598a47093617a401f803b007a1a3c5198f2d145e20b413a820f110628dc1b4831f113b31443b8488399d2320c326482d8bd202cc523849b19d228ac7968a2f07021f643ed8073146d1a3e4c28cd90d1e290c24d85e90166291c01d803d19d23cb45158a2f01c64aea347c49b0bd202cc8ca449b94be126c52d45ff8d1a43620f3c68f03cd17a652d85e9137a2f2401f8041259517a62f487c914bd17a652d85e914a6001441645e98bfe17a440f873714b6293c3b88791101a19b43f68a4a905b206c53145ff8bfe207c52745ff8166291c2ff8a4b0116171c4169249257a417c83b91c4905b02cc6438a468bd302cc52387250bd2022c5258c89149e17fe6808a5a8bd3171c79d45b3a28a08cc50a45b186721fe2059c0b3149615c401f803d008219ec2d9894517920be6416871e816700f402080b314be0be452786711dcd0be60598a5f007a01042d88a3f05f2467452145b1807e00f402087c9137a26d45e48cd70e3a1efc6d442f98166297c01f804121aa0be4529449b807e01043c88b970e3d02ce01f803b0082022c05985d9186a18f421a8a5b0f221c7c4c28c030fca298c0028a53226228c2059c03f008202cc4a28bc919aa1fa452b40b3949e19c401e80410b6102c652d8a53145e1cbc8208e35070e1d84515904514c502be02e867f0d021f2c4db8c8f235a466c164862111fa2e1405891fd015d02c602e88810ad623f461f8ed4815f0174164856b1c2a35d42808193175a23c405686810cfe2e12056c60507362042055c05d19ae423c089834b10220bbc1b08f9681132c2458c919b1619021e7aa8ae4810b26cc5a4408397220186094880c80bf18cc7ce405d80be01740308083010a021c0568a9b11062a7c0598a87011617a40448a7b21aa17fa044c0b3150e02b454d808b0bd230d421a85d9015e2a0c041808500be021c02e8061011229ac05580b108f2) (ReplayFast.packedGroup 6 0x824117815500fa047402085d30b4602cc01f8045027616ec55085b909e211b424280c700320fbc1d74161a50a4aac7234155833e01042e985bd03e2010408e81610ba6049434c8f7d02aa0d3a0f8c19f0082174c2dc419f808204740b081990ba602cc01f80450f8e11b42418485033e07c40f580810b76054c799822b06a907c63e385a302760bc479380c70b76049400c83ef1ca9067e34c81e503ae39520b0c16103d602040f2811d033201042e980450f8e20840cf86690d32204424283df03e20b4c207419f833e129c8ec872c83e307c41aa4161833201042e987c706421214257816702d2049407c801901020c3c0b04321833201042e985b90cd205763e388210bd1047608e80410ba605640ae85b8862b3b6404041598082174c2d180b3007e011409d87c708da120c0ac82f11e4e1fb406342f181de3ccc0b1420182aa16f2063c05d00761f2c4db89b5173a031c18f8b911cde0f8406291a70a62002c7d540c7962226bc56140c580ba00ec472831f172239bc1f088a72276469c2988fab0126031c06288b911fe3bc41d682bb21f107c60a985bc833f174c2df8153069d04760f28041033202cc01f811d02ba174c3f687e90b760d4465c8f33045e4d1420e415d8cd21fb493d411d8f8e174c0ae815302b2452c334811d08da120c0778f270f9626f47378bc90fda16a20ccc7e503320f4c02085d3008a1f1c6a6834d02ba054c0cf84850bda3df429b84bf0e061cb20cfc1991a9a054c0f280410ba61a642dd4199808a01041e985d3016600fc3f387e3069e0d340cf819901422a848f881d7081906662e98699197216e4077846d045e1f2c9a28198833f0294985889881cf03bc1a740ab85e226aa025c05d0ff22fbc47840418082012c47d83cf2169012e02e803b0082012c059803f008a04ec24781f10f9a26dc4da89bf187e2e744b687e901562f8c0cf8ee501ce44ec9698b31167637443388dcf0c6218bc3d091ab08ea4eaa073cbe319ae1f0c5fd82011662039c5af42018f8619c465f83610b59039e02e803b06460c843e18ee502760ca4654862b0c6a4d341f3836110a62e142d7886301ce1a52055c7cd137e25b44db8c8f19a20804055831f062a0ec41e187f916310c563e689b7187e2e54055c03b00ba1f344da8b9d136e323c61f91a7227602ac59f8b5f14160d2c63087f90fea479492240ab80ba00ec3e689b5173a44ec8d389bf12da26dc852885310ae2e14480886f0156280c5648b49145a0c542b790d702323ae218acc3f0b0e44d420f8501089502ae02e803b0f9a26d45ce913b234e26fc4b690a510a624044db8c3f1bca1a5c2b48ca91bee19c421091530156112a100cb2d16622cec772867102dd07c63f2804082df00ec1778eaf0d59010602580b3007e01041e790b503e205bc1698c508083012c7c280b3007e011409d8041150a1f2c0f8816f136e0f0c18a88fd07de0bc41d787e702d609ec7f187eb0c0a377c5a7416f9f0a1f2c4db8c8f02de1f9c0f8c7cb1f0a00ec02e89bf12da39bc408880d05de3a8458a8b0d16162c241f487970f1e20cc3148925067905be3e388211cde20441ef840f07620f0c04440418bbe03f4020922e809702cc01f804503de1794025849b0b4e01fc2b0816f024219a40f883150b221f2c10083c31ced05be24d85a709de012c2f281ef016600fc19486150c9e1f2c0b782008ccf017465488b482df0e543e589b711fa323c5bc805d150a324c3fa816f13fe2344597909d031218120b7c05d0076324c0b78a03167a2d1484e91f5031202bc45d45a78bca472c85a804b03de1a7c059803f008a123c3e589b7191e08047c185a7165a2cf45a28b4922122d022d3c03b00ba1f2c4da89bd1c3626dc6478c3f150a3b949af8ca90696169c5658b5516a22d3463091e523ea1d8442989291b1e155485445a7807632a47728cd70cf6450c055810716ce28340b14201936a26dc6478c3f176e0804083816301a6169c9b18cab165d169e5ce8ca90696169c58691271631169e01d805d1dca0c7c737913b0cf6021442982e116a1080666b8b9d114e450c586404b8bca07bc02588830fca4b9c34f80b3007e011424787cb136a2e743f682011dca25bc8d34201807601743e589b5137a386c4db8c8f187e080458c8b0b13ee2b0c5848b1523ea0d2c6308833170a24b42aa91e50ccd080602e803b173a23942fb831f114e44ec1f08bf31722041c61c8b8f02c6213404985a701f2221445c8e110102080415b90f9074b0e941d68189230508461ef880b187a1032025c68b0bca07bc8b6804b0cd24b9c059803f008a39bc408821107861fa47a1421187be1f2c4de88ab0fda10345858ac316120c04108836304ed05be02e87cd136e30fc6968c61116902ce02e803b007e011456080b3160a1f2c4da8cd702de1a3c64983b1216a1f8444e86690d12203440882ef15ee4c744588e4f232623da44ec05d0fc205bc0598b05007e1a3c64983b1216a2bd43e589b7191e1fd461f8045158227cc1948b01113a1d9c57b88b1116b454484e48b180ba00ec64983bb15ea1f2c4db8c8f0fea0b241d889b519ae26f445589f315ee4c746ff834b18c2464c0698fd5175a0d544078b85041e42f23f0c03b00ba2be40598b05007e1a3c64983b1216a2bd43e589b7191e1fd461f89f306522c043b38143213a)) (q (ReplayFast.packedGroup 6 0x2b2c558921f070e01341408b3d08f236cc57c8b510f220c148668d09047e041c82e871e85032d4c796830516a64484140454d9bb610863f58b4e85032d4c7968b4b0fce09ec5aa8281001a1f6a140cb1f165e2b2c57c8ae306f60c5c1238ab1243e0a046d9804d1b5a295459e8107077e402433485c108da1fac5a7879b0dc6424448c854d084128c63f38304945f0844450824e945b2e84230809e94570e045dd4079836e01e43a54195832a4802513ca051ed1288e14d82991091283633486131f090fd66d8881b03920a141fa4a0187c2196a34dcbe10d36149a4f6c90d0421279629e8eb483af16ec1ba83730b7a075c6ea49d5933e387c8ac49b3820a01da4d8c09b18ce3a62276c4ed0a4d26be50089ab8bc2252a4cac6691052499a3b9c19f132a1dca32dc9e5257d05e68c485dd02f23c72260c699098116ce393865b176a16ca403c0fd142a201c91249a580fe34fa4ccc09b0b35264e48e822a930f03f4878497d8b763c04101496f9bf6272c02c82931e59256e07e85c909850ff61fe92808e1f1cc4387495381fe48ac040494d8fce2c32269cb490b862d7a001c00304cf1e44988880c8007377c9a4861d1862070c10888a10402249411587911e7247a400189cd139e387c6688e1b1b221f2c3da835b03fa099c12740038fee1fd40cb82bb09ea17ec0b0800309a51876371879122160b8c173861d1d0d25263c889bd1c360b8c3da493b85b20b6c1a64923814a482c67a4217842e0ef44a64905844e3142480c19707e123ee5b58ae906fe2bfa47bca510fe923c69a88c6891b71d7c3ae815c8c3b49a44ce460b8c16181c2d3861d033123467c38ad524ea2c0a0b7c96902dd22d618782108a5f2b842b88ae284ef091c12f8a850a5e09dc5018b3d163a2b8455786210d020c5c071804d1b5a1624084863b126522c698a877084ef19ec8068b1f112e2ac213ac247009a0e0449b88a91c3e09d413b8f59057e208a0dcc1b9124108ee11d815c913b11145f586f7058e087a44cc20902b9225e23c824702220e046cc90a312921f048b8488395a62b2473c8aca87570c0488b840e80bb01741d5473b80ba1cea42ec05d1b6d1b0602e8fa68077017401d86c090af00ec02e8d8082af00ec02e8156821700ec02e810a90a701748b4484d807601745c7446780760174233484b8076017444b484980ba00ec818483d80ba00ec538443d80ba00ec21e48338076017447b483180ba00ec767482b8076017449140a780760174053448d80ba1232413c05d007626c2412c03b00ba27521fdc03b00ba0fea411c03b00ba3afa028c03b00ba014233cc05d007619e23f0c03b00ba2122131c05d0076098a3d1c03b00ba43da198c05d00760cc210fc05d043d0b8602e82e08a4b017429247a180ba2f72396c05d12091ad601d92288d67017401d8cc68d5b00ec02e8dea8d2f0174478433580ba0cd2185c03b06151a5602e803b10b9156602e803b0ab11a3e02e803b1c0d1a2e01d805d1f8518ee01d805d1cd9050e02e803b028518a602e909c8bd3017484145ad807635da2d4c05d00763a2a2d3c03b1e6d164602e803b1f1d090601d805d04810af601d82bc855b0174156453180ba4252283c05d14d912f602e8eb6895f00ec86b44a78076415224dc05d20ad11d601d90ce889700ec02e8c64828b00ec02e8144884300ec02e893a883b017401d8fd487e301748b94361807601748ad433d807611d2191c03b173d0c8601d805d1f550c5601d8826861f00ec415423b80762092115c03b00ba2e12108c03b00ba215a104c05d0076214a100c03b00ba20ca0f8c03b00ba2132049c03b00ba024a0f3c05d1061067e02e8f4880db0174036419980ba212a0b0c05d1759057602e8d8e82b300ec411415580ba00ec3d14153807601746b2411d80ba2e2a073ce791601031e1ba8fff06e102ce75285d712c902be75290c681134ddc58b404195ea2c246ee8e6e807f010404481ef0ba600fc34481590b7100fe0208089093600fc02280b30786055405786150d6a20f43f587c702c102be0448041016607bc2e980af0ac2031c36840af8112126c02080b307860e540f79063007e01147c1935f0f9626f470d8bc9018e04842a1874901ce203c8178c310076285c5698b5116c64d2c05740e78422202c4cc8b62818f19a43a440b38082022424d85d30b4602cc01f80450276039c8e5811d0f9626d45ce8153107a4cbc0638c11114d055624d81ef0ba6418c02284bd03cd054e2e986b30d7a079a08ec04120c6022424d80e7239649ec33481210cca0c52073c089008207bc2e9856101ce4ea436840e7807e02cc02090630112126c0f7856101ce01fc3e385d30b46011409d86150a2a324c1d88a9520fe20f43969103018d039e5b89067163102260209063016600fc022848f0332047407383b123960f0c27780890dda00ec13d87cb192626dc5aa8a1f16762d7c58c91a30ad60c7c74888ff1c2a054c37380bd1f5d02261d8827b0f9626dc64787f901122d5459d8b67063e18ea0a9c7cb136e26d46478b9d0ff20da41238ad681cf0d340aa807f0082174c02281530476117407384830866141c25f8201069d054e0208199023a168c059803f008a04ec1178209033e0d3c0a9846d090a031c34c83f103a20eba0a9c6690ba616f40a9815c82c707940928162833f) (ReplayFast.packedGroup 6 0x13442668299047502160e58031815218b401880850ba23a02042c0a90116021234dc941187e37dc2c4843f0fc102165a48915002d00c639c803101522cec5b3808b0db6005c2b5869b0b9a2d246758085205e39ca316c62d16e11ce65b880a91d0218b238bc7d104124e9a382c1e303e2223a306c55500da24b2054c0a916f2448480e40a98fd200c43828ee30f0617743ee80a90fda166430680128e0b00c45b3902f091e1c1462b9121186a33ac21a8bfd0fd24aaa382c48f00621a7c93885c71d961cbc3ee46f599ca40f22c9cea50b4100c62c992710062019459d4031a05e00c459585f115ae164c67586f5010a2d247b589451792205c38f83df047e091c1b88b048deb022c32e869b8b2649c232ecd9d22dd164e5b88593224218b65af808b19c232d22c9c0650b25179e34088168b272dc45af8c87196a46d467040318e4600c45af88591a71156e4bf899d1a2a3d6419983151f5112ce1038258880f101c25945259e5a0232203c52512be1fc43348f851c6e272c3f691b30fba3c9c7bb8e690ab6026c2c98595146a4c9c2038613253a028c245455b869e0d4403787050b3d152e4cf89cd1d0e3ba47358ef705822402292cf85010e257c99e92670ea21fb43b88f9120da1d140944511888a312c84f4505916608aa27ac751131a273471044d981ba039411d4493939a39aa21dc7eb1685102e3f68f84872f1fac5ac436f80a21f3a182c791195d09560df883284a7121c78b41cd81f6301a0e2ccef16b506e6437821082cf07140e6816681e30154078801904aa0b4c040845b098e14442cc4123824626e2078c0550372020405b845105a6094c99880f085a70a3c16982908373116c2ad84c681e71e4462340cd802e1f245a940998fc62d5200bc0f3169a035c5a5830500ca2cbc0dc8b1f088a44845428b3d103e2f9c55880cd15961b6c00b809912250c1657183050ee2033450e43058fd61f9c06b8b4b01e61d5c1828ae307860194890834f03722a140698a90860b2d3c14bc0f3169a1f9c5aa80cd1596275c4b88bed1d5a364457c823f21990a0631786311131040e3cb822a81af035c081865d15f1040e06b893502064c2434f81d787ea3052081ca31019b035c5a88103165e033412f80f3169a281c6278c150fce1f8c3948771169e4d147ed8b1f20b61d3c6c6897119ba2cf44c4899d0b9a1d045eb8b4b09ea0a6c14c85530c5a1cb43db4185809e102a0bbc69b1ecd040e0bb8b3d16a232dc08141778b0a035a081c0f3169a2d2c526881906dd03360668b2f020605dc5268b4a82ef0334597810316a2320c37a4103819a2cbc5a881d716aa20642c286f5169503365a8817716aa040c5a580cd156203cc5a687611ef21c5c58f4177903603345588717163e2d440818b4b01e62d34674873f1679040e0668d7281af2d440798b81169903360c28ae303ae2d5406b8b4b103205dc4b987db019a1ce206bc1d716aa2d440798b4d01ae2cf478f8b1f02063e8206bc0d70d3e168c7c240d783ae2d545a880f3169a035c59e873f163e206c4b940d781ae25a45a88f1f1385035e0eb8b5516a203cc5a6818515c6355406b8b3d1e3e0a0458f40d79c3e250c49b8d550db6281c2b48df71bde423c7cf8c01087e034c06b80e1021e0d443d0820f1c15075e0798396830b038c0798b4d03ae2c7c84c8939177e06145aa8b510503416c7d041d78e52075c60a8b5483af06146c28f1f1679061649b89cd01e62d3474f8b5081e70a0440d881f16aa2d445a581d7165e09ec0798185185e2b8c14b846f1e3e2ac459e8f851b0a203461f89670a950a5e07987eb03ae0a045a8881f16962c7c40d8a33165d061614081d7034a2c7c0798b2f103e2d2c5a8881b146d03ce14080f3052e0614149ce2d0e4a046c02c8292830b0a0440f8b4b201219dc33a81d7165e0a5c7168b1f16a2154c3b8881b04f62d545038acb00b643144128209045627344e789c713a2247449b8e1b11c625b435883050a3e076c0ae83bb03be06145588ef11dbe2be2182ce1b0aa61d9c21d84410a0a37b426c42978502207c48c40f38ee20a0440d881f03ae09ec5978b4b16aa2b8c7318297139a271c4a0893701e62cf47c28a851b0a42cc63c82ef17f6464c7d6852481e7075c5978281103e2d2c5a8881b16aa0c1479d85d1223a179c140881b16aa1dc440f81d704f62b8c73189cd11920c641db8b2f16a203cc3c88709101a083c08d92f70925179e392830483af28e439285e70fd61dc40eb8a1d15c5179e140881f1696206c4e58b55126a2c7c5a789d50bcd075e140881f1696206c51c89350faa130c07f872516a21dc48338af907fa075c3f7807f0eee1184097870d1ece08bc2858cb500f219a41b883f3258d28e6140881f16961f742e38934912f058415e465d96a2419c32e45e7969e2d2c5a893450ea2372a140cb511e5a2b2c3e38a070bce2c7c1408fbf156201946418b4b167a3e1423c8f0d0b2224422f3cff103490a065978b1f16a63cb42f382810fb21f6c5a88897224201cc57c8a3920ce1dc251ccb4b16a21f9c51bc7eb146744545aa489796a21e446d18b2f15622b2c5038a85167a11e444b8af918ce01dc74c810726e616bc1a78d4d12820f0c8e58b55187e323c3b884ef23ca422486281610b01179e67487db0bce24667c2900885032b8c58f8b531e5a))) (q (q (ReplayFast.packedGroup 6 0x37e47714271817a0d9a065c0211e65025e0dd80cb012e15f43f8808b002e4c0c73d856b0c42038c1398c1314a224dc4e68e630f51032e04b87f10afa012c01384a50116005c73c90fa812f012c2f8827126ae005c31088b10fd64dbc340867f012e27348cd87f5264a4be416483bf266e0f9c10480cb142e236c5b440cb97de39ac5094097809606ec13b85cd0fe215f49ab801704e2129445887eb268a4dbc33485bb1bce11b43108e1f006609d440f80cb1f3615149b681310a861b3c3328d5d25ba025a065c2750c4215ac49b81890a760c5c3a880cb206d09d6310856b126e062455c8b2704ea2b4a056c6210ad6253c4e680ad0fe909de138935706f60d1c13b437b8be2012a1a3c27126ae0d1a13bc1bb00962b2440f8be715c22bdc1bd857d04ee403a1a3c017037619ec04280271ff509c69ab8017068e09c45708e7915d509c60258271068e1c949ab801711961dc41cd8d7b25e22fd21cdc0170c4215ac0dd80e311060e1c68481070b1224cc49e8cd710fa450c0a6804d16390d1e890804a84e335c402541bba7da012a0d2ce1f09e90626017802b0b19051e3f5933682372bcc562930f164901ce33688eb10220bbc64c8605037620ca025c04b0236101c039936f101a438c0a3857d0116273449b879124d9051e88787a880e701cc08d8407009615f4315808b002e062449092a9196a0f7c5938a17004e35ec5698b4524c20dc4335918f0c9a01342c8823f028e083c4524189a1a6046c02587f121f615f40458a85002e101c039862b2552373c1ef8373020e42cc34d817e823701cc02587f10afa18ac08d83290116005c336800d0dd23c7c3b881891dc6326440886af07c60f9465a86ab20a6082450b8d7b16c6077c0ae876d14e906261498f2c801b022c3f88921001a016c3ee87db0e5e10146d1864d046e1c04381918d1366319c3f5825324161a641b885b91ef601e208dc11b139a24dc025857d0116005c680926c8237046c025862b0fe215f43fc87f5059206240d288f70fd64a920c4c57d0116005c0c4804a8237012c3f8857d0c563c7c08d87f50ff20b240458017031319b4800804b0afa022c00b866d0c5632d450b8d7b24da30fc49b89670a6232641778fcb0411046e2be89d112da046c01385d501163cec7718d4b1c4d046e4e8896d139a24dc2be808b002e49b46b1866d200a389c56e4073809615f4039804b0cda1f5c9b740bf817e061c0ba40ad859218140c4860309ee204440682ef015a06ec39a852b0ee21fac50940d781c6055a039c08b01ad012e9b5804b08de01cc5ad404b8afa046c0258b5a8237022c00b404b87360d1c02589cd1642495c08d8725159a09c450443478fe2315c1cd856b02361c94504808d0ee245843f5904c8237046c504404b8c421fd43b08b5700e618843fa876116ae012c2ea8a0880972c843ee8a090afa022c00b856b1336413c505880d0cfe0d1c49c89cf224e47e42c387f50ff2203c3b4819304ae012c34b831b0dce21821a3c57d0116005c4cd856b08720d1c2c444398e4a2b348278bc91f92386c77f857d0116005c4cd856b101a19fc407804b0b0e0d1e49b834680971c945668a0b0872110426c8ae504e227343fc819304ae012a039c57d209e0e6c0d2872300e611de203880c80e7168c2be808b002e046c79d80731ab10e6e2be808b16962c84039c56b0c423aec5ab8ab3141617dc8278e79167e0d1c49b80730b122f341498acd04ea09c457d800d0fb90d1e8278621141627348d6919b1cd62fbc67b880f0ed22d64141c7a904af0eec20e40739e5a2b346228b2119d22acc310856b126e09d42c48afb179a1f6c03987d881c33f2477f882281972c9413a8ad0810b39e400b40398fce00c2000c0310fce00c47c980310fca00040328a84800300c40428771007203843f28017068e000469d80cb15ce2ad45a08afd06fa14e408888d881971f9400b87e3268a0d1c2f880cb0cf63fec6ec8aff1ffa2bca065cae116862d1457b8ac901962802000c031010a1dc401c80e10fca1f8c1a3869f00ca095c2f88001163a2b845a18b4527962abc5968ac9009a038c1c386e3153a2684708847710ea25fc462882f029a1e7c83d81b30e09000600b93450cf615949318ca5063200044fd8b2515562b1454e89a11d56205c23e894112fe0f8c8478fc902150006267800105062ada000c7c706320e1c000839a899f0a0c568439b8cf6205c071867b07be0f8c1f28373020e450c2fe88cd128201341d983b507320e6c568884909d5095e01880850fca005c3f1825681c31f9400b87e300ca448454280e104af44a459140e19d0220642f88ff70d8e07b45da8f6c807300e403287e522422a146b88e8107a61bb43f18f5f0dda2c7484d8d25165900e640c8a4d0fca1dc440c803915be0c640708975150903863f18b350dba206447f897f0fb6173491840398fca005c3f183470ad600e45528ab71572095c18c924280731f9400b86ed0fc64d140708b2715ba2c9401c83190dba27ec2b58861131e072a070c7e5002e15ac37687e3268a11147ed80e101c63152070c56b0dda27bc5748f8b08d63b4c5e08dd712e20c9c07080a883971d043a184cf09a2133414d829d053217447088933039605843118908839705140e545d1864e0e7c18a81cb902e1a0411540a9931238443a08743064a) (ReplayFast.packedGroup 6 0x26dc4da8cdd191e017219ac1f3161a00dc12a801716a6281c55887c9136e26d466e8c8f19ae2d443b090c505c20bd43fb91e3213e2c7c6788b3d0696464c10442e5886a34620f9c03704aa07cc1728c2f16990b9612a83950652005c5a98a0716a21b6c3e489b719ba478464787611d1e33043fb8635058a1a5a0f9c01716a62b2c1c6838315620d9c57c403784aa005c5a98b4b006e2b2c1c6838315622be419a83f7165e1f240f991611f0a045c59e41f3866a2d3412a8037002e2d4c565838d07062be41fb8b2f0fe209ec5a587c9136e337461f833705ca35ac377843f191e1dac3b689b51562281c58690bb02ba1ad40f98dc7086e2a1219bc3b1066d0fde00b8b53169a2ac45a58a0722ce03f485a90c113ba2c348e5820709de27647c287c9136e26fc6688c8f12da3abc1368b8705de0d8219ac01716a600dc565838d15622d2c12a83350762472c19b8b2f019a03f423089b7191e370a19bc62b1b150cd612a801716a600dc565838315f20e345588b4b0fe20d3c1a690b501a608bc59784371bc20fdc066403784aa1fc401b8b2f04f60cd45a68235019a26dc61f8c8f0ff21fd41d8874d247a204c3864335802e00dc5a987c9136e323c3f8827b0fea1d843b5876d1696005c01b8b2f16a61f244db8c8f137e25b44de8bc9187e33743f8827b04aa281c3fc83b105ca1bbc2228dc517b206ec38b938b10610b962c3858f01a639442c14037866e2c7c12a825f002e2d2c5a98a0716a21f244db89bd191e386c19a8b0d013e42ec84484ef033e230c1728b4d145a00da172c5530ec23e346e482e506110cde19b8b50899f2e1c1d3c6db17b220c219bc01716a6095404f84ef212e2d345a5848f0afa281c19a8b0d0f921d8474789b70c62337464790890fee06641d8887b069a083c35f433584aa005c5a98c2f18a22d3410783a684ab005c5a98ae307120dfc1c58acb156214ec19b801716962be45718b5304aa123c2ef8b5101e21c9c5a684cf0ec21f244f49237136e087419a40f18bbe0734078812383ca048a12acb4b002e2d4c58f8af90f9226dc0038b0d22c22cf47c28cbf19323bac1778254866f14ec00b8b5307162ac41bf8af907122b2c2c08b3d16a20cdc58f84790f9226f45e48cb10f2232d440788ad0e3e1a14373856585d628ba19bc01716a60dfc57c838915960e2c558853b0aca2d446478cdd0bb61d642678b4d0ec21be419b87f68b1b19a480445818bb649f229dc01716a60e2c558837f15f214ec8b08577961a001c2b2c9b7019914ee597853b002e2d4c681801716a60e24565837f15f20e2c5588b3d16a2281c61f8c8f000e47948438bef0aca2c340b083ed0f9226f470d8bc90aee1fdc3b08b4d196a1e442c08759219644da2c5c2eb0e3d15de1d887f3237e200a2b2c5b11bdd14ee59787f104f6005c5a98b3d19f2005c5a989cd0ff20ce46888dee8a7333c401f452b83261a5a267c6db169a11be3938ea283eb07d451743d98dce0c3a176c0170f962d4a14bc7cd136a2fec63088988347012c018417980fa170c0d14177937e25b40dd90a5106505be66881bb02dd04a69ca816081cf1b6c68982ed145d00f601e84cf01ce2c140008b010252171c2ee852a8253039c6278b0481cf4acc01ec4cf052e05e44e5803d15ee05dc56c80e715f604a465b8f0681cf133c01e8af70cba039a0bbcb01099e00f457b8e79196e005c57d85d91b3a39945e3893b1ce900f626783d907ba14e45808179139605dc032803d20be11ba1ecc3d9160a133c4e58aff13aa4484926453987b22c1458084cf02f20a5c4e581770c2a22c43f58aff2322485a1ecc4cf02f20a5c02b85390fe200041ec45398fe200040bc8b01099e14e40bb84ea8a731fc40008b01099e191c237452b95f62bdc57987e315fe4a444f04297899e0a5c57d80010bb21fc479d90e8852f0a5c29c8b0081cf039c57c44eb825232d214bc4cf0b8e321c3928c4f21d105e626785e10a56313c0bc872521d105e60bc8ad9143a1dc43f584cf02f22b642f08c4f21d2272c579895715f62c045828aff238a192c14b4179899e26ac275813902f243a2275c4cf13562bf407e84eb0bc22c0436d910d0b3a185440384351ade2c1229cccb715ed14ae4bb84ce89d73efc267caf5009600040458b0108df2be46808afa864725a44e68eaf0d521fd43fc832309fa18a221cc487240d10168768b38873708d487880d30b161efc542871b040a08fc96c437b871a41e21b3c1ef0786047e1f6811e868f26dc064814315c50a0e5588b0d070a14e41f0831f233e213213bc3171b1109d604988c284e72ed407d859c837726fc4b68fcc803718bc00d40e18aea0472056ce1f09ea4dba04bc6e30cd21a0433f84f50b72387c443846d0e4215dc2bc811c810b0c3c48f404b8376012c2be92f1103e44840428f2d0116220c00b8a850c42025c4e689cf126e250c70f8e1b031202b433d91431956473c5e740ad968a2c74557879101c1025e2be80970096207c042808b002e18847969121233646b41d882c9069a08dc09e81ed010213bc0568b45140639ac3c88cf716860a0c40740ad876215f404b808b002e19ec0568937105902162be82730116012c8908b41010a2d8a139c04b012e06ec890857d26ae005c542862104ea273449b827284eb466c8d683b10ec248fc59342738fe2)) (q (ReplayFast.packedGroup 6 0x126e3df86f31a3107a62428018814f40cc2d7405d863a0c3a01dc71b0e3e1b9423f401783d22d543f38016806f111436d87c90aa635244f489b7137a086c10e8215122e00ec25180a70936488200bc1e916aa00dc5718b0d0632005c5a9805d1696152c3f18b4f0f361b8c7f08c271bb63aa45c38c990a9b27b4212454b806e2c340f48b550fc62d3c00b8b5300ba2d2c3e489bd179226dc42a86e3011a42843cd8d91186e41247548b8704be05145c88a2f03fa11cc42341e9806e2b8c2bb805d169607a464c89bd17920e542a686770a961fac5a790491b22154617588328a9701745a5854d0cee07a464c803715c626dc6478f5d140e089411587eb169e006c231816082ef0bbc0bb4303877a1da418145218f261ab2182c551177108e6084863a844b0f9c6824069859223b44948991078201a40c9818f044a1dba01bc23915f200dc5a787eb161a419c5a842258b1e1114112423996a208e45aa801716a601745a58a07109606cc5864239806e3e820adc62f0eba391a066c75f0772213a01bc03716a20334836894c806f01745a5801716a62d44066873316aa00dc3a881e91c8e26dc4de862b19ba323c42a8e1b17923bdc1d889a7257e38fc79c8edb0a422b2c11c8c2d0a950336182823f02b60332182caf900ba0dc41ef880f060a20422a5cb4d169e294478c453b8a921e4c3d94481864e0c3a223c447237110864de8bc9084111462e18e7488431e446588479115a104e38f86e7145d100e23c83ef841247442ac43d5913608821cdc5db12950dbe3378998868f15d447f43358ece47ba176c8a7233e042408e42d7862e44ea153c2eb0d29071e5e480998f3e1b8c5ec8ead2092376c0e1883280bb2d441768b550fce02641768b55103a071c02e8ae3002e2d4c1c4838b15962ac41ea839a8133026419a8af901322d3c16b801716a60dc411f82a6866b0fbc586409981320bb6176805d140e07a41a38a2085db2d3c3a8801700062d4a0e3c1c716aa07a40e38b5500ba281c1a38b0d137a386c2a187910f661d4421041e9806e0bb20e3c05d15c607a457c801716a60dfc16b869f08060cd41b783c9038d0dbe00b8b53103a150c1b7841303da1b2404088090efa1e045a78fdd10722d3219ac54303d2005c5a9805d15c62be41bf8334880707a457c881d05ae07bc20883c9161a1f8c1f7d06d169d07a602e8a3107de2ac416b81cf27c207a20e7c81d140a26b420781ed039d07a600b8b5300ba2b8c1c5881d0a860b5c2ae801903d21f8c20a87d31fba0c0460f43ef903a0b5c00b8b5300ba2b8c0f79123082226b41e4855d0ac22c3458f8a1d062200643f18b4f1b0627f459e43d5903a194432b8a110caa0f5432f439b83de163436a436f8caa144c404433787de333a19ac301002e2d4c40a8b508193032462e42d7915e2d4202ec05d16a10b3e3b58160813b47bc34a405d813a005c5a980370d3e281c3e5800518621e444db8cd1169a203464781c3059e2be40d98b0d07c60b5c1708b2f00ba425c5168b1f0a962d3a16bc037002e2d4c3e589bd17921a0c12a42cf802e2d4c04e803718621e4440681c30f9626f45e48005169a1a7c50391f520ce2c346178acb06de091c498869483c745dc0f1409d96aa36c45aa82c3041e2d343f18b4f002e02745a942c3903a0f4c6d88237046a0b0c0f6813c838f071c60642c38102284420142838a5a1a5212acc310f220f7c1f2880d06e21a5411f8930838f2c345ce801716a60a0c18f913a83671fac16741958f9a26fc66c8d5b241d05462408cbc821f482c20683db038e0284259837680bb3ddc5658037002e2d4c02e90b5069e0d3455880d3041e043c94f83fd01362d340a88195163e11442cc86151cba2d420cac01719b62d4a0a8c01716a600dc2eb87cf163e26fc0268c0519b208fc4e0410f841e2ac434f8037002e2d4c50384ef032a175c0878b1f009a380c4de89bf115633647b8814d1ab6054416081b303c6079c44741958c9e083c558801716a6336c6698b1e80bb2b2c1d883cf23960f0c75284ef161a0174558819501a6043c2cc845b163e13bc34f857d006e005c5a98a071c0601344db89bf191e33640a88b512112324c0c883f0821f1a7c2be8037002e2d4c2e185d7167a2c7c701804d137e33640a8814d021e324c0c886371762078a0cacab109de3a9434f857d006e005c5a98a0706a2083c2cd85d7163e380c02689b7137a26fc64788ab19b23dc43fb8c93058606541f8405d879e3a948e581ef01fa176c72685a108b6016a01bc01716a6095401b805d165e0cd4565838d07062ac457c81ef01fa176c4a590c11c9a0d3c16b91dd00b6472c7528edd0ac23dba19ac255006e0174597869f002e2d4c50387c9136e323c04f84ef066a1fd43fb83b112020b141a682351c822d3219acb5104aa017459787610ea22d345168b4e83e7327c4cc405d96a207cc02e8af920ce2c3202ec57d006e095400b8b5300ba2d3419a838d159608d41a683b116a21f243c889b7137a30fc6478bc91dee0e6c5a7843517410cd601b8ab1066e0cd41fbc20500b6241a19ac57d150a2cf40f98b0d140e0cd219bc03703e62c342be8a0719e22cf45428335819a26dc4da8c8f19ae0d2c8c98b5105c3431410482e080bb07cc5868255002e2d4c19a838d16a20ca400b8b53140e1d8474787c90c66) (ReplayFast.packedGroup 6 0xe43b8800712ce1a7c099848f09b506764b0803c805300a40a687e30962005a014c19d0062053400b861b0cda04cc01c87710052154c65b90af15c100a609980390ee22bac5a28007005106760a685c7033a313c34f8133091e00e43b88801097210d427684c10a3a081c79d808c840f005c0a680310c3619b409980390ee239ec99a84b518ea001c65a89cd12ce285c5b18d5506f240ac36d86fb043a10720cec039029a00f400b89610ee10536080814d033a2cc40e8c5c700721dc462787db18ae3cec39b419d8202067400087f1103e00e4810414d802e04cc103814d041607445708ae90a5e19ec3718c9c8417005c103814d026600e49e48b3f16b215c423c8a9d16b5081e40f8b3f1cf22d6a0a6c101029a07440328ade83a3005c08081d100721dc4000800712822f4409941d1949a2cb20a6c017026600e43b88ae5167e1f8c2b88031080e001c7d14101802e04cc01c8771009615ac018800102022d6c572814d167e11e4932904a829b04cc0258001006204045ad803927922b9440d80170ad61dc46748ab3179a40945ab8f2d0fc62b3486d8b59009a0e1c37193d9134221cc4bf814d07224e02080c017009600c440d800100721dc433681010a4a4f9a080c66d0266185c2b580390ee23b2461f89671c4e35ec0808aea826704cc0e88b1b009600c40008b270fca005c6e68cb483a304cc0e88723182a38b40458031002e012c1098b2c83a304cc0e8820b00721dc409c87f1040d082e49081d18e52305409c41a78072069c3b841398062012c9af4133826604e42ee81d12312082c032906300ae083412d837106e6096409793871052265413087e90459096e8c4906300ae17743ed920b080248642428537069e2fdc5308a5d26a509663c88373025e4e1c6728828845b1a64052853709662984940420d80721dc401e83e1186200e43b8803d07c20c7c10585dd189e01944e59063266a46245698b63048e28ac46b8bc91a2649ec2368994841746242ee85851a7239ec10580390e6e1dc2105c03921161dc2103c001011907462ee8c4f1a7243ea09cc133163a04e45908b27190e06b63c8880d02e319a433691b3002d04e6099819d163904ce099813900ca2c8209cc5dd1a721f6c627881f18ad04ce0d681d1026632dc01341338b461a7c0b880170bba34e401c877123121f6c0468139018e081c1059281069a01fc20083730266278c3d693450a1625920b8c5dd1a7200e43b891890fb602343ee81ff002604e42348a6502e2031a0e8ccb7164d06b601e803918f21dc20d3ce6f0079068e3f2803083431fa400b416592860c8a09fc60b0c32181a09ec74314461d0209cc9dd136201da098c7e5002d00e601c85af0fce1632095c67b012d03465ea813c819f180422440ad8a0a0a7a014c941005100e63f380390062012c9af80390fd61e0c018934501a2068401e80cf22de059400b812b0d3a3f6c0028e29015a2d82095c0390fd64aac0188fdb16d2155c5b140cf8072033c04b40d18072160c2c291210fd6457c2d840cf8fd64d1412c40978fda005a01cc097007204d479181a2807315dc06780970116005c3f581a1007a2cd45638b37257e25fc6478039166e2eac59840cf812e022c00b87eb034200f4000804b166a3c4c5638b37251602b471440978b8e025c0118459224a291406784a502561f9c068412b80fe0dac4d740d18fd6471433140cf8b8e025c22c859d0fd606849a280cf19ca3ad2067c09708b2171c522859d24061fb43f3912500461fac0508eed019e2f7c4d481d101a1033e05087ed148a1f9c2ce87eb034204fc06780d18cc626941b582af0e1a0d241d740cfa3b23a9204bc1a1019e272c04b8ec50272034409880a303aa122441440d18b8e12b204bc0cf1396171c0d080970972149c2768130812f033c04b822d041a1fb44e585c7034237ec12d80a5014212242dc84a50d31025e09587ed002e1f9c01881a11396171c3f5803d010239d423084b9268a009c0688317188620345ac8a0b012d04ae06781a11396171c522852709da04c46fd80fb00b6166c0d3816881a3439467140cf819e171c3f580d126e604ac2a5859d0b3613c403d8649035a194c26080a5055e0ebc1ef87eb25f113c606893730fda171c3f38dab033b207c64140d18b8e2f7c2de853d13961222067c5c7033a033c068854b1c0906760ce87ed09e2007c0e88bde8b1b1fac245c48b00610dae28c836a8a171464285874a84b3310c62b41b38b8e388a0d0c7ed007216342d783ed219a34240d985cd13961fac12c820b0baa122c2e3812f0972118488b83af003e06760ce81a117c117568b0848b880e4dba12cc58d0b9a272c2d78d09219a1fac9a285d503661fc412c80a5014217642f091612662122c22c91250866142c52445d9802e17642e384c10971176620389e31f9d175600b8f3b0b8e278c2e8c407201d17362d787f10b63352c3a445af80ca16322d0d34513c516363f587e7006216340258b3501164484656458d8116005c3f380310096161e5968b35006a2cda2c1c7e70062012c09a4577809600e2268c771162d133626884cd04750dd61ba8bc300ed0d1e283831d068d093e6c881fd849e07f40078d948ab33abc80c815c84e347fc7a040c1818209c2190c12713b2170411f93da801730e418f80c500160c822a5c5c510e1))))) (q (q (q (q (ReplayFast.packedGroup 6 0x137c00b45838d26005a2bbc689002d159e32180168aaf190400b45478c7e005a274c63d002d138e348801689bb137400b42e989d2005a140c4e3002d08c63a8878d0aa61ecc4ce88550c3a203433b8c99133e3ac466191e904620aec1408544801f003c174453d8fe246a216bc37f05ad10f66e9843c8a6f392c2684535a38e1aca297cecd0345095e1dc82568a4f01f462445259cc2159a282cd3502e113fe2e488ce89e325e407344ed8ffa13420c5c5d70315136601584d88217018c08540478e4e011a26dc02f0f45087e016821e899b1f2426844c98f9205c20e6c5df0399130e3938ff48983175c71d44b9a2f206ca25ac6591a3912b63bc90dc895334b40d944a5a80a04e2251c92b09a1127e91d816489174cfc01e447794f2039a234d2db09a1112661181b2859b0b340e8442f88a634c20dcc613002d04a62a981e111162234422804f0a8e128c19e84ff0f2a04a20a4c7c908f226d466b814922921e943d381b8880f2b846f88ae4880b170429a84a909110fd66ed81ac87bb068c0e48ec302c90006000915687970004202439d800223ea1c8c00111a10de6000925886930004387408980020222177c0010e75036600080d8855f000481640258002009214fc0011d190a4e0008df4850f000498f427b80022a32130c0012209096e000908c84b30004217423b80024ada116c0012589089e000933284270004953420d80024a12103c001223d07fe0008ec683af00047e841d180022b520e4c00116b906ce0008a1a835b00045b541a780022c0a0d1c00116dd0676000882082e300045b9416580022ca20a6c0010be504e60008b46826700042fa40e780022ce2045c00115d901e60008aba80cb0004398404b80021caa01ec00116c900e611392ee806319b40d040298fd61342013c3171fc1004e0008e1f19a21f2c6fa400d863a1332000c02900020194099848f00721dc4006825f01161cbc09c8031004e19a420381711052004c2e38b5b209e3dec26180ff20ce203c01e83df07fa0dc43f7807f08c21ddc3898078804f00a40008133091e003412f808b0e5e00e401385c7098603fc406878b268a204493d83df07fa0dc403f8461036e142c7b34027a01e00a400080650b4604cc247800d04be022c39781390062101c23c804b009a009c01c80e7196e285c2c88911093e10d40a692a926de49ec1ef83dd06e61c3411789b0829b04cc025800d009a11e4014800100ca168c247825f01161cbc09c8031080e039c65b8a170b22244424f84350652183c2cf861520be05941e54139800200a440d812d87a60d4c70440e78002019482785a308ed022e0008065182a321c0188407200e04cc04584790002019460a8031190e101c006804b009a00e43b88cb7142e16444e389110a8e039c9b78b8705de08243f48531002e0ee460d40e78266022c23c800100ca30540188c87080e250c6d783cb0fd24d12045c00100ca30540188c870ba1012e013800100ca35ec559804b196e45343ee404b9af600040328027035a2aca013c00d04be00040148133091e25dc4d5872e801b00a400080650266123c0068027229a1f6c62787dd0116012c07e87df0366016c14391cb1b81012e00080291546012c99a4027801a35ec014800100ca009c00b81ff008332dc5594027801a39e46bd400d801a2b4c0138cb4801b003409d8029000201940258027025a01040738c57027200a40008017029a20440afc3df23d9053601c819d0ee104e6014800100963b2a096c0290002012c2b88ecb002d039e02090fa801b009c88d80290002003409d80410116320c0328031004e0ca409980390ee20a4c62b81a706ae3b2c00b861b196a285c5b186db064634a44438e1f064a0c9c09689671f960bbc1fd80e6825b00e43b88c8f11fa0e72045c00100522b2487d804b8e4a25ba020c0390ee21f8c02089df0079009e0008065004e1f9440d8c831f09009e334800100ca00e401884070b8e321c0098d4b1e761a8a006c13b0002019401c87710b4600341ef83e1007a0dc411f80410062101c0008065026632d45ad8e13004d0106014800100ca075a013c029000232dc90d936f145a2b4a006c5a30002019465f8b5b1cf232d400b8407034500060968029026601043f283d326122a14013923f008200043f2812d26123e1400693e6804f04b402093090392009a020c139001b04b40138001005200e40a680310096057c0e882930116003402041d1825a009c0a68031009607260008f2e82bf0004018804b166204b40998ce9080e2cb4045801704f618e20a6c0291036313c1e98f231fee057c1a7412d800200a4096804b0062206c0e4814d1e4631fa0a6c001025a012c01887e5029a366c9f3414d805204b402580310fca005c2b5813307a648fa096c001005200e409680310fca30541fa8040825b0004099848f14522cdc5568b3113fe00a401c87710116005c26d84c912d2259c3b087690ece3ac46478b3321760664869887b24262b1a000c00100964484596808b0426005a080c8371b9500a601487e90052022c080812d03a20532096c08b0266123c32e812d22dd053601487e5091504069b780290fca00c434f808b007219a42038013190d00a6080814d00520834080802915be00c4103814c841b1f8c7a5420b99ba339c6c3875b1aa2364c10a823a840f) (ReplayFast.packedGroup 6 0x472403081e503d61e4402390e9016e122a0e9ce3d0ba6150c3e489bf12da34bc2dc40b78fc64a444f440479c7a174c1c880550e4e011c69880b708da006418882cb052101860d391c91c7a00843c88061045243a40e981a71c7a0e4402a85d3137205a412880cb116e285483983df04b9032e72280ca84bb069c12e91c884a3069c71e839100aa174c0b489b9045243a40e991c904a2020483983df04bb1f8c885839c84a3116c2278e451e6508a60e981a71c7a0e4402a8727008e50340ea85d3137202dc91141d5834e472471e802109d5074e0e981a71c7a008457d91c921d2340409841d3834e38f41c891c900aa1c9ca0681150f221f2418089bd1c361eec2a181d3094a174c4dc84c5024a07a20e9c1a71c7a008457d8391039a11dc56c8df10b5a48cc1ce40ed8f2244b205ac3911c7a0154393940d022902562b58617239900860d380ed0abe00841c880550bca353c0f7809503a6049400c83110169074e04a81a7072200840768561039e179402a81ef02d2353c0e990e90e4e10bc147822926e5074e1c880550bca07bc25281a701da15846a7810702d211b425582d3010203ec8ce8476812b0e440d3802101da15840e7855f00aa17946a781ef03a6006409281d5012a09720eac39100aa17946a781a701da157c0f780210ac2073c0e98019024a05a4069825d21d22dec6988477263a0b920e9c055014209448b690e903aa3cca076ce3d00420e4402a85e51a9e07bc07681d301420c44128916d082a3ccc40e90e903ab120c21741d380aa17946a781ef03a60754004916c83a7179402a81ef02d2048436b81ab103a09748748b7b1c8903b62f2805503de05a405a831301a243a43938c6f098a0a3c2638081045210b407640d1903a284436c40b585221054393881d21d100862f2839100aa07bc0b48d4f03a645b417f8377098a12fc01087270d1a002487480b50622207491c80d086ef0e442b0855f00320c4405a80d185220a2c3938d1f21d2207406840218bca015409084c5097e06ac2cb87270042355a17fc39100aa17940f78d4f03a645b424184850b6e3ccc00c80b5062225641488229095643a440e86d685e713a44aa42b386520e2416640b980ea0acc83583f505fe0acc2d980b908be1c9c385820f16ea034c03a906b05e61f344db8ce706860c649b7840b273d0bfe03a823305661c9c22f8b7520d60bfc02092928693021c65a4041850a0e2c0208ab885ff01d4159906b07e90bce2038ae8856701d411982b305e602e481a89550e4e117c3398e430a1a28349b742f38e4e3a8c30a82b300ea175c1fa87c9136e0bcc647860b26de49ac338840b27750bce4db8c8f0fea4972159c72708be2dd2064cb6901922c4a142c13907162aba119c7271da101d63938ef880471d3432486050bfa05c401180e720d6059409881ad0ca21964038c59908c2289a011d345004604e42fe817113c604c2011c57d0c0a17f40b8863f0c9206b43a680230d1a01d403882850b72170433082b30a121c341148233020a28449038a26856717f40b886490e9a19842a0855d0d86289a142c5cb0b7901c60d686490c7e181401180750d1a262c0e881ad0c9218fc30285fd02e2008c03a874d02ca0a1415984350c8e3db404582ff020e049c03c804d05e6038c03842ff8d1a1702179c3871eda022a159c74d00ca1c1a142c16503a21a3450882850692083c11b808b21de1f9c2e0807909a2041c026838701c60c6488842858d1a15f428485b90d86496a13fc61522aa155a03ac46d090a121c8ef8165186e2614601874d279a074403285ff00f2392466440238c0a17f40b8863f0c921d34348807505e64f7c33084891a0e0194011870d050a09fc11987e706ee0acc09782ff00310bce2e58a81270d01d63a6863f0c0a17f403a86490b9616f4348817106e2172c2dc8009103a0bcc34986bb082901d634886490c7e17f40b886050e9a01d440e80650e0e4df409780190d2741641b889b305e6115c502840e80eb4f8403a4691a3be06b2344c23525b116f63938da10b7a3cfc082466f89a219ae4f180968ccb36d435a466393c604e203ac0750031191e2b581308c7f191c2fe863e8cbf0f9c104443186fa01e209bc431026d191e000864709a119761e581308cb3170c14481388caf1b8c23c906e8ca73c9c21b464d84963872325c3791bb5192632285fd02e1191e5c881a6815b0b9c05646458262190e0e48de3035916be04b84d086a7171422f88b70e2629141a98bdb00fe16ba1fac37907e919063aa875302b918fe3f381708c7b19b419146398cda04c2316c1330b7118762c184e3003118661c380788c27177c669460f8fce1342305cb4516861d445a44605835a068c3a7803c8c072d0c3a78b40803b007459b45058a0a2af22fec1ad0ea2068a2fbc47f1216243c18a8249040117d6371879d183117ce8d887c88be31f3404545e1a24638f22eec3290716128c0038abc81b70c6406d45d98f9226dc61f852322a62ddc34a44fd8f6a13f43dd45d58b96002473e801885f7276417d90228ba31a148218eea8b9b002486c4503860e20f2186c5030619171e0118436822f19c408b45b18ad6304a001c751000516be2fb8662830317dc3f7401f8bee007a0bdc5f70301005e0bd801689cb139400b45918c8a005a2c6c649002d1616323801689bf)) (q (ReplayFast.packedGroup 6 0x123c010837f13de011c245869f2216377c1ac835b010e19b42e98d0b016e25fc23b8cdd0b0a28f46cf406180420dfc0378ae52392127c030874d01f63212037c061093e00841bf8391239207bc40e80b5019601bc07dc7e321c9032e508881d01a2149c289808080df0e44010837f13de011c245874d04be176c2e787c908ee2b844db89bd088a15a466e8e1b0bd61bf49bc87b30f6a0afc27d82e30e590186010837f1cf6011e010806f06fe438c1c8804708ee032c03080b9093d0186247802100de0dfc065839d008e11dc71e80610e9a472407d8c8515c903ee0f785db01f61e043bf856301a103ee0018aee8197011c23b802100de0dfc71e874d07222e8c8e481cd093e32140ed8ae4808f0084037837f13de0e443a6825f008e2e8c3ba91c90306051c5774047901e0e44065849f0e4e011a065c06f00420dfc1f08adb019619ac57040cb804201bc1bf839d1c7a1d348e48c850f922b944de81ef0b9e386c09487b3101a150c33480d125ba1b42023c06f072215f471e80610196129405081e503d6011a065c06f00420dfc1f0866b15b502862e98055022a04940b48019019606a4a06406f8042022c1be8079034601bc0e480a103d62e8c1ce9345188641b42d740a1831a01bc0ce81c902e2068c010808b062e018477e8163082202841f084d1078e2e8c9a28c4301f5028605081c882c71d341ef8337221620444078c3909a206b4336879903e208ac1db8f91243a09945d18885116627342658183119241f41a240a1a216204401881ac80df068c010808b06fa01e4030839103de028400c831100de22bc206406f8042068c0c8818d0e9a05c41d887f713a2271c4e6806f011600841be807903de0184050801905be068c18b83c7222e2e8c289850d073a442c6ef835d07d219a436885db0b9e036423b813917f6221c84980350dd606e4177816b01ba2142050c021034602840b18777222e06420b1c18d01420b6c037802101160df403c81ef03460c5c1ce87892216377c289835d0cd2048436881650b9e036432b813881430e44010806101160df403c81a3031a08a40f7907301422e8c040839d25ba144c8368ddf09a219a404b86d1006a173c09c40a18042022c1be807903de0e4403081a3014209442e78009024a3c040b1425182721e445c8866e84530cdc0c8d06709a106363ba839d004206340d14125824a04520c6d06d0c1d04562e989b881db0154393818c816b0c4c16d93b880c31d34010839100c202d40d1808b062e0df403c80ed02ca1c9c76881910eea2ed41ce934503d608a440280a51ba204e2052c055014a12142e98115130613147be83010976150c29987b903720f2c4ce422983d60f5c05280a313b610420c8c72700aa130c34f819d03221e241fa85130a2e476a0c8cba303d600c44088e6f07be13441e3841081db02d40d1806101da00c465a40ed80c202d40d18021073a4d14076823102e103ee1f085ae81db203c1f0860e816b01843a680211c7a0dfc8e480fb03d602d424f80ed0eea439464240ed8aa61a7c577819d0f9230744db8301191e3cac20b40b581f600841bf8e3d00c21d341c881cd08ee02d43ba8b8315dd02d671e80fb03d647243a6918707ae02d418080ec81f74724010837f176a2e8c1148aee80c300841c880611c7a0dfc8e48ae501f62bbc0c881db174608a6001839c83b701ec9d1419187220084030837f15ca03ec57791c913de1d3412f847703220e745d1818321c6051a0dac0550e4e157c2f289831efa3d120a3c7c9136e26f46478e1b0fee2fbc0a387b4832311dc010806106fe0e4457280fb15de38f40f791c913de097c399878f230e04a404084ef0f9235b44db89bd0c6a323c70d8ef71d0e051e8fa82c10e5904a63c7839106260b6c74b840c81f71dfc094406180420e440d1808b03920c5c1be807903de03ec5da8ba3073a4d14330814700c2020496e855d0a1a1b442a080d92481018603f831300c2203a0a3c6691bbd03ee0e4808b072201f403d80fb060204a43c4817103461d343f584d1076e4462094c0a50146276c0e740fb8346008403e808b06fa01e40f78c3100c30f7c1f0840d222e1342010cb0118620e441ef80fb00421f8c0e78131073a01fc32a878f00c211ea010c021093e069c56c838b13e60e4412f8afb0f92154c4de89bf1c36245c4b681471c5e33140c881b50251051e0ea8afa81f7069c5828ad901f61f244db800715e2377c3f5839c81f7069c0a387c8815f39d407d80ae83b30f141e38e74828f2c1456c89b7191e421c00381c30722097c0a382e3061a0fac47988bc828f202c5828ad9136e001c57889bd1c36051c3da41d58cee19d440587bb272a0b8c0e9c2750619059e336861b02dd020e69d8fe080c320740d38e3d03de00841c885cf01a23e6c369855d003219a41888cb30bc1008603081a7239238f40108afb07222b643c881d309161c9c76884771886059c25280830b5a2bc41e48b0482cf38f41c880550ba6059c02381a9180d059e09281e52266059c2c181d883a72bec24781a713e61bb436d90e9140a0f2469d80b715ea12d427540b78f221f246138fe1196a26f42b685690ade14b433b8bc90bed01860d391c91c7a008457d839100aa01840ed81e503d607542e98791008e122c36d80b7086a309c23681d3097d02de0d38e3d03aa) (ReplayFast.packedGroup 6 0x146a1bbc57721b10a061cf8d948227158422e8280814f0c5c9ff8e910dce0c3c08980a686db2b0c1028aa886b7070c2a843598aee16e219bcb15142e2c047c0831f234e17a447f42ff89fa0bfa189c22b04120584246844685030a0428d42c18b4a0b02188c43f11690c263018b44851f26dc4de8cdd10aa09ac70d875b051d07e63c289f503f20a3a180ccdd187e23fc9df8bea85ff18343dd42e5846a019216ec56b0cfe107416dc6231fe50b4e46387ca851f377c885878f23de070c147414b81aa04240a5405d86360172165c1b3004606b43c6813c858309ac1a342a995d22b741448ae084e71bfc139429195c22ba401a8aea851f02b45eb428b96c62c545b48ab916022d1418f86dd22f909d64f1880d0cda2cfa132c50f0a4909864f48b5684bb0dcc54c812f0032394c074c1f3013616542da8cba8183030407441c596b207145ab4251814627920a9c0e70ad61ccc01181b310c2221c40b898f129e0f943a1813d0c46054a126c1a71bb213420d5c4b10261007e1e183af003e025a0c2c171012a2d7a094d13d01350496310892e814319ec7374061823a084470e886f0231011e62180968053079409240218252011c11d812900524d14011839d008e05c40d180610722061401080b908ee377c39380a1027200d4052d0670b5d0286247808b062e06cc2e980a5039207bc4c180a103560452052c6e3234218ac33b8675139a203c67e85e91c3e0f9c2a68cd4814302940504029825200840d18791172200a2023c12907220184023818502c608a63f18644822b174c02a8c730229058e40e816320163dbc2b08a04843f075440740d99c3e24dc3c88fad0b121efc65a867701b1076e2ed92390b31061609481a30f2200840c28b9109a106163f3806682d73d6406c86e5061d03667ac871b0e3209341fd40678252068c3c880670c2a01840b581ef025205c40b281a30042022c18b81b3030a0ef484387691e0a273478182bf1192250c2a180fb068a20344078b910cd20d7426886d10bb603642e78477110e04e406e84710fd60c54375839c830b185403081ef025205c404581b300420e448fa880d101e2e4433484d1043e06142a180fb0da205842ed863508ed061610f81b30276097c0ed8184843f189404b41db877e076c78141858e5a12f40b087bb1086061207dd1f5101a0af4407406782d604a40b88165034600840458317036601841c8825f043e15242a780fb09161d843fa880f139a273c1f383e91aaa232470d809304121ed4461830900ce0adc1de82bf10a60d1421a826101a6176c2c940fb901a04a40d182290a9e150c010808b02e22e44268806103de06cc02383910cd219ec09c85cf0da209440e68ea508ee03ec12e897f191e421c65091f5112e203a12ec56b0cd2153c18b871f08da12442df8933126e041c5ce89cd06da47d48438ca1097909460948171034600841ce8e6b101e27341ad8e1f052508a62a48129004205c45c884d10d3e1fac1ce8e6b1bbe203c4e683e707d2387c7858694843f04a4010817103462e44268854503b71fac01141cd86260f1415482dc811f22fc4ae8309011e060e048868682d704a40d18021039205ac33b8675030606d68fa822a830704a404581710392060c0d181650aa606cc0da86310c5e05841de87691e0506d6094808b02e207241c8816b0306068c0b285530366097c2a287670ed205847ae880f139e063670d81d483071e440d1416b996a068a081d1f51dfa040c4064163903a4ee44048313142104a6010837f21c6058c094839c82c700841bf91c920ce051e3f58ada82531f244de8bc901f64a22034c201132e08243158db9059201a43b790bb02030cf48ff40fb86b6203a068cc43026101c632885db00e1032e1a58ee5045502d60da80a0808f011c03040858dee1bf437082c5043d01be1f383e906c101860108e3d0862022a023c0d10fc60184037816503460e44023808501a202d40e48021091647d406587bf01161d341ce93451d26372c080899f133a085410e8d5510aa1bdc3a192151056377a05ac1ef0b9e02d404340d1808e018411d40cb808e018411d806100de05940d18391008e021406581c90e9a03444ce8feb1b95034603080470042022c18b88ff0fc60aba065c1ef0b9e021c11d80b58efa032a042c061004204e40d191f519623b94030839104be0084023848b011604e411d8317034606cc09d874d041208ac43188bd010a1b6c05a85690ae615d418a82150df225ec66e8c63133a1ef418682c100ce030c1a240b590c22efc70d86f90f7a0874186408580c2011c03781650042022c18b81a30366122c3a683910aa6153c0e481ef103a02d406585db01b211dc1308eb3055e11d43bd80dd0306144410e816080df0e440308047010a1794037808783de021c3c1408580c2068c045804709161d340108391039208ec068839d268a3bbc15780fb134601543a6808501ce177c2c286130b32020421a831305b23c641458971047e2fb46854085891e06cc2b4856f0ada099c2ad8cdd10aa46e437c9215042a021472c40fb862e23fc70888611d6626744b8898f0f6a377c5c886f90eb61d0c90a82e3042a20aa068c04700c201be3f1823a80c3011c010837f1cf60184023802106fe0e448e487e3073a3e2c0378ae503de1794043c81d016a1e1c28980d080df))) (q (q (ReplayFast.packedGroup 6 0xce2af85610065020e40e83d305464f8450880091eda396c3674071a5da0b32019d20b039d009e328881d03de021c0ed8a26804b19447b6836b013d007600e87e30cc204c43f38071268a009c1ab82c3004a00cc98991bd0dc632d43e4856b0406309c7f086690cfe1a044db89bd21b211b47cc8c3f1c362f242dc8bf90f3e4be42e58833143a020a019cb3716d22c54575856b06320acc473402585860d5c3f1934502621f9c12f93e10066009406d856b0f9226d466b8cb502364be433483df06e6073c09e8b43279627e209ed3cd025e10e400c40dba68a2cd47898adf0f9232d418c89b7137a19fc3408fe110aa2f243008ba9218a1d1c14e8a2e804b4f849a2881d142e2cdc5b48aeb004a15ac37188611126263c629889502362d142e681791572038c0e580db04fe103208dc67b1a8e450a019cb1515b62c4c58486e3196a15ac3e48fe10cfe1a044de831b17922ea42b292f8804f00743f1934502621f9c0388f3d0ad6009c01985e3004234ec08d8b9104ed046e4738b1280674d1453b87c9202202cc2b589b7137a30fc5e48bf9196a3ed4836866900660f14236898b023502ce5808b690d8a2b4a013c1310fc61f9c9a2802716022d1458a83e113910286108822b061e058430f8fac81071e3c55f8adb15ba2a9497693fb04d20b72013c1310fce1f8c050401d8fc6009c1ab80b30b4601c434f801d16662d8c7eb8b6101062b9c7ed87c9184e32d44de89b50a5a2f245d4910b05d6070c41986950ad64f62041c01d16c22d8c7eb80711666283c09887e71a9a15ac58880d31fb634647f08c27196a0c94193852d08360c540a2910a803b02cc2d180710d3e020c3e489b7027a00747ed864710aa33740fb8ae91f664a0a0fbc78f0f0a367c90a910b1bbe2f5c4fa81f705ce0ae41cf882a803b1f244db885519ba2cd4945801d051e289490a910b1bbe2c24291860103860f8c34a413d8f9226dc0988db1041e1e1459a856b1fb60a12041c027016601c440e8b3716d21b740418aeb02f2191c09e417987160acc55c81ef246a1732041c1311a9a36c42b580d3041e00944308893177e314c37c827f0e9a3db2013c0711fb64d140bc87c9136e26f466e8bc918f6009c5998afd16c241246ed8c271752070c296802e804f01c40bc80270fce191c13e402785223f6c0418fdb02f21f244db8291137a386c42a839503f208b40138afe852301c40bc87c9136e3f6c09887e704fa15ac14241799fb601c459b8b6316022da4148802115d60c5c323817885232c040388b3707a604c43f3856b162a0f5c4db87cf070a349455c803f164d0a3e59a8adf026a49420fccae921ca11ac3c287b5057e07e2142cc3f19ba0f4c47f8b95069a18541078fc71ed909f659a9363221505e65bf8b6281671f8c0389345050a0a3c3e489b7137a26d442a8e1b1792335c0598ae715d211ac570827d0f0a27d48858bd7066605e2059c9b71fb602cc5998b410ad23ecc7db40b3852202cc0984291936e3ecc1169282851f4d147ed8b63250e2d14575813d05660e2c0128ab918ee2c9c2f2808702c50a169a281311b62083c3e489b719ba278c1ce830917d104f609e8b6884fb2b7c2b48ae0845b1d3c1474179a32607dc1cf82b9015900764da8b35003a2b7c36e93d9051d04f60128b7e816715ac13e4071903a1944059906b00e2170c0bc8e75176a4f52038c0b300e22074096906b02621f8c3f3827305524d1414f87c9136e339c42a89e326de43145018b43155e0a1433f86810412364c37186410279080e8de878f0522278c50e8b0a816708b43f1881d0ca202cc11e85c3019e099425a920d144e482c777902304064dc42dd42658b8616640bc82650d9e1b6434681ef1a0e24fa067c5c3047a19447b68db101fe0dac9fe40b382621f8c32887e70166033c2eb93450f9226dc66e89e3147a493a067cfdb05524d1414f87c9063226dc7f088550ae220340678b42816704c43f186511eda36c43a6820f05b202cc7ed82731bd239e45a0427396d22d141448b26845b194440e82730b861664116906b08c205e4145cbb5144d08b632882730b86166421a87e70fc60a2c010822d103a19443f38d3b0042170c2cc8435047a034c5b187cf136e337467391b90a5e10363a690148517194413985c30b3210d43f387e3244e3db43a6836b013e3dd4145822d845a10549a2901085172d8c5b486dd18421bda139c131103a1f9c3f1828b025a01c40108d3b014209ca145c1310fc61f9c7ed828b004234ec3e789b711fe15c47a7428b8fc604c43f383d3216a0a2c050c40d08220282145cb01177a0a2a139cb01162a2d1455c83e1128d01c603885db04e6217a20accef0f1e4d02050caff01422d0a208c78f20da11ea206cb13006a2c2a145cb01162a0f84145440b91ce2cd2203cfc50e8509de4738afe82330c54436822b023209da1ecce9107b223fa1fdc4d909360d0a1facac71e264a2c65343d796d22c0436e93748797469c42640bf8ad630fc05f435f81de0d4205fc8fd0b1202fc45d402f8bd23d6a016c6770cea203c05b835f05d60c64419402b805e00ac016910713dd0f2625c89ee878f32a450140a98ad61b8c5e084451ace1bdc1938623015225c21e2c79b136e26f44d08bc9064a0c9c3cf8c3707f60f942f3439d96823f5c4f143878ad6188c792437d89be) (ReplayFast.packedGroup 6 0x2f5c30083450732205a019c7e3003a00f4073808b055e00740d181ad0c8e00940e88b9b12e24f64307402d803a03e4012c01d0066178c04587e3268a06b4016802502721b8c098867b0fce134418c8152805b00cc012801d02721f8c01681ad02ca00740d18cb7039204c432c80da806700743f181ad010600cc1ab803d0db6009409c825f026215c433d86430fce1344043808b07a60a8c7bb828903160592043c1ad0046068c3c883191f662a74203881712fe11f414e829b07ca021a041c01d004a1f8c0d6864b003a00f40d187910fc606b401986db0fce13440418130810f28bc1494083804a04e40738569007a19ec0a9831901160a144a0811a806700743f181ad004a04e400e81a30f1a04c433d87e70499009e1058ae8804b00743f18645004e0f4c0128c2d006500962e180248067009c00e87e3055e00f40989345035a008c0d185a301ce1f9c2b584d10066123c2e58083011209347598407153a19fc34082fd053627b2019c4d101ce06cc0548164804f00740d1825f011604b401386ed0fc61f9c0988023035a4d1426883190066039c2b586e3110e1f140a98407131a318c33f8681053a0a6c14c82cb04560f5486f40338b86036a013c7e3003a04b40d68023007a022c01380e7010e1f9c2688319027a05942e58032810f007401380e7025a06b41579345004600f404581a3036600840d383170cba234c4bf82b11a163d6409e81650b96021c03c919f026215ac20388871d6623544c6843f057603dc79c82ed105602b440b413d978204c2013c01d025a4d14011803d103a19442e1823d004e166421a826517fa12d42368a271dde24fa096c01d045103e63f3821281a307ac07c8168812b41c44d9402d8fc602e200bc459002d007600e80d1005a04b40fd813d0bc635346d880d3045e03bc2e387e30262161c13a809510f107ee1e990b483bf26dc61f8b310ad628ea0b1caf7168641b458541519e8606ac0fb92f8825b04c4096802d003a1f8c0b184b1268a2d64598856b0f9226dc4d093c922c209d2096c02d003a1f8c0b19345101a127413a402d8262007435c8131025a00b46a687e701a2034c2f1801d0fc605446218095251505465058b59156621e45988acd161e15ac1c68e031aea20344de861f1c364fec16e910a805b007409687e302a202340ef848f0fce46f456d8b0f0f1e00b20efc01d025a054403887cd137e336496b89bd122e386c04687e30fce46f49898adb161e2aa45618b070f1e377c64b882f0aa619dc0ef85030f7505463f1801d025a04f41ab825f268a0544130848f0fce09dc0b689ef15be2ba456d87c90dc632d44de80b70cee19d45e4832525124314517416d805a0c6413f816d07162e948ae92f9136e0ecc1da83e507c6339c7158c0b192e112c0fd80b682db279c0b68ab684df0e2c137427f86322ab40e28b35174a4be42058cb5137a0f941f186710cea2f240f8928904fb15ec517402d962627dc58484cd0dc626f45e4802d251109de5ac8ab315ca2cc49e48b0f07161b8c65a8c311bca0f941f18283184d09860a887e3268a097c00e812d0f9209844de8e1b0fce4be465a81d50aa6405c51489fb15ba2c1c18c816d8dc602da0a8c13d0fc60074096934506ae1f2462189bd136a2d645728b311792377c885856b0dc633dc944868127b21542096c13d01a200740b683d30bc635346d8812d1eee08bc09887ff1cd20ff404d807700ca0d4c0a88e990d96043a0b6c16d026109865ac8ab315ca2c841c587cf186227f440689bd03862f249c085f5054d05b635b87e3027a034400e8ae504c228740b6426190f22acc572838b04ea2d641ab825f0f9a26dc4de89d3101a1b8c61888551792070c1ef93811c7e4f341758a2f08da3f94419829d1fbd07f61fa8af483572bcc8338b0681a3034409e87e30f9226f45e4938525f64eca068c7e3003a06ac5ab8fd701a106ae3f1801d035636c49a2820f02621e146218b5883970bec25989d8835704f400e81ab0fc6072c0fe8fd716c209dc588808d04c2049c8a087c9188626f430e8bc91be6170213bd16104c107f60e587e3035604f41ab801d04ee023412f93451fb608b43e48c43136e26f442a8bc9218a2e1c64b936f0422080433888a1124a2d0c0fe8d0a845b049c8a087c9188626f430e822c84ef072c3f1813d035600749a287e716261d3c6428b07101a19a4809939e83971f8c0d5813d003a2d5c5ac887921862b943f38b0f279209dc37a85c90ba6072a13bca0b167e1e144fa82150ae615d418a8cb1028a203a130d255196907a60938bb3005245040f4422d824e2f2474a85c0805b1e44016880c84170e2c55b41c5955a0e2c56f41ab803a06ac5ab87e316c218e46ef41ab803a1f9c3f181ab14162d64559887921862c3c572822d27920e2c3e581c5107226dc20f84f904160e64885422d96b22acc43c8ae517ae0e2c1694061863e1b6c7548fe1237615b4030420380162e420fbc55303a9040e0fb8abe817f26dc33686171dfa040c44080be83f31e4421441f7a1c6329a0edc67d1065073e57d9067161d072e5c6826082f32bec587904f1721058e3f3801d0fc63d0c3368010827b1f8c00e87e71e8618e4008c011161d021e0b187e3010d036e40e865120d616642938461051500ce06d881d00661b3c32a81cf1cfa482a06dd3e10011)) (q (ReplayFast.packedGroup 6 0x743c44261803a287a127c01d16d9067600e819c849b00745824171803a05c211ec01d15dd08a600e8abc843b007459d421b803a2dc210ac01d16bd082e00e8b2a83f700745a441eb803a2d9a0c3c01d15ad035600e8b18818700740e4808b02e2030c01181ad0002310c2d786db0632001c1db8b91187625fc6a08bd91b2237145c38215145d030e0e4857d0e661fac00e86db011605c40d984d10632001c1db897f17b237145c38211012608ac43388b901aa07ac3fb82871a8227344e384cb110e238c7448187018507ae1db83190eda079c7ae8631138e295469388e3030e4f0206ac01d02e2022c26883b70366037c0f387f7050e35044e680d5043a355421e41e78eda0b3a06fc3b7063218c406f8a54806f066417182eb121a00da0d4c01d16ce0a345ab413d803a06a409e8b6703ce3f5c7ed8b6114a21f2c4068e47136e17ec93c41e7803a04f45b38ae70f96079c4db411d823a05ac405836483cf001c3f58b108353007409e8b670f962b9c4db8007012e2c4209ec01d027a1f2c4de8bc91b8a1b6c5ec8e1b136e39ec62b81e7205e2dc4406880f27e619dc1048201117a243c0d4839510660c5c65388ff1a1a10920d4c01d027a1f2c4de8bc90db62f646e28c57005615f473d81e7205e203433b81f10ce2310c38d880f251e4cbc12f81a907c209f20f3c01d0f9626f45e489b719ba31ec6478c57000e110c7ae932f074e19dc3a441db8ed618bc72340738c3601ca0ebc66d1d5d06f600e8bd904222284100892516da3fe46f1824e835300743e589b70db63ecc47f8b19062e2c14866823f181e1fac7fc413d803a00ac09e8e7b003a15f434f87cb136e337463d8331000e4cbc00291d2832f1db43fb82c50df1055e3e589bd179226dc0a983bb1fa5054e647826d0db62f648d28831083a0052067c5c327c2033a09ec01d15de00ac00e87cb137a2f2409e85c316e240bc71c413d803a1b6c3e589bd179237144db8a1f16922dc48178d17186220340e182c08263076c655412d8f860c9c8c98507040208ac3668925062a135c215411b803a2d9c5b6928d249648546ef910b05ce14a427981c3132503de3b386251c8d033e00485b881231fcc0de408f831e18a2019c1970ec202043e086dd0dc2469c0198881116623bc493863700d60a841e083e1074a229a021ce5d0ec21f2c4db8c8f0fee065c4e981430086189434b87cb137a22ac70d89b719ba0b1418386fd0f7a09e424b8a7c8103065c37c91f7058a0fc2015c01d005608ea019c22b08ce1f447c6402b803a4d7c00e803300562d9c9298b5715ce2d8c3e48303192226dc6478bef0101020e2b583d8810300745b189bf12da2d9c4db8c8f0fea283c0b08521121626f45e48e1b243606ec6188c9725c60bac17180379d8600ea015c033010200dc0158021003a0e2c1598c57266a020c3e4811703d243ea015c02b010100de00e80330102287c5af8b71099200dc4db86db1656337461f8ee1025a0084159838b157a07a487d932b207609ac47f831d09b6033a040c01d15de2b948b58aea806700740198adf16662cec59b87611dea17bc07b8ac68067007434f811b010200cc5078b6716462d8c3e4817f196a32444db89bd137e30fc64780071c36245c5e48cd9210e2fbc407819900da067c0f38161038621144b188f9111e444c03383eb055a0af4971816b09421d8c027837f0295019e40781c301220b8c17587bb0e361c7c23c84270c421a1a019c01d0102046c019813100ce0acc1c582052669020600e811b0d3e123c04087cb026226dc4de89b5141e2d9c5b18c8f1c362f2400391fd210e2fbc0bf8c3102c220340e188f502460fac15682bd25c6032c38f87bb19ee091c047412381220b8c17f4081803a046c01082b307164cd42f281ef03d2048c7948055130643ec08380d30ad209ec68c846d086a12fc2af856100320b5404081a9124504c6015812d803a1f2c4db8cdd18f626f45e48ce7205e2dc4607880f27e6203436d8ee11b8a070c2968313005e41ec419411b803a39ea07ccc990455020e1c580330f9232444db89bd19ba30fc003891718f6017c31580e5226a215c58391611555017e5599161161d00ae3e689b7187e339c647844300be3374015808280bf1f0402f40f7826a077458440e58c560cbc1958cf31181017e3df86e10dbe017c1fd40db86320c5c2689161034d033e3e1832d065e3132012c5cb15020d640128483090a041400c83f320b1031e1df863501ca2952056cc371b224124175850681530efc8a78c92806702a436d87c9192226dc4de8cdd187e245c63d803304d615a442b8b1c815300749958b2b17ca1b6c18089b70991020e3e789b71e2200ce3e489b7191e110c66e8c9123c205742538fe1063a136c9e78bd2805b1f240ab89b6804b15dc2dd401d803a04b4161802c803b04b4012803307a61f8c00e81d1035a068c04190b50fce01e426880a9034e02241f083810cb502a61e986511eda42d401280cf1b620b640544083803a1f8c01281a3026206b40e887e701ce13442b58083261e069a041c12d006620740128d4d1fee07b40f780828153385c8ee80c6810f04448a14083a7a641c46dd8076806704b401280330ca21f8c3f3801d03a2022c01e81d709a2086c18c81a302622e6c62c897112f615c44c48c630272431c9a2921501a6) (ReplayFast.packedGroup 6 0x26dc4de89bf101a323c70d8bc912da19dc33a8f5d210e0c141e4803706c101b61c88a1716022b4c3e58317048e0e8c4db89bd137e085c05483e907ce323c5e4896d12620cf4115827102c1017e58a833b15a5013e014808d009e0acc5758adb22c20d22027c029011a0d5c09d804f15ca282c8278b5b00be2b3440687cb18622cfc34289b7137a1a0c4198c8f1c3622ac5e483a9048a45ec84391390e3e125413180a90245013e05b9161252645843e689b7191e3d7409d8029009e421c3e68c97137e25b44de8bc91c361e4465a8dcf060a19dc5018ac906c201b41d48245121e154c01d40b78052470c3c88c311b9e0f7c81192de80df1884858808280530394010813d04be04ec078802904c20a2c11e8215043606341268c310f96082c18b83e907ce20344de87270cea386c5e48ed1045607547ac81350d4242c405b86e5062900a609d80e501e20e54010813d04be00a44f790e315ca2bac6e7880d0f9630c457089b7137a30fc6478e1b060a07540fb85430d422b7407687f51926174c23784350c52064c2c78ade805304ec07280f1033a008412f80291416413c5ad8afb18621f2c18b83e707be26dc4de80a9191e386c843805509de0eac27e405582c21cb407d87ba805304ec07280f100420f243e689b7137e323c4b68f5d0052015409a81171b7218ac0808af70ece06ec84391f506c10156072813b01e200a401083c9027a097c1198055009f499c3a4402980420f2412f813b00520154080804f026901563e689b7191e3d7484387cd137e25b44de8e1b0f2230c465a830503ee01bc579404f804204f42be87cd136e323c7ae89bf12da26f448b83c90dda04ec5938b0119320c5c77e82250422082419e884510f6013c02a827106c211341de86a1192503065808317004204f437680c106ca14bc69b824b077a088202ac7cd19a204ec0b785310c2a0ef4784402980421f344db8c8f1eba26fc4b683c9027a04ec39380550ba611bc01481350c56324c0dd83bd02022fbc1b086c105be1ac400c854324210406010862b19260ef43e689bf12da42940dd89b7191e36e47ae83c9027a1bb4580801b044a040442e40f182f203c4116c27705a505e656c8aeb20ce2b6a078c1791a76008400686f107921f3458a89b7137a26fc3c88c31191e386c4b680a9060a421c03740e5859e03945728aeb06922bac4f7916110962b6a072c2cf06ae097c1168407072a45840728a0b209e2cfc5ad87c9196a26dc4de84270d0a1a0c6478e1b091e08cc84392a9026a20cc648812281cb0b3c2039161045a03c41ab825f01ca1f248fd842681cb123c11981350f92039431589b7022e30fc6478b4514061fe405b83390ff50b3e12f818d041607a417d418d843608543e482cf05a63fb40c689bc880f08b41ab813b080e105c119840a882f1f244db800707e9101e0939141080e4d1420b8b5900062d6a20bc7c9188626dc30e8007207e0a6a203c3570f9226dc00381a1064b05dc587422d86ae0a143e489b7045a001c0bb8097060108b6142828b03d6086c7f6822d050503c601e8407268a03c48b0832526de499c001918a81e30d5c12f80f1042a093c06a821b0f961b8c61889b7137a0f8c1f28855179206f2203c03d082e101a213d2a9137a2f2470d880d0386499c9e381f7167e108420dc4790b15105e3f580f0880f0a2c10a8c43034103c612f80f10f9626dc4de80071c362c545878b07186207dc65a40f18e4e03c40f484070f9910569768619011510465e881a0881b045c3e4440b8f92101e4db800707f70cb45874149850607ec0a4820a87eb2c2c9cf8b07029317440a443f38042160415943d987aa17142dc93e10c390f5e3cd86e32126365414e830e87ab120c242920b27990f4e1838d02878b323c85d84ce8783068452843bf8c362cc2197c48310ed0c6e1978ade8047232466883430be1003657886f115b100063f58171224e24cc4c4856b036606b401180010dc635147088741077a0efc18d800c876b1fac0d643b38fd62ba206bcc3f01ae449a13dc7eb04f50e763108c610f9a32ac88089b704ae322a1c0cb0b17322c1a0aacac702aa2cd21bfcb91234e3d4c426435b936e26f40038bc9158602645894345841607ec13f8c5f049d0cce04c8aa2865f08740038b08865b2c2406a811716150cae20e9048803726dc6478f5d0035071e0d08b1282ab1f2c0e389bc8037118c00d815502b905de336861b02ee31d2192c28305310a8612582a082b7068457440cd819a056c0b0431d8342093a189d0491bb60d6c6c840cf819e0fb40618487279906161d79035218d055677e8155101a203c33a865e818734249f092c2807b04f401e80c30055007600e8184861300742824181803a0602183c01d0bb90c0e00e860a8603007499742fb803a49c2173c01d09a50b7600e8cea85b3007472142d5803a4cd2169c01d1ce10b3e00e8e0e859b007477142cb803a16c2161c01d17c90b0600e932a8573007487d42b1803a332a157c01d18e10ab600e93828553007427842a7803a4fca151c01d09d90a6e00e85368533007492f4291803a429a147c01d21d10a3600e938e851700748174289803a4d7a142c01d18ad0a0e00e926a84ff00747fc427d803a132211dc01d047509ee00e92f484f300749554277803a4d6a135c01d25c1083600e820c84cb)))) (q (q (q (ReplayFast.packedGroup 6 0x1f2c07b89b7191e32843e589b719ce302c647908702c222fc4de8bc91c36001c12f813d0dda1e44618830d101a0f7c3dd836d279a0af420c82490075017e69d87cb015226dc4de89b5191e339c0038e1b173a421c6058af123ea49ec86887910d2a0cd402a4041806e000c0d080c8806f2bac01b82b30f9626f45e48ad300be0e5404c91d2806f2bac006803700420e2c55c80410eb22c9c3e489b7136a001c66b8b1522c22d145e8809680832bac50b800d0d3e00ac3e48b630afa26dc198800708ca2da201bca1715d61f344db8007162a00dc02040538bae11ba01bc03715721f344da8cd7137a2f2457589b7000e04f40298b45220201b404381310f4e278a036cb15001a13a44aa9261186e474a029c03715722bac3e689b7000e2c544df8cd9136a2e744de8bc911fa339c647813d142e003434f80cf0b862c042378317044a4344593829500e2025c67b8e9103e208441158885111e05840f186250296391c08e817509ee181a01bcaeb0f9a26dc0038b15142e00dc020c13501ae025a00dc1ef003500de09d8aeb0f9a26dc0038b15136a2e744de8bc9122e339c09e825f001a1a7c2ed846f164e00dc5808981044a43440208b45220249841f7404195d62c0486882250bb615f40f7813b04be025c67b80af03b2024c0f89073113e21a41ef80c0806f2c541ab916118522d14341831323a500a634283e51021006e39380b502290036014800d047a0854114821b006e093400d8187062e1f24130838b136a2e741238b93021a04243e489b5137a2f2465a8c990b5618ea00dc00d006e0934014822904be006a01dc19f0332227c04e401b84361f244df8cd9137a2f2470d823d0716085414582d3031a32d41f483e71932075433882110d4a21144868053003600ea01bc037001a0854145804704d500de12f8357001a08f40148229071604f410d821505160b4c0c68cb518860f7c1058283279a013c1ec832f05d205b2006c029008238f4006803715ca282c5ad8afb159a3ec455987cb062e085c4db89bd136a02a46478bc9173a0da408487911c523d64372830f03321d9c3fa84fb1fdd00de0068029008238f401b89ef15b22a945758abf1f1232d40818247136a19dc33a87bf0f822e7475e863a806f00a4020800d016e38f4036808d174a00dc3c88cb518620f244db89bd062e19dc33a83e7191e386c054822b210e0c140b040b79c7a285c5808ad315721f2c18b8217137a26d44df8cd111562f244b68247173a0da4084810d074624c41f3863b04120c2c2d581410ab102761108bc5061d003612f8029008238f400690e315ca2b645528aeb1b9e20343e58c3107d20f9c33a89bd137e08241088e1b17923364420890d03ee0754029803b0d4a006e1b1814e801b097c01480411c7a00341e487cd136e26f44da8bc9173a335c00d904f16b62bec5598b3f1eb20c5c08891f5233e0da47878715068d006e71e87cd136a335c5ce89b7191e1bc41e48f5d016e0f245808ab924ce2d1464c831702223bf46fe8eab01c20da2006c25f0052010471e85a3001a282c8278b5b15f620343e58c31062e070c4db89bd07ce02a46478e1b210e01543b380f70139003612f8029008238f4006839507921f344db8c8f1eba006c05bd0870f9a26f470d87911862039418283e700a9006e01480411c7a1f341e48b010036474a038c3bd0fee0b1c478400d84be03c45d283c9001a1bc44db89bd162a323c70d8791044a3d74843830500a9010602089ef15ca2bac001884b028e2ba2020c35700520104038808d016e02f43e689b7137a26fc6478e1b11562f2466c908725524b5c07a904f159a2acc59f880d0d0644e43428263106602a407640f580520d5c01bc7911b9e00da05ec041016e02f415a8003072d03b617182eb06f6048a05ec5a3008202dc014808d06ae00de03887cb0f2230c44db89bd137e20346478e1b1792336433b8675210e3d7418292d7006e20ca05bc02900e202341ab8b5b0f9605dc04b91c2808300a405b804107162ae49818ab313ce1e4405e884b094502f65598c43009d02de12f8357005202dc05e86f10f9a26dc4de89bf191e386c5e48cd9210e4aa496b80ed209e2cfc40684270d061a14247883305d6048c38d87c1015103b601487cd137e336496b92a9136e323c84386f106ae3d74072c7cd192e26f45e48e1b0f2232d41828dcf0cee07dc0b0883312160bac01d40bd816e02f43e58003136e2d6400387eb161d02f605b8029027a097c3e580030f2230c44db89bd188620341ef80071c36013c0fb93cd01922c1c174832e816f0d5c0148b5b15722e943788177012e2c52027c3ed01864f3427184e5090e0cbc7f2862c805300a402780b7049a08f4159813d030e1f2c4de8bc904364afc12780f5062e26d45ce824706d2041c1d181bf136e339c10a8261051632648fa880d1eb238a438f822b0cd20a0c372846d062a16fc05e85d31a6e019481340b78052013c145826b101a4584141404f805204ec027806d872201b45728a0b209e2d6c57d8acd1f6220343e58c31062e085c02881c3137a0f9c0548bc90e3e24c425e80f70d2901b603689ef21c62b645758abf1b9e20347c48c31048e19dc33a89b7137a26fc1f382110456323c70d8bc912da243477f8305007605842a98631271901b603687911b9e0e443e587911862) (ReplayFast.packedGroup 6 0x47d402a8769077a446415f8d268143323c037809d9dfa47d407c4091801a068c01e807502ca07242a9825f0f22022c0d98171013a01e404884d101be001c4ce83dd272a0c14862872c813b00340d18791039204ec04884d1172207fc4064091801a05c40d181c9007a01d40b28231076900561f28014804f47d4013408d993627fa028caf7022e2bd2015cc97045642fc0b04027a10e0272006c027001a061c11e802b04520e2c3e589b5137a2f24130828b101a203c0e1808d00a20932046cb9d07160c5c12385ab126208e45c94051804e08f4015822907161f2c145880d00a226f45e487eb011a0242028c02704d60036013802b045200340fd8051043608f41c587cb136a335c5ce89bd179226dc130828b05a6203465881c30122093408882d71eb23c3c819834681230e544de8bc906ae0282006c051004e086c11e802b04520e2c3e589bf19b226d45ce89bd1792386c4db8ce704c2003434f828b101a203c33481c30122093418b82d71eb2025c67b8e910456082418a8889029635440c791128123203c1ef839506ae030c067837306e2147410e8107047e20cc137871f006e2e9c24a820a80a3009c11e802b04520e2c10d87cb136e339c06a8d9304be26fc66c89bd1792245c70d813d0dda003434f828b101a203c5c88ea9038609dc02881fb19620104104820b117a24a40298087043a17642aa4051901e070c334825f0d3e00dc10580510412024c44488bd1146444c043817d23cd014613087d123de14b42fa8499272a14043b940378b960f542dc402b806e0e54013821b047a00ac15987cb136a2e744de8bc9030e0984006828b101a19a404881fb19620144050c31300d902462e79161049a091c63e8b92806f009c135802b806e009c145802b0cd607ea036c7eb049d00ae013828b005600dc09d821b047a098400685a3040a008412687cb1862203418b89b7137a26d41ef81c307ce30fc6738bc9173a3d64036821d012e3a444e983870232028406e8f21058a407a046c52d055d01b62e781d9014d00ae013821b0056003411e813d07e607ec01b80679cf2025a01bc02701aa019c01b81fb04360034036807184ee30c2036c25f06ae1d64020820a80cf009c01b81fb03d61b6c11e831905163f8401dc7c9137a2f2452082a6806f0034013821b040a419c1264027804e00dc0018ae90fd6009c01d8ada80831f242e88ea9084100ee013803713de00ec0a187c88077009c01b800302b5009e01d806700820acc01b8003004e39e4001843a804f00ec01083ed001a458406180cf279a009c24384e7038a10cc2b586211d09019e020803b07160e24010800d00ce01b40388d02810f4e5418687ba80e30acc00383070eb20e02036c1dd06d9010604b803b006e008400687910082019c0368cb50d0a1a0c3e482b306ae26dc4de8007060e2f243ac880f160e106c419406d83ba2c2a033c1dd25410106010800d0aee43641e9403b807600dc0208003076500ee01d8041072a04f43768037001a1a7c04687cb136e323c65080f7210e26f45e488ab1c3623f467380030f2230c473c89d3101a070c501816102ba067c0cc88f5045621fc48d889f23ea252412482eb010e169c38d82210f821b9419f834309aa024202ec791101a070c47a806d07d60bac9c8812280770034020808d00ba0e5401b869f00761f2c4db8c8f1942421c67380f70f22274c406868100ce0c5c1128c091131019e3e589bd179222ac70d89f31582058447a8086807704f412f87cb136e323c6509087137a2f2470d8ce7187e03dc1ca86ed0d3e000c3c88c3113a62034334868100e227cc57f8833007605844a48ba7024607bc2e7895d0e9a150c03386d1039a3a9409a40718f9626dc6479087137a386c6738070807727cc553883304920bac01d86e50e35029e2e181ef20e602ba04ecbef00de119c02a4071862e3024038405d80824584006813d06ae0e5437680370d3e1f2c4db8c8f210e01740468ca101ee1f2c4de8bc91156386c4db8ce70f2230c467b880d0d0220cc12482eb0e361f043728c0902ba23cc043803b1545023604b804080df421c5f791fd02c101b60e188f512ba060c1f5405d8f9626dc6479087137e33648b083ed279a033c20c813517de47f496b819900ba01bc04b4041808200dc0018ae90f9627bc56d805f82860682020c037001a010402f87cb136e339c0038c0b15862c2c0468af10f22014202fc041027a00dc006805f0f9601b407b89b7137a26d469d8c8f19ce001c5e48b9d19ae3a44054908718162c2c5788679033215c458380a700a60c6a036c357008200dc006869f00d9017e12f8041006e003434f808d1a761f2c02f806d015226dc4de89b5191e339c70d8b9d210e302c88091a700e21e448fa81d309f9023634f835700db1f2c4db89bd191e339c0038e1b1792421c6058b0b19621e44618880d0d0a20cc17182eb0e361c7c3e0847901520bfa020c037001a01043e589b7137a26d46478ce7000e386c4558bc9173a421c6058ac300da328407b8161011a34ec578824707462e4c0df8cf70369023607b816111ea1a7c1ab80878f2230c4406868107d62e9c122812322f6125438f406d8f9606841ad4041806e097c020806d1a761f2c07b80a9136e26f46478ce7000e386c8438c0b15e201c63c891f500a901b60208037001a)) (q (ReplayFast.packedGroup 6 0x26dc66e8c7b02ad00de2c88d1c803700343e589b7137a2f240d08cdd18f63f6c00d9320806b000407e92270b1a1644a04400f93ee2bc45878b110db61f2c4db89bd19a233746478bc9032e2f6477e88310c6223dc0eb81a0801b168c00680d503d6085436d87cb137a2f246e28037006a08a40c381eb0f9626f45e48dc5042a2e1c36d8bd90126230c108890d115626dc47e8cdd04c200f413f8791034219b463a83df06e208fc8408ed7009a0bf4007847f23721bec7488423058e0e8409f403d9a46303a01bc0d50f962e1c4de8bc9136e21541ab825f037a00040d0815f18e9003600687cb136e337463d89bd179233441ab8013064a055c0038b570047186c31e40138046004a01ac00103964302011ccdd18f6323c0d08a511fb623dc00d87f716ae2d841dd83b917b218bc1954013958602640e3400d80021f2c4db8cdd18f626f45e48c8f06ae004c192800d07620d3c094802314a23f6c00d81a88047000404f845504a6482c8f64013802600860008cdd18f6323c04f84ef034229447ed801b0fee2d841dd83b917b20caa00dc001191e337466f8b59032e0f12009c0011622337c0e3400d8f96324c4db89bd0c36189c5e48a0b02a62d5a003c3290003003400d81a3011605c40118079002604e404880e70ad200040b28e790b5e44043c88319000e31dc4a0897f0dca1b9c7b090c502150006006802300f2022c00d80130122039c07181a3006a1bb4247802100021342010c1390ad244043c881b302e20c64003883b128218cc8c9880f05c205144e68903126e096c8308ca2802700340098023082a074403c801b0042022c01b80cf00a900de00681a30f22004c011841503a200dc0b2807900361a7c045817109a201cc00383b701ce2674071880f218a0f9438881a30f2220342d181710d2a006429d40378026008400d880d0cd200da011c00d0036004c01081a302e207bc01e8165004604e40278213023e0ec43f585fd035a4ce43fb404f801a00f40b28023027211e40d1813b0f22006c009802106ae022c0d9817104be02441c980e711be23840379101196a27343428e1f226e024a011c01b002600840068205004500f600d800d006a004c0108759042645840334035801a08ea011d1610425006e00681c9034608ec3c88027001a07240b881a30f22022c01a8023003613440b280070f56154c65a899d043d00d662181c8803700340e481710036039c31581a30f22004c010808b0366008c2688213044e0c6400381e9139a273c4b3880f00f224dc4c78fcb218a32641ef81451f5a08449e6891d065e0f5c17481ac8047004c010800d22c2105402781d0803700340d187910392009c00681a30f2207240458171007a134410980070f5601d44ce8165101a07dc4074013801a068c045801301ce006c09c802309a2021c01a83b4810f003404581a30026039c00d80230b5d011e2a387770225008e09c81b302e20c641db8029218a32c417089cd1192096c1a086e50dce0374177401b801a004c07381a30116021c00d81d1012e011c0d391610045011e0b8856b0f2206cc18b91f51c4a203c37286e707d232d433f822b05de01bc06e8da48037021c006801301ce022c00d8023808e01e200dc087001a004c07381a30476008c04582050036069c0b2809702e206cc3108cb50cfe1a043c891f5042208ac03789cd126e387c7d6816a810f003400980e703461e44011808b02e2084c2688b91034e081403c80e3010e0a1c3108019834217f2009c00d0046004c00c4067801a068c03381388123003400cc1390032019c0d1401983461e4411d808b02e2084c268825f00a6001c5c8816512fe11e44568029218a32c42094013801a008c0d1808b02e201cc04e81d1012e1fac0d68019062e091c04880130925006600681a302e2008c11d80730b86076404e81d101421fac2fe81ad04ce025c03c83950f22069c54083ed00320594032804d014e18547358ddf101e27343408833115245ea053c3ed0b8607642cc818508c2271438482d104c900662e1854b2262483481a8ea5054a0062050c00d034602740e8802300e6168c3c8869f02e245840d3824723ea203c1f487eb0bfa06b400982671bb613d434a409d804601cc006823b03461e4404581b302e2014c0678165034e0c5c04b87eb0bfa06b43718267012239ac406880f19fa273434083e70af2387c0b5821081231b8c6ed85f9110e13d2039c5c3001a08ec0d18791042613440298b91034e203440782050cd20f7c2dc93cd090e11644be859c80ab039c023c0e30003000404b4023801a008c109803d801a068c3c880470391008e00681a30f22072401180279b9e04e2011c25f001a00f40e4808b02e20244073862b00aa01e4071808709a2008c0d3804f200a15ac03989328047003404580e3039205c431581a303660c5c0638023196a036433b899f139a009a011c1710116072431580e3062e29541de80c703461e440d9809d17de203440789cd0cee19d41f389371c3e008c10089511f5a056448784250bd21c8204ec1610139021e18c87ae80ab00340e481710122039c315825f03461e4404581b30276036c063805502ca154c65a85450cee1d9c3b486c102c21ac445f896b1c36021a02ac00d02e206cc04581a30392024407380db03d2069c063862b04be1e44050899d060a) (ReplayFast.packedGroup 6 0xff401580630342020e9b792670006212c5ac402b800213bc3e692a907c60f944df8cd9136e323c2be84610b22096442d92d700e61d345d187f726de0eec1dc926700560fc43fa4073800211842c8859f0b32348438984b706fa026a031c3c713fd00ee57d89f30045005e00084e903da0f4407f81af0b3e1ec400b40118b4601743e589b7136a2e7401d8011002a01cc93d867f01820c7c5c8913b114e029c79a821100c6042404140c193e6050c5804073800a017401d801100e6060400080b71b461f2c4df8cd9136e323c3768733017a4b5c0a18b27166e09a485b919b235a0ee442e40bd800202dc2e590971502015c4d9938708a60cbc2dc84bf04a6138435d86bd24164e6205bccf107ed01ce0ce807307be02a41f0927b0cda2bea054c001016a0ff403f837120460dcc0978d3d07b608d42044073901e31d4827401180761f2c4da85a300ba0014008869f00e601f45808003016d01f6000857706ee00946d180a900fa0f442b3834f185a357c7a380650372068416c84e517fd02a600083771b4615dc1fe854703424be41ef83730152041205bc1a115fd02a667d84df0371004601d87cb137e33644de8bc900ba00140ce80a9015e4b5c0d08011268a212c9a740af800200fc0d08091937a386c04840a9800202a46d180b5015e068409992f9268a4dbc1ef866906e243ac2dc40b5800201ec1e893e5185a2a52057c00107fa068497c83df06e6041426f832e8153408c1ef81a125f1029e4da8b9d136e0f8410140a1869a000201dc0050076022c05040318002117c47480310a950286002807980023ddc1fe8049009a019477d8180809b0004474851906a5012604381808047001c011403b800a01bc01d8049001f170c2bb800f09d244942cd85b904a21222024c005007601bc2be87cb137e33644da8b9d136e168c02e86ed25ae0274032807700f20124026884b039d01360268b5a80ef00047bb8f2707fa26cc03b8591224a137c2da8fe4813b26f470d806b010e024698b92f8810f28b4000406b800208d41a89281145a164497d825c809b001c3e58ea9137e33644de8917115626dc64790bb170e326411582091102219444d88b31206033445e8087009a42040758243012201ac1dc844d0d4e324a048c007044643d2043c9b5173a26dc4728c8f18822b048c1831f07c22fcc1d6873d05410126562804915e5017600380050f96021c4db8b0b187e323c0488b0918c201742f986672335017658587cb136a024493f8cd71612464c4db8c8f187e4794630832d137a2f2470d89f7162a30c401e829702c247d402e4091961626d48808cd7137a2f2494b905116160bcc58384790ba22c543c88c311cfe154438f408793ee1f2c4db8c3f191e021c58480910c42466c8d6856b059201a42808e14813320b40004091962a000c0e34087800a021c587808b8002170c7328e7500fe0ff2043c0070f9633444fb802300762c1c0439049038d021e0378aa90f9626f470d89b7191e27dc58a8553196a07dc01e83a90cee01340ca802a80df256c000403d8f2246ba01dc00108be23a42a580370063397c4a9401b9b8e1b6c5e493b5064e464c80d8ea9015a0c44096400b8516278a002c005001607ac3e589b50db626f45e48bd901aa3aa40fd802904220984145913900763f846e38480801b00042eb836e80170014005800d168219ec9f3400d80162d8c00181a116c1002e3e589b719ba31ec18087cb136e323c66e86db032e26f45e483c5234a01ba002c005006200342d180d503d6006c10e824d0db61a7c18f87cb136e26d447f856b00e5001601885a3007a1a7c0028b11141e2bf43e589b7136a2e74005807387c20c7c5ce837e800b00f434f8031001a168c36d80050f9626dc4de89b519ba2f245ce8c7b1b8a2f64180815700e60cdc1f0828e80f32a9c062824b17e501ce57a9363063e0f2a034c007233614ac893403d800e00c400687cd136e26d44df8c3f191e2e744b6803d16ae2c445078afd26822ccc9298ea91dfa212c64c831f17e6229c3cd87f900d217a411c403d8f9a26d45ce89bd179226dc6478cdd0062168c36d84491b8a065c5ec830102ae0f1457d8ea1063e469c34a4031806207ac145803c806300c434f85a300e62c4450787cb137a2f247548b6302860952039c7cb136e469466e8c7b00621a7c180806f82ae0f043e589b719ba1b6c6478197136a391c3fb91b90776240421f815d05ea1992018c00d006207ac10a821d0b5200f40d0827e8063001c3e589b719ba31ec6478cd1001a01bc5ab9253064600c447b406f8f9626dc66e8c7b137a2f241808c8f04da00f41e28157034221e202ac1e716c50036006805503d6170c3e589bd17920a2c6cb8d14801f170c274859b001e1662033c21b0342046a005c01502ae33dc57e9341063e0f845f9800b1d220bb202ac30100aa1f2c4db8cdd18f6050c0ab8b6280ab00342e184e90b361664180800f0f9626dc66e85c309d2166421a81a114a23f6c7b986f724e5003e2bb8a8106b24a740dc81a117fe137409b400d8b460034007801a809f323c13683c5159a012457d401b84c203540f58215049a09dc36d831f044a1f2c4db89b511ca2e7463a880f187241245c38bf3114e024c0f8800b05da22e4442841f074a132c5e9400f801a003c00d804f16ae258457e404f8f96))) (q (q (ReplayFast.packedGroup 6 0x7d2028c2890a3a1f244db8cdd18f6323c166804b034214f497c92b90c66095a025c6210ad6050c4f88b62807700040028021060200ec7bb809f00fe193c0c5804b00b250040f985c30f9226f45e480510002027c010864f000a3ddc03f818b00960c0401d8059280207cc3e489b719ba31ec4de8bc9191e170c15c857d0d3e0b3403093451fb609e493b853d2572278c0404061936a335c208403b8002001c1ab825f027602dc0b9838f05720a243e488e1007626d2028c28b05ba0a9a01dc34b00523aa4049403599a2059c1c2803a8043001401a802101e249ec338805115ee0e145574051800a00d401080f1021a008c00787c924f619b40308005006a0084078810d0046003c3e4927b0cda26f470d825f010e02740a88b1480470a3c1c282d48043000401a819d04be0d5c0288021185a02d48e58023029a01543e4842705164d1406381a080ab11841b5809a804700040108c2d239643c411a803500a206749f080c501464a740118133015234f41ef8c6c8047031403c859109ba18740dc4021800e000401a805100b20d5c12f8301050a012c3e49401136e334466e8c7b00420ae4213814d0ce20a2c19181170c2a0a240f9809e8043000402c804b28020a143e48cd1136e337463d8023137a2f249f080c50c3a008409980e52301008642a8cdd0042019a028c001212e0a143e489b719a2337463d802300a20ae433881a126dd014614287c919a226dc66e8c7b00460c045c389bd1792323c247835704be168c9f080c50a3a0f641448ea9040208ac487805103d6086c14582a70db6342c17e81f517a501465c390bb1b720b8402a40238cda008c7f640358002097c09d804501be00d404889870f9208b402892a907c203f2048c285020e04043e440358002011406f8035130e1f2411680c700c30684048829a806b168c06f813b06020a1414783e10f92204463a89b7136a19d433b803519ba2e741448c7b101e01840bf40df8002011409d825f06ae037c0708c2d130e0ec43e48149136e109c647904f21e63cd2070c00101be0d5c022813b050a1f240a4816701ed037e00082f72046049c69983df01c21f2440889bd0cd22f242e0880f090e0a2c07780c721e2037a083c277020d04460c383830499043612683850451042e0c3838d045104260b98000820f0a0c408401b80363f82082caf5070a2ab2081caa9070a2bc2080c001000e32644df896d136e23946478cdd000a04ec01f8c7b01fa42ec7548b8704120cf446e8271071e0d8418f83e10e7903f6002939f16160fd4583881106ba3baa07dccd102ce008c1c689ea81f309b41d34013936e26f45e4801281ef001c12f8357000a04ec1c788dd11c21f2444889b7137e323c4b680f7065a2e1c85d81e119da3aa410440f7800242d41d883c10fed03d6566838315f503ae9a080eb101d03c657d8385156503b60b78e6f056103ae33a853481cb138c78d40e3959a0e3455940e18002172404f910d0a2a3cc206fd3e10c3a2764093823f0b8211b40d08fdb0e390316961937c813326dc6478c3f018a466c1d88098818f26dc61f80c517f2031a06ec7670eba2da206dc0c702ce282a06cc0070f9626dc61f8c930a56163a066c00714a23f5c94593431b7e0332062c9ff0189035e6158d78819f18841df40cd888a0212064c07f013d03160628b08818f33440118b0f02862d6a062c143166d030e10c869680a3014457d40c180022c245858621233638cc6f740bb80fe062a059ca17005a2cda045c08b03f5004627f8000801f425c000400580020014008800f0516086c05987cb1862310c40689bd07be09dc10a867b179207ec05b837106e6368c11f8d3d055a083c11a80bd061102ce0028011001e0a2c038805d030101c66218214801f004406a80050516086c00787cb101a30c44de89b507be09dc1f18bc900d601f40fd82c117f6209c89c891d063a1f2c4db88550dc60a04473406b833a02a4141400f80020044002806b05e613a40cd800f0fa626f45e4805d068901ae008821b000a01c4000819d051602d41fe880d050601ac01b807780ca01da02ec0011eee01ec1fe402b8002472c616401780020ddc6d18577004a08d487893e10d124a0469e8d5f1432151c7bd81b88023005c015801100ba001405987cb136e30fc0318143168a0e7459b40b380023ddc1fe807f00f64d140c587cb101a09cc33d8a03028501ee230807f0eee062c04d401780ba005c0d0934500f60ec44278b91266d01ee002805d002e000461692f901660f840018afe802f00040158005002e07b41e88c2d008f0684000807b25f20f7c7d283f8802f0004002805d002200ac00b83fd09de011c3e589b7137a26d461f8c8f1c362f2403181a1015b4d149a3923126de4be484490b7083a0d2c053c30323dd011e2a38017008e15849a280a70e9a14346728001037204846af9163069d029e000856108ba011c2a380170e26146c26f8f15000202ec9a2936f25f20f943e689b7137a30fc6478bc900c618441a783b10fee0c0c34180a715a62da47e480ac814f3bdc1708b34802f000434f857d05e60e6c00b83fd0f9613bc23089b7137e323c66c92d701361d343fa87f70772240204dc0011cd20b94386402b80221f344df8cd119b200ac13a904f02ce44ac011402b800200443e689b7187e067402e8005016a) (ReplayFast.packedGroup 6 0x34166402181ae285a006c00d0c6a0082006ce8f001900860038c3f19ba36fc2228005072a00843b0913f213e030c0424021987e33746df8ad300422c042228cdd048e1b6c60b8ed7237611cc120402d93fe2ccc0118b3715ea1f2c72e8761136e26f44da8cdd191e239470d8b9d0fee001c8fa803280570004009800522ce067400f803f0f9226dc4df8cdd191e25b4016802b0076001c0028395141e2d5c9298b631b72154c6c58bef011e1ac201dc28518f618ac9f5800d80420032015c02b164e2c8c8348e5c805b001c3e489bd1c3600141ca89ff158e2ccc0118b1b16620aa459b851f0ec2076c3188697227d007e00083c307da0f3408f840f03ca02ac1d7801f012e0d3c0bd80ee802700040029167026a0114009820b07861f244db8cdd187e025c16580d306aa083c148401b8c4215ac00283950f923a3c70a89b7141e2c8c2208c3f191e01a43b491ac802700040038045000a459c09a825f072a1f244db89bd19ba30fc6478e1b0022294447b92b91af218d43198697019a0b148d7935516c500463f58004801b324c72382c9000a0e543b5844501b1002604b8005802600340088005001200e4016801b02161f244db89bd187e323c70d8063211242dc5f7814303424be49b7841d1962029a01ccac7071a2ab201ac00107fa07b4023402d800a2aa41c68ac280231f2400880050012004c7ba800d005a042c04c807c805b1f2400080050012003400880131eea368c0ce802d01c6042c4db80c707f630fc0d0808d010500b600080b507fa02a44d98c33241500ae562838315e5008e9758ac680432c041c18ad2802700040048013007e016c002811108d204ec008800d00560194010869f004600e43e48383136e2bd44f98b0115e62bdc6478cb10ba20b82011c00103de12b479385cf01a20bc45d18f50804300240098005022211a407a87c9006a02ba009c01300220084006802d016e07ec13e8fed137a19ec5e481a100460d12016cfed05a60f7c035401380220084009800d016e019c01687c9136e30fc64780630046050c06040238ac2008a016c0110042004c00680b700ce158409d8a17166e00b4011c1a10a8e4d1467281208043000491683fc802700440068009002600843e489b7187e018c1fd805f0105008659b8b5b081a2d12009c0012046276409382f7086e194c1ef820718d617b2008c009000a0044009401b95720e3456940118002004434f800d00120014180828900360ae405b853902220a3c16683830095006e14484a90f9226d466b89bd179226dc66e85690036323c85b8058802300240028013001a00443e4828505720a2433881171fd9004609d800d0546002400287c9136e26f44da8c3f191e2f245ce8011022203d4076808d01d6013c0bf40118f9226f45e4902307be2044334902307be203c190817e801b000400480050022015c0858f7700420ff4011800d0f9226dc4de8c8f10aa386c5e4807f08a21184277806500f60a7c9a292f926de4d1c1f283e321120a3489f91ef07760e648f48a12801b000432785d711d21584260800d224a3d5c11788350699008e0008021000a00240088f7707fa118408580e3004600ec3e480fb0b22096201dc7c90002008400280090022008c0718f7707fa042c07d929700e62e8c04193451b9e280a011c00101c63dd47bb83fd0216008c3e480fb00ed008e02680368043002400280110027042c981838d05f10046004802100b6004c008806f05f60004004802100b6004c00887c9136e323c0ce8065216a02d44358e68802700040f781b08023004417d813b00121f2406d8012804302c4000400984be001401d8051045a002408287c9136e26f46478e1b24f6008485b8ea91796419c3c8803d17de27cc40781610e5a0af43dd402182060012004c13b004200ec0288023001e1a7c12f800900731f244de8bc9136a335c01c89171d52014c0d5906700822bda029cb27269e4a1c5a287a52326100a01ccb1516162bc458387911cfe203a004c0210076008c004802ba68a4be49a7800318b5002600085cf046a07bc01587770e1a143c28a84570da20d7c00482ab0071008e00080510076008434f825f000a0c04147802305120114166822d00c2012e3e489b719ba31ec00387c9009626d45c88e6f07c226dc64790b7173a3374754817f109a1b6c8d281c10c9a2272028c03b0042097c00281090046014c043934500a21f2414f89bd17924d1c5c881ab0082058a028c001046a0d4407f85c3019239d201dc00104be0d5c01d805500a2035410d81fb0082425c105405180020154028803b185a472c1d8806708ba15fc78a406789de1f244db89bd136a026461f8c8f1c362f240d08063015a0a7a02ac00100a200ec61683cf23960f4487882350042081400b93e125b24f4c8388d3d001203140db93cd080a286420083ff08da14fc36a87c90a1626f404c8bc9055d0146000803b185a472c1e883b106ae008434f825f00a6118402a809b0e9a44fc06a820b05ce010410d403b80420c0401d82890f9226dc4de89b519ba335c63d8051057215a4030801b83d61b6c00d40618f9226f45e489b7191e30fc4da91e500b3337463d8c8f069600a417080f916c5014614487c9137a2f244db8cdd06ae097c9f080c5014614742ea805103d6082c1458fed05220b4c75491850386)) (q (ReplayFast.packedGroup 6 0x7c00487910cc6007c000823b001200143c88c430392001c0c08011003600ca003c001000617f4011804300b6034c1d880491a8a039a002c001003e0024003823b0016019400680051cf204e2002c001003e000c002879102ca039c310930500ca00b40e8873313661fac20c84d119ee203c00a814505c224744e689cf138e135470f8e1b11d618247e48eff0d150036015804c8017000400180870086016c02080e701a60ec421a856b0c42346c8cd40098002000c00f8005000e05943c881a10bfa06b4118800b03a200340d3880d1d5a25fc70f8c8f133e4be48fa8eff1dd21ecc7358ef7057a0024480400d800206840038165001a04e400985ae801b0004001801f0476001c0058165034206b411881c900ee004403e400b8002007c001800702ca06840d68231039208ec01184d1002604e4005800c80270004001801f000a17f40d682670dc63c2c824868f12fd002e02d801d0066005a003c001003e000c3c8823b000e002c0d38019035a1b8c009802183a23ab40d2880c8027000400185fd004602e404480128033002c007c7eb0002007c0c881a68017007c0018001000e002c3c8823b001e17f400c80e7235a203c4e683df1c3e0dc411f8292803300ac05d804e801f000400f800700161e4411d866300ba02dc01f80bc800f000400f800300161e4411d82f301ce008409c8019034206b400781a7004a134401181d11d5a25fc70f8c8f133e1fd48fa8eff000d0096833801e801f025c0008003000a007c11d800b003206840d6800f04ce1b8c01081390d3e123c3c884d1218a4be401a802904021a3c277892d133a325200cc00300020062010c001004a069c00f80010149002e00f80010f2207246218001039200840d0801f000600043c885fd035a002c2d74021803e000401081a703921e440138001000608ec22f8075006e171445b854b03a2017c5228615048e1d345d1883f0525008600f8001033a08ec3c880b5009e00840178379101900be74b80a88043000400f81c90f2200dc013401f8002068a009c12501cd004600f803b00a60142006ce93034d002e000800500061b8c073862b1b72203c4e7898f0e86326414e839f028a12bc67e40078012001c6ed400980060014319863502c1001e34286830455001600081b2800705c4000c00d0002000c08687cf137a2f240058005004609ea001c00b00060034002801f0076008401f907126e63422001c00100160024008827f053201c433d808a80030004003800b001a00fc002801f004600847ba803b20e24dcc02c4001800e00242be800b001a00140118f7507da000400885a10005001e002801126de001c0958002800f00443e589b7191e30fc0058005072a008c0048045000e004c310856b233646b4017818901ba00f2003c00b000a00e400887cb004626f45e4800909624b944df8cd9136e323c00683950b8600cc02582b700fe00c4032804725ae1d3472387f70c4e18940034039807200440018005268a19aa001c003168900e601c800b0afa0034002801f004600ec028c021007e025201cc00b00224be41ef80008027018459b400180220034002801f004600ec010837306e2028401c801b009e11448eb801300aa00040ce89ba8067170c0258450803701fc00d8032808b26f45e4800d000a0e541998ab6805f15ac16d400b80c607ac36d800b043a0984002839504363fb414582d30f92309c0e189b7137a14b45e48d0b1b8a00bc419400b80c60024002828b00ce1a7c005804500d201b2022c051008a193c02b400b80160b9a034c063001a042c0c381eb000a0e543e5880d181e26f433f824717920c4a033c07100c700240088fdb14a200141ca87c9227e26dc66e8c8f10aa31ec47b86250c4e018a01cc00d000a0e5401c815480c7001c0cb82bb16c23f5c8f4400380062d0a030c00316690006074800080bf254c000405b985a000202cc3750001015e0f9800080ab043c000405386ce0002028c9050001013e1fe8000809b3bec000404b9cca0002023ce690001011604f8000808743c40004007800e1a5a020cba1000100fe6d18000807b001c314403b879a0002019d047000100b6793800080573ddc0004023985e0002010c34f0001007e1e18000803b0f3c000401b846e0002009c22f000100360008005078600341a780d3185a459c009821d001200741b380110419004e0008005078600341a780d3185a459c004801306ce1f244db8c3f224e00440fe40138002002400283c322ce04ec06787c902ce077a006c001000a459c009800d04c2061c0f5821b043a00242b5801b03de0d9c088803f049a1f2c02d820b058626dc4da826927f24de466e80d30eca47d40b481610b9e032c0fd401b800200240028013001a459c10e821b072a085413e819d017e007c126400d8002004c0029167027600ac1b3803f001a02cc00d800713fe2b1c59980230085003600380010026001401583670d3e459c1ca802d0f9226dc4de8cdd187e323c5e48021001a2d8c5f780331b161fd431481930ff607e2019c007000200148b3801300561a7c1b3802d0c6a003457e803f0f9226d45b191f5136e323c5f78acf07062c8c66e8021173a26f45e48e1b072a00cc89f803d0d2d00ce3b480f30ec60fa4971400d8002004c002802b06ce00fc8b3869f005a1f244db8cdd0042) (ReplayFast.packedGroup 1 0x1003e000c11d8791001200140d38007035a002c0118020801700040d38e9309a1001e00780058002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2460512 : (runProg 6 (evenMask 217) (s2460512,get4 s2460512 0) p2460512).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h51 h52 h58 h59 h61 h63 h64 h92 h96 h115 h120 h122 h125 h191
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2460512 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u125 Z3187 125),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z808 1),Z3918,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u96 Z1617 96),Z2287⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z3443,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z984,Z3994,Z984,Z984⟩,Z1773,(R u63 Z2398 63)⟩,⟨⟨Z468,Z3632,Z468,Z468⟩,⟨Z1163,(R Z4073 u120 120),Z1163,Z1163⟩,(R u6 Z1924 6),Z2580⟩,⟨⟨(R Z628 u69 69),Z3787,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1383,Z2124,Z2797⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3311 u120 120) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z868,Z3936,Z868,Z868⟩,(R u1 Z1650 1),Z2335⟩,⟨⟨(R u71 Z311 71),Z3501,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1027 u5 5),Z4012,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R (R Z1824 u44 44) u52 52),Z2437⟩,⟨⟨Z504,Z3666,Z504,Z504⟩,⟨(R u57 Z1231 57),Z4105,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u7 Z1965 7),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R u70 Z668 70),Z3829,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1440,(R Z2169 u122 122),(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3351,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z900,Z3956,Z900,Z900⟩,Z1704,Z2358⟩,⟨⟨(R u1 Z376 1),Z3547,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1071 6),Z4033,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1848,Z2471⟩,⟨⟨Z532,Z3718,Z532,Z532⟩,⟨(R Z1292 u58 58),Z4125,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z2005,(R Z2721 u61 61)⟩,⟨⟨(R u7 Z704 7),Z3864,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1502 u32 32),(R (R Z2222 u105 105) u123 123),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3410,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z952,Z3974,Z952,Z952⟩,Z1736,Z2378⟩,⟨⟨Z434,Z3586,Z434,Z434⟩,⟨(R u7 Z1116 7),Z4053,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1884,(R u57 Z2497 57)⟩,⟨⟨(R Z574 u92 92),Z3756,(R Z574 u92 92),(R Z574 u92 92)⟩,⟨Z1334,Z4148,Z1334,Z1334⟩,Z2048,Z2764⟩,⟨⟨(R Z760 u32 32),Z3900,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u63 Z1547 63),Z2265,(R (R Z3104 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3210 u122 122),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z824 65),Z3922,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1629 96),(R Z2301 u61 61)⟩,⟨⟨(R u7 Z292 7),Z3469,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z996,Z3998,Z996,Z996⟩,(R Z1795 u115 115),Z2409⟩,⟨⟨Z477,Z3641,Z477,Z477⟩,⟨(R Z1184 u32 32),Z4079,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u70 Z1938 70),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u6 Z641 6),Z3801,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1390,(R (R Z2140 u44 44) u58 58),(R Z2803 u120 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3320,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z875,Z3942,Z875,Z875⟩,(R u1 Z1659 1),Z2340⟩,⟨⟨Z315,Z3510,Z315,Z315⟩,⟨Z1039,Z4018,Z1039,Z1039⟩,Z1830,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z512,Z3689,Z512,Z512⟩,⟨Z1269,Z4110,Z1269,Z1269⟩,(R u7 Z1973 7),Z2693⟩,⟨⟨(R u70 Z676 70),Z3835,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1452 u61 61),Z2188,(R (R (R Z2853 u115 115) u120 120) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3373,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u51 Z911 51),Z3960,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1715,Z2362⟩,⟨⟨(R u1 Z386 1),Z3566,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1077 6),Z4038,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1852,Z2476⟩,⟨⟨(R Z549 u44 44),Z3724,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1312,Z4130,Z1312,Z1312⟩,Z2017,(R u125 Z2734 125)⟩,⟨⟨(R u71 Z720 71),Z3874,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1511 96),Z2253,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3417,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z959,Z3980,Z959,Z959⟩,Z1744,Z2382⟩,⟨⟨Z443,Z3595,Z443,Z443⟩,⟨(R u7 Z1126 7),Z4058,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1895,(R u57 Z2505 57)⟩,⟨⟨(R Z579 u92 92),Z3760,(R Z579 u92 92),(R Z579 u92 92)⟩,⟨(R Z1346 u59 59),(R Z4158 u120 120),(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u57 Z2067 57),Z2768⟩,⟨⟨(R u96 Z775 96),Z3904,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u63 Z1553 63),Z2269,(R u125 (R u121 Z3148 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z847,Z3926,Z847,Z847⟩,(R u96 (R Z1636 u92 92) 96),(R u125 Z2316 125)⟩,⟨⟨(R u7 Z297 7),Z3473,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1002 u92 92),Z4002,(R Z1002 u92 92),(R Z1002 u92 92)⟩,Z1800,Z2419⟩,⟨⟨Z484,Z3652,Z484,Z484⟩,⟨(R u96 Z1194 96),Z4083,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u70 Z1946 70),(R u51 Z2606 51)⟩,⟨⟨(R u6 Z648 6),Z3810,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1398 u32 32),Z2154,(R u63 (R u51 Z2811 51) 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3327,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z882,Z3946,Z882,Z882⟩,(R u65 Z1679 65),Z2345⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3517,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1054 u69 69),Z4023,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1837,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z521,Z3703,Z521,Z521⟩,⟨Z1274,Z4115,Z1274,Z1274⟩,(R u7 Z1978 7),(R (R Z2698 u115 115) u120 120)⟩,⟨⟨(R u7 Z688 7),Z3841,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1481,(R (R Z2195 u44 44) u59 59),Z2875⟩⟩,⟨⟨⟨Z163,Z3380,Z163,Z163⟩,⟨Z925,Z3964,Z925,Z925⟩,Z1721,Z2367⟩,⟨⟨(R u65 Z405 65),Z3572,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1093 70),Z4043,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1869,Z2483⟩,⟨⟨(R Z553 u44 44),Z3739,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R (R (R Z1319 u89 89) u92 92) u122 122),(R Z4136 u120 120),(R (R (R Z1319 u89 89) u92 92) u122 122),(R (R (R Z1319 u89 89) u92 92) u122 122)⟩,Z2025,Z2755⟩,⟨⟨(R u71 Z727 71),Z3878,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1519 96),Z2257,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3427,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z973 u52 52),Z3984,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1748,(R u63 Z2388 63)⟩,⟨⟨Z451,Z3602,Z451,Z451⟩,⟨(R u71 Z1139 71),Z4063,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1909 6),Z2548⟩,⟨⟨Z596,Z3775,Z596,Z596⟩,⟨(R (R (R Z1370 u89 89) u92 92) u123 123),(R Z4163 u120 120),(R (R (R Z1370 u89 89) u92 92) u123 123),(R (R (R Z1370 u89 89) u92 92) u123 123)⟩,(R u57 Z2076 57),Z2777⟩,⟨⟨Z787,Z3908,Z787,Z787⟩,(R u96 Z1563 96),Z2273,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3302,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z858,(R Z3932 u120 120),Z858,Z858⟩,Z1640,Z2331⟩,⟨⟨(R u71 Z303 71),Z3488,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1013,(R Z4008 u120 120),Z1013,Z1013⟩,(R (R Z1820 u44 44) u52 52),(R Z2432 u127 127)⟩,⟨⟨Z496,Z3658,Z496,Z496⟩,⟨(R u57 Z1223 57),Z4088,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1951 70),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨Z656,Z3823,Z656,Z656⟩,Z1430,(R (R Z2164 u105 105) u122 122),(R u63 Z2815 63)⟩⟩,⟨⟨⟨Z88,Z3335,Z88,Z88⟩,⟨Z892,Z3950,Z892,Z892⟩,Z1695,Z2353⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3524,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1063 6),(R Z4028 u120 120),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1844,Z2467⟩,⟨⟨Z526,Z3712,Z526,Z526⟩,⟨Z1281,Z4120,Z1281,Z1281⟩,(R u71 Z1997 71),Z2706⟩,⟨⟨(R u7 Z697 7),Z3860,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1490,(R (R Z2217 u105 105) u123 123),(R Z2883 u64 64)⟩⟩,⟨⟨⟨Z189,Z3386,Z189,Z189⟩,⟨(R Z947 u115 115),Z3970,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1727,Z2372⟩,⟨⟨Z427,Z3578,Z427,Z427⟩,⟨(R u70 Z1102 70),Z4048,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1878 u5 5),Z2487⟩,⟨⟨Z560,Z3749,Z560,Z560⟩,⟨Z1323,Z4142,Z1323,Z1323⟩,Z2035,Z2759⟩,⟨⟨Z735,Z3896,Z735,Z735⟩,Z1525,Z2261,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3436,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z977 u52 52),Z3988,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u51 Z1754 51),Z2393⟩,⟨⟨Z459,Z3611,Z459,Z459⟩,⟨(R u71 Z1150 71),Z4068,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1918 6),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z610,Z3782,Z610,Z610⟩,(R (R Z1374 u89 89) u123 123),(R u57 Z2083 57),Z2786⟩,⟨⟨(R u1 Z800 1),Z3912,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1572,Z2277,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u125 Z3192 125),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z811 1),Z3919,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1622 96),(R Z2297 u61 61)⟩,⟨⟨(R u7 Z285 7),Z3445,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z987,Z3995,Z987,Z987⟩,Z1774,(R u63 Z2399 63)⟩,⟨⟨Z469,Z3633,Z469,Z469⟩,⟨Z1167,Z4074,Z1167,Z1167⟩,(R u6 Z1925 6),Z2583⟩,⟨⟨Z633,Z3789,Z633,Z633⟩,Z1384,Z2126,(R Z2800 u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3317,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z870,Z3939,Z870,Z870⟩,(R u1 Z1653 1),Z2336⟩,⟨⟨(R u71 Z312 71),Z3505,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1031,Z4015,Z1031,Z1031⟩,(R (R Z1825 u44 44) u52 52),Z2439⟩,⟨⟨Z506,Z3668,Z506,Z506⟩,⟨(R u57 Z1232 57),Z4106,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u7 Z1967 7),Z2687⟩,⟨⟨(R u70 Z670 70),Z3830,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1442,Z2170,(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3352,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u51 Z902 51),Z3957,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1705,Z2359⟩,⟨⟨(R u1 Z377 1),Z3550,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1073 6),Z4034,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1849,Z2472⟩,⟨⟨Z533,Z3719,Z533,Z533⟩,⟨(R Z1293 u58 58),Z4127,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z2011,(R Z2722 u61 61)⟩,⟨⟨(R u7 Z706 7),Z3866,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1508 96),Z2250,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3412,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z953,Z3975,Z953,Z953⟩,Z1741,Z2379⟩,⟨⟨Z437,Z3589,Z437,Z437⟩,⟨(R u7 Z1118 7),Z4054,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1886,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R Z576 u92 92),Z3757,(R Z576 u92 92),(R Z576 u92 92)⟩,⟨Z1339,(R Z4149 u120 120),Z1339,Z1339⟩,(R Z2060 u120 120),Z2765⟩,⟨⟨(R Z763 u32 32),Z3901,(R Z763 u32 32),(R Z763 u32 32)⟩,(R u63 Z1549 63),Z2266,(R u125 (R u121 Z3136 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u63 Z3231 63),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z830 65),Z3923,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1633 96),(R Z2302 u61 61)⟩,⟨⟨(R u7 Z293 7),Z3470,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z998 u92 92),Z3999,(R Z998 u92 92),(R Z998 u92 92)⟩,(R Z1797 u115 115),Z2412⟩,⟨⟨Z478,Z3644,Z478,Z478⟩,⟨(R Z1187 u32 32),Z4080,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u70 Z1940 70),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u6 Z642 6),Z3803,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1391,(R (R Z2141 u44 44) u58 58),Z2806⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3321,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z876,Z3943,Z876,Z876⟩,Z1661,Z2341⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3512,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1043,Z4020,Z1043,Z1043⟩,Z1831,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z513,Z3690,Z513,Z513⟩,⟨Z1270,Z4111,Z1270,Z1270⟩,(R u7 Z1974 7),(R (R Z2694 u115 115) u120 120)⟩,⟨⟨(R u70 Z677 70),Z3837,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1453 u61 61),(R (R Z2191 u44 44) u59 59),(R (R (R Z2854 u115 115) u120 120) u127 127)⟩⟩,⟨⟨⟨Z141,Z3375,Z141,Z141⟩,⟨(R u51 Z913 51),Z3961,(R u51 Z913 51),(R u51 Z913 51)⟩,Z1716,Z2363⟩,⟨⟨Z391,Z3568,Z391,Z391⟩,⟨Z1079,Z4039,Z1079,Z1079⟩,Z1858,Z2477⟩,⟨⟨(R Z550 u44 44),Z3733,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R (R Z1316 u89 89) u92 92),Z4132,(R (R Z1316 u89 89) u92 92),(R (R Z1316 u89 89) u92 92)⟩,Z2019,(R Z2749 u113 113)⟩,⟨⟨(R u71 Z721 71),Z3875,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1512,Z2254,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3422,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z962,Z3981,Z962,Z962⟩,Z1745,Z2383⟩,⟨⟨Z446,Z3596,Z446,Z446⟩,⟨(R u7 Z1127 7),(R Z4059 u120 120),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1901 u69 69),(R u57 Z2506 57)⟩,⟨⟨Z580,Z3761,Z580,Z580⟩,⟨(R Z1347 u59 59),Z4159,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u57 Z2070 57),Z2770⟩,⟨⟨(R u96 Z777 96),Z3905,(R u96 Z777 96),(R u96 Z777 96)⟩,(R Z1555 u32 32),Z2270,(R u125 (R u121 Z3149 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z849,Z3929,Z849,Z849⟩,(R u96 Z1637 96),(R Z2324 u105 105)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3477,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1003 u92 92),Z4005,(R Z1003 u92 92),(R Z1003 u92 92)⟩,Z1803,Z2421⟩,⟨⟨Z490,Z3653,Z490,Z490⟩,⟨(R u96 Z1200 96),Z4085,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u70 Z1947 70),(R u51 Z2607 51)⟩,⟨⟨(R u6 Z650 6),Z3813,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1400 u32 32),Z2156,(R u51 Z2812 51)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3328,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z884,Z3947,Z884,Z884⟩,(R (R Z1687 u105 105) u113 113),Z2346⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3519,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1055 u69 69),Z4024,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1839,Z2463⟩,⟨⟨Z522,Z3707,Z522,Z522⟩,⟨Z1275,Z4116,Z1275,Z1275⟩,(R u71 Z1988 71),Z2700⟩,⟨⟨(R u7 Z691 7),Z3854,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1486,(R Z2196 u59 59),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨Z164,Z3382,Z164,Z164⟩,⟨Z926,Z3965,Z926,Z926⟩,Z1722,Z2368⟩,⟨⟨Z421,Z3574,Z421,Z421⟩,⟨(R u70 Z1095 70),(R Z4044 u120 120),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1874 u5 5),Z2484⟩,⟨⟨Z554,Z3742,Z554,Z554⟩,⟨(R (R Z1320 u89 89) u122 122),Z4137,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z2028,Z2756⟩,⟨⟨(R u71 Z729 71),Z3879,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1520 96),Z2258,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3432,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z974 u52 52),Z3985,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u51 Z1749 51),Z2389⟩,⟨⟨Z453,Z3606,Z453,Z453⟩,⟨(R u71 Z1142 71),Z4065,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1912 6),Z2551⟩,⟨⟨Z599,Z3776,Z599,Z599⟩,⟨(R (R (R Z1371 u89 89) u92 92) u123 123),Z4165,(R (R (R Z1371 u89 89) u92 92) u123 123),(R (R (R Z1371 u89 89) u92 92) u123 123)⟩,(R u57 Z2078 57),Z2778⟩,⟨⟨Z792,Z3909,Z792,Z792⟩,(R u96 Z1565 96),Z2274,Z3178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u96 Z3303 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z860,Z3933,Z860,Z860⟩,(R u1 Z1644 1),Z2332⟩,⟨⟨(R u71 Z308 71),Z3489,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1019,Z4009,Z1019,Z1019⟩,(R Z1821 u44 44),(R Z2433 u127 127)⟩,⟨⟨Z498,Z3661,Z498,Z498⟩,⟨(R u57 Z1225 57),Z4102,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1952,(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨(R u70 Z661 70),Z3826,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1431,(R (R Z2166 u105 105) u122 122),(R u63 (R u51 Z2817 51) 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3337,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z894,Z3951,Z894,Z894⟩,Z1698,Z2354⟩,⟨⟨Z368,Z3531,Z368,Z368⟩,⟨(R u6 Z1065 6),Z4029,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1845,Z2468⟩,⟨⟨Z527,Z3713,Z527,Z527⟩,⟨Z1283,Z4121,Z1283,Z1283⟩,(R u71 Z1999 71),Z2707⟩,⟨⟨(R u7 Z700 7),Z3861,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1491,(R (R Z2219 u105 105) u123 123),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨Z190,Z3388,Z190,Z190⟩,⟨(R Z949 u115 115),(R Z3971 u120 120),(R Z949 u115 115),(R Z949 u115 115)⟩,Z1730,Z2374⟩,⟨⟨Z428,Z3579,Z428,Z428⟩,⟨(R u70 Z1103 70),Z4049,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1879,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z562,Z3750,Z562,Z562⟩,⟨Z1327,(R Z4143 u120 120),Z1327,Z1327⟩,Z2038,Z2760⟩,⟨⟨Z739,Z3897,Z739,Z739⟩,Z1526,Z2262,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3437,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z978,Z3991,Z978,Z978⟩,(R u51 Z1760 51),(R u63 Z2394 63)⟩,⟨⟨Z460,Z3613,Z460,Z460⟩,⟨(R u71 Z1153 71),Z4069,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1920 6),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z613,Z3783,Z613,Z613⟩,Z1377,Z2086,Z2787⟩,⟨⟨(R u1 Z802 1),Z3915,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1586 u127 127),Z2278,(R (R Z3183 u58 58) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3198,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z814,Z3920,Z814,Z814⟩,(R u96 Z1623 96),(R Z2299 u61 61)⟩,⟨⟨(R u7 Z286 7),Z3446,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z990,Z3996,Z990,Z990⟩,Z1777,(R u63 Z2401 63)⟩,⟨⟨Z472,Z3635,Z472,Z472⟩,⟨Z1170,Z4075,Z1170,Z1170⟩,Z1926,Z2586⟩,⟨⟨(R u6 Z635 6),Z3791,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1385,Z2135,(R Z2801 u120 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3318,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z872,Z3940,Z872,Z872⟩,(R u1 Z1655 1),Z2337⟩,⟨⟨(R u71 Z313 71),Z3508,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1032,Z4016,Z1032,Z1032⟩,Z1827,Z2444⟩,⟨⟨Z507,Z3670,Z507,Z507⟩,⟨(R u57 Z1234 57),Z4108,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1968 7),Z2688⟩,⟨⟨(R u70 Z673 70),Z3831,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1450 u61 61),Z2181,(R u63 (R u51 Z2823 51) 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3353,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u51 Z905 51),Z3958,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1707,Z2360⟩,⟨⟨(R u1 Z379 1),Z3563,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1074 6),Z4036,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1850,Z2473⟩,⟨⟨Z538,Z3721,Z538,Z538⟩,⟨(R Z1294 u58 58),(R Z4128 u120 120),(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2014,(R Z2724 u61 61)⟩,⟨⟨(R u71 Z714 71),Z3868,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1509 96),Z2251,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3413,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z954,Z3976,Z954,Z954⟩,Z1742,Z2380⟩,⟨⟨Z440,Z3591,Z440,Z440⟩,⟨(R u7 Z1120 7),Z4055,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1889,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R Z577 u92 92),Z3758,(R Z577 u92 92),(R Z577 u92 92)⟩,⟨(R Z1344 u59 59),Z4150,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R Z2061 u120 120),Z2766⟩,⟨⟨(R u96 Z771 96),Z3902,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u63 Z1550 63),Z2267,(R u125 (R u121 Z3137 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3924,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u96 (R Z1634 u92 92) 96),(R u125 Z2305 125)⟩,⟨⟨(R u7 Z294 7),Z3471,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z999 u92 92),Z4000,(R Z999 u92 92),(R Z999 u92 92)⟩,(R Z1798 u115 115),Z2413⟩,⟨⟨Z480,Z3645,Z480,Z480⟩,⟨(R Z1189 u32 32),Z4081,(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R u70 Z1941 70),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u6 Z644 6),Z3805,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1395,(R Z2142 u58 58),(R u51 Z2807 51)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3323,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z878,Z3944,Z878,Z878⟩,(R u65 Z1670 65),Z2342⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3514,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1051 u69 69),Z4021,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1833,(R Z2459 u64 64)⟩,⟨⟨Z516,Z3696,Z516,Z516⟩,⟨Z1271,Z4113,Z1271,Z1271⟩,(R u7 Z1976 7),(R (R Z2695 u115 115) u120 120)⟩,⟨⟨(R u70 Z679 70),Z3839,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1454 u61 61),(R (R Z2193 u44 44) u59 59),(R (R (R Z2857 u115 115) u120 120) u127 127)⟩⟩,⟨⟨⟨Z161,Z3376,Z161,Z161⟩,⟨(R u51 Z916 51),Z3962,(R u51 Z916 51),(R u51 Z916 51)⟩,Z1718,Z2365⟩,⟨⟨(R u65 Z396 65),Z3569,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1086 70),Z4040,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1860,Z2480⟩,⟨⟨(R Z551 u44 44),Z3735,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R (R (R Z1317 u89 89) u92 92) u122 122),Z4133,(R (R (R Z1317 u89 89) u92 92) u122 122),(R (R (R Z1317 u89 89) u92 92) u122 122)⟩,Z2022,Z2753⟩,⟨⟨(R u71 Z723 71),Z3876,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1513,Z2255,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3424,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z965,Z3982,Z965,Z965⟩,Z1746,(R u63 Z2385 63)⟩,⟨⟨Z448,Z3598,Z448,Z448⟩,⟨(R u7 Z1129 7),Z4060,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1902 u69 69),Z2541⟩,⟨⟨Z586,Z3762,Z586,Z586⟩,⟨(R Z1348 u59 59),Z4160,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u57 Z2072 57),Z2771⟩,⟨⟨(R u96 Z781 96),Z3906,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u96 Z1561 96),Z2271,(R u125 (R u121 Z3150 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z854,Z3930,Z854,Z854⟩,(R u96 (R Z1638 u92 92) 96),Z2329⟩,⟨⟨(R u71 Z301 71),Z3481,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1004,Z4006,Z1004,Z1004⟩,Z1806,(R Z2429 u127 127)⟩,⟨⟨Z493,Z3654,Z493,Z493⟩,⟨(R Z1212 u120 120),(R Z4086 u120 120),(R Z1212 u120 120),(R Z1212 u120 120)⟩,(R u70 Z1949 70),(R u51 Z2610 51)⟩,⟨⟨(R u6 Z651 6),Z3816,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1428,Z2158,(R u51 Z2813 51)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3331,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z886,Z3948,Z886,Z886⟩,Z1693,Z2348⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3521,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1056 u69 69),Z4025,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1841,Z2464⟩,⟨⟨Z524,Z3708,Z524,Z524⟩,⟨Z1277,Z4118,Z1277,Z1277⟩,(R u71 Z1991 71),Z2703⟩,⟨⟨(R u7 Z694 7),Z3858,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1487,Z2205,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨Z187,Z3384,Z187,Z187⟩,⟨Z929,Z3966,Z929,Z929⟩,Z1724,Z2369⟩,⟨⟨Z424,Z3575,Z424,Z424⟩,⟨(R u70 Z1097 70),Z4045,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1875 u5 5),Z2485⟩,⟨⟨Z555,Z3743,Z555,Z555⟩,⟨(R (R Z1321 u92 92) u122 122),Z4138,(R (R Z1321 u92 92) u122 122),(R (R Z1321 u92 92) u122 122)⟩,Z2033,Z2757⟩,⟨⟨(R u71 Z730 71),Z3881,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1522 96),Z2259,Z3095⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3433,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z975 u52 52),Z3986,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1751,(R u63 Z2390 63)⟩,⟨⟨Z454,Z3608,Z454,Z454⟩,⟨(R u71 Z1144 71),Z4066,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1914 6),Z2560⟩,⟨⟨(R Z601 u5 5),Z3778,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R (R Z1372 u89 89) u92 92) u123 123),(R u57 Z2080 57),Z2784⟩,⟨⟨(R u1 Z795 1),Z3910,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 Z1566 96),Z2275,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u96 Z3306 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z863,Z3934,Z863,Z863⟩,(R u1 Z1647 1),Z2333⟩,⟨⟨(R u71 Z309 71),Z3491,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1022,Z4010,Z1022,Z1022⟩,(R Z1822 u52 52),(R Z2434 u127 127)⟩,⟨⟨Z500,Z3663,Z500,Z500⟩,⟨(R u57 Z1226 57),Z4103,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1958,(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨(R u70 Z664 70),Z3827,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1434,(R (R Z2167 u105 105) u122 122),(R u51 Z2818 51)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3339,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z896,Z3952,Z896,Z896⟩,Z1699,Z2356⟩,⟨⟨(R u1 Z370 1),Z3545,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1067 6),Z4030,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1846,Z2469⟩,⟨⟨Z528,Z3715,Z528,Z528⟩,⟨Z1286,Z4123,Z1286,Z1286⟩,(R u71 Z2002 71),Z2712⟩,⟨⟨(R u7 Z701 7),Z3862,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1499,(R (R Z2220 u105 105) u123 123),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3390,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z950 u115 115),(R Z3972 u120 120),(R Z950 u115 115),(R Z950 u115 115)⟩,Z1731,Z2376⟩,⟨⟨Z431,Z3581,Z431,Z431⟩,⟨Z1105,Z4051,Z1105,Z1105⟩,Z1880,(R u57 Z2493 57)⟩,⟨⟨Z564,Z3752,Z564,Z564⟩,⟨Z1328,Z4144,Z1328,Z1328⟩,Z2039,Z2761⟩,⟨⟨Z746,Z3898,Z746,Z746⟩,Z1532,Z2263,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3439,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z980,Z3992,Z980,Z980⟩,(R u51 Z1763 51),Z2395⟩,⟨⟨Z463,Z3620,Z463,Z463⟩,⟨(R u71 Z1155 71),Z4070,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1921 6),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z619,Z3784,Z619,Z619⟩,Z1378,Z2117,Z2788⟩,⟨⟨(R u1 Z804 1),Z3916,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1615 96),Z2280,(R (R Z3184 u58 58) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3200,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z821 65),Z3921,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1628 96),(R Z2300 u61 61)⟩,⟨⟨(R u7 Z287 7),Z3458,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z993,Z3997,Z993,Z993⟩,Z1783,Z2404⟩,⟨⟨Z474,Z3637,Z474,Z474⟩,⟨Z1176,Z4078,Z1176,Z1176⟩,(R u70 Z1935 70),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u6 Z638 6),Z3792,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1389,(R (R Z2138 u44 44) u58 58),(R Z2802 u120 120)⟩⟩,⟨⟨⟨Z35,Z3319,Z35,Z35⟩,⟨Z873,Z3941,Z873,Z873⟩,(R u1 Z1656 1),Z2339⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3509,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1035,Z4017,Z1035,Z1035⟩,Z1828,Z2450⟩,⟨⟨Z510,Z3675,Z510,Z510⟩,⟨(R u57 Z1235 57),(R Z4109 u120 120),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1971 7),Z2689⟩,⟨⟨(R u70 Z674 70),Z3833,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1451 u61 61),Z2183,(R u63 (R u51 Z2824 51) 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3372,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u51 Z907 51),Z3959,(R u51 Z907 51),(R u51 Z907 51)⟩,Z1710,Z2361⟩,⟨⟨(R u1 Z383 1),Z3564,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1076 6),Z4037,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1851,Z2474⟩,⟨⟨Z539,Z3722,Z539,Z539⟩,⟨(R Z1295 u58 58),Z4129,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z2016,(R Z2726 u61 61)⟩,⟨⟨(R u71 Z717 71),Z3873,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1510 96),Z2252,Z3052⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3415,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z956,Z3979,Z956,Z956⟩,Z1743,Z2381⟩,⟨⟨Z442,Z3593,Z442,Z442⟩,⟨(R u7 Z1124 7),Z4056,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1890,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R Z578 u92 92),Z3759,(R Z578 u92 92),(R Z578 u92 92)⟩,⟨(R Z1345 u59 59),Z4151,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R Z2063 u120 120),Z2767⟩,⟨⟨Z772,Z3903,Z772,Z772⟩,(R u63 Z1552 63),Z2268,(R u125 (R u121 Z3138 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z845,Z3925,Z845,Z845⟩,(R u96 (R Z1635 u92 92) 96),(R u125 Z2310 125)⟩,⟨⟨(R u7 Z295 7),Z3472,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1001 u92 92),Z4001,(R Z1001 u92 92),(R Z1001 u92 92)⟩,Z1799,Z2415⟩,⟨⟨Z481,Z3651,Z481,Z481⟩,⟨(R u96 Z1191 96),Z4082,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R u70 Z1944 70),(R Z2593 u122 122)⟩,⟨⟨(R u6 Z647 6),Z3806,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1396 u32 32),(R (R Z2143 u44 44) u58 58),(R u63 Z2808 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3325,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z880,Z3945,Z880,Z880⟩,(R u65 Z1673 65),Z2343⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3515,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1053 u69 69),Z4022,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1835,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z519,Z3701,Z519,Z519⟩,⟨Z1272,Z4114,Z1272,Z1272⟩,(R u7 Z1977 7),(R (R Z2696 u115 115) u120 120)⟩,⟨⟨Z682,Z3840,Z682,Z682⟩,(R Z1475 u89 89),(R (R Z2194 u44 44) u59 59),Z2862⟩⟩,⟨⟨⟨Z162,Z3378,Z162,Z162⟩,⟨Z919,Z3963,Z919,Z919⟩,Z1720,Z2366⟩,⟨⟨(R u65 Z399 65),Z3570,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1089 70),Z4041,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1866,Z2482⟩,⟨⟨(R Z552 u44 44),Z3737,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R (R (R Z1318 u89 89) u92 92) u122 122),Z4135,(R (R (R Z1318 u89 89) u92 92) u122 122),(R (R (R Z1318 u89 89) u92 92) u122 122)⟩,Z2023,Z2754⟩,⟨⟨(R u71 Z726 71),Z3877,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1518 96),Z2256,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3425,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z972,Z3983,Z972,Z972⟩,Z1747,Z2387⟩,⟨⟨Z450,Z3599,Z450,Z450⟩,⟨(R u7 Z1130 7),Z4061,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1905,Z2547⟩,⟨⟨Z590,Z3763,Z590,Z590⟩,⟨Z1365,(R Z4162 u120 120),Z1365,Z1365⟩,(R u57 Z2074 57),Z2776⟩,⟨⟨(R u96 Z784 96),Z3907,(R u96 Z784 96),(R u96 Z784 96)⟩,(R u96 Z1562 96),Z2272,(R (R u125 Z3155 125) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z856,(R Z3931 u120 120),Z856,Z856⟩,(R u96 (R Z1639 u92 92) 96),Z2330⟩,⟨⟨(R u71 Z302 71),Z3483,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1009,(R Z4007 u120 120),Z1009,Z1009⟩,Z1812,(R Z2431 u127 127)⟩,⟨⟨Z495,Z3656,Z495,Z495⟩,⟨(R u57 Z1220 57),Z4087,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u70 Z1950 70),(R u51 Z2613 51)⟩,⟨⟨(R u6 Z653 6),Z3817,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1429,Z2161,(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3333,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z889,Z3949,Z889,Z889⟩,Z1694,Z2351⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3522,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1057,Z4027,Z1057,Z1057⟩,Z1842,Z2465⟩,⟨⟨Z525,Z3710,Z525,Z525⟩,⟨Z1280,(R Z4119 u120 120),Z1280,Z1280⟩,(R u71 Z1993 71),Z2704⟩,⟨⟨(R u7 Z695 7),Z3859,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1488,Z2214,(R Z2882 u52 52)⟩⟩,⟨⟨⟨Z188,Z3385,Z188,Z188⟩,⟨Z935,Z3969,Z935,Z935⟩,Z1725,Z2371⟩,⟨⟨Z425,Z3577,Z425,Z425⟩,⟨(R u70 Z1100 70),Z4046,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1876 u5 5),Z2486⟩,⟨⟨Z557,Z3746,Z557,Z557⟩,⟨Z1322,Z4140,Z1322,Z1322⟩,Z2034,Z2758⟩,⟨⟨(R u71 Z732 71),Z3895,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1523 96),Z2260,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3434,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z976 u52 52),Z3987,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u51 Z1752 51),(R u63 Z2392 63)⟩,⟨⟨Z457,Z3610,Z457,Z457⟩,⟨(R u71 Z1148 71),Z4067,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1915 6),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R Z602 u5 5),Z3780,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1373 u92 92) u123 123),(R u57 Z2081 57),Z2785⟩,⟨⟨(R u1 Z798 1),Z3911,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1571,Z2276,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u96 Z3309 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z866,Z3935,Z866,Z866⟩,(R u1 Z1649 1),Z2334⟩,⟨⟨(R u71 Z310 71),Z3495,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1025 u5 5),Z4011,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R Z1823 u44 44) u52 52),Z2435⟩,⟨⟨Z503,Z3665,Z503,Z503⟩,⟨(R u57 Z1229 57),Z4104,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u7 Z1962 7),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨(R u70 Z667 70),Z3828,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1439,(R (R Z2168 u105 105) u122 122),(R u51 Z2819 51)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3341,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z898,Z3955,Z898,Z898⟩,Z1701,Z2357⟩,⟨⟨(R u1 Z373 1),Z3546,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1069 6),Z4032,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1847,Z2470⟩,⟨⟨Z530,Z3716,Z530,Z530⟩,⟨(R Z1291 u58 58),Z4124,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z2003 71),Z2713⟩,⟨⟨(R u7 Z703 7),Z3863,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1500,(R Z2221 u123 123),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3408,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z951,Z3973,Z951,Z951⟩,Z1733,Z2377⟩,⟨⟨Z433,Z3582,Z433,Z433⟩,⟨Z1110,Z4052,Z1110,Z1110⟩,Z1883,(R u57 Z2496 57)⟩,⟨⟨Z566,Z3754,Z566,Z566⟩,⟨Z1333,Z4145,Z1333,Z1333⟩,Z2042,Z2762⟩,⟨⟨Z752,Z3899,Z752,Z752⟩,Z1534,Z2264,(R (R Z3103 u92 92) u123 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3441,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z981,Z3993,Z981,Z981⟩,Z1768,(R u63 Z2396 63)⟩,⟨⟨Z466,Z3627,Z466,Z466⟩,⟨Z1158,Z4072,Z1158,Z1158⟩,(R u6 Z1923 6),Z2579⟩,⟨⟨(R Z627 u69 69),Z3786,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1379,Z2122,Z2796⟩,⟨⟨(R u1 Z806 1),Z3917,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u96 Z1616 96),Z2283,(R u125 Z3186 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2460512 ok2460512)
