import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s2441140 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195173) (lf 155653) (lf 155653)) (node (lf 8412490009117514285188) (lf 126454038577176) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 13624729795) (lf 13134568226422340206660)) (node (node (lf 647175) (lf 3424585) (lf 647175) (lf 647175)) (node (lf 1417261) (lf 128657491050586) (lf 1417261) (lf 1417261)) (lf 119311039013061) (lf 1925227)) (node (node (lf 10256777031044682629126) (lf 3252619) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 11363464596172608782356) (lf 16040845519) (lf 16040911023)) (node (node (lf 2214846487) (lf 10200743943) (lf 2214846487) (lf 2214846487)) (lf 4094124085) (lf 14698504347) (lf 140754603065534))) (node (node (node (lf 873787397950718084) (lf 3457325) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005338427555) (lf 139649252048936) (lf 127005338427555) (lf 127005338427555)) (lf 125907840311491) (lf 61029808365639)) (node (node (lf 139273) (lf 3539285) (lf 139273) (lf 139273)) (node (lf 12685025453) (lf 138555109113976) (lf 12685025453) (lf 12685025453)) (lf 12175328513094859710530) (lf 1071986469458493610)) (node (node (lf 10330428896601853558792) (lf 3539325) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12752191654) (lf 1761427) (lf 17248936145)) (node (node (lf 12819095703) (lf 15301640199) (lf 12819095703) (lf 12819095703)) (lf 103916399665325) (lf 12839492371139302883356) (lf 3326211))) (node (node (node (lf 1237127) (lf 3359035) (lf 1237127) (lf 1237127)) (node (lf 89464347826477860678582280) (lf 125356808634426) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 56630151028807) (lf 57731273498697)) (node (node (lf 10403094675) (lf 3309923) (lf 10403094675) (lf 10403094675)) (lf 11879702699) (lf 630859) (lf 15906726093)) (node (node (lf 50031738707987) (lf 10200743941) (lf 50031738707987) (lf 50031738707987)) (lf 12416622761) (lf 188022327394326) (lf 206716307046456)) (node (node (lf 2617548835) (lf 12080021521) (lf 2617548835) (lf 2617548835)) (lf 8523341871) (lf 69825364418639) (lf 3293453))) (node (node (node (lf 630829) (lf 3547567) (lf 630829) (lf 630829)) (node (lf 58827831894059) (lf 119860995244116) (lf 58827831894059) (lf 58827831894059)) (lf 8486466154191170060422) (lf 15638257865)) (node (node (lf 86321931657363) (lf 3441003) (lf 86321931657363) (lf 86321931657363)) (lf 11879686313) (lf 7449747535) (lf 69826438324327)) (node (node (lf 1946378261) (lf 15301640197) (lf 1946378261) (lf 1946378261)) (lf 34638576115755) (lf 136903762043033) (lf 17181941996)) (node (node (lf 55528894275619) (lf 15704342545) (lf 55528894275619) (lf 55528894275619)) (lf 11806195463340117327904) (lf 193520355377184) (lf 3211543)))) (node (node (node (node (lf 548883) (lf 3211559) (lf 548883) (lf 548883)) (node (lf 56627600613411) (lf 139648178307096) (lf 56627600613411) (lf 56627600613411)) (lf 46734143692867) (lf 13134568226422339960868)) (node (node (lf 9961593105864873607174) (lf 3162443) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3288703013) (lf 126459138850916) (lf 3288703013) (lf 3288703013)) (lf 8560262142083443769540) (lf 59930565173291)) (node (node (lf 10671546515) (lf 3449251) (lf 10671546515) (lf 10671546515)) (lf 103916265447589) (lf 5436448841) (lf 131407411994831)) (node (node (lf 4228112411) (lf 12080021511) (lf 4228112411) (lf 4228112411)) (lf 33539064504365) (lf 1024091) (lf 17249067261))) (node (node (node (lf 303109) (lf 3260721) (lf 303109) (lf 303109)) (node (lf 1384489) (lf 117659824472116) (lf 1384489) (lf 1384489)) (lf 125908377215173) (lf 108202919607636519910162470)) (node (node (lf 1187977) (lf 3473751) (lf 1187977) (lf 1187977)) (lf 15906349229) (lf 120410282221763) (lf 68726792478821)) (node (node (lf 119307817394327) (lf 3441023) (lf 119307817394327) (lf 119307817394327)) (lf 12752044182) (lf 1744981) (lf 17248886993)) (node (node (lf 1318945) (lf 15704342535) (lf 1318945) (lf 1318945)) (lf 139100906021021) (lf 8523604059) (lf 3482023))) (node (node (node (lf 79790579942186610048679940) (lf 3277117) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 101716705222823) (lf 138550948364346) (lf 101716705222823) (lf 101716705222823)) (lf 56630687883331) (lf 57731273269289)) (node (node (lf 1269907) (lf 3457381) (lf 1269907) (lf 1269907)) (lf 11745452199) (lf 7315497029) (lf 130307900350637)) (node (node (lf 102815008792731) (lf 12080021509) (lf 102815008792731) (lf 102815008792731)) (lf 16711622825) (lf 14564384919) (lf 141303956185305)) (node (node (lf 2886000675) (lf 13422362641) (lf 2886000675) (lf 2886000675)) (lf 11732696719070832476190) (lf 122610245099679) (lf 3244303))) (node (node (node (lf 1679505) (lf 3178821) (lf 1679505) (lf 1679505)) (node (lf 10994736881380318609451) (lf 136353669906516) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 40136939708425) (lf 128108608430249)) (node (node (lf 117108525703317) (lf 3309933) (lf 117108525703317) (lf 117108525703317)) (lf 3557187603) (lf 6375989319) (lf 69826438324271)) (node (node (lf 4093878293) (lf 15704342533) (lf 4093878293) (lf 4093878293)) (lf 11584834534455804051482) (lf 136903761928345) (lf 140754468831420)) (node (node (lf 55528894341157) (lf 16912449553) (lf 55528894341157) (lf 55528894341157)) (lf 1441185969377509408) (lf 6778806307) (lf 3408153)))) (node (node (node (node (lf 1335429) (lf 3408169) (lf 1335429) (lf 1335429)) (node (lf 10847144907794660253702) (lf 116559507521576) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 46734412161093) (lf 129757943210180)) (node (node (lf 1302663) (lf 3178833) (lf 1302663) (lf 1302663)) (node (lf 7315234853) (lf 139653278580836) (lf 7315234853) (lf 7315234853)) (lf 8560262142083443769480) (lf 13355938164705535475754)) (node (node (lf 1253401) (lf 3187075) (lf 1253401) (lf 1253401)) (lf 103366442524836) (lf 14027432137) (lf 140203773452495)) (node (node (lf 6375858207) (lf 13422362631) (lf 6375858207) (lf 6375858207)) (lf 4094074925) (lf 8389353501) (lf 3162371))) (node (node (node (lf 1351813) (lf 3227955) (lf 1351813) (lf 1351813)) (node (lf 57727649128487) (lf 128654940913716) (lf 57727649128487) (lf 57727649128487)) (lf 8412670170696942895236) (lf 128108608413863)) (node (node (lf 1204243) (lf 3178845) (lf 1204243) (lf 1204243)) (lf 4228259887) (lf 129207314800843) (lf 68726792478765)) (node (node (lf 7969714099905612644488) (lf 57349) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8120639541) (lf 14564368533) (lf 1071986469257216176)) (node (node (lf 270367) (lf 16912449543) (lf 270367) (lf 270367)) (lf 1135011022429913260) (lf 6376054815) (lf 3178761))) (node (node (node (lf 6198790635083801870468) (lf 3309887) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560081976655523119240) (lf 119860189937736) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127007083520195) (lf 66527500509225)) (node (node (lf 46732801122323) (lf 3408231) (lf 46732801122323) (lf 46732801122323)) (lf 16040452263) (lf 15906480331) (lf 15906676941)) (node (node (lf 120407194820755) (lf 13422362629) (lf 120407194820755) (lf 120407194820755)) (lf 136901614280857) (lf 14430036119) (lf 140754200363224)) (node (node (lf 87650737709102135901454371) (lf 14362001425) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 140200551866543) (lf 140202699579551) (lf 3490067))) (node (node (node (lf 1417373) (lf 3293509) (lf 1417373) (lf 1417373)) (node (lf 129205167038635) (lf 125358687682646) (lf 129205167038635) (lf 129205167038635)) (lf 12101424440460528091144) (lf 136904835899593)) (node (node (lf 7822230218758660702340) (lf 3309935) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1482805) (lf 14027448519) (lf 13503584176538449985582)) (node (node (lf 10537361557) (lf 16912449541) (lf 10537361557) (lf 10537361557)) (lf 105016045559963) (lf 1117012018962432152) (lf 210015244632126)) (node (node (lf 125905424130211) (lf 92369177608216) (lf 125905424130211) (lf 125905424130211)) (lf 5033730115) (lf 7181459523) (lf 3522841)))) (node (node (node (node (lf 1597575) (lf 3195179) (lf 1597575) (lf 1597575)) (node (lf 11745435815) (lf 126455112319016) (lf 11745435815) (lf 11745435815)) (lf 97926090784102505085681668) (lf 1062977070777794724)) (node (node (lf 1695903) (lf 3391829) (lf 1695903) (lf 1695903)) (node (lf 11611234469) (lf 139653412798566) (lf 11611234469) (lf 11611234469)) (lf 58829174300739) (lf 131407546245323)) (node (node (lf 31338296188951) (lf 3416479) (lf 31338296188951) (lf 31338296188951)) (lf 846777897163456660) (lf 1745091) (lf 17248936173)) (node (node (lf 14966595743) (lf 14362001415) (lf 14966595743) (lf 14966595743)) (lf 8389107741) (lf 1024077) (lf 3227907))) (node (node (node (lf 188423) (lf 3424565) (lf 188423) (lf 188423)) (node (lf 57727649128457) (lf 109963645616186) (lf 57727649128457) (lf 57727649128457)) (lf 43435608825923) (lf 1071984270166769830)) (node (node (lf 1812127763) (lf 3408225) (lf 1812127763) (lf 1812127763)) (lf 7449468971) (lf 1053962173263995074) (lf 13429788191944845393964)) (node (node (lf 7969822190145161560200) (lf 139269) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3825541145) (lf 52232641372183) (lf 811059)) (node (node (lf 88521357631641) (lf 10200743953) (lf 88521357631641) (lf 88521357631641)) (lf 1564735) (lf 69825364451415) (lf 3178765))) (node (node (node (lf 368657) (lf 3440961) (lf 368657) (lf 368657)) (node (lf 1400875) (lf 136352864600136) (lf 1400875) (lf 1400875)) (lf 127007486173379) (lf 136904835916005)) (node (node (lf 46732801187861) (lf 3309929) (lf 46732801187861) (lf 46732801187861)) (lf 3288719401) (lf 1062963875027697860) (lf 139104127590605)) (node (node (lf 981871590655615122) (lf 14362001413) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638710399027) (lf 136903762043093) (lf 2072701)) (node (node (lf 93469629776035) (lf 15301640209) (lf 93469629776035) (lf 93469629776035)) (lf 1144019321196232862) (lf 1144036915261587614) (lf 3227925))) (node (node (node (lf 253969) (lf 3260743) (lf 253969) (lf 253969)) (node (lf 129205167022243) (lf 138552827412566) (lf 129205167022243) (lf 129205167022243)) (lf 114912455614661) (lf 16712016041)) (node (node (lf 47830836387863) (lf 3424627) (lf 47830836387863) (lf 47830836387863)) (lf 29140480991253) (lf 14966972619) (lf 16040943823)) (node (node (lf 12684861589) (lf 139271) (lf 12684861589) (lf 12684861589)) (lf 104466222637210) (lf 1558297154224209946) (lf 141304358887615)) (node (node (lf 125905692598437) (lf 116558433779736) (lf 125905692598437) (lf 125905692598437)) (lf 11880144576919061954627) (lf 57731139264549) (lf 3277083))))) (node (node (node (node (node (lf 286725) (lf 3227941) (lf 286725) (lf 286725)) (node (lf 8412526040113556504708) (lf 128653061865496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1630403) (lf 13134568226422340206628)) (node (node (lf 385055) (lf 3457353) (lf 385055) (lf 385055)) (node (lf 3288703019) (lf 136354072559706) (lf 3288703019) (lf 3288703019)) (lf 128107132035269) (lf 61030211084387)) (node (node (lf 10268893331) (lf 3375481) (lf 10268893331) (lf 10268893331)) (lf 11363446580124630417428) (lf 8781650092566125297862) (lf 17114718415)) (node (node (lf 4228128799) (lf 10201653272) (lf 4228128799) (lf 4228128799)) (lf 4094124077) (lf 122060489179290) (lf 140754602934462))) (node (node (node (lf 1089541) (lf 3522861) (lf 1089541) (lf 1089541)) (node (lf 15503515811) (lf 102266661453876) (lf 15503515811) (lf 15503515811)) (lf 125908377182403) (lf 61029808136231)) (node (node (lf 270353) (lf 3359063) (lf 270353) (lf 270353)) (node (lf 15906250925) (lf 139654620758136) (lf 15906250925) (lf 15906250925)) (lf 12175328519692063703115) (lf 129758144315562)) (node (node (lf 10330428900450345598984) (lf 3359103) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12752191638) (lf 1794243) (lf 17248919785)) (node (node (lf 14966579351) (lf 15301927012) (lf 14966579351) (lf 14966579351)) (lf 103916399665309) (lf 1826911) (lf 3350935))) (node (node (node (lf 1368199) (lf 3391803) (lf 1368199) (lf 1368199)) (node (lf 89464347826477860678565896) (lf 126456320278586) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 56630687899719) (lf 57731273498665)) (node (node (lf 1220755) (lf 3375461) (lf 1220755) (lf 1220755)) (lf 11879702695) (lf 7315497035) (lf 15906726061)) (node (node (lf 10404224882845128286226) (lf 10201636888) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12416622745) (lf 1540282755446259734) (lf 25233924152)) (node (node (lf 2885984291) (lf 12080783412) (lf 2885984291) (lf 2885984291)) (lf 8523341855) (lf 69825364418591) (lf 3326221))) (node (node (node (lf 9887797121271134814212) (lf 3391811) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58827831861283) (lf 125358553464916) (lf 58827831861283) (lf 58827831861283)) (lf 8486466157489704943750) (lf 15638257833)) (node (node (lf 99516071190675) (lf 3457387) (lf 99516071190675) (lf 99516071190675)) (lf 797232803100295312) (lf 5302214727) (lf 61030076833871)) (node (node (lf 237595) (lf 15301910628) (lf 237595) (lf 237595)) (lf 34638576115739) (lf 136903762026697) (lf 140754468831420)) (node (node (lf 29140078370853) (lf 15704662122) (lf 29140078370853) (lf 29140078370853)) (lf 1441185969646010416) (lf 6913040483) (lf 3227927)))) (node (node (node (node (lf 548899) (lf 3227943) (lf 548899) (lf 548899)) (node (lf 56628003282983) (lf 98967321215016) (lf 56628003282983) (lf 56628003282983)) (lf 55530236715075) (lf 130307766132933)) (node (node (lf 1302673) (lf 3195211) (lf 1302673) (lf 1302673)) (node (lf 4094042157) (lf 128658162139236) (lf 4094042157) (lf 4094042157)) (lf 7969930299079227113608) (lf 59930564976683)) (node (node (lf 14429642899) (lf 3473785) (lf 14429642899) (lf 14429642899)) (lf 103916265447573) (lf 12396576851988690042896) (lf 131407411994799)) (node (node (lf 6375596059) (lf 12080701492) (lf 6375596059) (lf 6375596059)) (lf 33539064504349) (lf 745501) (lf 17249067257))) (node (node (node (lf 565253) (lf 3309873) (lf 565253) (lf 565253)) (node (lf 26940786663461) (lf 119858847760436) (lf 26940786663461) (lf 26940786663461)) (lf 125908377247941) (lf 13208337187768711561254)) (node (node (lf 1319057) (lf 3490135) (lf 1319057) (lf 1319057)) (lf 1433647) (lf 129206375243971) (lf 59930565189709)) (node (node (lf 119309428007063) (lf 3473791) (lf 119309428007063) (lf 119309428007063)) (lf 1515577) (lf 5704818709) (lf 17248886961)) (node (node (lf 2214846493) (lf 15704580202) (lf 2214846493) (lf 2214846493)) (lf 139100905971885) (lf 6376087583) (lf 3514795))) (node (node (node (lf 79791760533807327459983364) (lf 3309885) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128105521160359) (lf 139650460008506) (lf 128105521160359) (lf 128105521160359)) (lf 56630687948871) (lf 66527500738633)) (node (node (lf 1220629) (lf 3506533) (lf 1220629) (lf 1220629)) (lf 12819226795) (lf 893005) (lf 139104127639757)) (node (node (lf 102814874558611) (lf 12080685108) (lf 102814874558611) (lf 102814874558611)) (lf 16711622809) (lf 122610110881991) (lf 141303956185273)) (node (node (lf 3422871587) (lf 13422960712) (lf 3422871587) (lf 3422871587)) (lf 12819325103) (lf 140202699612367) (lf 3260687))) (node (node (node (lf 1286277) (lf 3195205) (lf 1286277) (lf 1286277)) (node (lf 129204361732267) (lf 138552693194836) (lf 129204361732267) (lf 129204361732267)) (lf 44535120437257) (lf 16712016101)) (node (node (lf 117110136316053) (lf 3342701) (lf 117110136316053) (lf 117110136316053)) (lf 3959840803) (lf 7449731143) (lf 69826438291535)) (node (node (lf 237589) (lf 15704563818) (lf 237589) (lf 237589)) (lf 11584834534455803985946) (lf 1117012018962530504) (lf 2089087)) (node (node (lf 88253503491431971867082756) (lf 16912621692) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1441184869865881632) (lf 7181492323) (lf 3424537)))) (node (node (node (node (lf 1597573) (lf 3424553) (lf 1597573) (lf 1597573)) (node (lf 10847144907794593103878) (lf 117659019165736) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 55530505183301) (lf 129757943210148)) (node (node (lf 1433735) (lf 3211601) (lf 1433735) (lf 1433735)) (node (lf 7315365933) (lf 128658296356966) (lf 7315365933) (lf 7315365933)) (lf 8560262142083443753096) (lf 13355938164705535279146)) (node (node (lf 13745439023113) (lf 3219847) (lf 13745439023113) (lf 13745439023113)) (lf 103366442524820) (lf 941365585509941392) (lf 140203773452463)) (node (node (lf 86441664369572614550798358) (lf 13422878792) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4094074909) (lf 696397) (lf 3187075))) (node (node (node (lf 1613957) (lf 3277107) (lf 1613957) (lf 1613957)) (node (lf 26940786647049) (lf 136351522422836) (lf 26940786647049) (lf 26940786647049)) (lf 8412670172895966150788) (lf 130857454854342)) (node (node (lf 1543675923) (lf 3277149) (lf 1543675923) (lf 1543675923)) (lf 7449485359) (lf 129207314768067) (lf 68726792429645)) (node (node (lf 7969822190145161576596) (lf 1105925) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 31339638497305) (lf 14295802005) (lf 1153052362329948336)) (node (node (lf 2214830105) (lf 16912539772) (lf 2214830105) (lf 2214830105)) (lf 1135011022429913244) (lf 8523604047) (lf 3211529))) (node (node (node (lf 7379382255801213173892) (lf 3350935) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560118005452542083208) (lf 125357748158536) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 118211393167559) (lf 13282196222757367775272)) (node (node (lf 29139004497941) (lf 3424615) (lf 29139004497941) (lf 29139004497941)) (lf 16040583343) (lf 14027432133) (lf 15906676909)) (node (node (lf 120409073901723) (lf 13422862408) (lf 120409073901723) (lf 120409073901723)) (lf 136901614182553) (lf 122609976533143) (lf 140754200363192)) (node (node (lf 11208532131) (lf 14362484822) (lf 11208532131) (lf 11208532131)) (lf 140200551866527) (lf 1144036915530088654) (lf 3522835))) (node (node (node (lf 1679517) (lf 3342661) (lf 1679517) (lf 1679517)) (node (lf 102816082649251) (lf 126458199326806) (lf 102816082649251) (lf 102816082649251)) (lf 12101532526851584983048) (lf 136904835899561)) (node (node (lf 7822230220957683957892) (lf 3482023) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 31339638579221) (lf 14966989007) (lf 13503584176538181550126)) (node (node (lf 12684861595) (lf 16912523388) (lf 12684861595) (lf 12684861595)) (lf 103916399583387) (lf 1794139) (lf 210015244501054)) (node (node (lf 125905692565667) (lf 98966247473176) (lf 125905692565667) (lf 125905692565667)) (lf 6644342851) (lf 7181459491) (lf 3162395)))) (node (node (node (node (lf 1335443) (lf 3244331) (lf 1335443) (lf 1335443)) (node (lf 127005338443943) (lf 128654135607336) (lf 127005338443943) (lf 127005338443943)) (lf 97926681079912863791333380) (lf 1892455)) (node (node (lf 1695919) (lf 3424597) (lf 1695919) (lf 1695919)) (node (lf 12684992683) (lf 136355146301546) (lf 12684992683) (lf 12684992683)) (lf 58829979639883) (lf 131407546245291)) (node (node (lf 18143619751945) (lf 3441021) (lf 18143619751945) (lf 18143619751945)) (lf 12819308711) (lf 1745043) (lf 16040960209)) (node (node (lf 10671579287) (lf 14362402902) (lf 10671579287) (lf 10671579287)) (lf 68723570810925) (lf 1024029) (lf 3252619))) (node (node (node (lf 319495) (lf 3473717) (lf 319495) (lf 319495)) (node (lf 89462576903014139050622984) (lf 116560715481146) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 47833655337027) (lf 130857387475110)) (node (node (lf 3422740499) (lf 3440993) (lf 3422740499) (lf 3422740499)) (lf 4228243495) (lf 1053962173398212802) (lf 13429788191944442740780)) (node (node (lf 1269787) (lf 1187845) (lf 1269787) (lf 1269787)) (lf 8120639529) (lf 188022797295686) (lf 24831082546)) (node (node (lf 88521290514576) (lf 10201735192) (lf 88521290514576) (lf 88521290514576)) (lf 4228341807) (lf 52232909938719) (lf 3195149))) (node (node (node (lf 630801) (lf 3473729) (lf 630801) (lf 630801)) (node (lf 25841543503907) (lf 138551887888456) (lf 25841543503907) (lf 25841543503907)) (lf 127008023044291) (lf 128108608659657)) (node (node (lf 83417800140907063963435012) (lf 3342697) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3288703017) (lf 1695823) (lf 139104127590573)) (node (node (lf 981886983952621714) (lf 14362386518) (lf 981886983952621714) (lf 981886983952621714)) (lf 33539064487979) (lf 119311441764505) (lf 8389500989)) (node (node (lf 1351717) (lf 15302008932) (lf 1351717) (lf 1351717)) (lf 4228358193) (lf 778321) (lf 3277077))) (node (node (node (lf 385041) (lf 3342663) (lf 385041) (lf 385041)) (node (lf 837765199746654370) (lf 139652339056726) (lf 837765199746654370) (lf 837765199746654370)) (lf 128106595147973) (lf 15638012073)) (node (node (lf 10256524826167014998022) (lf 3473779) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 33538930286629) (lf 16040714443) (lf 16040943791)) (node (node (lf 846764701413228692) (lf 1187847) (lf 846764701413228692) (lf 846764701413228692)) (lf 103366643761306) (lf 14967070923) (lf 141304358756543)) (node (node (lf 125906229469349) (lf 117657945423896) (lf 125906229469349) (lf 125906229469349)) (lf 13356277955) (lf 59930162520101) (lf 3408159))))) (node (node (node (node (node (lf 155655) (lf 3309861) (lf 155655) (lf 155655)) (node (lf 8412526040113757855876) (lf 136349643374616) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1663171) (lf 13134550210374361710628)) (node (node (lf 647199) (lf 3490121) (lf 647199) (lf 647199)) (node (lf 3020251173) (lf 138553095848026) (lf 3020251173) (lf 3020251173)) (lf 128107668906181) (lf 61030211084363)) (node (node (lf 10671562903) (lf 3408249) (lf 10671562903) (lf 10671562903)) (lf 11363464594523139899412) (lf 1712209) (lf 17114718383)) (node (node (lf 6375612447) (lf 11274616839) (lf 6375612447) (lf 6375612447)) (lf 4094124061) (lf 745557) (lf 140203706269886))) (node (node (node (lf 73733) (lf 3178801) (lf 73733) (lf 73733)) (node (lf 15503581351) (lf 109963242962996) (lf 15503581351) (lf 15503581351)) (lf 117111747322053) (lf 13208364209916567371846)) (node (node (lf 401425) (lf 3408215) (lf 401425) (lf 401425)) (node (lf 12684992677) (lf 139654889193596) (lf 12684992677) (lf 12684992677)) (lf 120410416455883) (lf 130857655943338)) (node (node (lf 10330428900450345582600) (lf 3383707) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12349390998) (lf 1794195) (lf 17248919761)) (node (node (lf 14966841503) (lf 15435874311) (lf 14966841503) (lf 14966841503)) (lf 139100906021045) (lf 6376087639) (lf 3416479))) (node (node (node (lf 1630343) (lf 3440955) (lf 1630343) (lf 1630343)) (node (lf 97318121824421) (lf 128655343566906) (lf 97318121824421) (lf 97318121824421)) (lf 47834057990211) (lf 66527500755017)) (node (node (lf 10403111059) (lf 3391845) (lf 10403111059) (lf 10403111059)) (lf 12819243183) (lf 663629) (lf 139104127639781)) (node (node (lf 10404368998033204142098) (lf 11274616837) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 16711622837) (lf 1540282755446259734) (lf 206716307046456)) (node (node (lf 3422855203) (lf 12482723857) (lf 3422855203) (lf 3422855203)) (lf 69823216705583) (lf 122610245099727) (lf 3162383))) (node (node (node (lf 1286289) (lf 3424579) (lf 1286289) (lf 1286289)) (node (lf 10994520702001000833058) (lf 126458065109076) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1646665) (lf 136904835915977)) (node (node (lf 117110136283283) (lf 3178861) (lf 117110136283283) (lf 117110136283283)) (lf 3959857203) (lf 6375989323) (lf 61030076833839)) (node (node (lf 2214830101) (lf 15435874309) (lf 2214830101) (lf 2214830101)) (lf 32439015923739) (lf 119311307448473) (lf 17181941948)) (node (node (lf 55528357437477) (lf 16643981329) (lf 55528357437477) (lf 55528357437477)) (lf 1441185969646010400) (lf 7181475939) (lf 3277079)))) (node (node (node (node (lf 9518817198302440767492) (lf 3309863) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628003266595) (lf 102265856147496) (lf 56628003266595) (lf 56628003266595)) (lf 55530505150531) (lf 128108474179749)) (node (node (lf 1433745) (lf 3244363) (lf 1433745) (lf 1433745)) (node (lf 7315267629) (lf 136354743648356) (lf 7315267629) (lf 7315267629)) (lf 8560226109437932765320) (lf 61030076801067)) (node (node (lf 14429708439) (lf 3506553) (lf 14429708439) (lf 14429708439)) (lf 101716973625493) (lf 14027448525) (lf 140203773485263)) (node (node (lf 4228112407) (lf 12482723847) (lf 4228112407) (lf 4228112407)) (lf 68723570860085) (lf 8389353557) (lf 17249050873))) (node (node (node (lf 1122437) (lf 3162419) (lf 1122437) (lf 1122437)) (node (lf 22542605918217) (lf 125356405981236) (lf 22542605918217) (lf 22542605918217)) (lf 7822338331541218279556) (lf 13208364209916567142438)) (node (node (lf 1450129) (lf 3539287) (lf 1450129) (lf 1450129)) (lf 3288719403) (lf 129207314784459) (lf 59930565189677)) (node (node (lf 101715094446217) (lf 3506559) (lf 101715094446217) (lf 101715094446217)) (lf 3825639465) (lf 186922681532436) (lf 1153052362330144976)) (node (node (lf 2214846489) (lf 16643981319) (lf 2214846489) (lf 2214846489)) (lf 139100905971869) (lf 6376054863) (lf 3547567))) (node (node (node (lf 79791760605864921497911300) (lf 3162431) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716705222793) (lf 116561655005256) (lf 101716705222793) (lf 101716705222793)) (lf 98530627489893313900199942) (lf 66527500738601)) (node (node (lf 29138736029715) (lf 3539301) (lf 29138736029715) (lf 29138736029715)) (lf 16040452267) (lf 14027432139) (lf 139104127639725)) (node (node (lf 120409073885339) (lf 12482723845) (lf 120409073885339) (lf 120409073885339)) (lf 101716973658265) (lf 122610110881943) (lf 141303956054201)) (node (node (lf 3422904355) (lf 14227767313) (lf 3422904355) (lf 3422904355)) (lf 12819325087) (lf 140202699612319) (lf 3293455))) (node (node (node (lf 1417349) (lf 3227973) (lf 1417349) (lf 1417349)) (node (lf 102815948431523) (lf 139652204838996) (lf 102815948431523) (lf 102815948431523)) (lf 57729259970569) (lf 15638241481)) (node (node (lf 117110136348821) (lf 3211631) (lf 117110136348821) (lf 117110136348821)) (lf 3959840787) (lf 7449862223) (lf 69826438291503)) (node (node (lf 499741) (lf 16643981317) (lf 499741) (lf 499741)) (lf 11584825526706189451290) (lf 977398781112287384) (lf 69826438225983)) (node (node (lf 88255274378863047984037892) (lf 17046683665) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1597507) (lf 6913024067) (lf 3473689)))) (node (node (node (node (lf 1204359) (lf 3457321) (lf 1204359) (lf 1204359)) (node (lf 11342766243) (lf 119858042454056) (lf 11342766243) (lf 11342766243)) (lf 55531042054213) (lf 127558718357668)) (node (node (lf 1695879) (lf 3342673) (lf 1695879) (lf 1695879)) (node (lf 90673421238059478307651620) (lf 136354877866086) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1663051) (lf 13355929156955920744490)) (node (node (lf 31337759301653) (lf 3375485) (lf 31337759301653) (lf 31337759301653)) (lf 101167217803412) (lf 1761493) (lf 9372022478413690945710)) (node (node (lf 10805829783) (lf 14227767303) (lf 10805829783) (lf 10805829783)) (lf 8389107765) (lf 1024085) (lf 3195139))) (node (node (node (lf 1105927) (lf 3375413) (lf 1105927) (lf 1105927)) (node (lf 57727649128485) (lf 138550545711156) (lf 57727649128485) (lf 57727649128485)) (lf 8412670172896167501956) (lf 130857454854310)) (node (node (lf 1812111379) (lf 3318163) (lf 1812111379) (lf 1812111379)) (lf 3154468903) (lf 981897982156300482) (lf 68726792429613)) (node (node (lf 7969822186296669536392) (lf 1089543) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279119913) (lf 118761551593620) (lf 1153052362061512880)) (node (node (lf 270365) (lf 17046683655) (lf 270365) (lf 270365)) (lf 1135011022429847708) (lf 8523603999) (lf 3227913))) (node (node (node (lf 7379454313395251101828) (lf 3375425) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560118009301034123400) (lf 126457259802696) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127007486189767) (lf 13282196222757233557544)) (node (node (lf 46731190542357) (lf 3457383) (lf 46731190542357) (lf 46731190542357)) (lf 8781505959783715651750) (lf 15906513101) (lf 16980484301)) (node (node (lf 120409073868947) (lf 14227767301) (lf 120409073868947) (lf 120409073868947)) (lf 1116994424494424216) (lf 999917878962077846) (lf 140754200232120)) (node (node (lf 11476967587) (lf 14630469649) (lf 11476967587) (lf 11476967587)) (lf 17114325167) (lf 1004422578034032798) (lf 3178773))) (node (node (node (lf 1679533) (lf 3162439) (lf 1679533) (lf 1679533)) (node (lf 129204361715875) (lf 128657222615126) (lf 129204361715875) (lf 129204361715875)) (lf 12101532530700077023240) (lf 128108474212521)) (node (node (lf 1237015) (lf 3359091) (lf 1237015) (lf 1237015)) (lf 33538661834789) (lf 16040730831) (lf 16040943847)) (node (node (lf 10805813397) (lf 17046683653) (lf 10805813397) (lf 10805813397)) (lf 105015911211163) (lf 6376087627) (lf 1720444884026638398)) (node (node (lf 125906229436579) (lf 102264782405656) (lf 125906229436579) (lf 125906229436579)) (lf 5033746499) (lf 106993846205060452603936802) (lf 3195163)))) (node (node (node (node (lf 1597587) (lf 3260715) (lf 1597587) (lf 1597587)) (node (lf 15503532199) (lf 136350717116456) (lf 15503532199) (lf 15503532199)) (lf 117111478853827) (lf 61029942616163)) (node (node (lf 927837191354318982) (lf 3473749) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15906218155) (lf 138554169589866) (lf 15906218155) (lf 15906218155)) (lf 58829979607107) (lf 130857723322570)) (node (node (lf 84626873552489231146975240) (lf 3473789) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 12416508055) (lf 1794263) (lf 17248936169)) (node (node (lf 12819095707) (lf 14630469639) (lf 12819095707) (lf 12819095707)) (lf 68723570810909) (lf 8389304397) (lf 3260675))) (node (node (node (lf 581639) (lf 3506485) (lf 581639) (lf 581639)) (node (lf 89464347826477860678582308) (lf 117660227125306) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 56629748359235) (lf 1908841)) (node (node (lf 10109040946669330530323) (lf 3490145) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 7449468967) (lf 1679437) (lf 15906726117)) (node (node (lf 50031738724379) (lf 1089553) (lf 50031738724379) (lf 50031738724379)) (lf 8120639513) (lf 1540282755446259734) (lf 2039929)) (node (node (lf 88521290481808) (lf 11274616849) (lf 88521290481808) (lf 88521290481808)) (lf 4228341791) (lf 69825364451407) (lf 3244301))) (node (node (node (lf 368669) (lf 3506497) (lf 368669) (lf 368669)) (node (lf 32438747504683) (lf 139651399532616) (lf 32438747504683) (lf 32438747504683)) (lf 127008023109831) (lf 128108608659625)) (node (node (lf 83418980732527781374738436) (lf 3359083) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11215841098488869093392) (lf 5436465223) (lf 9298226494919463764140)) (node (node (lf 1286173) (lf 14630469637) (lf 1286173) (lf 1286173)) (lf 33539064487963) (lf 136903762043081) (lf 208915598770236)) (node (node (lf 29139809902627) (lf 15435874321) (lf 29139809902627) (lf 29139809902627)) (lf 4228325409) (lf 778273) (lf 3293461))) (node (node (node (lf 647185) (lf 3375433) (lf 647185) (lf 647185)) (node (lf 1053937981860438178) (lf 125358956118106) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 119311039013063) (lf 136904835670185)) (node (node (lf 10256777027746147745798) (lf 3506547) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 33538661720085) (lf 14966972615) (lf 17114718439)) (node (node (lf 1302559) (lf 1105937) (lf 1302559) (lf 1302559)) (lf 104466155389082) (lf 14967070875) (lf 140203773386943)) (node (node (lf 125906229502117) (lf 119856968712216) (lf 125906229502117) (lf 125906229502117)) (lf 13624713411) (lf 59930430971941) (lf 3359011))))) (node (node (node (node (node (lf 286739) (lf 3162407) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 138548666662936) (lf 1368103) (lf 1368103)) (lf 1613893) (lf 13134568224772871192612)) (node (node (lf 647215) (lf 3539273) (lf 647215) (lf 647215)) (node (lf 7315234859) (lf 139652607492186) (lf 7315234859) (lf 7315234859)) (lf 119310502109321) (lf 61030211084331)) (node (node (lf 14429659287) (lf 3424633) (lf 14429659287) (lf 14429659287)) (lf 11363464596172608667668) (lf 5436465225) (lf 140203773485287)) (node (node (lf 2080595991) (lf 11275395112) (lf 2080595991) (lf 2080595991)) (lf 8389107771) (lf 745549) (lf 141304359002361))) (node (node (node (lf 172037) (lf 3211569) (lf 172037) (lf 172037)) (node (lf 8486285992611741450374) (lf 116560312827956) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 125907840344261) (lf 13208364209916567371814)) (node (node (lf 663569) (lf 3424599) (lf 663569) (lf 663569)) (lf 15906218149) (lf 129206509478091) (lf 1941613)) (node (node (lf 119307280507029) (lf 3408255) (lf 119307280507029) (lf 119307280507029)) (lf 104465954029718) (lf 981902380739608722) (lf 17248919729)) (node (node (lf 8191210140627843104918) (lf 15436144742) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021037) (lf 6376087631) (lf 3449251))) (node (node (node (lf 40134926082057) (lf 3178813) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447402149) (lf 136351925076026) (lf 128104447402149) (lf 128104447402149)) (lf 56630151012419) (lf 66527500754985)) (node (node (lf 1237139) (lf 3424613) (lf 1237139) (lf 1237139)) (lf 16040468655) (lf 630853) (lf 130307900350669)) (node (node (lf 10404369013426501156891) (lf 11275378728) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12416524441) (lf 14967054551) (lf 206716307046456)) (node (node (lf 6644080675) (lf 12483436602) (lf 6644080675) (lf 6644080675)) (lf 69823216705567) (lf 140202699612375) (lf 3211535))) (node (node (node (lf 1417361) (lf 3490115) (lf 1417361) (lf 1417361)) (node (lf 10994736874783114616866) (lf 128657088397396) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 44535120453701) (lf 136904835915945)) (node (node (lf 99516339658901) (lf 3195245) (lf 99516339658901) (lf 99516339658901)) (lf 3557187619) (lf 7449731147) (lf 69826438324303)) (node (node (lf 270365) (lf 15436128358) (lf 270365) (lf 270365)) (lf 11584834534455804051498) (lf 136903762026649) (lf 16980476092)) (node (node (lf 55528894308389) (lf 16644186232) (lf 55528894308389) (lf 55528894308389)) (lf 1441185969645944864) (lf 6778806339) (lf 3375385)))) (node (node (node (node (lf 1204357) (lf 3375401) (lf 1204357) (lf 1204357)) (node (lf 10846892702916925472774) (lf 109962437656616) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 55531042021443) (lf 130307497435301)) (node (node (lf 1695889) (lf 3342667) (lf 1695889) (lf 1695889)) (node (lf 4094009381) (lf 138553766936676) (lf 4094009381) (lf 4094009381)) (lf 8560262138234951729288) (lf 13355938164705535475786)) (node (node (lf 7895918115861830975622) (lf 3539321) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 846777897163456660) (lf 14027448521) (lf 140203773485231)) (node (node (lf 6375596055) (lf 12483354682) (lf 6375596055) (lf 6375596055)) (lf 68723570860077) (lf 8389353549) (lf 141304291885304))) (node (node (node (lf 1220741) (lf 3195187) (lf 1220741) (lf 1220741)) (node (lf 26940786663433) (lf 126455917625396) (lf 26940786663433) (lf 26940786663433)) (lf 8412634141899923931268) (lf 13208364209366475784230)) (node (node (lf 1712273) (lf 3391835) (lf 1712273) (lf 1712273)) (lf 3288719399) (lf 129206509461699) (lf 68726792478797)) (node (node (lf 6789122479188201341064) (lf 3539327) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3825639449) (lf 14564368581) (lf 1153052362330144944)) (node (node (lf 2214846489) (lf 16644104312) (lf 2214846489) (lf 2214846489)) (lf 851282596235411612) (lf 8523604055) (lf 3383707))) (node (node (node (lf 110512261243017) (lf 3244351) (lf 110512261243017) (lf 110512261243017)) (node (lf 6789194545579406164104) (lf 117661166649416) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 98531217785703672605851654) (lf 57731139051561)) (node (node (lf 46730922074131) (lf 3359079) (lf 46730922074131) (lf 46730922074131)) (lf 12819226791) (lf 13758980293) (lf 16980484325)) (node (node (lf 102815008776339) (lf 12483338298) (lf 102815008776339) (lf 102815008776339)) (lf 136901614280873) (lf 14967038103) (lf 136904835801273)) (node (node (lf 6644129827) (lf 14228267092) (lf 6644129827) (lf 6644129827)) (lf 17114325179) (lf 140202699579599) (lf 3326223))) (node (node (node (lf 1679493) (lf 3260741) (lf 1679493) (lf 1679493)) (node (lf 129204227498147) (lf 119861129461846) (lf 129204227498147) (lf 129204227498147)) (lf 12101532530700077023300) (lf 15638241449)) (node (node (lf 7822122132367603810436) (lf 3285391) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11289668610479358230546) (lf 14027448523) (lf 13503516619794991923246)) (node (node (lf 10805813403) (lf 16644087928) (lf 10805813403) (lf 10805813403)) (lf 105016045559979) (lf 1117012018962530456) (lf 210015244632158)) (node (node (lf 99517145063587) (lf 17046839422) (lf 99517145063587) (lf 99517145063587)) (lf 4765294659) (lf 6913024035) (lf 3490073)))) (node (node (node (node (lf 1335431) (lf 3162411) (lf 1335431) (lf 1335431)) (node (lf 127004935774371) (lf 125355600674856) (lf 127004935774371) (lf 127004935774371)) (lf 55531042086981) (lf 129757741613220)) (node (node (lf 1433759) (lf 3375445) (lf 1433759) (lf 1433759)) (node (lf 11879686315) (lf 138553901154406) (lf 11879686315) (lf 11879686315)) (lf 58829979623499) (lf 13355938164155175485482)) (node (node (lf 18143619768329) (lf 3391869) (lf 18143619768329) (lf 18143619768329)) (lf 103366241058964) (lf 1794261) (lf 16040960233)) (node (node (lf 12819112095) (lf 14228185172) (lf 12819112095) (lf 12819112095)) (lf 8389107757) (lf 696349) (lf 3219847))) (node (node (node (lf 73735) (lf 3391797) (lf 73735) (lf 73735)) (node (lf 57727112224777) (lf 139650057355316) (lf 57727112224777) (lf 57727112224777)) (lf 1630279) (lf 127558852591782)) (node (node (lf 3422724115) (lf 3375457) (lf 3422724115) (lf 3422724115)) (lf 4228243499) (lf 1053955576194228418) (lf 13429720636300764741676)) (node (node (lf 7969822190145161576584) (lf 1106053) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524279119897) (lf 1761367) (lf 1153051262549885104)) (node (node (lf 270361) (lf 17046757502) (lf 270361) (lf 270361)) (lf 1135011022027194524) (lf 52232909938767) (lf 3326217))) (node (node (node (lf 237585) (lf 3408193) (lf 237585) (lf 237585)) (node (lf 8560118009301034107016) (lf 128656283091016) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 127008023060679) (lf 15638257893)) (node (node (lf 46732801155093) (lf 3506535) (lf 46732801155093) (lf 46732801155093)) (lf 1450033) (lf 15906480325) (lf 16980484269)) (node (node (lf 837756402579759250) (lf 14228168788) (lf 837756402579759250) (lf 837756402579759250)) (lf 1531963) (lf 119311441764553) (lf 136904768684216)) (node (node (lf 11476983971) (lf 14630920282) (lf 11476983971) (lf 11476983971)) (lf 17114325151) (lf 1144036915530088606) (lf 3195157))) (node (node (node (lf 918828892453732484) (lf 3227975) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129205167055019) (lf 136353804124246) (lf 129205167055019) (lf 129205167055019)) (lf 12101532530700077006856) (lf 16712016073)) (node (node (lf 47830433718291) (lf 3391859) (lf 47830433718291) (lf 47830433718291)) (lf 33538661834773) (lf 13893198023) (lf 17114718443)) (node (node (lf 12684894365) (lf 17046741118) (lf 12684894365) (lf 12684894365)) (lf 104466222637226) (lf 6107521051) (lf 1720444884026638398)) (node (node (lf 99517413531813) (lf 109961363914776) (lf 99517413531813) (lf 99517413531813)) (lf 6644359235) (lf 1876069) (lf 3244315)))) (node (node (node (node (lf 1597603) (lf 3309867) (lf 1597603) (lf 1597603)) (node (lf 11745419427) (lf 138549740404776) (lf 11745419427) (lf 11745419427)) (lf 125907571876035) (lf 61029942616135)) (node (node (lf 1187857) (lf 3490133) (lf 1187857) (lf 1187857)) (node (lf 11879686309) (lf 139653681234026) (lf 11879686309) (lf 11879686309)) (lf 12175256455500821782594) (lf 130857723322538)) (node (node (lf 10330428900450345598996) (lf 3506557) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12819161239) (lf 1761475) (lf 16040927441)) (node (node (lf 14966579355) (lf 14630838362) (lf 14966579355) (lf 14966579355)) (lf 95509714816837451367415836) (lf 8389304349) (lf 3293443))) (node (node (node (lf 1122439) (lf 3522869) (lf 1122439) (lf 1122439)) (node (lf 89464347826474012186542088) (lf 119859250413626) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 47834058006599) (lf 66527500755045)) (node (node (lf 10134659219) (lf 3514795) (lf 10134659219) (lf 10134659219)) (lf 7449600047) (lf 5167996997) (lf 16980484331)) (node (node (lf 50031738740763) (lf 1187973) (lf 50031738740763) (lf 50031738740763)) (lf 66524279021593) (lf 188022797295638) (lf 25233924200)) (node (node (lf 1335331) (lf 11275477032) (lf 1335331) (lf 1335331)) (lf 8523341883) (lf 69825364451359) (lf 3260685))) (node (node (node (lf 630813) (lf 3522881) (lf 630813) (lf 630813)) (node (lf 58827831877675) (lf 117661971955796) (lf 58827831877675) (lf 58827831877675)) (lf 7896134315035445444742) (lf 16712016103)) (node (node (lf 83418980840616371454885892) (lf 3391851) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11879702697) (lf 6376005711) (lf 1957999)) (node (node (lf 2214830107) (lf 14630821978) (lf 2214830107) (lf 2214830107)) (lf 33539064422427) (lf 119311441666201) (lf 141304224653501)) (node (node (lf 55528088969251) (lf 15436226662) (lf 55528088969251) (lf 55528088969251)) (lf 4228259873) (lf 663585) (lf 3162391))) (node (node (node (lf 385031) (lf 3408201) (lf 385031) (lf 385031)) (node (lf 1053944579064430763) (lf 126458467762266) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 114912455614601) (lf 9150634525732254580904)) (node (node (lf 10256777031044749778950) (lf 3539315) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 11363464596172608782372) (lf 16040714439) (lf 16040911055)) (node (node (lf 2214846491) (lf 1187975) (lf 2214846491) (lf 2214846491)) (lf 1548349) (lf 122610245001371) (lf 140754603065566)) (node (node (lf 6641602578041397330052) (lf 125354526933016) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1614019) (lf 57731139018789) (lf 3178789))))))
set_option maxRecDepth 524288 in
private def p2441140 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46608c8be112d9137e26f84e08f4702243d187ce848f20544418b9c82332ddc07a824702321fb45fb4885871a0da23f6c8850fda2e6458c832b02220ce44a2821d12ca2fc41dc8749127624cc0118bd9129a0e1c2ca89550ac6014c4a8844317de1ebc4918beb16612fbe015802510aa21f41f3847305ae190412b81fb12c12f661dc83cf12ea2fac49187af112e2e7c4aa85890a2e25723f6c7ed110b0cbc4a447ed86561d5c58c87ed067225123f6c63d005600945af866712a222144b2424781ea2ddc12381b7004e009409287ed0f5220544418b9d12922f645f7839517b1091e123874d036e009401381250fd61e9c42c87e70f5e248c19183b907ca2fac4ba8787079e25c41c3894c848f06dc0128027024a1fb43d488150fd61e9c42c8247129230145ec4247805200945cc8b19068a0ee4103875707ca18f41bf823f0622091c4a24b7792b203d46038b76982f0ee45cc4c079266008c19783391292251458c8215155d2dde4ac8b770ab225540158027004a06dc09287e917fb1e9444c852c96ef305c4ac851512aa30741dc8bfd12ea16145bb895c97fb03d44ac8c17183a06341dc8939000224c41e0810106462f4c1a483290fc625244a282070f36301c3e487af0112248c5fe8c1b1832259260dc3291266008c60d4c1d8a2a25540138025036e04943f587a710b20f942ca8bef86fe2fba60dc223155d3066375876e982f304460ac9550b2a2fc2609c3450ead304628a8958981f06dc0924c0d97d22d2a605c6d100ed204e484881298132d5c4614bfd8b7a2ff2603c029004e0094407883504760f6c1834c05872a2fc2601c3490cf21d5a600cbd1060d2ffe5b28b1097fb14744ae4b4b805600a45a54bfb8852184255fc6d5157d2fde195802b004a0cbc19c8949128a2c6410e875312ca18f433e8951110b2fdc221888511ad2fe62f1862497ef18f4103821d0cfa19cc4b2895112c2110c5fac5e30c552fce5cf895497e31e344b84ba1843a18d25cec02b0052009458c8345040e1d4c31e8ba1047e2e744a84bef8eca25c25f6c3cf06f12fae2d7877297d32f244084be78b9e2f96388877e97c306dc5f04be388ae18ca5f0c33d004e00945efc12517bb1fbc3d5890d0e852f6e5ab88b697b300a40138025024a0c1c5ebcbcd0fd12dce3c08b730f052f56167809c95bb2b744914bd3868a1d525e8cbcd10ad2f3e2d985e109c313843b74ba18052009431e867d17412f3648c8836979719e43a94bc9923223125e3c125178b24345e1c8bf0fdd2f065da8740977f19dc3a84bbd885218525ddc6e10c5d2ee63d389068fe724443f94bb786fe0f925dac907121221625afc67d16bd2ece3b984ed0ee12ec61bf8764975f02240a287c70feb244c3fa4bad8cf225125d5c74317532d643b94ba78a7613ac3b74ba58f5e248c3b94ba3874a0de25d0c23f12892e7e01580270a592e762398945088608744b24b9b8cd61d425ccc34506452e5e3d48814972b1cec5c9c835124a23d236dc6db00ed2e4637e8780971f24145c6c919122d2e2e5ab8834971315643ab4b878cbe1d425c2c67916bd2e0e3d288d0970316a43b94b7f805200945becb21047d2d1e5a3881496f71dcc4ba4b6f96de20da41fc7ad107d2de61d4876696ef171c3c14b758dfa1dfa5b9c5d10e0a02725b8c89916df1e945b6c9050e852dae4828919106e0c0a5b4c34106492d9e3d5889e96cb14b446488f311392d8e44f88bf10792d8648c889896bf0d3c3ab4b5d95c620ea591cb2308e52d6e3b88b5992062d5e492892296a3178c5a84b558c4a2d4e589890296a300ac0148605169f2bbc3a24b4d888218925a5c5e30c092d264418b4791e6242a5a2c9230f5e2d0e4818742800724e400189310112084c3e48b419202202a59fc66b0ea52cf61b388418f5e210259dc93b12660f341e5809c9673198437e8638966f0b9459ac029004e0c0a590cb2110292cce2148492910b11cc3d5888496631e2c4ba4b2f889614ec2768624965b229c48489289657115c31b4877920221da594c5eb0e752c9e22184728b6f16dc225853a964b10dc3124b2391062c863d4890b0e892c7e3d789030e892c7637e873496371d14576caed106d2c661a28324962f112c2f586e30c492076477881c962b0b941c682fe962724944674b11882a1812587c5e30c052c3615682649617185430984d70da601da584c6150c26135c2164b0189fe2c02583c2790d492c1637a86a496071794354868e91bb245449288dc96030b4c04e4aff8f161dfa57ec5e50d2d2bee139837c95f313443b04af787a60f4404e4af58f121e0a579c78915e31c0c3bf4aef918a2bb648c890495d723cc46a4abb95760032574c1db0c2d2b9e3c4878095cb10dc2814ae38f522322570c6bf0d392b7e2e685cb01392b763d78896958300340f48ac095b70ea43654ad98d3e1a9415484d100ed2b5e3c4876295ab1afc34f4ad38d7e1d9a568c6f70d3d2b3e0ed81d8959b1e243b04acb8f8e2b2603187970f752b1e3c980d1158b1e440064ac3801a2b06031879112221ee255fc6d700ed1b363c487648d971b343658076957b0e543ae4abb81121e5448987c695731f1c0444ab78f4e246a55ac8f5124a240a559c3fd0d392ac61a38136955f147c2908020955b115c555c21d0c6d2aa628c851b01d60084553c1ef0629) (q (ReplayFast.packedGroup 6 0x1ebc3d388cf11761e5c12782070c4e18ac36f86e10886119c4f789d30ab626ec3bf85a3036e17823cbc9e30bca076c2038629139610544e78c5f13ce1d1448387a710b2240c3d788cf0816319436f86e113de1e5c315844313a6156c4dd878107720d041e789c3138e06dc41bc38107c91e5e37089ef0dca1b7c0e08229108620dc4bd893b0682083c3c089c310120ee41e78797138e1e54172838106d2003405a830098cb1894631c4430a2a274a630c1b70245317e05680a90cf231761a482568c5302bc05680a90cf61cd4128848d04ae1b7c1038437065618a446787af12061d141a489e698b70cc462cc2e507020bfa62bc67b09192c7605780ad0f122c7262ac7150e65314e3dc806298a30cac3a24c4f866e1d0a626c64b082a1802625c2e9158931261dc8376988f2d943004c458a7614b421b840709192b163c98ac49887110c29d4c418d4e1cda61fc0ad180930f648d87a7120e1d0a61dc0d7060130e604486ef0f9a22d44784c3796ba180a444c91111110ece1fe84cf08650ec61d9807107610c760e9831d062930d610e8254986713542698610985b1c04110863495f32be425a400388ba000a612c7010e6930160338069015e1b7439b4bd98c7a00c401989530c9e18544b14b7b86662dc6023812496a329ec2ac8a6c96772cec52a864f14312cee3208643141d227e27d84ef0e692056381850f0e6903f622a8632800303f44a2824706760094014889f12a219443a2890b0f52205411f820701ea0c94123800101fa251459d8c251291227e07e8945048e000444f894916770cec0158029004e1d0c48287a5106e2314183830306fe0e5439c89710ec61a9c3678bd8913f03f44a28247067604644a080f5127624cc612889f12ca2dc44aa856501d604cc3308c050e021bfc04e8aaf832e0c8a44fc2470232250449980230c8e2d4444f896112aa03ac28d8519062a07d401043db8cc218d207ec11912820d1c12383db12a22abc4ac80f501fa30b2557cb7b01ea2aba1edc2470232250459d894907b615944aa8b9f11321e944828c3186621d0a5dbcaef0e7d0f6e08c8941009e03d459d894916f604dc09a8175048e0cc449d81bb01320f6a5bdc119068e250259dc247023225045bd856516752dee123811912820d3402780f5026a03ac59dc955173e22643d289050e7e04644a0834d176d2aa6482873e8003091c0008b7b048e00045548b3a955f24cc0118aaf185f08541924c2d92ca309e10e83249553091c000832b155225545cf88990f4a241439f8bb78c7a091c08c894101ea24ec0118b69043a259431f896103f60c540738b0a955300041238aa916f52dfe4948bb90e7d220e47988829553091c0008aa9167503f607e864516fd2aa61958119128224cc0118aa896ff220c3d4890b0e7d2dee19d894496770cc44a44001848e000461340038dfe18ca000c003048e00044a480f50a2a25643a18903120a1ebc3d28923106e2cdc4a6832307720f3c5f5897487b72dbc07a8b3a8007091c0008949023225040148027004a0d1c4a2851512b21d0c481890512161ebc3d287a91146248c41b8815060e0e544b8878912ea16bc5f5876f16f614ec0c683c107b6191c275800296f7091c07a8029004a1d04481890512161ebc3d287a9124620dc40a8b37047e2534103832907720f3c5bd4b278cc618d244fc89f173d00065db8c25048e04644a080010e86241448587a50f5222644418b9f12aa15944a880fd12ca091c07a8325040e08744a2865116fd03f601580250c8a2c9a000c119128203d4000893112b2156c4aa80fd06461f8c1dc879b0f92091c49c89310e86240c48387af0f4e248c42c859512e21e244ba87710ee613b40c785dd011230ae15983e898532d84482489f913e1d043d5890c976f30941238119128203d419183b90e86241448387a50f4e226442c8b9f12aa03ac099831303522eda613c95516e32dc45cf4c2582320d0c4a04c05980a25843268b7f040e18d2602c933004610a4319861508a207d428d802095bb0d443aa424792da091c56e811912822eb4602832b0ea9308e103832497ef1ebc451853a975b0cac3a94add848e25b456e8bf7065a2eb25fbc32b023225045fb875698432d5c48a4c178ac21d5a56ec949048e25b41958add01ea2e6433c8c16983f2c4c3154c178e9204644a080f5127624cc011867700aa04dc09a8175032e06ea56ec11912821d5c2b08add12b1091e4b68247023225041a587530eaa3016602856717e5305637b8afe848f25b408c8941048e2fde2b38c14848f305c12389490eae1e345fb4c1d8f5e248c5f54c1b8cee1d5a59dcb37129a2cec1914bf78052009c4b8839517ee2d741834c1782320d2c4a04c0d8b5e2fac603cb2d0a752fbe48488a696632494451424797de04644a0835101ea2cc43aa856712aa2e7c44e87a9048d301644e87a911922fda598cb3117de2b7407a8c1717d6248c3d788c317ed2b76598811912820d4407a8c170eae159c4aa8b9f15ba2faa5f7c959023225041a885610eae03d45f74b139626230a5f7cb19040e18f401480250cf22fbc4a24bf78c7a197c3358be197c225925f8c1a9026d2fbe32f866b047e2594606896097c32d2c4b04bd98c0e25825cec1fb16ef19bc3094003800608ea3f6c3ab0ec51f3e221862489c307ec33786bd0c25) (ReplayFast.packedGroup 6 0x26fc3cd89ef0b5e32c465b87af0fce230c303846d19720cac6074cb9815a02a461a4cb7914614fc07a821d196b0d241924cb18d5232c2659c5e5082a14b444e87a91192181c58886a90c7a32c64f5878d190132be3258bb7162132b61bf876699570d3c3a947a593c6179412789eb00d2019c2fb86dd015e02b430188c30f5e233c4918595139e158c2ac89cb13a630143a487310f161e920d7c1af0bc1301603480670bee1b744f185e5015e02b460287330cbe1b7c654c7cf13bd329e05680a9065630d2652cbb70c05328e5778602956b1cec55a874498ef18f432f8c7713bd3286111863a993f088c31b4c9d867a1d0a64dc3bf1701326656689ee99230efc646c1b707c931ee19e874490bf24bc1f287ad8f5a217a63bc443156f1b8431247a58dbe27bc185c5af0edd093e4f181db06161e943f48857049e279c63d8ab7137e079c4e18c77062a0c44065837f074a27ac64889bb0672321407a8c8c9923159c645c595139d31de2f281db156e26fc0f389c300ce019464580cb192226ec2b38569024e273c4e584150c9e14b444e87a91192180418886a7064631dc1da4c91937e322c06581db0672321407a831106fe323619183b9036e0ce4092823307c1322e0ed831498f7093c4f38c7b18fb0d144e14c7b83ce31761a489be956f02b4054867904ad231655b88c691330d14188482d815a02a462e424f86161e9448281db049e277c3f7c63f0e7d17fe221862a849f17fc3a2832b0676093a2ffc0ad015218f432685ff137d093e4df80ad0152087412747ab8dc2189a2ffc25706561d0a185c9e3122e17fc4df8c7b13ce226418587ab1376079c4e1837f0c9a0cac3a289070f4e216448187af119e179464a89eb074a271c0db83e507d60ee41df822b13de1e243c086df0dfa189c4ef47ab83ce0d0c4e1430b8bfe26fc44c81e713860c2c1a189ba861717fc4df81e71386076c18b8c7b13ce17fc4df864d11320cac3a2890d0f561fbc065830b181d1ee620986008f27102c21d8472861717fc4df81e711320c2c4f18c7b13ce19341958745121a1eac3f780cb191603dc48387a710b2077c0f288f7118a1794119811718fa0fa439d89e31276027c1ac82ef105a1e4c3dc8847191a323e0b6839e991b179435483990c02131c0314c8b865632160db811e913317fc4df81e71386076c18881db0bfe26fc0f389c3113232144dd8c7b13ce19346464c8581d60c5244ccc7b13ce0c2c2ff89bf0c9a079c4e181df03ca23dc462889913c6273c64489cf0a6e076c2b785e512f624ec04f85950b2e27ac03187b90f261e441a18c850622103c1d2800d138e0bb439d430b8bfe26fc0f389c313a6323c1a189d3191e31ec2ff89bf03ce076c64889cf061631462ca89ea8617076c46285ff137e079c0f281df18f6274c6478c91139e279c32689c313c6019449f8c51061603bc0588c8912f624ec04f8c8b081e00343c88793192f1ee42cb80629917179430086a70ecd31464f188c518f6279c2ff89bf0c9a076c0f381e513a6323c64889cf191226ec19589c312f624ec04f8c51120e24343d387ab10b21fbc18b837f19160e9406780d5138e06dc03183e507d61ee41de82330f26048c3ef8100992326ec4e989bf13ce1934294855713963144483890d0f4e1eac42c87ef19213256354875c9923011c19589c312f624ec0db81250246032c059831706fe0f940c681010fbe1e4c3ea816b01bd323e44c8c8f1376157c2ad89cb139e10546488c93819614b2648c0ab0152041c0974c8f8bfe26fc63d89e70c9a079c4e181db062232366418c8b86fe31f2644c5e50d56105c3004c7d867e06dc3a38907121a1e9c3d588590fde0fac119812498f717fc4df81e71386231444c81db18fa0d1464289cf0ac6272c3278c7a990f197c3c6875298f7278c2f286010d4e1aa463d4c858a5a320e0658314990302bc0568c4098fb17fc4df81e71386077c0f281db12f624ec04f8065127e31f44e585630ad2273c20b840f0b2e018c3dc87930f22003405880ef068a0c5263fc97b1276027c06780d5158531f62ff89bf03ce270c0ed8415139e0d14298831498f727ac63cc78d0ec131de046808b074a0f643c3876098eb15742ac89cb082a273a639c7a712521dc22ffc5ff13be076c05680a90cc608741284c6f8dbe18ca635c1b301a6047a634c3b906511e564898794959706dc1f5480b959602223cdc0af015a01a403386fd163a1b743984629851e0a241f545ff922e22640ed89e30bca17fc3148c690e9a279c39f89030f5e233c4918c6b1386078463789ef0dc208a44bd80ad0152027c3138625040e094433d89cb08821dbc3b882bb032202243e4879b1016083a638c6970d22130c24f4c6f8f1227ac636c6a9157931ae4f1834118d323142f280ad0152093c12b82070e9219ec4f389cb0e7e240c3d788cf0c4e1b844f7878913d61aa42c48c4d13ae145c4e746299132278c2ff86290d4e1aa43b089ea98cf1ebc481873e98cb0b944e383cf065215343c14c5f81a60c022ffc1db015a02a431e863f0c8217fc12b89e713960d3c2b185691386273c4dd879781ae14b2314c8c503b6278c2f28601080e18a44e58415139e317c4f3879718ca0cc44e14c6586560c54075833d13751e5e4f185e503b6101c31489cb082a273c62f89e7015a02a43a28903120e))) (q (ReplayFast.packedGroup 6 0x23cc41d830101ae0d244f844b7959a1b5438287030dee254c4c98abf02e612dc56fc58514a114be63386fd0a5e2b7c56687171a761d442ac8a7318ce14bc69e8adf159a34ec38b87510ab2256c55f83a9147a0b942b18a4f0ea60cac353837f0c822d741a48a1296bb079c5ae8cd29a77145453b4b83935e027256fc7050e06297c4cb8acf813a238e2e883d70f0514be37e86f71a7a235438287030dbe14bc533899712ae27344ca895514ca0274566817d0d4e1b5455f815d075205cc51d82e5096e238c53044b795be10162c18405096d14be37e86f711aa145c29748d58bc61794549452f8dbe1bf437b8703159a34fc38b82a90d4e319c382852f0a6a146428d88d5152a269c4b387530ace158c0108abf0656280452a83a904fe0d2459d896705e2081450c81d903ce011c103860317d208fa46acd490ea6158c46a89531a76257a46ac56305521a9c55f83a904fe235451f8d4105ca110c320873b1706189246ac8d51a76351246ac8fb11e6232446a8d4b0c4e18941038443132600845678b0e9a970d2459d4d498d4e26bc4b789e5135a25b454d8a83013a2afc0be815d0752291c17288e38e7623ec47b88f31232238c452868f0d2216dc24b825f1a9114be36f86f70e062b3438b86a718ce1c142038033157e05741d4852f0ea226bc4f289ad12da2a6c5418a47013a0b940be873b11f623cc46488e30c0e1a3c34881e90936125c6a4c26110151f1648887c49a8f0d243a94d4594720b9439d4b5d96ba0bfa6a1c3fd096d3506541856314a12c4e58986009a7f00bc0bc8abe9a7b319c37b86fd151a258c5448a8b14c617ac5668717157e1d441d485590ac629045388a5305ca110c69e8cb18e7632c429d4d3d8b4a145c53e4d3b888619042d28d1c98cf1e243c58aa09147319c4514d3985ca0bfa69bc3cf065134d63c3877e990332043a44d338f161d42698c677163d33b605780a9086e110c6764d2f8dea18ca683c5631a0d226e484889a9a5b1c1c3bf48c79212231a695c8ab117e24b43b74d2999fa279a3f5c9090fd5348e691892a9a4f19ac3ab4cd18bc6190c668488192122202692cb5b0e7d348e57586249a0b18fc32289db1396155c6824d21818a0de25bac78916e9347e2218d1d8a76189468dcaeb11512c7e05780a912fe023c2488493083a118a467cb1f119d2d665ac876e9247248c3b94d1996fe1dba68bc0af015a1b7c37087330d7e278a68ac3cf075d344e662876e914f2424453853a9a2304c44dd4d0f815e02b435386a90e621bd44f14d0d971e1d02682c63d0c8a3412685c3b90641342632c86349a0f19c45994d0593962cce05780a91665340e21b853a9a0304e44dd4cff8cda2fea67ec6cf015e02b43c6866b0e6d33ee1df877099f3225c31945278036007c2934cf78bca180a3e4c7c9011133d6221854096ab2d5439f4cf3971e1cfa678c6570c2133be04487cb11de1f9407d4923963e248a63bc0af015a31da653c33f194e26fa45ec8bf117933b624589ca99d71bdc3c248dd91ba1a4266ec0ab01520d442b38cdc99d310dc07a854299cf191439f4ce5879e1e02671cb31116d338631e873e99bf18f43a24cdd81d604e266dc78f0e6533661c389c699af17ac3124cd587721e02669c1e7161d33460f3860495bb158456e4ccf815e02b43c68ccd8cbe1cd2665c0af0152115c332855d0921332606b8302998f19e44df4b83970623da662c929198724244694cc183ce0bfc5ae8b10997f1afc37a869c99671b3c3094cb1914a246447b4c818f0e18f43218753137e1e6c1a9834f08da26ec06b89c298ef18f439a87370dfa1b3c4ef863f13b531760f3830698ab0cfc6024c459662240a602c6510e891ebe0458065019205623d4c08b12fe031c08747a5868604e23cdc0af015a1bdc35f87328e93278c2f2824f0e9232c430188c30f5e233c3d285f7015e02b40548069127e1e2c3cd873513be1b7c31284370886272c2b1848d07fe10ca3d2c9ef13c61d2412785e50bee02bc05685af1962180c46187af12461e9439a86df06151e9605780ad00d2019c3c6876f0dba1b7c3984749849e278c2f2874913de19dc62a89cb0c06230c3d788cf18ed1d263a4824f13c617943d289eb0d52180c46187af119e19dc60289ca8f4b1d2412789e30bca1e9430187a78d4e1d823d2c8c30f5e19dc32f89cb1966277a236c46d0cee31144f187a70f521e1c4f586a90f491ea63d38c4508da158c4e7824f13c617942fb80af015a02a46408603118623243d787a9119e22742968407091a10dc3cd873513be1b7c3124c458c7a1e9c2fb878b0f361d4c4ef864318b91e9e2368563139e27bc2d787a7015e02b42ca89eb0f1a1cd444bc6df0edd1e9e05780a9124624a43d787a7112e229c6224cbb8c7a190432789df137e32e61a48cb888db11b44e54ca99812180a236c46d049e278c2f28ca9197627bc2d78c550c06230c3d788a3124614fc07a8323197b0ee43b94c5593c602bc056808f011a1a9c65887490cbe315265dcca9049e278c3c587530cbe277c65987af11862c3c35386a9196f2b344f54cb388861e2c4f185e51146233c29d86250b461b7c3bf4ca98bee093c4f185e5015e02b43a6874f19021cd430186df11861ebc4678923061627bc3cd8ca888db278c1278cb3139e159c4dd85e50bee18f4320864f13be) (q (ReplayFast.packedGroup 6 0x21e2433c8ef10dd20a647788288f9b24043e6479992021e62401c90110051f8e48087e28fb324043ec47b592021ed23e8c9130fa1219648988e690c7244c445481992262062400c91310011f5e48987d6909b244442648179222205a403c911100d1f7e48887de9047242441147fb92121fea430c919159d0fe648c83f89087246445748339232210a410c9251041074649281d0852b218414a40bd90c202f23f8c8610fe11f4e45f87d28f8722fc3e14831917e22aa3e5c8f30f951cee47f873a905f23f439d482391f21cea410c8f50e751ff647d873a8beb23042fa43f990c60fe23fdc86507f11f4e43383f885df20cc17747d1905e0bba3e6c83105dd0a5641182948f97208414a41d18ffa07420c9c7fb032502f63e980bc8f871f4405e40898f9a02223dfc7cb0111018e3e180628f7b1ef403147a18f7e018a006c7a100191e7e3cf800c8f3b1e7400647998f320032660c64f1981352e0228d4a8f2300a43c84b738bc62dca698c5631a6131ae1978c6a977717ac5dd4d3d808a34f26b6c3531ad9334e3218cd298ef1e2463b42dd814a0b7206ec02701b9037e01380de83d700a40f541ed805207b2080c039020103ee01c80fa81ff00e407f420f8076083a108c03b0421084e01d8212889b00f4226444f807a113a20dc02b083510660158418809700940254049804a0122285c0a70a150136012804c81b7009c06d44d5815e13523cdc7890f3532e63338cb888c70114231445f808a117a230c04508c110c6019843080ab00fc02a4513815e144a078c02f01e103be01780ee81e700bc07942e3815a0b8a0dec0ab0379014601f805080a700fc0294b0d85062c32580c0451601043e020810e885b00cc2164205806208120ddc0ab0375089e0218226886700cc219442f806610ba21ac0330869080e0188202840300c410041ff806207fa6a1c4cf1a850ece01983b28fff19cc3ab47918bc617b42f7800d03da1e4448887fe9b3706dc19783e4965301d41db48f7923223dc5944d9989621a726cbc50109e61cd227ac72f09ea1cda6cac4b10e121a72483c9291212241c3f74d938962140a5edcbdb0bc1364648b87429b1f30f464a48df96ae1dba41ccb4506151f1e48488388f77246446f439d8b361b9c04487c712261eec1ce86b10d5e018a6c6c4270c31362e363869d099e184248bc917120936260cf83789b0f1b0436180769b0b09c41bb47c58f8a02226c1c29d04f9335e2218cd69b0314142f0439d8eba0e741cd859900c535fe2da87729afb05ac18047c180c622d43e04d7b8b7214ea6bcc2d704ad35de2f18a628f2b1e540064871916a21c2436c90110d935d6449886b922621aa6b9c4370a8535c6027812e9adf075c1bb4d6d809e15a409b49179232245c3ae4d6b85920df26b4c6e10edd359e2d48d189acb09e41bb4d638cfa1d5a6b0c5c70f09357e0d485e09abb19cc3a94d5b92521dba6acc4270c212b661be837702e62b626abc6c50d3d302e3698c0a9aab1d9c391876490eb244443a4d538c0618242f384189aa3087419048d39212234c3134d4f84460ca26a6c64508861cfc622854298e731cc4694d4b88be13c427f87309a7b0f345804cab859a09f2633c5ad0bc2137429d4c6580e601d41d74bd5834a0f625b9c63f0e822d4c3154b13862a0c440bc80ee96130e1c522452f961200cc30a44d589aa144a25bc4b70a5e01040218b191315151e33c8caa8a5f34f42a3878b16e60f542974acf91ee1cea297c5471a7a14ba2a5c1f10c2512de28e84b68a5f0f5c04e44b78a961e2c567852f096e268c57bc6cf0ec112de69e85470f162dcc69e854715ee12da2a5cd3d0a8e1e2c37e8b75170e197c3c085d10a9618e456bc04317a92b3e69e85470f161afc37b8ad70f022b3c1b78af70d42006457c452f9a7a1e2c5df854711aa2c4c2ac87510eca12dc31e867906fe35242978c6518cd2c4e3c587a71a7a1e2c5df8547096e2c4c6a4c70507a21e02589c52f1626319a6a2c6791a8d34f62e78af2962723544d38993132e19045894c7d8e0a31d61ea8780896f1e2c5df84b70ec92efe2ae8bbe98cb264c6328986972719ac30c44b78f16151c56787030e0a14bc56686cf0e2e1d4c3a8832b0ac2147425b452f85ca34f225bc73d0eb214bc37b86fd06fe12dc54489ff1516035c2f5873b17260c0225bc6fd096e2f5e2c28a7e959f0dfc2a3878b0efe1e042e785d118ea1d4c3a885590ac215741a4832b07aa2b3c04e82e51326261c4cb8983008e06dc06b812517ae0c0263ac78b0a8e1e043bf85cf0ba20dfc31e865f0cd619dc33c83d5159e027417289a71326268c4c385e318cb0cb46608515132d2c4e20a88c98e76180457188fa8a8f1e2c032806719fa1e6c566876513b60dfc58989c711921dfc1d7854717a5232635389e30bca1e2c38b87530ea20cac63a824f0c0e2324479883b1a7231f2589c78b0eca0dfc56686a719fa276c3cd89e30bca0e944e18c650e2e1d4c3a8832b0ab215842ae8c75049e273c4dd89cb0c0e035c58988cd107e0c02632c78b19c92c4e17287390dbe1bf438187051a7a31e467e8c6513be1a9c4ed8207082a190458986269a7b2b3c6338041008634da633c09d15ee319a567c98f159d319e2e88782896f1e2456687170ea60cac35386fd0dee23541bf84b70c82105466086011192) (ReplayFast.packedGroup 6 0x316c18081db03ba02cc3cf8cb31c5e2a7c2fa86c50886185c2148a5c9c63061c2bc4e2f8bd6195c54c4def9b8e37bc50e8da11c5b24a45dc8c309bdf371c6fd8da112522ee46f78e29150537be4948bb91c5224bc3d68def10662f34172852912da26b41df832d0702366c180836906ce34e41f1813d0282070c0f182d901ba1f5470cc817158a17c41334e138cae18ca6fdc2e51c3534d627885129037371c2e983571a6a206c5168a911bf62a346d0892f0f5a0efc1c08d9b13fe159c4bf87549bf7285c6e5cdcb1c51206e2e983571a6a371c40d8e131b8e38646fd4e218c062ae43558ac89c33371c70c8a37141625244c489c1146628ac3268e210e7e359c4828903108621845988b5705d60bb429d853f0ee613ac0c683c506c61f242bc83f50f3138ae1e383c5101538a619a87429c33371c70c8aa31442387e49b8aed186138665c58a1d183b37343a183bf183a240a40dcdc7103637ee53d8a13171628a240dc81b1bf62a1a6f4c0dd0f3a1f6a40dcde91036384e51a8e13143d206e1dc881b146e282c5f58e21125224ac5f788230a760bac1768949131238643cc89c10b16161c3de87cb1c3d3866224843b145e383c51247cb83ca0e0c16d825f0f95206e1dc82e5103620844308835124e1dcc49b8a209037206c70c8a20903717942f485e705ca0ee45c58975136a24dc1968381106a2f34420885706d20d9c1f1814105b20b6c3cc881b04cd389e2b38e009bd337a451b8a0b129226244e083bf17d624a4496892f17de22f43d6853f01ea0c8c195898701f206dc2f08c6707ca0fa41c182d90f8a13140b68c529c4b03d41914e238cbe28ba710c5e51c3f37945184e1d82822b0a6f4c2e51bd2288470c8e1b90c237ba70cc985128a0b9429485e70bd20efc1c08beb1252249c49787c710661eb41b48d9b027a05044f88ac50ace1f543aa80dd06560c0270bc7951c0f1f8407d4de985ca381c6f44e158fb21ef2703ce071c272e2c5524e118cbe1d4a478c8f10ddd383e2b18e0d8cca1d42705c0a701461782703c5e517162a7c6f2c6bf0ec134d66f28d351bb5374653885a514f9275e4eb8019002a005c4554d359a6a37cc6e88a11144e29a417283350e8624144308e070efd37466e885851c1325744ce89d5142a2a0c0f383350e86378c4824d359a6a37ce6f98a629c0b106c00688729a6b38145088a2714d60b9469a8de91c0f178c2f28a650e0e299a702c585142a28ac54282e51a6a37a42f185e514fe1c1c5404e038ad238061a587549bff0b944304dfd8b0a29ba6fdca15171628aa6f2cde51bb537e66ea81429bef1e643fb47cb8d5a1f2a6fac34b0ea537966e98dc71bca29b45318b8b142137966f28df38b0a29f26f8c831125a36826f2c5851bc937be4938da09bdb21844934deb8f4e18226f4c73b107e24da6f3c03d09c6113c006887a9bcb371c5438b8b1429378e1728bcd10c20c0c69c85e70bd203640688389158a164c6294de190c2178c5394ddf945616945144ddd9b9a1d0a6edca3b0b0a28fa6ecca6d1baf16145434b8b877e24dc5c587729bab1fd455c4dd3944e37462c28a2a9b9f2f3c2c9880a9b9b0cec1988a0a9b97240c5ab8da0926f0e0449b4dc79b8e37262d485af14dd371e53d85a5150d37162c48a829b8713cc27e849095b309e456c4dc1971e32526dfc19f02b136f62c48a869b772a443268a209b73302c03b8db78856185a6dac2cd05a207626d9c2210c7536c613c8d870d3d36be6c3869c9b5b19b43084dab813613e4352829d04f536a633086329b4f024404a85d49b4b13f423147ab8bd61eaa6d1ca1b140606dc19c83e49b430efc3b94d9d9b3a367e54f86a91521367654f89b715212d7646a8acf8d5218024dbc5e50c0126ce04b85d88baf00c401783148ba7175c04c85d2935f025404885d893571c74391869c934f068c0874055815201524d1c58914f9267e14b869e933703ac09949978b1222aa4bec01b12f9264e0398156931f0114021863a9317185c488c1d51221261e1a589f29307079c58a497f869627fa4bec0e512e70c5418982a50401257e2b1893f8cca1d5a49bc2e5065a24ce0f382fe924b158c48cc6710ead0a7634e829d0d49244e0db833907d5244614c81fe9213079458749018c862d72010c95b004123fe4ab88fe91fb25cc47e48fb92de23ea47cc97711f123d64b588f491e7254c47948ef929623ba473c94311cd23064b388c0917f258c45f48b5928e22d2457c94f115d22ae4af88aa813b24fc04e488b927e222a43cc93d10f100fe016803e806b24d401a48538046214a02ac02d00a90146016805080a700b4029404b8142012a024c0a100910136050804c809700dc0254049806e0122026c0370099027649b809c8033006404e4017802e027200ac015013900864cd802091ff265c01048fd9366008247dc9af004123e64db802091eb26ac01048f393260082477c98b0041239e4c180209183269c01048bf9346008245ac987004122be4c780209157267c010488b92fe008243cc97d0041024e0498020812302440104045808a0082021c043004100fe01f8020806b00d401048539266008204ac09500410106020802080c7214c031400d90a600323dbc8530f6d022645a80888f3f22d43cf47dd916a1f723dfc8ef0f7d1e8647787a08f3b23bc3ce486f91de)))) (q (q (ReplayFast.packedGroup 6 0xb9417d83890ec22eb412f86bf14353a361c482e5050a2eb61df836685f71dbc17d863d175a26144de85731d0f24a43e38e8b125e1eb4493883305ca0efc1c08dd507c60da41808087105302d40a287f910520b7217dc5970ede15cc17d8927106624a43e38945137a0b941df838106d20c1405a81451c0f1fe42c987a085f73a1c195876f124e20cc4948bef128a26f417282fb077e0cbc1b489f10eaa1584509853f1cda02e47034e878ede24a43e38e8b1d0e2ec469c4e8b85ca0e2c744c0d906013a1e493883312521f1c4638985128a26f41728573077e0e046ea830106d20d9c04380d1038605143fb87f9100620743d081ed1912099a6eac92f0f5a249c41989290f8e0b941df838106d20d9c18083e3016a05141568dd49d0b006400a80429d071a4426186969d031af473e4e7f808e11da73ec6570c2539ee5f58e798a2a29e273bc5e50d561a42731c1e70bc6334c3768e629c4317943748e209ceb1d0c739c905121e2f3441987ad02bf0b941df838102bd39c60f3864d163634e2725c1e70c1137666ec82469c7324bc3d68927106624a43e382e5077e0e0471c4dd99bb238ee28b8a6c9bb3145c5088dd91c6f16bc706c51d14bd2ebe15c8bae82bf0c041b483e31b360f9405a815f05b203743ec87c89bb30b942b983bf07020cb471d87729b9702d471b42479c96091c6e94987930e1d4a4bfc8910a1520de3748770848f392c6ec8e4b048e39a441b833512fe16a42da85b314c225744ce89d5150a372c53e8743120a240c5e68b571c1a2ae47048e6d8b2e164c5644e09866a368e1728da29b971cf4704497f9b9639a241bc61d12fe36842d485b50b6629844ae899d13aa2a0c41b8a7d1c1a2ae43e2886b173627f406b833305ca17742cb859318a60e240f18307106a20f44108b67178614b45bd83f308352e6e2b08b9a9c1b0f143b886e91cd9378e55c80b90f2920de0f385a913aa26744ae85dd1c1a27f42b087550656378c1df8857106d38360f389d5133a2574172833301ae378c18187e9106a2dec4108a510bc615747068a7e92ff25fc737ca691cd71614541497f925225fc2d48a611cd629f433587eb0ea215842ae89fd14a2035c2ee8b7a9cd724a43e3893692ff25fc5308b8b14fa39ac736ce41150139ae49487c711360b945cd856113fa0ccc06b830303b638d42968a7f080e196430a497f971624bc3d683bf0702366c4bf85610b0a27e24bfc7510eaa19ac4bf4e699422161450a4e678ac238024c3c1b7130d39963268923877e0cec4914e638c0a2ae42648ac89cc31ae403188ea9cbf0efc1c08d9b12fd3976133881d0fb5396e2ac87509cb327744d2880a9caf19445294e558f4e2402729c5f110c1394610582091575393e28287329c9b2d643a04e4b8a2a091a724c92917723772717c6150c220a9c0ff4e179866144a6fec1070645368e1c48c1d83c60bfa43ac87510d1206e4448c52848f206c60e82470c3b29ac2c28a84848f37641238dc70c3a29dc5098dcb145118761238dc70c3a282c5198da112522ee419d87428c3b371c1238da31c8218741728a1515062a0419a8e350e8629fc4818b3116ae14ec3b78c6f886e31ba30ecda112522ee430e8743066a16145084df197ee240a6d1cda3146628ac7178e411461368e1728da30c7a2a0c39f8905120621845988b570a761dbc310865714fd368e31e8da112522ee439f861d8b0a29a2123cdd9048e37f452f42478cd6374c6e3824705ca29843a9832b069627f406b8da11252226c3e3852d0606101c0ed8614848f0b947208dc7048e38d430e8a570ea215a41df838117d6390c6d1461d85ca110c29d8cb1115220c4441892d0d9e1dbc30886df0c3a101c396850508dd091e6e38df11c661d4c19582e50e7a14ec29f803d086e091c6f786df0ede24a449787c710461eb41fb83bf07020f9469c83011b3606c40e380b31c2d391e3ce87e49c6716145324c1d903630747198a3514f22a9433587510ace0efc1c08a071c8b2fac6cd8e438f5a24ba719cdc71c66288453d8a87146e0b94335832d070227b44da89750ea2159c2b18a0914ba06dc0238e41153e390c3f587c71046048c5bd8d390be217cc07b80d303c62b142c38c529c8706dc1c088591176366c48985e107760ef416d858b0b0e141c4054e418d8a1d82719cdc71c66282c5158a29077e2fac494892f17de1eb429d853f1c8227044c489490ea21d4c2b38563065627cc51281b701f210fc1f483e50b16161c14582d91015390632c8671145e110c5124e3f8bd6347a71ec66b0c2538ce6e38e331b4224bc3d683bf0702366c4fd8567173538ce17285291c6628541df832d07022fac71dc929124e24bc3e388330f5a38e618083691b360f940af80b502fe38de0a280dd0fb21fda719c2e51c6625144c283bf07022fac4948927125e2fbc41188330f5a14ec29f836706d2366c1fb81cf027e050470b4e358bd61b8443089270edd38ce1728529077e0cb41c08beb1252249c49787c717de208c41987ad1a720c0429d853f06d2366c01481dd016600f41fb813d1bd113fe27f845e9bdf19643194c1d9036371c60e8a351542287c6e58aa4983b37bc51b8a33183a28a2717c63d1ace1b8432b8a2e9bdf17dc6e382e51bde2a8c4ba89b5144229ec19a8743120a240c5e68861166214ec29f83f70702) (q (ReplayFast.packedGroup 6 0x2e6c4fe8ec90ee6249c5c6881c9737162471d891516ae2fac5cd8a6e9c771624294881c9c4716242ca8a608d1b388c3468e3a9dab061c05c81449da706340c181229da306442d68ab89d9f178c32186049d9b1fd40a248b38f4222ca346ce23048e0efc346851714213b162b387549c2b005c45a468d865a1a32608c0b501b92cf600b88fa8d1b38542b982e5071a166c346881d8b360b941c6875d0b322cf460887731252249c49687eb0f8e20cc45e8b3506020da405a8e0b159220743de4c118b5e30447628ecb8a2a2742762c5af0b363b1c704c5151331207670488930fb23b12346c91b122a1f1c4208b571a72368c180836906ce1dc43b981dd016a0ae42da81450ff22074133868d10453b16042818702fe03742f08123008e142a70ac32d132a27344aa85731c2a166c7628ec98b6616d4172838d1d8e246c48a87c710822d5c180836906ce1dc40668bae9d8f16cc2da82e5071a1d742cc8b3d15921f0455c88e91d8e1dc449489270f8e20cc70483689d8f0b941c686e905720d9c35b88450f8e260a59ec2e5167938564e6895505ca0e3470685af17d624a43e38bef1b460c042cd8ebf0b32385406e4ec59c721dca761c2e5071a24144818bcd10662d5c2cd83690ee616642da8e089d8316bc28a8a129d7f02cc29f4ebd8dc22a5275dc5070bc134ee2d78d3a9d731a241334eb7804e009408c81209d6b10a430c4eb1820e04d2757cd391b4607745614e97817214fa704c2e51b460c043d080b50ff205125b7cb6f1c11388e2ca8246967b368c1438b3d1069301e2f18cc0974f17045d3498789d614ea17dc5c1180e3062123c24705f628dc4c38deb8a2e289a4c3ca3514163a5c51983bf15ee28b44c3832b067227cc6fa8e670eaa28a42b485af17d628944948bef0a76110c7114987930e3abc3b98929118e37ac0ef81e50ec2231c4e08989138625244a586a70d7e2afc518815d0bca3224300882318a6103c7584eb3882e202a758c2ed158937ae3b086a70d7e37aa5dfc5e51461261e3278a25177e28a45f5892f0f5a2ec44c34eaf8b5e3aba4c3c63d130e0f9274bca3514160efc74b864d0e7e240c5ab8beb1d5f14745144ead882a11ca755c66117c53a5e6e6874312062d5c5f58e969d5317a42f387949bd733dc5184dd98b5e14fa17dc2e5048e376417d8a1f154a37ac5038333077e3a82753c83d178620ec44180d7008e10545bd85df08ed3a960eb827a9bd7287c1968dea9d2b1e640c387f7028937ae50f85731bd62a841df8ea5126e2a3c5cd8a790b5e2fac4948927125e20cc3d68bad1d293a9641a8b5717d63a8e28e8a789bd727a44d88743120a2f341df83f387e6316a17dcdd905f6091a62cc0d901a2314c3de8ac50f6a0824025823e85f70bec510832d05ca31646f58a091d430e046f14e07926e2a4262cca2118b22a8c4f689b512ea0b947038a7b1bd6282406b838107760ef40db8301106a20f45e68b31117a215c63389130b2e164c3e28e4785b6314a6f5ca2118b22a8c1a587550ea615a452e8deb03ce19ac5484deb8c7a0e0469c883b15c619ac54884151bd5381e17283811cce282406b81b7060220f45e18b7b177e297262cc9ed12ea0b942b983350e8624144878bcd10661eb47458da307020c040688e0718b22eb40a2836898b30cd43a18905179a0b944f689b512ea0e0418080d701a2316c0ee8da312062cc41dd83bd0a3a3a3c53d85ad0a7e14ec07d84451c8d0bee17d8c591d42373450e4ea1865a316274cc0a1014a090a2fac2b3057a08f21f9c74312062d5c3b985b30b6a1dc44828bcd1d1620cc5b081e303ba079c01482e50b2639b43e08ab910c21ba437682b90bea0fcc1b382fd0a593a3e7368ab898b30bec62c8e990b5e0e043b08e8f1ce23a7e28e8a769d3315cc6d08e8792521f1c6d18e8b05ca2cd449787ad124e20cc5dc83bf07022eb41f1836906ce34e418082d9046a070c068873f028a26b43fb87f90f322074749826698b30b942b989bd130a28741df83811d0e1d0c3b88773120a16d42d98bcd10663a2c180836906ce03445d742fb85f60cb462c4dd588ce178262cc2fb1d32375474f876d18b221643b2837f0bba0f9274fc2fb1baa31644948da09d3710543044dd59baa079c6d085af1d2f1d84747c6cf0a3a29c26eacdd5078e3a3a6eac5731d2e16cc6ea4e999d323a6c67d4e9d8bca29d274dc92918b31f1c62c4e9999f60bec74c85b30b6a37561df89290f8e3a2c0f385730ec224bc3d6838107ca028c6ea86cf13413a663b7892f0f5a3a641e38bac9c33164c6298e1910453a662b982fb0ede3a5e4948927106624bc3d68e958f8e3a2c1728b35077e0e045c58d9b07c634e4180836906ce0b6416d81dd01a205143fb87f9103a099c74987991302268459fc34b167d3a4e2f8882285f70bec748c5af1d1b14745094de381ae366c5e8830084df09bc34f42fb930a25144de82e505f60efc1c087731252249c4978bef10661eb41b483671b360ae44f88e8706563a4c3aa85611426208c29d853f039e13ac1fb8de29d0f24bc3d68927106624a43e38381077e26144de85731a722eb47468e8685f70bec1e3876f124e20cc4948bef1d223a4e19582e507020cbc1b489f1030e1d542b0853f14253a4617d83c70ede3a3e49787ad175b0e041c4c1b107c90bee3b789271066) (ReplayFast.packedGroup 6 0x3ac18946dd80e601c436e4f4f85b20afc2fa83e103b63d361bf83169e97150468dcd1b0c553d2633b84929e8f100c27884629e8b11242258aba9e870eac1d680769e83246c3ae4f3f87f6118a79ec37905360df279dc2b50392099279cc37906f60b2c6c14f3783f6184a79ac395065a079c799c8c70f8e3cc63018f2f8e720bfa796c34516320c8405f83cd021d3cae1e783769e5312fc20c4f278bd20b9c4114ac183c22b02792c2071a150e6e1cd86b50eb93c8e2f482e710c13c861a283209e3f00f45648f1a9e3b173c38887849e3713a40c88ab89e3308741a482529e2f033417483009e2b19343a04f13802e00640204f118b7a3062738c3351ce13c3e37a86349e1b00bc01985349e1710ac6784f09814e028423b89c89e0f16f43b74f0581ae313c576caed06013c0e0e381ec9e0314fc77fcc450e853bf606b81209def21144948ef69df7048c77cc7f111593bde1b386870ee130ee1978c3a96c72d8c2964c93880e324a77acae30ff93bce01b803b1342079c11f4eeb81ae2dea36dc6d90db53ba674c81e713b11046208846e958f00f401c85408d1b2b1c62942478d1a091c2ca8589144e145c5154eb98cbe1d5a751c3391d9139ee2cd859918a5091e3468247146a1e3473d4e87867206dc1f44e7b8d1a28cc6e6868d146628dc3a1890316ae0efc3b98beb0b5228a428e8a2a9ceb17bc10486269bd3196c5fd468d800a37a43464e078b2a29b26f4c59514da317e28b8dbc8d1b00141238aa50f1a1a325b7c1b701b91a360028a21154638a44828bcd1c0e00145528c5f000a28845518e29120a2f34481824714da25d4172833507020c040688b6f13da1a344da8c5b03ba076c36783570ece319473a8de9153d39d630b86130e3a19b4559842c9bd3164c3de88210be21e6262fce6b000a28845518529136a25d462f85170a2a2a1c53d8381066a0b946188905120620845e68b3118b60c042c5853b03ba3afc1fb8de89c7310ec29d4c5f866a0e044f689b512ea0b9462781b7120a240c486890f179a2cc45e188bd0f5a316c18085e107ca244c06684c507760ef41198c5f02461f8455c8c67020124660e78eb8903b15a448c4005800a207471c8e738b2a284271cc81d000a1624739481d800a20741df85950b120cb471c8beb1b95397630986170ce210b2706c3331875372e7068a60924316544e6481d800a0e3417285291cba16a42da83bf12420cb42cd881d123624543e388410602372c1b449218b5214a41998921103939ae28a85171b8d248619989210f5a38ea691c6eb0882348c60c4e5d8a520efc2c48ee90ee538661978e749b4704d409b8175037500166d18247000a1e3450f4da3800a091c735878d14d6368c2d48e5d1509368e19683bf070225c44f489b105ca1dcc4948927125e1f1c41987ad1b463a2c69c830106d20d9c1f181dd016a0b6470c493f8ad224fa735c2e50a5239ec73589b112e22a142d483bf07020cb43b98929124e24bc3e388330f5a34e41808da306ce0da477683e303ba04f40a082d91d0d317e1998c5f1b462b22743c0dd0faa205c5628e5304cd39ee2948573077e39ac7748e7a9cd700143c682469cbb16bc7514005848e0014724c7590f1d057e35e8610800b00147248a1d065a057a3eec9110d45057e0af80051c9229a43ee8e6a9c5b1c7430947dd800a057c7248a69143a15cc743415f800a14a40af85a90fba3baa0afc0051c5a1f7450e8aa115063bbc7798a95065a27944d68529125e1eb449388331252330c3e382e51b460efc1c08bad02be0da41b383e31a720c04043813d0282077411a822b01ba1eac72e4ef3943a24a43e38381065a2e2c69c8a8d03b632ce32b8cb29de32a6c2f28a8c9ddf24bc3d68eed877e3b9e1c08d9a8fbb00144948bb91c5a313c2948ee7142a24bc3d68927106624a43e382e51b9a0efc1c08c5b06d20d9c1f18301051204f40a082ad05ba03743ee882a9dcf3b9c0024e2d8ae614a40028e2d1dd72874774c32d1c713b9e4948bb91c5100160028da09dcb011c2394ee38dce3b92765c4c50bc13b0610f83209c133b8c3a14005800a16a47048517150539ce28b8a149c1300142d78ec11d9638221c5c2e5071538262d78e09066a38a42d985b50a5239ca772c1e70c9a38825d7c5e90bce132c56143f385ca0c041b4836701a2062c5d74005800a0fcc6d04ee3921a22f470543f38b5226744ea8a1514c22a0c1df83f2800b00146d04d7d8d8a1d9a1c5c38b1af900162d780051d1937ae2658ac8800b16cc2da80051bd53b8621b8474800b16bc74f80050a3a2742002c5930b2e16d42b982e5066a1a347148905179a20cc59b8c530fe60efc1f98005028a3b7e1c0836887e70cd47148905179a0fca76ec1dd06053a86362861698bf0b941c58c5e9ceb0b947504deb939a265453483351ce92dbe19a874315da3a2a346c33516dd091e123868d1bd616245154deb8d1a091c2ca8dea9db70e3c3ae828706cd3b66283843f08e93b5e35a89089d930efc71d4ec78a2a28a2761c4cd0a2538ee1c38c8c9737270c00a8019002e23ba346c2470d1a36f434682471c760cb43468247173638ee2c48a14914f24a422188a697371a3412383bf0b3616244ae899d13aa3b0c3a18a83173620d441f8b5712423b1c3b94b9b8b1227544ce895d0b36388c294898314fa))) (q (ReplayFast.packedGroup 6 0x3d8c7ee4cf780d600bc016832307720f346cd8cf69ec7004c008800f01ea041c7e288e69ec31aa44b54f5b805e00c4036806b062a0eda603c02f0062301c7e94eb1820a027262cc6df0d3d301e7af80130022003c2a488fb0c7a1d1c4858883172e24145e68b6117923dfc4b1855b12ae301c4a3867b0cc6254c46084150bc61804588829103c22ff406880d701b2132c49e893500462b2462987b3158a012421e8472980f18f47bf8963127a24d400980110046003c0f3854d11e619844608cd31d9e105c207869b05d20b9c56287990eaa0c1c1c883930f791d567bf8963081e105c0f3893d126a008c06b8f8f18b20a34121469b9efe258c0f3893d126a008c1818c1d01ae31622a6cf7f12c6079c49e8935004610545888e4b0e7217a42f384cb0a5a3a2460e868c8a93004400780130ab6255c7af854912ee15344a18eb11fc215a44ad89531f56255c008800f0026175c47787870ea618f434d894f05ca0e04603469b8f0e0f3c34d454d8a9225dc008800f0026175c477855b12ae04447ac83230b2a23f43c38f5b0eaa1e0c2a6856c9eb71d542ae89a70f053d661dc83cf1c32253a2a4c011001e004c2eb88ef0ab6255c7ac88fd1eb61d543a98f6311ce1524191832507723d84479867d0cca3f227b0c1b701ae3f7c5bd8f609fbf1fac42c8bb11b3515260db80d71ebe004c008800f01ea047c3f38b311bb215240104f63801e00440098f5b0ea61d542eb88ef1efe258c2ad8957005e00b475885690252256c4a9812f082a03d46ec88a517923d8a7adc00f0022004c7ac878d11f93d667ac855b80260044007855b1eb625dc7ef878d1fd3265c47e4fdf8eaa1d4c2b189530a2a256c31e80130022003c32f88c108863dfc4b185e30b5e004c008800f132e23f468e87610dc21afc47a4f5b8026003c008855b1fbe239c28a895b1ebe265c47e87870a2e1d543a988ab0ac616944a98f5b10b21d843b28fc30e2e1e027adcbef18863d6a7f3c3c310153f562dc87728ab7004c007801111f6156c4738f5f006600b40db8fd50a2a256c3a18903121a2cc445e899711fa145c45585a50a76178421b85051e1a15c4191848d07723e841bf8d549fab003c00980111faa3f9628a80209fc73d7c7bf89630e8e1fbc32689671aa2251a7eac0f50022003c0098f5f0e86240c5988fd48ab7004400780130bae23bc017802d1fc2156c4ad8c3112062cc4094812f01ea3f567ea8aaf8b4a14fa094c06b02522abc0dd4fe180d600bc01681949fab145c4554f5f80260044007832b1faa23fc7af88fb0bae0cc44774f5f8656004c008800f0bae23bc7af8fdf80d600bc016856703293ac62b08eb09fbb37644ad4fdb9efe258c32085e306460c8407a8107040e256c2218f4a9fab004400780130656175c4778fd5065a22d27eacfd512de19e419580130022003c3a9878d1f553f6601680311e33199c78c4fd78c9a1cfa7eac32b005e00c47ea4f839fa23e0a7eac3311fa70c544a54f6b805e00b41dc831f1ed60f9a7e8c70d0b961e127e7c183030a1dca7e6c7850e3a1e0a7e5cc3d15793f2616782269f8f004c008800f18c2011c479856312ae3f160db80d7023d3dfe7bf896f006600c433586149f231d745c688569f13081c1944f7f802600440078f89116a3dfc7c88033005e00c430b86a70d9e23f43a08905171a1d7455e837f062e252a7e1c37f077232327e0c2e910c13efe08383549eff0cac19a8f7e9f13004400780131f7e23bc1988f889f7f00bc0188fbb86820c527c4c013001e004401780311f760dfc18b88ef072a23f43678f889f773eec3538f889f7b0aec15783e29f77004c008800f1f121b3c6c888fc9f73252c01780311e993ede20a852c9f6b110c2854fb3805e00c47d8c3a5062d3dde47e8f558f1a2e1a34dc0130022003c3c087830dbe14042d1869b1eee0274460870f1ea91a6e0368011012e067c1be87610d3609f260ec39118393ebe1c882ff05130a241f140bd81a202f27d6c6fd0f093eae2ca88fc9f5309dc1be4fa789d218927bbc7111eed3e9613b83d106f93e8e1ca83e29d130e4c7444fa18e862ed41f24f9f8b8210fc29d4baf927a24d40118609175e18122fcc5f90e813e7633387569d7716b475d4f9b978621727ccc2cd06f93e5e3d386009d4f035c7534b6383ce2d8a7cac701059218d27c9c6e70f893e4601980310c7a18527c7c8690f62012c06b84189f1b1d0c7c5cc450a813e2601980310cde1862424c7a110913e1e4828ce089cf139c7c2c3f1093d3e0e13b809c932f004c008800f0b2a23fc28b89969f0320844814f7f8bae252a5d6c3bd17593da607a81071ed13df61e38d7e9ef705b47bcc16707c93dde389809c9eeb07a47b9c39105fd3dc613b869e9edf1d0c47d4b1b96360bfa7b6c6ff0c69328e32681e719461d027b5c1a9025d3da629f895a9ecf06dc1f28859177232727aec7051eb93d962f385e915893a9e0f38ea706052d8e20a8b6306053d8e0098011001e197c33c88c119a222d2758c02f005a3ac27b0c679128d3d7e19788e6980f19ac6038962832b04e409a8195037533de67b89429ebb1c0c04e4f5b8cbe259a7acc59512ad301e0098011001e197c33c8677118222d460389529eaf105c2078ac29eab38fc4b54f53833206ea67bc1bb025d1b260f48cf68d8f1b2436380769ea3) (q (ReplayFast.packedGroup 6 0x4c1aa85150cbe34bc31a822505c61cc46a5847d1e1900ce06b8f7f12c63d7c0098011001e00cc1c88baf179a215c4828bfd0a7322d417ec2db122500ce06b8f7f12c60bc408881291ebe24f400980110046003c29c822903ce0d54019889d11422b8c41f8303060e1ce41bf8393072a23f44a38f7f12c6181c353878d0ec500ce06b80330a5908e6327841516ca2d8a019cf5f01ae3dfc4b1853903ce315c42b87e902520bc4088822906aa03544b3893d126a004c0088023001e105c20a840f11e60bf4181883b15c600cc4ad859718a6325c3a68997036e23f4092811f01ee2b143b287610bd20dfc35383eb0472180a64bc53901aa259c09482f1022208a41aa8013001e00442ca8f7680671994019802d08ae157424742fd927a008c17e8c9698af3dfc4b1893d00462d845e68303060e0e4c2968947882e3d6a29ccf5f128e2ff4482890d178614e25fec0130022003c094834911f63d7c3a1453981ae3dfc4b1893d00462d845e68c571d1236045fe40d5801e004c008812901aa0d04477834911f60d1c473853912ae3dfc4b18f5f04521fbc4828b61121a2f0c5e680d7175e315c7448bfd1efe258c49e80231b03105c20a8ac90f6601346074c5781ae3dfc4b1893d004614b420b8415081e0bf43d88c53009a06cc0924baf872207a418345399efe258c0098011001e04a406a834911f61fbc4818b310a2e22ac29c89530a2a256c43fc4430d37169429d4539802600440078fe5001e004c0088517115604a406a834711ce06dc7bf8963069223ec3f7890d117a240c5988033005a169429d85e1086e141462b40d5801e004c008853911fe145c45580d51ec6256c019802d0b4a1a6c29d8c43086e23cc2b18677091d1a6e0078013002214e447f8517115604a406a834511de22d47bf8963114a2f2466986a70b123c3447e874d0ec114e6009800f002204a406a834b11ce0d144778f6312b63dfc4b188b50c86178c7af80d71f561fa443f88a5117223443aa81b711e6047c3a785390b4616bc31289770dbe3d643c244c381ea0ca206acf7f12c6004c008800f116a190c2f18f6312b623ec3f7890b15d6240c5988b2f121e1eb44868bc3172e24145e481291ebe00bc0188d810b4a16c4455851712ae1a6c4738355036e130c18b853906fe047c091891301aa033c5d74d819efe258c0098011001e22d432185e31ec6256c47d87ef12162bac4818b31165e243c3d68b9702523d7c29d8c430a7e11244798d8111fe145c4558f4f128615947864f4f9efe258c0098011001e22d432185e3127a24d40178023022206dc07c80f706aa162c2c38e510c4e3acc7a7880a9b03004c00780111efe258c47d87ef12062cc47b1895b188623cc29d8437121a22f44858b97120a2f24019802d0a521a6c473856f036e3604245474f825200cc016853b0bc210dc282848b0e9e123234dcf7f12c6004c008800f116a190c2f181291ebe0d2c1a188fb11de1fbc65181e7120a3b3c5888bcd0d353ace16d81e504792ebe7bf8963127a24d401182db05b208cc7598bae89873d8c4ad8f7f12c6004c008800f116a190c2f187ef12162bac4818b31165e24145e4890d1ebe24f449a80230a822dcc31280f901ee082c7288ab9081e1f4c431860109861a1425147558c86110c20a8ee48d373eac264840f0eaa0bf434d4fab9efe258c0f38bc9179a334c767830706060a4c1c98f5c9ec714747b14f6b87023ee27b1c0130022003c45585151ec524061c082e512013d8e2c289569ebb3dfc4b1893d004613247adc40f05fa314a758c10d065133de07b8f448b83170460c4b6383ce2d8c39c8b10980f1afc47e45d78dc21dc22adcf7f12c6079c0098011001e392c3028ecf0d4e17944b388f50dea34bc31a8437040e11bc11e85498a0a0b5c398430f8816179c30242fd926a008c17482e7158904a6094894f0022003c00985d711de0e04172854911f63dfc4b1855b12ae3d7c17e88f3061e301c7f18323064224145e689370602251c06b82191d62250a603c94f0022003c00985d711de0e04603854911f63dfc4b18f5f005a00c41dc87431ce2243c4a387ad04ae0b5c1f1430f980e004c008800f0a9223ec7af8033005a143c246843708a611544ad88c10e8631147ad4129980e00cc017802d00260044007803119ee0c3c477812900420bf44798f5d0a9a143c229848c9ebb004c008800f0a9223ec2ad89571ebe3f8c191890d17863d8a2a6c3cd0796027217ecc0700260044007854911f6156c4ab8f5f1efe258c01680310c9610543a38905121e2f245b08bcd0f5a15344a38253043a095c46082d70bc62c445fe80d705fa250c7b58fda825333dc008800f002600c4017830f11de301c2a488fb1efe258c2ad89571ebe00b43a1890512062f245b08bcd166204a44a9864b0a9a251c129821d1182110c7ad41298ab6004c008800f0a9223ec7af874312062cc46038129086e15047ad80f512ce0c8c192822508aa0f3404e41298a6e00cc017802d091a123c287856f025204bc07a81051ed2376404e85a312ee1c141e587849eb73d7c7bf89630a822dcc611c0f5184533de1bf8f5b19ee25dc1e7878906461e043c181a31eb933de008800f00263ecc67b88ee9f1f16e429f4cf78ab6255c7af80130022003c2a488fb0e86243c3d6890d1786240c5988cf701ea) (ReplayFast.packedGroup 6 0x3c0484041801e010204ac00f0129010e0078042808b003c0224947801e263a4a1c00f181524f60078d86926b003c589489d801e2afa3e9c00f161501de00780768d97003c365474f801e2b6a3a6c09f1276035c0db8baf024a39b43d9804c885f135c217468d8b721dba2fac565026115fe26784b48a9b0cf47b3453982e6055a251c5eb1045069e14c827a8253105c2078ac081ab2cbc22484a30fa502762f1806d00d601bc04e406b961e2424035409d9ca22ae411e828d159101be10585f50c4d01b60f2806b83be2b0a018c52d03ce008c2078303060e1ce4174816d0c061e6414987bc805b003c021804105ca34dc457402383c20b9c1814013985214b2008c0d70471003e7bf8963127a24d400980110046003c7af8129005a250c1a58343068e23ec47788b503ce19343a3890512062f244218b57166200c44bb806b12d6179465186ad00da23fc28b85151156371c4ad8d67155e1dcc342818d0af2058c771406d97923dfc4b1860518ae03647ae886080d7003c00980111efe258c094802d12860d0c4778347116a079c1a588fb1ebe19343a38905179a316c4578b8d01aa259c035831b0a9a1c2431d84f700d901ae007801300223dfc4b18129005a250c1a188ef068e22d40f3834b11f63d7c3268747120a2f3462d88af179203544b3853900d601bc3538d950ab602740d3851711fd156e3858f70834f00b44a18013001e00447af8129069623ec7bf8963068e22d43268747120a2f341a188ef006225dc0f38c5b115e243445e890316ae242c5cb893d126a008c0be810502a60ca41bc81a7040e0dfc0d48eb3047a0c1c16c80d91b9d01be7bf89630c9a079c49e89350046180c30487390bd2179c28b8c1d05fe0c0c4ab8393082e1a32035c00f002600447bf8963025200b44a1834311de0d1c45a81e7069623ec7af864d0e8e24145e68c5b115e03544b38b8d00d601bc2ad837902b2026425a86f500d9156e0078013002222ac018897706fe16a47bf8963002600440078129005a250c1a588fb068623bc0188977068e22d47af81e70c9a1d1c4828bcd05fe1ce465186a7060e02dc4558c5b12062d5c421893d126a01bc3b9876f07860f0436f869d092a12d42bc84db02d637e229cc00f002600447bf8963025200b44a1834311de0d1c45a81e7069623ec7af864d0e8e24145e68c5b115e00c44bb890316ae01ac03785a30a7236fc1bc876f06fe1b7c17f873919461a9c34e84f9096914e62d180130022003c094802d12860d2c47d8f7f12c60d0c4778347116a079c7af864d0e8e24145e68c5b115e240c598890b172e2e345e480d512ce14e41bf830705fe145c39c8957194618147b480d91eba0ca41038eb28a73004c008800f06ee0de413b819f0afe0274384806d8d3a1a9c55e8c068063003c00980111efe258c094802d12860d0c4778347116a079c1a588fb1ebe19343a38905179a316c4578b8d01aa259c036806b079e1bf45c887850f1223f41db83951e562fb46df819f00623d843ae4031879e3e0a017c7070f0100b60db8129005a252c29c8fb3129e3dac7af80130022003c1a288fb1efe258c1a088b50c9a1d1c48787ad07ca0efc4bb8539005a252c0178031062e3d7c0098011001e04a41a288fb1efe258c1a088b50c9a1d1c48787ad01aa259c37e8fc315cd14e60098011001e3fa2128c6b500670e5c3ae402d81aa259c128803310b20e4401680130022003c7ec853880672ee45f787c710263dfc4b1825103d2003c0098011006623fc06a89671ebe0e445d7851711561d0c4b78fd90a2a22d44ad82db036e169455789130226217412188bd0e9e2f62128c00f0026004401988ff022203544b38f5f113a23f412888c70fd6204c4408bb91ede003c009801111fe06dc7bf8963002600440078fd9116a079c28a895b127a24d4011865f1eaa158c7e3895317b203e40238b7b0ab63b6411f824301a6104c157880a84a3003c0098011006623fc088889d11fa09443a686a718f200b612880130022003c4a3837f070200b4457425190b209444cb8b6306520ee46cd4b63801e00440098111006623fc44e88fd05e203544b3812900da0874112835505c61afc37a865f0f1a1cba4cbc00f0026004401988ff01aa259c088889d11fa145428b806f021e026425a8cbe84a3003c0098011006623fc06a89670222227447e851512b624a428b88ab05e204a41bf8381115e09441aa821d132e0ca41bc8acb8336043a4cbc3b9079e3f544bb4251801e004c00888ff04a204a23a6c00f0026004401988ff0222227447e8129132e0dfc1c088af005a0946786874d0ec900b6088885905e204a41aa81b701aa259c10e8f5f00da00b400880310cc6094416b82df07d209f462449979efe258c4b585e5117621640078013002200cc47f8111113a23f428b88ab1efe258c06a89671ebe24f449a8023128e3f6428a8f55116a256c2b181e7036e366c489895317b20ac42c380471d76180c2c588cb18a62f0c76987c4928f216408882f101aa259c0948f5f005a00c41aa821d0cc6094416b8aca913b0bc406a8967025222744a3891b1579251e09480d512ce0bc444e8f5f002600440078bb91ede3dfc4b180130022003c7ec88b51e6a2f642b18f0c913b3dfc4b180130022003c35386a911ea1bd444e88a18cc62e8244ec6f500da))))) (q (q (q (ReplayFast.packedGroup 6 0x24a446387eb10261f1c5f78cc318861894313844b0892081c4e589d313be1d3469889ce8e9b272c2d785f712f6027c046808b1276023c2948dd901ea165c67b8b190ad22e6c4dd832f1f5603dc2c9809d0e993cb6046808b011e147428a89d70b0a273a654cca9137e32e469289e6995317dc03382290ee224a44938bb9171a3f5c4f38ca913d6343c55e875d0b2a270c1bf8387139e0d1475c83110626271c66e85590402074c7964d0f8cbe343a7f0c6a90bca32543018fdf86fe076c1884fdd83a60802654c77112522ee47eb8ca913cd3f6e4948bef0a7d32a605780ad199e197c3c68f550dea1cdc12789e30d4e179465487709a2f1e3468b4fd98a4a148c4454fd3815a02a412b81d304a93f2605780ad0e6a1cc435f878e9f8f16e46214fc5811e01a428b851b0a3212d4583888a9f871dcc0c6853e9f730cec3a24ccd815e02b437e8ccc8eab1d542218bf710f93ece0eb837c9f5703e42e1853e930f13b44c34ba796622d5c5d34f8383ea0c5a7bfc3c10dda1dc27bbc51d13ad3dbe1c3875c955719745554f6b8ee61dbc62983c107863e4a7b4c315017e24d27b1c58513ad3d863c4877e9ebf1a9c56640e381c604ba7aec28d07c5092e194824b06453d6e39f8aef0c093d6628a84629e9f06b41f24f478d52180a7a1c41513953c4e0b583069e1b224c2854edd8b12275a6fccaeb12560c2a6e7c78d18a132066e789df096e274c67e8c8113b5373e37e8cce9a2337b47ea4cf98d4e3f2a2fac0ad015208741a38254822717d44ef87a90cae044a599c5191bf11e9605580a9068604da08ac2e71db9044e2fa89df0f5218f44ed873f12062d5c2d78b33120a272c6e78b310ee61dbc15f86df031a2f344bd809f011a022c49d808f1f3e14ec3e484370876044c31d8b9b043a3c8c4df8799066a079c05982e90605044e2fa89df0f5218f44ed873f12062d5c2d78b33120a272c6e78b6112162e5c4418b310226273c3b983b9121a2f0c07a83290646081c10e832b068626fc4dd87a5008e090406583df0249044e07a80ab015210547cf852d019605ac09889bb022a03e40898477098a25ec04f893b0ee61dbc1dc82bf06522ae4103821d15923acc4df42ef8f3a0bba3d4cb33139617d44ef8dcf01ea1ea43a1890316ae2cc44858883172e24145b08537011e33e44ed864b0b5e34444e7876f0dbe3b4e319851908bd344607a897b015602a404f893b082a14ec29684370876032c0b58ebf026226ec0898477098a18dc103821d137e01b411f4cf99666272c2fa89df1b9e03d43d4874312062d5c598897b013e24ec67c89eb0b5e1dcc3b7818d0dbe0afc68886a71b2205b476989cf0b3a3e7c55c839715913b4e28c8537011e117c3194d11815e02b43984cf98d9e2ccc2fa89df1b9e03d43d4874312062d5c4858b97120a2d8429b808d0116023c30884071da62e6c68889cf0846117c046808b011e145c4eb85b919f1344605580a90a5a032c06b8d109da7184c0ed8611080e03d43d489cb015602a40348f3703ea26fc3288ed3139e10b429683fb019604c44dd8047047e081c31b4ed3884637e628d888a8f5302ac05487a89b9f373c2d78df90a7d3a165d089be9bf32ccc4e585f513be2fbc4188929121a1cfc32889bf0ede1b7c5d04dcf8c7a16bc6dfc73f194f240c598853e966717d44ef86610bea2ccc2d789df015e02a40348491092610dc1fd8433194e36e66f887429a031a9c3984ca7815a02ac054808d0116023c1958ca7137604dc09c80bf01d6222c1118b9b04aa0cd44df4b338bea277c05780ab0152196c59984910926273c21b84071b7222944188b61121a14b43a180cb0656329c6804db98b5e14ea3d4c32b026e329c4dd45f5815e02a42d787a912062cc42fa8ced139614ec21b866d092133b65988c428f5314dc39f861b015e02a4047863d0c8a369c4e545f58b5e276c3f7890316621ea44dd8cf7015602a44b78c430a7e33b44e580f50a6617d26d8c18d0f911ea64ed87ef12062cc43d48cf69b5f142c2f04cf780d214ec67683ff08651ea63f7890316622d5c31f897b013e0234045893b011e146c28b851912de14fc44589d701f203dc0df8fd51ace0afc7a247a58f4a26ec3d4897b013e0234045893b011e146c28b851913ae222c2dc8fd51f1e06fc29d83c3078233da3d4c537011a022c04789df0a36145c28c87a913ae222c7ea83b91a9d1e9605580a90f49369e2488f3f09253656200869c9b0f193c0f38c37126d36061d283769a5f0c947e483229a2b09e43514c49862a0c440bc8c48997f0c4464bc3a1074601da62bc3150622184c30a817909ae31261548076985315e40c481631bf1302e3b2876107522272603c6cb075a1d925fec8c70f8e3cbc30247b98d661ee25ecc5dd1f412d963b88bb31f9e0acc55c4b63805600a43044b13928226e43e04b0b8c6a18cc228822300892b6e03188eb0d6d2b662fd8f2e958703940768158818f031c4d34ac19376005c00c801511cd2afe19083250342043a4d7c4931e8e123a078c0c301e1265e03380651a29263e18a80c3126925de1f7853a92df0234045808f0a2e14ec2d289d6801f003c7a1496b801e3c4a36dc00f0db51b1e00786c692cf003c7424963801e36e24adc00f1b61255e0078ad88127003c0494953801e369a4a7c00f135d252e0078dae8123) (q (ReplayFast.packedGroup 6 0x24ee49d811313de1e243b086a713be178c05780a91a66124c58f89e7080e3414300493b822627bc3cd85190f121d8435389df0bc602bc054808f0c7a2c3c300824f080e3d64245484f939e044c4f78ccb013e277c2f1884f13ce0cf431f8745121a2f0c4858aeb0f36278c64480af015224ec4e5896f161e18041278407081e124c245867b086e26fc315890903be08b463f8c0e92df044c7af89ee9277273c08989ef1996027c4ef85e3109e279c7af8c4c909f044c4f7879b18f232043538d330c7a19dc7a18600905b044c4f785f7015e02b439a86f7187d20263c3832b0ea60ce4663411f811e100c231409f813e272c330811e8d9b148428f888a823f047c366809f1396044c4f781110bee1bf405780a900d218cc5f184510ade10cc24946cd813e272c599882c823f044c23589ee813f044c4f786fd013e22844df409f8d9a202408989ef08d6279c19e8747121a2f0c4858b97036e1e244f5811f008e3acc0918125047e02cc0f38595013e24ec2cc859b0f421f6c06f4809822627bc23589e70dfa1b3405780ad0e6a198c4df833f101218ec5a7884e92a7044c4f7808b011e145428b85d50efd213e05680af022627bc37e87330d4e11ac4f386cd0446213c62689cf0a2a145c28d851912a61dfa427c0ad015e044c4f786fd0e661a9c23589e70bca1d144f189050f3600bc5c689eb079e33643ae4809808e0cfc3668437164610dc3668415139e1d144818b3104211b3608989ef0c96279c235c78b1999084628a896f13a507062f481c10c05047e08989ef0dfa047c4f382070cbe18d208fcc1f1396047c023811313de0cf43258207036e1d1c486890f17861eb409180f506520ee41e783e5138e0dfc1c386cd13d5047e047808d011626fc6288b9b022627bc19e8c1f1396192c103861b12f624ec0db8747120a24344878bc9179a2f0c45e87ad19720ca407a811f024631ac0668ccf05760844404880716823aa4412884f08d606441e4838118b60fac31482dc88d7192c04f893b0bc23b2c23587bd03d21812667c11313de32e40db81110116019477383e5138e0dfc1bc8d2102b214740874cb987720f3c77389c698a3081c05680a90682198c12a4c1f822627bc10383da905b044c4f783db8dfa0f6a3aac7c50beb1bb43b882bb1fd111b62d78b3116ae25ec04f893b05d20b9c5f5876f174e14fc3cc82bf1b61044e7f1846d02261b7c2fa89bb1a62272c41689bf1a2e273c3aa89df199e31423aac5af0ea920b669889cb022611b436f80af015a02a465c834913be178c32084430cf220b4398825503b61a9c1038c1f0c05345e0898d31139617d44dd85af0a6e11b436f89bf06723ae44ef86e11a2e110c4f189eb17ee21547648fc5138d3ae6047865f1da534c629b811308da1b7c75c8d310cca18d4599c22316653ae623681130dbe0234045808f139e16542c289eb13ae345c4ef86650a4a2c2a742c5851bab3f644eb45f588da044c36f834b0bea37544ef42139012084a6eacccf13d616544e78cdd8ace3ae22fac113069616bc2368d1713d6322c30d8537015602a4046808b011e159c66e8d310eae04e409b8b9b139619e406580f5072a110c4df8543065a079c4528bcd060d044e79689d30b5e279c2fa89df0c7e1cfc48688bd08da1bac376876b0dbe1b844f18fc912162e5c4818b310226375474285e116ae3ddc7dac3c317d53dde4bd809f0f4622547aacfb50a753a1631f897b013e24ec0da81b10f8a314c29d86230886272c33d89bf06763aca6eac63f0e7e243445e890316623b2c0db89bb0a76110c4e585650b26273a6e7c28d05260faa687c28b05b932ee2c28f76955b0d0c18845f59fc6279c089853708da1b7c2fa876b155a19844e5856b0b5e11b436f85f50e7e240c5ab8da117d6271c7e283c3022616bc39f890d117a240c5988905179211b44bd809f1276278c12785e50dce3d6c30186ad1c4214ec0da8dd4955b279c05780ad0e623f2435389e3049e1d362f28ca48beb18f43268e8488db1d3431e8aad13a611b44f3864d0c7e044c4df89df0bea08744dd856f0c6e0cf421b874312062cc44b7446d8e9a2ab44e985af0c7a0234045808f197632e44df864f13963f4c5cd846d139e158c3b78f55124e27ac5c68d0f157911b63a6863d155a274c65d8cb9137e193c4e5808f011a022c7e98b9b1b9e0d2c4dd80d70b2a27ac6678f550dea11b27e9c3451b9f1d4c4af878d199731444e74cbb8e9a2ab431e85f700ce277c3218641137e272c1a4882d1a623f4c4e782031b9e151a556c63d0bee019c65d8aad13ce332c4ef8643137e0d244168fd30405332e55689e71972332c4df864f13952ab631e864d0c7e192c4df89df155a272a65dc63d015a02a465d89e70c9a18fc4df89df068230d265dc63d068a1d5c2ae8cbb1395349605983008e9b1d344f3873f12062d5c6924fe98bc6189a692c08d0116023c69285af1a311d363a683bf138e0ee44bd809f011a022c49d808f0f5e273c7f48929118e226c3e38bef1fc6376407a8b9906462e6c195834b069226ec4df80d70b2600c27f4c08d0116023c7f2c30b1a4b274c28e8d249fc73cb44e947af8a2a1eba692c9d719ef16a43b747af8116145c28d85190f5e222c1be81d706420ca41a5810e9953145c4eb474d9952277c2f18d2513ce3cb44e985af0eea) (ReplayFast.packedGroup 6 0x1f5c3f04dd5859609ea603c065180e1d826d8c4f7080212d2257c01f095e09f2595c669165536b608583289b5707c46da4d31803a043a694c7130f0932660cd8c989a43178c6264d178bca325435486e90c061ee40b6828f159216d455c4d078cb618d2682c14d06f50b86170825499fb1b845184b1d8cf62c7266cc3d707aa2e6a126c065049a0142667c4ef1d85333614b82e2999709643484cc799f630847b74cbb844a18d23bbc861124e1dda65cc2a506ed32de7b78c211b412b3e2f28ace995312cc22f4ca39482079c5064c99818a055a649c065002a25aa645c59514c932062d889de98d708641904c5181ae0cbc6424c3f86920df40eb8226983b0f5460e4c238b9e1c343bf4c1d8e1e1e025e5c065002e006400a88fc891f123c24884d308652d760d08b00963b013c12a4ad785a2022e032808a93d70ccc4f54acb866e3c12002c2f100092ade3408b5c8d931ab436449ef80ca05c403b49eb8c9e3a9a036c02900d904a6014812893cf00f47a240058ed600124efc03b1ca1276e3228d1e93a70cd465149cf92ca3962480c32d1201272e1968c1c938f1b4478549098c8624224dfc3f51bcd26ee2808daa92cf17ac55b493b8c863b5a48cc03d1e35222e383863a87e30fc479447a9850e2462366c2c91d49069e0ea81a688db019400b80150032230207ec0fd0159095e22a8da8815f031456540ad80ca005400c8017128d02a650e821d1529023e0328ad68117005c4b34067954a376453c406580ce272c03289db0cda022a046c1ff0c2d022e047808d011602a45cd80ad06620cbc4f38257137502b649d89eb00ca276c694874312062d5c49d89eb015e02b4046808b011e2f2c39b87310f121b7c7f289ee84af019c4e5806513b6038e1a5881c81572f3469c40a980ce272c03289db015207d433689c6815302a403389cb00ca276c445841f0f5102a636689e708da095c4df833f13760cac05580a90206038a12bc46d0656019c4e5806513b602b405481fb0cea095a236c46d00ca276c03389cb08521ea65e5806513b6019c6d689ca88db332c03289db00ce272c33689cf011a022c047846d1976274a236c6cd13ce14dc03389cb015e02a4047846d068615bc3d48493092227bc58e8f3e88db273c4f38743120a2d844818b3100ce272c03289db015e02ac054846d13be07d4635853b0a7e10dc07a848d192604ba4efc06513b61854649831488db273c032846d13b51b3603289db00ce272c6838345139e2074236c6cd08d9271e0328c8113b51b3600d81f5126911b6046808b011e3a12034c7eb1026048c611823e80cf019c5e58c9900ca276c67e89e7179630fc23280690d9a1cfc4818b5708da1d9c1d289c7077e2fac645446d80ca276c67e89e70d9a30fc232808d0116023c0348b9b066211b432b89df18a2322e4e983ff0a2a10b2236c06513b633f44f386cd179602bc056808d0116023c309873103b61b7c6b389d708da14744e9446d80ca276c67e89e706621b3439f8903166224145e68bcb0b5e38e42368cad05fd1b3603289db19fa279c5e580af015a0234045808f0c7a19443098731137e07c436f8f3717360cc43a1890316ae1dbc2d786cd13a532065e5861298ff0bfc18382e901b931de0238339048530fe61f806513b62f2c3084c3f80ca276c61f866b13cd31ae046808b011e16946ea4c3f80ca276c32b8c3e98c70f3c1904c3f979601944ed866f1e5a274c4ef863d187e31444f7893b196d31462d7874719da240a61fc33b137d307e2a18c0f965a2faa5f1c10706860c925e5c06513b61b3c0334b33926a3da400d8d2e8e9319cc3a44b238b6630624f1c46f0bb6310a4e1c0eb132f0d3418a496f86820c424a9c37f1b21245e1c6875c8f370e1c6c847498ace11ae1a9875682272e3455e409f8cae18d2032c11313de027c3c5846b13d6322c04f80651c4e26ea235c09f022627bc25b89d308d6277c3cd80651376245c4df86430e92380248bc09f00ca26ec427c3531795027e08989ef013e1e24033484983aa0802416c3a50ecd2026424839e8f5f09e434f409f93ce044c4f7809f0c7a31dc416409f813e019a3d2c9170e7d0ebe1ca8f351e81027e04f89e6849f08541904211988a2aba08fcbc9179a3cc204fc09f13be044c4f78b1d0cc2272c05680af0dfa1ccc3538663137e1e6c4f185e51f7224145e48c4d12a6273a04fc61b022627bc3cd89e30bca01944dd80af01521cfc4828bc9013e272c3b086a70c02180c203824f0916124c08f867b137e334c4e181070f49027e08989ef0f361cfc4818b31120a2f244f185e50ec21a9c62689cf18c60842032c06500cf24ec4f54065909e2b8c485809f13be01944f3863f18f5019608989ef12de019c032876510122c8c1d7808f011a022c5cd837f022627bc4b7884f119a20fc6a28997137e079c3d74b23822627bc25b89d30f3625bc04f89df0a8e26fc321874917a51ebe18380d70f5e273a4b7c84f15c6242c04f89df022627bc3f7878b13cd24ee046808b011e16542c48ca9139d213e427893b13d60234045808f12dd2c7e0db839512f70f941f582b105b925be28b8edc9277213c04f89df0bc6044c4f7808d0116023c3c4893b1396190428a851713a6275c2ea85a50efe1b7c68f493b822627bc3c487610d4e1e6c4ef893b049e158c4f3863f161d))) (q (ReplayFast.packedGroup 6 0x2bd2794c7111e5140ae1eb8fff820a0c9a593c6fd164d3ac675883291b5a3ffc81080409d630f5c7585029872a0f92813c45d1a7a0f2c1e680aca04b2b5c31b5023921a22f42f0502188b618ea80fc015003223e280ec28905b6090a151c7350e5a0a8c171501b90061ef280cc10d07ae353c28f85210121405e2598e509997332c1bb501586823542809c019002a005c01050118682309a807c0b3020140363818ad6a0171c14381896aa0130d046354bc5867e011c3a38bc50241401e19f804716f9401631a822501f9400e33486389a970b8c6a5500183ea0c527ffc7110e26324a7fec0550ad604d27fdc3cf0f093e4e37d82df0e6113163748f928823131420849db8dc217ac4ed4f8b9f161cfa7fccd490f021c0c6494fa3874a20b418980e7113937ae1ca8859123624a47d183e5157a0a345b281671bd53fde352829d0d993fce1a5834900a136161d38d849f9319f42b18fc586921d5a032c34100c93ee619e8a029eef2afc10a80429e8f158c33b8d329ce30dfc1c08bed148539960f886149bc31b8468987aa986f1d943b08bbd8daa003a5cac9370bc62e523aac63509fe18da1d6c515075a3ee453c45f9834606946a745bd84ea005a1d6c515075a29c428b85bd147a146c28c80211e8e1b5444e85f91452003c7f7876503de1e246e38a131cca29ea2fcc515075a29c47a386bf14ea179436b86a70b7a28f428d851900420b9461b8bbd0c9a17e45098b950ea930de51e8381066229d42f28de10bf2076c61b8c5a8bf328f41c082e503b2096413f8db505962b9c53d83bf0bf221141b34de185ca39c43a08a13120a085c6f04f478a2a0eb4538851714de16f451e851b0a3200845668a7b077e2e0449487c717723f5c50987550bf228a43a1832b067a0c5407589fa8bf32ee43e382e50662316c2fc88228eab076c0f78c5b14510eb628a85bd147a146c28c80210eaa07c40fa86cf07591d5628a85bd147a0eac3aa8a289a2f1c4c3c047558d9e2b343098a7b0cde00121d6cacd048d0eae3aa83ab075a345a3aacfef0db61d9a2dec5150a2e29bc4e8899912b23d1c4828903171a2d5c2de8a711f8a29ec3aa837f1eee0ee41b7877117661dcc7e486df0b7e29e43ae86a70996164434f8a750d621ba44054f779e8e24144818b570a2a16f45388fc514f61d541bf890b15d62e3428d8519004227444ac8f7702ba0ea40b98a7906fa1d7413c81d50d4e132c53a86131cfa1ac431e866f14e62b2450986e10f56259c2eb876f041624627bbcf4712062d5c28a85bd14e23f1428b8a6f0a3614640108ff31f923dda7f9c1d504da258a3aac51514f61d547f94ff58796005a7f9c5150a2e29bc28d851900420ddc0ea8f770d9e3faa7f8c5a309fa1dbc31d86e114e53fbe07683169fdb196c07e4feb8c2e3f962158fe38ece3f661d483a700ed3f4e3b2876107521b6a6dbc4971015345e03b86db1b6d16f628a8fc514f6145c5378d171e8e240c5ab890b15d624145c68fc914f216f41bf83770eab0ee473587728b7b27444cc8959192a1d7453a86a70d6a1acc2c8869f18a61b7c37a87710ede29cc0c885bd0c7e1d527e4c51514f6145c537851b0a3200846e38b810ede0ee436f837706fa255c1d48a7502b21b840cd8d4f14e53f1628a8fc51eba29e27e2c5151f73145c7c0c58914dd345e28a851714de345c7bbc58914f1345e28a8d1714f63d763c48c0a934f0f3c631878506520d1c4d34d178a2a146c28c802104f229d42f2851714de075c7a3890316ae24144218b8d17920d5c4e889990ed620847ae86df0dce1b843748a730c6a198c5098d1714f2302c3918dc7105a2e0451489d305d21a146144d178dbe145428d85190042075c13c8a750dc229cc31d86350cc2117c04c8a4f0cc6284c31e86e70a2e07544e8899912b23b4c64a8d1703ce0dfc3b98a2907720de456183169ebb1dac735876e91bb179464a86a911b92ef628a8f5d14e618f428d85190042074c10b8a130c9a19445388bbd149d3d1e7a387429ebb18f428a851b0a32008432286470c7e293c5098a7103e22ef27acc7110f0a13f431d4f478a2a3d1c1988a289e8f0cac28a851b0a3200847a38325157e03ac7828f449e8f08547a2c33b14253d0e2218cb098731dc45d98c389e830a4c7ae4289851e0a2279fcf3f142e191c5444f3f8c7e193450c4c49951e193450f406580ca312265fc065197d302e0328c0a98af019462b400f80ca003a4b5c06512d51b6e03286da8d8f0194363496380ca258a4adc06512b5255e0328956929701944a5401780ca005a00ac065002900660328018928701944a14d3d80ca34f249ec065127934fe0328d3e913b019444e47d380ca1f4a028c06500a1014e032805296030194580407780ca01da365c0650d951d3e032874e9e6b3e043a14f318c7e07a4587829305fd3cb633086ff1e53115431c4f1b80ca022c00a8019002e011431c4f0b8bc618fc3004f058a32146c18a81ef00813b5e0bb8f509da717947a34ec9868e37f275cc32f1e2d2cf6032801916792e0e03285cb0b9a2e0a753c79515920b9c4e54ea58f022b5c19444d780ca07ec79b861509ae3122742cb451fa9325e0328c969c2b019400c8e1496bb0194192863716ba18d26c4c1a51b113966220850708e93946351869d059a09ea700c065002e005400c88ae9bcf) (q (ReplayFast.packedGroup 6 0x145c1d990a106e242fc1d9801908661d2e03a8e5086e30b4c34e416f8c62264c0b783710ec21d9c1d383a900ee133c21384210a4a416402180410b461dec192874b21890dc628b8370a1af23e42d1906111f50dc64c9866b06e1435666285d686e318c44c9837102dd434e47d906111f10dc631e860d079e0dc433685a30a46431628e852511f6195c460c8f9004223d447989db11810dc686283b9080e149486185830a46427c85f837111fa23e402188fb11fe214c43c803500821cfc192801317720cac0658deb062e2e6a868c4cf07fa10b2847c4cf07fa423a0b7d0c50c6205bc84f83d8a19f291c51982e506d1433670c8a069d6f2a8c54d8a5914ee2a542eb8443198a259a4a0ceb7128105be28b816f0ef61d8431890cb8a46432629290c7a16e23f2862c0991a86428276fc2e51dbd39762f58ded0bad2cde59b894c82df264c306863107ae148c2928043007e010486183250b0642640ab807302e605bc2168e5d062e121433a813106a9264e28b8992a187350c1fe8094a183328c5114cfd99fa28ba751cea31b4142f61fd845ea15f031408750a5953a1b8454b499393260ecc85290590ec21dec3188523215d42c65488a9f0bca41ca857c51d0a4a253a852c631214a19dc2918430a14b101c31e85250a4610c447e88fb11ea22fc330873f159f2bbc55b4483a14a120c3b9892917721d0456749938766428431890b1217a0f641d990a1217e264c8578582a17b0ecc85083d9076642fc4c990bca17f148c2928094a17b422c00c90bb802a42e65e590b78b2a23fa4c9c019002a264c21950b594d242ce2ca8aa0a16318c484f50af8ef61d8284cc0c12131427e2918525012536762ca8aa48907367455244358906134c21a43b580e601d41da447b88f60fec2184ea39c863a8a7b3c0691251247648e8f6e8c63145c318801f213e3d9c30690af002e054c0d285831a8612b484750af859e42b613981d8a1570f441e980169ecf427c318801f080e0ecc218847b1ece06947fa5057954a2a4482b90a29ecf34541dc90590b06054c1ba8017011e0b4c1e881d91b66076c33b8f66a1533f5c50950a39fae288284fc631213e19b485150a785a60b2c34f50a38c62427c241801f08660ecc85080730036055c2c190a30a3a17627b3c63d20ca30247ad8f66981330245514f679ece2a42852c8c315c62d5c48587730e822a8a851c01b02ae160c00b82c505a61dec399509f803e10c4216860d099e427c850c1a5033a160a84fc017011e0b2c0ec509d87ae0f5400b509b8132026c1ec509982e2055a2ffca7b153217fc52e507f954a2a746f08a968c63145c318488585ca2212318c01f20fe18c4252908e8027004c39f50978bd6189a773ca43145e3b9c500509594ce17ac532509194ce37845324631813218c404d909107b1424e39f8a9aa12341fc3188099003e006c845815700e6423e336842ca11b1654531507f8c62007c83f508b8b96160a83fc3b30136026483f83d88c63145c3185089a0ca41d2843ca8b14e22a2452990858886259a83ac605156e28c40f38a1a959f2a6c5468acf1541302654d8a8d152a2a842eb8c09156d416e5518aa50e7e415e5778d9c9ecf41948428ba91eb63af675e8a9a97532a2c3708a888c63007c31886770cd610c2318c01f00360ee431e90570cda18343378657085a01cc03a84cf09a6345483a86310b461714280905b105a1d9c079837f06de0764103831f06363ff47b38ba92102419c6f08a9aa0cf37343a34f67954628246e68f66a0b7026c66d4631a0ae41d400f866d085a133c68a86570c1a0ee431e905b0a3a160c31883750dbe419c0ec50818e7e2a5283dcaa3154a28dc6e683951f41419e103907721022bac8339082a0ef381c55250758cda172c381851d0c61415e04d801f080e18f421983b3086201d42698d150cc219ec83f90570a0241d4102882d19b541d6280809b20ea168c83283b906de07641038cdb105a41cc5d4873f1536378454a5073a0ee28da82bc01f076641fc31e8407086601cc21886610cf6345483283b920b6160c82b837506e21b7c83981db20f642163b88929118e2ee4302873f151941ce832801b077241c40ec820720e6420457586272107322c54b508192561dc2839d073154941fe2e5870320ad41f67ad8a8ea0f72a8c83ccf5b152141de5518a211522079c7ad50758ece336e1718cdaa0e72a8c5108a911b3e274c51b507186220c5c1a180eea0df0d3c188506d954a16bc53c506b8b5e29c2834c5af14e5419e3d5862d14ae110c53a506591aa2a2c2f58a88a0c716bc53b506196fe1dca82fc5e51eb541763d688cca0b741642528fe2a0b3160c1b887668c63183400f842d099e134c2c1850306ea118431881d8a0af145c219843109a611ec2815055875201da829c4d30859414603b84ad1295341634f86c1127a325c682504f8342066c1be504d83ce0cb411f504b8c7e233c7f450498416411e3728626a03f005c80f50458e661cb416082970cde0b8a821c66f09ad41061768820a07f1c1c3c2485190a20f2281ec65d0c69387609e8e1ca007115c80150398ba240e281dc789186d40e62e7808aa06f040c1aa4eb1833e0df46c4829b04f9154e11283291d62154c6d94ae78e0a2b9a81ac82b12f540ce10c8328a0630784562502f87aa0f5c00c502d879e) (ReplayFast.packedGroup 6 0x1d40399139105a345438a878f080e44ec29282c320b641c2161c017215a36d41618732a0b70dfc68a905b0136336c36f85010b060dcc0ec820721262a8450f8a970676412a849d093227a24a41858a74a1fb05bc0ab882d0a4a43f4896513fa2763d6c85a513da126246c64a513ba11a2a3a89cc2011fba07541bb8309064144de54d8fd7143544d6335860d1cfa44d2856d0ad002d44d6306815702de430c41684070c7a19b421684bd225e44d428e82f106ae15cc83b911321ca41a439f90cb120a242c48181bf0f76220c5758b5722223c243d589670bae1b842f58207007613a40c883c11042076455c825910c61f4434b8009093d44d668a90caa267005c139821f03b1230646088faa2630cec726512fa1fa055c292816f225b432c7e685cb0afa2bec87c512b8dee4142861c4cf0766325c306837706f242840aa89ef04e209b486151299bb229ca0abc51702ad26ce04d89b2a24f089419051239512286449b8a2e82af055c89191258cee10c2891c66b02ad44868778a78a23f165454b511999ae2a723bec387072a288a117c1051925055e0ab86570efa08bc0ab866d22322a8c885c63d0a3a442a88cc77d045e055c33684070c7a446488dc51d0e7e240c5ab8b31129e446c51c8a43147a44762d78c42a2370efc8698da0a2332a6452e8c478a3a278e39f89031662242c4418a7b0886278a117c157045e1d8433689ab0a2e43423a5c6e11a3108be28e822e88df063455c422f8efa055c32b866f0cda1d2c203863d045e442c551422f845e1cfc4818b57129e2edc3708c46845f292c5528a991442297453d910908861cfc1c3833b1216243c44187ad08de11cc2ef822f07d5445e3708b530f9d44561df8a38a227444c840873f1536296453b8e3f8dc238fa889c90316ae1dbc88886e12105444686d8a9ca21b1dcc886891ca21f022c6498326a21b1b8483e4e7f969239fa062c0c50081442e52383bf1d6d44265518a9f15321cfc2f5890b15d617fa883ca490b2a28ea82bc1a320ad43968318aa2a0af066c2c1474b8a2e1d2a5dbccfb176d1d2e0ab866f0cda1df4306863d21a210b43a5869d00361b7c28e907721ca091c881905682a3054419481a30b0544161df91038b5e28f2880c331146d1df656690fd0ef9099e1b68369056e099a87fc595144d43f62e6816f1f9943ee59a89488efb145c0ab816f0ef943e600b90b88efb1474292877d1f9943ce10f83288efb183431e866d0cae19bc21680730b96168c3be83b521e543de5328a5f18862932879c01720e2087c19480f521e62a8454b8a791a9a296a879d0f321eb165453450f3a0ce240c598853f21dd43c606b8012a1df165452f477d8b961df447e50eda03607aa875c16b0025251e0568db3128d2bb65768740817f02fc02050e98d3a0b34351479794d628d43cb8a06a15f302410c832106520d1c857448383ee0c420abc1570906439e28b8de5076626aa241c157080e18f428b8525086610c41d980750cc219ec34e86a31ca21bdc0ea848321cb01cc1da9070a13316f434f41518336054419481d7012140de1948321206e010282bc247148e292c632cdcd1c99120e1238a47148228348608a431b9a1d045778ece86e3426418b431d94f22a5c6218a5a82af05bc203863d06e2145c28e8525086610c421a83b300e612f4330867b20ca0c743b3837f18ca055c2c185a30906415c848c20719330ca41908343018d120e4f689b51522292c5518a99144229b453d90a320f2241448188610b2e2cc417690e500d9055e0ab8c9902fa02440df83290646081c19583430906415e82b8a9b152a29dc2d78de0a0af1cfc485890315d62d5c4a787ab188f286452190691245253e53a891d17d5120e4f6897515222a8c54c8a6d14f628248258b730026153406782bf13cd0c7603a807321ce415c2d19065129e0dd424183230642081c18e90910196004c5468a9b15421aa462350e78b06055c38ac099012e1c5466d50e5889214ea82bd0571545438e5ab8896981300544b5808b0651120e604832b09061d04482890317922d5c3b7891d21be1b8455b8a969c57166c71550e19482291486085e50c09437e1df8a40a0fb0efc5214ec1877e2922604ca47077e302248ec3bf14890dc60b784070c7a145c28e8fcd08622b34330867b06e2427c8328ec1043e0ca448e80c7151e2a8450f834320f943760f38a3486e3172c2e68370a127231c5dc8ab7212541f651a81e720f9247686d891d2119436e2ca8a66923b1aa455b8ae31216247439f8a46a1b3079c82f50d78b5e29d274ece9d14e1434e2eb90689b27172c3868d92a11f06846494bb7861628f2559c24714951df604990588c63299c3188a6c8e9b0b9456546318bae29922bdc34306290dd61238a451482292452390c10d521d321b8cbcb1706006400b801511ea22fc3548bb7136d05be28b8ab30cda0dc40d2816f1566429c1ba8631077218f4868869d0a02006486b437582de0dc43be857b0d390dc61b8816f1566423c1ba50a1992e0c5a559c51706e205bc31883b907664284292837515661a743be85010032168c31e84310cee434a559c2d31566024a1bac58306ea1a8a86bc66b002a435a1b8c51706e143160c3880aa0b3005400c90b686e305bc1b886310a4619b43a549938a4a02423a5d0d10e9610b21b8c63102de)))) (q (q (ReplayFast.packedGroup 6 0x29ec105873f120a242c481890d171a20cc5758b311786335c3718b71070e1d7426586b10d0e0dac0b190c519e92dc65c68a7b0416081c52589b512ea27b41dc83870eba132c3588cf501ea06341938ab906560d0c5648a0902d6059c5b84ba59572166c56449518cda18f44a8851d20b525461d9866d0c7a344c31e873f0cda19bc31e890b15d6254450c8a1b141e1b8466b8e8c92a318f43368ba512062d5c4828833171a2544549851d14e633ec37386e9070e1d7426586b10d0e33cc3b9836b0b86058c4e74cf38dce25944d289dd1c5525465d2890316ae242c575890512a2147453a85af19e525465c686e112ce1eac2eb876f007a13a41e3851d22261d7426586b1222e335c2248951139223dc17689dea22f27444ac8e2aa2270d6447b460b8c1600fa75bc3b30cde19b431e8ab31d6e44361238a46a127240c5ab8cfa9d6f1cfc1238ba592162bac51c8a43148a1b8466b86318a3a28f21d9c0210d7a19bc33686d11286053431e85170766325c1bc83b90a3a3adc82d873f12062d5c2ca8630876718f428e85170765160652d850d8b2a293216ac021079e00fc30b82d503ea07f42868c970612424c39484d90b022e92849c02121262e965d2837ca127054c85f8d49221d14365d2837685ab00fc30b866f0042244416a81ff0a1a24441e7837d029a424a286c03f0a1a0dec394814d00ee160426c50d78b962bc27faca5b088629e25d2d09f04f914361bd8377029a0f44855807705c61c0c286873285ab19bc4888021054a3caa010c03f00420b5430b882d0e571d84337871d12221a7a252c3cd1fe90b56010866f007e185c4168911174a44340f981d30ec21d9c394871d0e560ea403b84d9094a0b541e683cb203d2e96336863d174a344e54a8a9b14b21b8428e90631a2629da5d2c66f007e008430b882d122218f488681f303a61d843b387290e3a1cac1d4807709b2129416a83b90a3a419c4818b57174a41a42eb90d685ab0df416a8153002d44363378021007e185c41681ff054a1d9a87ec37f1995008601f866f004243f48738f71203e445c8738f71221a407a87ec0211ee2439c337803f21fa2cf488991178c2e07d44c95113a1ce3dc459e910d8c2e054c488910d03fe0f34838510d854a0dea59ec015167943f6010866d007e18f487e861703ea147488689938a46264a886cf7121ce11b400c8015202623cc39f89031662447287ec0211ee2439c337803f0c7a1cfc30b89110d3e1b7c5ad83b902de244400b8cb89ee31bec7b84cb9997207fa873c4b10df21a7286ec4431be21cfa861c6b10065344e6898cd699e71cfc4818b5716621dbc3708435886a295a010c517004123063708d1c83bb0774173820903a1008683b863d0cde19b428e83b3007e149430b852303ea23042d780208767416c7038cf32106430c54d90e50dc20eca861d08320ce240c5ab912106161db437084d2a0f73734833890317722d5c8614cf39d6e33cc6e690671216240c4878bb915d62d5c59887ad218618c44f68975136a2a6454f8a21221229745528a7b146e41ec2cf85eb165e082c55e859d188606143e28f4118a543665d389cea1871dc467e90c30bae27744d289651bd62a5a861c9e1135225a46f58a9ca1270a941db5089952a259c54d4cd1952a28745468cd1146542061ca8a328c1b428414c860ca0e7178c3e74ff18bd618aa7a9cf53136e28c27a9c9b71c96286a71fc5cb05ea006229ccd1f15110dc629c83709ab72d5c5988acf14ba29ec6218a98959f44343b7496b944e079c50848ef9682083a23dc47b14ad239e39f8acf09a5183664b83768a072ea468c44d394ae228c23dca93086b310c53a403f8a4600fa218c4f30a021cca1d9cc650ede2a6c52c8a9514ee24a42f58cc30f9d0bd63c58d48858728643708a1a82df054c1be4157a0be26dc354848482a313f4280863a826342b41108016807f145c01f91250cd600fe292851702ae0b0c0b784070c7a00fc2198431086a0ecc23d807502620bd43b0876706fe2b34873867b0e3a0814269850302a60df40eb81508a071474281906520e628745468a33152a2a6c87281e7065a1b845fe8d5a8a07147439f89032266140c2be837d03ae130c7f844d391f623bc45f88b521b223d217ac517007e0ecc292815705ea345486342f5807e04c428b82c3086219ec203863d20ca44ec89f84852112230c410911121fe0bd46da4485a1ba287a098c517007e1984218403f807e121428b851d0ad500fe32b803f0a4a145c863851d0a2e00fc33690d102ae18f468a813120ee420c88990e50e7e240c5ab91110dc20c2c8904131807e145c897403f8a2e0b0c292866d085a01cc07984070c7a134c47d803f11fe23bc02080910026035c0dd813111cd134e28e851702ae1d8416185250cda10b403980f309a64344306816f0c7a3454566866f0e3a015484985a30afa3d4c1be827303ae430c09880f520ae25ac7f8890320ce420452c8a77154638fc54d4ff18b462d5c598853f14ea3fc453d50c386aa0c82849c51d08c2160c2818153226541c613c837c8587145c161499783de265a82dcaa1154a2a5c53c8a9d14b61cfc2f59116858744d42188677226a10c4330913502ae10d4218816f218618f433d90fd0a3a0b0a6dacab7118a325238acaa1143e2a5c3709130858720b42928433218e) (q (ReplayFast.packedGroup 6 0x44dc4818b57199630dc3918da1105a2912665c90316ae2a74549876f0dda30644b489a913c21194482890d179222f449d859b0b3232060318ac9112a2ae42858fcf0bc10e26564880907122ae2636c299109131962cf8fe698b30d6450d8a9300422a2c4b489a913c219fc232863d0e7e242c481890f172e2d5c57187ad0b5e29d428a8a6718970cec2da85b316b61dc43768e8f1e8224225adc33b0b6a16cc1e0886b0f9224240f2828d05261ed4121891300950d661ba80210c7a0d6450c8a8916363e1c5ad8a9710961dcc4948bb91fad2d6e4b289a513ba2f245c68ed3156e32540f284c702da2dfc7b54b1b8a3a41a2435c5b51d1d212e1dc907d1746053440dc89d10590d661ba802120ca19fc31e86e116360d644258d1889c71dbc49387bb171a24a44638ed3156e325458184c7051e05b4271881b1f09212e4de898510960cf44f8873f12162bac3d5820717c616bc509484b8dc21d0482589051216240c5758b5712ce175c27483c103220224406820f039621823e8c9051216240c5e48b8d15d62d5c7698ab7192a259c2fa85d7051e131c0b68f1e86b34194232833b06b10e7e5e48b8d1fc10d6637082f10ae61d048258e4d120a242c481890d121e2e5c5758b5717861eb44b383590eb21f4402c80570146016c05080a51d320fac67d81db06fe0e7c4e28fb10622212c0658343024a2c4a3e8c5d709d21eec104820b0dc2246440c8cfb0fa221821acc74112062d5c4858aeb12ce241448787ad0dc2412c1058e4d06b2145c43547d18fa201841328e7686b3175c0c884e91792082410586e119120ee43dd803b05e215cc1ac8ab9014602944f483eb19f61aa41bf8ccb13890d663dd8b8d10c21f441ab8359192a3b023e8c86310321f42435c741120a2f243708a6b139a2adc263886a9637008450b86e10c7a0cec7268ae98a3a41aa395c595151d0dd601090650c7a0dd43ac872b13c226a44b48a8b152628c450d851700de299a4a8cc4b060501be0f383350e8224145e48605081e274c264890b15d62e5c037890f0f5a240c5ab8bcd12a21bac58d83c315d12c6e19a87c511ca1ae402e8f3105d20272574cf410d72239447487c50f823f3c1c983e492a3079c19a8741120a2f24302840f066a1d044858aeb0c4a189c4818b57120a39343b884e903223f044ef472b8042419431e872b143228bc54489d30d5a145c5328a2f14320cd454481e70e82240c5ab8905179a2f244b289a513ba2ba437389510ee60f0c71080d907260c1a4a8c6e70dd216d44a84ae98e82240c5ab8e4d0ee206441e085b312a325944d289dd1d1d1cae010863d0a2e419c4858aeb0f56240c5ab85d705761b84632896709d22e5c48287bb179a2f246e690650ae625445a5872b1382282c51389191cea0efc644881910c621843e8c7d10012127c34786970d5a3cea395c2bb032213a401d86c90e5626f450887c501123224629880d01b2008c107472b8d920aec2748ee9077e274c0f3872a92a3419428e895090e721cc20c486b8e82240c5ab890b15d63934312877112320fbc435841893c71bac73149518dc225844ec8a17145a29c419a873f1e6a3934485890305d22e9c2e18aeb0f56259c22489de8e2b079c76943758042419431e857320f6419c482890b17921eec575837513d22a5c5478a9d1d82287c38a90a5146a1eac4b3848506ae0f0436489d309d21cae48c86050d56206443183ef1e76127c57e43758a2e18f40108dcd20ce24145e48b8d179a25444858aeb0e561eac10386e118ca1eec83d83b920ca0c841948355020e0dd48358c950d5243f24a8d065151628c450d8a6720ea0e540f388fb8a560c1a395ca2f18da2a22318c0f5024517fe07a832480cb01941da896e88130cec19e89f0831f290c3708a44804318c4551818f0c1619bc3678021156623ec20444a98e5635f2204ca990cde288419d863d0cda29743a3890312162bac55986cf12ea27b43058a9f0bd61d843b38729001e1364254851d0c2e29ec2ff81f519ae23e428b86e3016229b44f18d5b08123202395c2a50d8a07d400784ad1ca118c60c7860b0d9e0084318872b11f7185c0fe81f51ca235f4256800e8e571cac0c786cf004219b4885472b831e1b3c010866d0c7a446a318c18f0d9e0084337860b0c7a1cac1238a47148629146e686e11c9a16bc318472b8d9e1cac30b41038206010245ac5ed0c490ece5e68b8d122e2c543538ae8831f0ecc30589510d7a063c45a861703fa07d472884b30a4a23e245acaa50cde2a8c35e860b0c7a288451b8a4b071a0b9430b833503b62c6a0c7c9510d7a0ecc305818f0c2e07f40fa8e51096622d429288fa916b182c0c789510d7a185c0fe83b303ea3944259866f0c7a31645ad852511692d6e19d86bd03ea1d041df8b5b0dbe1a7c84f81a698b31494457418f876619bc0c7910c9317211449483670ee2096462c418f8766254435e866d0cde182c31e8cf3031e1cfc4c5909299eb0e341728366831f25344e28a491472290c5068a23147a262c19a874112062d5c2e08b3112162bac22187cf19ea393431687390bda063c4ef80b3072a2bb2679c2470a2a441a4c5c6df13161a7a5b8c33f008e03e43a28903121a2cc45e18543030a048a4a8ceb7076619b4337863d12a227b44ba89b515322a8c5258aa5153e288452e851d2212) (ReplayFast.packedGroup 6 0x28ec2c985971fcd0a6e14d851d20c50a6e01084e315d2147483485e30c7a1cfc48286bf0ec21d9c430871d13561a7c256829b20b601dc1d485af147a0b9451445038b5e293a271c0210c7a15cc3e889230a062a342718aa08a07248c3e8806f0cf6008431e85030c7a008468c9065222627744d2896514aa2a4c39f890512062f245c68b570b361ee48868f6aa22718f40108d1920ca2dfc3b7877318321b8437689e1135225a439f8905171a4424886c6b5194a0a3c3ae4d19a14a3462491c5171245442e6d08a22a21339ec1e187c4a1fb029c05089d1088611d2491c923216940d66d08a4682cf059c81a50c585f214b284cc73f12062d5c83e8772a127405c5204e2b909638aa83dcda11475405e5bf8da0924718f4010806f0cf6248c52d8a6b202e2a3a4a8c5930d7223a42cb87c09247008484690830fa218f42f189511a461cfc482890b120624345e48b8d1a262d5c45e877315d61dbc15f8e0b169633cc491495180de19ec2c047d18a2e1f4485a44e9920a242c48187bb15d62d5c3d589670bae0aec2748919087a06443e48863168231c40e4820e8fa3145c3e8484b8d6a0e3c3ae47d1804244ec425806f0cf618f467089051216240c3e88bc915d62d5c4b889e9152e2a7452d8a6b12a21eac4b385d7082a3224356907a8fa316545328a67139a25543e8507b857643ac78f484b8a2e212c010913a909701bc33d863d0a2e212c83d508985ca208283dca6b14b6405e54b85e3195e1cfc4828bc912a20a4420a89e912e21a042c990eb1cc1212e31e884b0e7d3e1e1cd8c52909718f42ca8a65132a27344aa884a99a3439c66880169a43007c80b4cd18df642625d2ca8f12a32a5c52d8d2114d5082e2568d1484133dc400b406f804201bc54a8a8d143a08243538723174a1afc36a8a9b0dc2424c3b78929118e334c519800f0ec9082603780210cfe18f483d895119a2145c54d8a950dc21dbc4948cc32112231c50e8de10412082c5238a8d08ca29a46448a690dc21dbc49688bd1252226c49589e5135a25b45c587cb0b2e1e843de87db1c6a0bb43cc840f088e14b40d780da99a33e1c5238a1d151a29a454a8a9b0dc2178c4f289ad12da33ec494892b125e231c3e38cc30f961eb4644893721121eac8248a3309d2081c87285b517c62ae45028ac906720e1464849518a2e01bc54a907b15361b845d28a1d004218f48498de10ede082449488c70f8e29a45468c89143a27944d6896d105a28cc66881e7065a1b24207859718a614ac4a8509380de41d283dc06f004219fc5d29075007e336c50e8a8d20f6291c5c5905b146541ee0378ba5004219fc01f8cdb18960f2c1e690e7167941d628e90e4a0ab145c85a4f878a2a4392271ca9515361b844f2896d09c61dbc662908898cb0f046324ba58a2e2e920d7c063159222540d74ccb8dd6112c31241af9572142c0d74ba580de42d24f7c207064124ee1e683cb1679231649d88c504a1251651189d31419248e1e18251174923ee48980dc90d7144421284d8909724144858903171a344c5758b5704a217d475b4359814602941f4406f8a2e0d64010867f0c7a21ac0378a19151223ec35f803f19b61cfc4818b570ee60ee442582471896290a47dc8fb0d8212b4288803f09b123ee54b8a650c7a0cec7eb8923120a240c5218bc9171a2f345ab87730772332c1bf8c970eba28bc56c81e711f61812037c86b00420d6433f863d13de1afc01f8cdb00de1cfc4818b5712893a467ec8ad2928b25143b94c81848e29024a2c3b91896437a037c6bf007e336c232863d00de284439f8903121a2d5c45e894496f3005470a4945937a26144a2876f18321bb42c9859720b632041238281141a2de403b406f8d7e00fc31e8cdb00de3f5c491890314762d5c3b983b9189501be2f18fd7120a242c481890d17922bac5ab88bd169633cc705806e99b71afc748406f8ee60ee42f186bf0eb21a04491806f19b63a462568d858a22136266dd05b1446312e6658d8520a927be010913b1f0e178c435802106b219fc31e8fd7120a242c481890d17922e345758b57117a2d2c6798e8d1c1627bc53582511a2630643b983c3174927be3c78fd7067639344f786df00ea1b04256851119b61ccc16086a093df178c4858aeb19e624145e48b4b12062d5c3408773189624ec4f74ccb86f20ddc0a68e629897242c5758e8d0bc633cc4828bc91696240c5ab868118321dcc62589ef93de01bc51a4c4b9a263192435c02106b219fc6658c4b163621ac7484e379e82180a435c63d06761d044358e36a0b7003c3b3486b921e1eb435f886b01462d6e0528cad07d521ae31e846510d624145e489090bc6242c5758cf31696243c3d68b9716b63d02435c63d10d5312e8418c4b1f0f28442ca8a1e989718f439f8ccb0042312c33f486b92162bac74685e319e624145e48b4b0b6621aa625c63d12162bac2f18cf3120a2f245a5890f0f5a240c5ab8b9708ca3e1c4f48c4b14d53e1e4908905179224ec689863d12162bac74685e319e62d2c75bc5b30b6a2e92746c20b0dda3fa24f7c3b91d82325c1bb8d6506f209c410089ef062d105e53584171cef132c3004e6384e201da6adc90f0f5a0e647bc4d1397921acc2638f0a99e700f401d862a999700845744c5987821dc21bac4ad09b10d66010867f06ea0d645458a1b18b2))) (q (q (ReplayFast.packedGroup 6 0x31340ae84c7144e168436488b2977b2b345de8d5499b71cfc4828dff1451312e5218a3d188628e24c5c0211316311c38bc77f0e2e2b325d2d0d71749311e01f898b20ca008431e85170e7e2414485890317922e345758b3104d625c44d889e9152e2a3c5248a9d14d6147489089450cf62cbc50f90490f96435c747817d18fa2f2a5d2c77f1f9a2ba638283d71795262e01f9065004218f43c4898b0b46171c28b873f120a242c481890d17922e345758b31117a09ac8908e0b12e226c454b8a8f14922a7453584170b2e2514410853b0cf60bac1768449143e1e643e587bc931700fc010878920ca18f428b8ce1120a242c481890d121e2f245c68aeb166222f43d6826b12e226c44f48a97151e292454e8a6b191214748908b2f1f9a0ee44a284650cf6287c19d90490f963dec7478ac90b6206c44498dae928b2a5c5358b2f151e32244f489b112e2296c5d2831d08861f3c20a86ad0b6218ac15e90eb101509ae883908d1ede1aa486d403f804200fc391826b1a921bdc35f85170efe172c2e68525003243e213dc017216d09be1e88957012509ae01f80210dee1c8c24586bf0d4e09ec31e873f120a2e3486b877f0b461734137867b128a3dbc13549459482290c2f1894484df1cfc4818b31063a24145c68f6f120a2e3455e8a2284d730745e5420b87aa33aa01fc51700422b3401086f704de00fc33d87690b9617346688523218e005416f87330416144c135807322551da637b877e84df09bc01f867b04f6008431e87890e7e2414481890d171a2f3459888bd0b021da47e685a30b9a171c7058cd1224238e429f80390002148c86380b11266441c84683870eba1ad42ca8a2706622c548188e7a9267310c54b476980421da41eb8cd08ed300843c490ca84df008456680210dee09bc4ab869f04ee3f342e585cd0a4a2ba2137c3d319a2432a01fc021159a008401f826f1a4214948638cd10b9a0f5c7e6403f8cfe00fc01089330f12336c3b4493384f618f48338905179a09bc01086f71316053467280211896254429285cd0b96373437b8c4706fe1a7c13b80191736385445f802d1265312e66883d320e1311e01089510b961734292877b06ee09dc574c019217125460108729879e3f32137c021159a09bc010427b8a2e09ea1d0c0150032404c2368c4311e509ee01089510dee09ec39186c307421ca44cbc78121ae4272424cf6f220d1ca686484b30d4a37543c0448b8b8e1dfa1d0cae9127909ee01086f70742311c34f848b0e5209ec00d81ef068224d2394c0e7132e09ee038909f04f5122e01086f70d3e439c1d08c4700e2348401f8729091633442e6909d1f99122e028867f00e237542454729988e01c401086f70d3e2124073857a891700847e687811ac23694394848a988f0084895895104df1bdc137869d096643221d0c02107422ba61d1814d17d90e86010898b04e20e84795498b8dee01dc256869c92a31e24603492387a642ac00c87d1802a23fa245c56f0915035606a8ac48f73034409447b390be175a3a5c5e30e951d3e3a787648e972c3c09486008e3f0cc451744e9877e0e04172898a888f147429185251eed0fe613c81d882eb05d40bb831284171ccc76186a080df410456240498d82082a010c04900422a4454c85e309d22a8c0378a4b146e18f4880874106eb37fc482406f8a2e1d2c037800f009200845488a9909d21b5401f87610e52136424a84bd06ea2a7c1788a4b06fe2a8c31e8a6d0e3e18f4536873f121e1eb44858aeb120a2d8454885e3136a25d44f6867b14420cec3e590490b2e39b462987bd0fb21ecc83c852d10c20bb403680db07f206dc22383e5077a2ae23d9c40f10c20bb41758ac489d31d2c037804900422a6428b8fd90daa148c29288f904162a8c1d2910109d11d2e6aa806e89d328dc31e8a91153e2a8c3a0890517921b245e6897513da29b464485970f7a13a433d871f94ba105462344e9946e2a444da8975144242c40f3840f0a56045418182e90f31138e103904a8537054c1e6837c80df145c83b804980de19ec14d804914b22a6c54a90751ad224a45f78c431d3d012614d806f0cf60084024863d0e7e242c575851d210d012631e806f0cf60a6c88d863d004201bc33d84e30536419411484e914aa2a4c024851714ca1cfc482890317922d5c6448c4d0ede1dcc35686e90dce165c1e189ce8093295431e851712ca277453284150e7e24144858bc91106313435386ad105a28bc2ed8e6d08ee1ecc878804889d3138c31e802100de19ec14d84e90e3e145c3a590650eb227844b48a67195e1cfc4828bc90f711c7e31e874b14ad13a6271802100de0a6c83285170cf608a431e85730e3e1cfc485888315d633cc3e886e109d2273420a8f088fa324145e48b4b0eb227845338caf0f73313414889508e3f1474281429b89c6008414d87b9152a2a342f1871f148e1f44494837514660b9441143758d7e00fc82d8c070e520dd23e8c71f20691ee614d84e300de008431e87b921261c7e35f803f1d2201cc03a83750e3e41423dcc63d0f721f4484c47b98a2e19ec3e8863d0e7e240c5ab87b920f51f4631e873f12062d5c35f803f0ee60ee462584ad09b21ca43b047699fb21da23dcc73f12062d5c3b9876f0dda306448688bd0bc6242c5758cf3120a2f245a58da11472313465782911c16) (ReplayFast.packedGroup 6 0x24545ab8d2109462a7a820c595206b297c5368a2713f20efc7768e4317d52ade3c5878315fe1c0c3828ab6a0630d143a94f77945e28645008a5500230ccc0084f6b9ed61e2c86b8aff04123dac3c584e90ea60d147b58c1520ca09ac2ca8915147642245134b0394c62c0c5334f6b8a3a3dac8418f7714922a3c552906d0bc636844938dff068a28d27bbc3450b2a40c27b5c51d21063ddc7b58a49151e2a948368a350bc637ea818ce071476298c52f8a2705ca0efc2f18ded17d53f9e51d8a6314be0e1c2d7859b0b3232dc35a80869eef420c28e85731ed629244b889b113d229ac5478aa514f241b476085e31b4224a44938bef104620cc2c980670a760bac176859701ea11242258b9916321e743cc82cf0ff21ef41ec8ed5070605f41b5825d0f913dae2749107224242342ca859b0b3229b42d78387196e1ad43ab808792aa273403188950f8220ac53691210b5e368449787ad125a22f44948bef077e43dc23285691c2a27e411481b70bc20f9c285808705b903be2928523157e375449a40c1818205c40774f4b8c863b4a761caa51d82433270aca6b14da284452f8e1513f12ba63248a168e2f41b418e44e98a2e2ba401884e90f0e1c5a274c0310cd613a2752c10b1a5d27ae51b8a5d144227ac5044cc1948228b45488a6313fe23561df8e1889d300c433c8ea500622ba47618a4314ca2a645448a19145e0b9433b8a5522460e0419687c71982235435f84e89d871474018867700622ba43c68ea50c7a3b0c6404f13941e24045124ec38bc62acc1238a3d1472379422185af031e3472752c0311d222ba274fcdd914e93a463c68c369cf73b0470c4e7780822c626d2c41514b933865cc80f519c1055e00a81569907076c6414ae98a2e420c28b803115d2305483b8da5006219dc52d8ec10a3a358453c4da58a2e369270ac5af1d4537e65098a29065a0b946604bff882a0c4c18880cb03b62ffa6eac1d30085366633b8d989b4b00c433b851d1b33441c28683bf21de35862218c0c9a43253c3708bb695d3145c57447cf9bf21f3a67ec20707723c82574d083006219ac57486770c7a41dc67e8a9d14b62a3c76090a50bae24a466190730a3a448267ec0310cd62ba42ca8cfc9a330b941c08cc099fb29ac51d8a6714c629b45d286a9198d33864f78f4a99b733f451b4c4794ae1b8452e4ba594ce1b845364ae98a2e00c43c5877f0e0a1e0c86b8ba5156f0f5c84e902f002a42da4c5ca19143617ac8448a0a92a307ec7dd49459736316c7004933898e39da473ca2d0bc628ba1d0c70d1b310b562f685ef0f2a279c768853a853b12c414e420995d21e0a0cbc197034204da018c03100420ecc104429589ce1e02104d0550062008431e82951266168c2e585cd0b8e1cfc4818b3104120b541c442098cda1af4473820907410b5601083b30e460b52499c951052b00c401083b300420a54018866d0b8e168c31e85171265087e194808b043e427a499c73f12062cc42c091211213310c841460b9be21d1a14ac03100420a541d9c6cf15990a560108fcd004200c414a863d0c161474336873f12162bac1d983d707aa435c3bf9013002a11b400b80190dbe23d466b88f287671bdc35e8908852b0ee4018866d0cde182c010863d0e461c7428b873f1216240c487888315d62cc43d6858112120ecc4b889b113d22a5c5248a9d14d6287c2f5833b20920f5c1ea8bcb09b61474890893308863dec2d8841115722b2416d825f1e820a241c182948767145c01887230766182c30b85230a4a07d486343b3806218f439f89050cde182c6e69107076643fa484d0a70d3e069c30b48e79ee21c8c6a444d397922e343dd84d2806300c401088e712123f345738b82921300c401088e70f12139a3b4c7890ed1239e01890548e531c143c044e787ae0f5486b8b3c88f70cd44c1446f93ba00fe87e89c880630084018847b007e172c20bc5cd07130f3c7fc8ea482af005c00c88be807f0084394847a806311ec1ab803f20ca008431e85730f12262c2d185cb0b9a171c3bd803105e2145c39f89051216240c486890f17922e343dd8aeb166222f43d68e0b02ae19ec88884e712e226c454b8a8f14d629e420b8a1f0b2e14fc19d9049165e19fc564846f071119fe356890889cf44ec269cab7192a1aa4769802b098e0dfc0b6828f06ee314c12c88890d22139c34a41578c7a1cfc4818b3112162bac4828b8d1792419433f84d30c02055c4a291208c03336c5294157992a0dfc8578378806300844c585c70b461e2401f90650c7a145c39f8905121a2f245b08bcd117a382c473867b1b9a4444300897113622a3c5358a35082e287c01881568c031cfc4828bc90c024232473c73f12062cc44828b8d09a616048908cdb1266239c3548415157a289a5dec3931e25262e010871d1ff611ea300ced30b2a25aa23dc021188e00fc23d867b1316168c2e585cd0c7a145c8328bbd1b9a18046e6873f121a22f47058905179a2d845e48a41129a26345228a3b141a288c8708c89006314ac01846018c022e6c459c3d515cd18061728f3488f7008462385170c7a1cfc4818b31007e41942b9851d1316168c23d8c4b177a22cc3008cdb9512310c53846018e7e240c5988c4b0c0222ce8448a248c031cfc48688bd1c16240c598890517921d6466d853f00022b34353889d0c02)) (q (ReplayFast.packedGroup 6 0x298c335806521261af483d86110c263cdc2ec8427083e07d40fe8e1503460664048807706a215a4070813280cb19ac53583450eae426440e8e151a4207ec243806517251ffe5358a6d0bee3f9c1a28d990ead1f7605c85cd0b9623cc0c74295903a03ba043c08714d2291c857857305e2431c2ca8aa117061c143c482948e6b30ec50441cf987627fa043d0af0b4615cc04387390e6a2694532896514e6290c3ee83811bc62a6483e8da10b2e24a44938bef1066376429d836906ce0fdc74b8ed5039e37da3eed0830e6b178c39a8a41113e441a39ac7350bd6178c17887dd113e1e346a28c808fbb0bc462082470cf235b43ff913b0fba37e62ca8a9c9adb0bc48208ec2988328ec52f8a6d048e40d41df87ff1ac2293239acc410b9a172c6f18d6c89ab1cd426a872e9bc71e2c44f8d799bca41926b6c8f319ab16545e54c418b9a172c2f1909514c6063c4c5c4110e51021e85780871486168c4c58dfb1531262e2e685cb11e611b20c7c0150032063a479c3d50e531e2c39447ff8ad2013c33e8dc30bb2068c0cc8d6c86a7005400c801711e5063e00b88fe810f42bc04385a306a6292451d878d113e29043ff818f13ea380c6258a39114a10543208bc91f2d063e51d8a3d14961e344e2894d131a0cbc0db8de50eca063c522837f0ede0bec3d989291a8a0f0c1e088c7141a19fc74747ff9492172c2e688b31c01104635e90a686a742bc1a980870b460bc420882470cf21ffc4c5878d1be9262e6fd8aa48fff0bc476187d1848e18063c68d44882342bc1a980870b9617343c584110cd6227c3a9834b0ffd1046857808706a60b942d182f11882128c66a87d1082229c452783811bf110462d1808705ca0d4c66a82e50702262c4d0860114a625844ec8a170b2e229445488ad088619241968bcd11062bac3d682ff139610443158bad18a63ef41168e590f89262e3c58b3b05e21d846f2898b0d4e230c78984151ea5335653c8f4314b531063c585cd0b961ffc172878b0702213c6208a1713fe35e47064c41932e20d44c5c2f10ec2379435389011315265e1c082e5187624dc4f8484f8f1635123ffc2e5140e2f2c1c08de30e0a33523d3c2d71c9d0d4e0438a6b06a61e341788d45048d0d4e44f878d14c60d4c2518a4d0fa228443d38d868fa31e3442744a38cee15a469943538f1a0e0417289f9065e351472a8a10810f1d6488380870b2a0b942d18e1b14d9021e04385cb0b9a16543c586f70f021bdc60e8997205e1f42043c2f11882091c82083530b2a1d6417284a304d60bc412380870ffd31062d1878b21f21654335875306560b9452f90fd1bea26544aa89cd070e27e40db8d45188228442cd85991e2e3aba87ec449196131061c3883d179a1f1c45e8857123617841f58abd0a0a0b5c62050f985ca1d641358823123543de62987bd158a200c0688301060a0cb40f650f1877a3b7a857c0b914d2165405c82f1154215cc05c8a47215e431a4f1c64313c501ae321806a873b1ba41ce40ef8a3a03ba752c01b1d49154e1ea8552a00f19448034eb1834a3ac2839c64120e543a635f8acc817b0ba405e448b8e0e122c0178be70efe174405682cb0d4a429c268808f1b6218ea04ec64301390fce27683f2835f382c0d74e218dce388258fc32f163d01ae5b1806a96cb02945b24de3865e378a6a9cb631aa52dc63288b7085f7112c17d45538e26154a5e2c65117893ac604b8eb0a1c318fc2fa4e8d8c863a32306c0750c1941262f5904884df1c3c13741dd8bde0772867c63f0e893e1629b83ac822b0cd408a44af813612ba25fc4bf1f09031e2a780c68aff0ff42bf50cd877a06c47d050cb814602941f547b98d8a184a06ac0d10b263cc40f087b900c6314c44780d4a1930f043768774a18f25b44d68a9514d229dc5198aa321ca0b941c083bf1b4224a44938bef104620cc6ec85ed0bde433c2cb8ed51d2e37da85cc5af1ad142c65798cd915e942be05c84e78f12139c57a507b8d7a439a83cc0b504cd41462ca8a349ed744545128e1913ed3a565128eed13ed12a636284a90c2527ae8328860849b27ac54840b981721e346f280b9113e1474126489f8f1a2bda126c0b90f1a13a46fa824c88671cdc27a8512849b1e343b08765113a1b5429181730ea61d442198583080a15b444f84f709de09342464d79a11220d205cc51d0171348651d8a6513f229b45338ba5070e0efc67d81b70f6624bc19c87ad14220f9c0fd8d78996f07ec4b74ab783ea315a3eed07b0d7a184430990d10fb91b4e369861081732adc65b8a9714f22a947608d6114b602e48288f6a81732adc5358a97136225c45248573146a0b9465b8aa520da3b046d08929124e2fbc41188330b2e019c2f685ef1dbe02e474a4cb7956e2bfc3c5870304112ade8418cb720f22adc7b584e9212642bc51e8a4b0b5e34845968c4aa15f2adc83c85952133297c5368a4d077e3582849c6bd0c22184c86881fd03ea394265bd079220e13a4123904106a61d5c2ca8087870e297c5368a27077e16bc2cd8599010e2fac65b8287124e20cc67a507b8d7a184430990d103f207c47285079956e13a4699878b1bea15b283ac78b2061418e0fa852ea0ab43a40d386a2a0a30d1407180ee956f13a455b9051156e0d1407750518ad20d443ab4ab7a20e2adc2748247208215a423544a39236) (ReplayFast.packedGroup 6 0x3843218a6d21720d141cf8926882f1cf4010841700ca3a4402482370e7a00841ab90830ae61caa2a3c23700ca3a4402490650a8e1f745328955139a298c5368ba514ce29ac18586a91252249c2cc859b118e330c5c687bb20e61d741288b0306fe1ef4837886d03b60fc61f886068a8f1e2c2a347dd80ca3a4484185730e7a00841ab8065046e01247488d450f161cae395906505e216544b88aa520da26c454e90a51c6a42e4494892717de1eec6ec853b0d2202ec22481cd05dd1cae395906505e216544b88aa520da27a454e90a505f61dbc71a86ad0d5624a44938bef0f76376429d8597017611243de8c530f9a22240e68c7080931cf401080650fba09e43fb8d050df2005c0a9837b0092325a3eec7dd00c91fde37d82771a091f762928523008639da3e8c66b20e91e5e3688d58846f08dc032471780e207f43e942378cd60d1455b82368cab14442464237868a08dc2928d2f0a46010211bc673069e135a043cc97197e0c4c0fe80e700ed01960328655224101960328087113e420a043c73d004208dc36f808715fe172c2e682f50463022c6498d36810f08c42ca873d0042019411b889f0dbe2a9485286bd20f63dc434e869f010e2f2a33ecf3d04f908de11b873d0042105e1e7878b21ae105c3c14237846208dc32a89290616367232ac89f00c918be22488b489531ec4629804b03c6090a16ac40708e508de11880650fa20b5425482310b2a0194118862f0c9219f42fb889f17de2b1c44d8b9f065a1f1c3f5806720da281c3cb80f712ee035c0db8593083604944348237158a0b9c664462f8cfa17dc39e889f17de226c8368797188625dc2c98655083621c446c42d58462019439e802105aa165417a878b21ae2f2c2e6820915fd12a611884a900ca1c5c317467d913e2fbc33e462f8462226c5cf84a90c5e01942ca889f17de226c4f4806720da281c3cb8a1f0cd603e407b853b12ee101c22589df02be41fa254c73d004212a403287dd0cd61e2c6fa47dd8e7a0084032823105aa1fac2ca8a0705ea1e2c62890d701ea2f2c1e7815305351f4644f90508c5f213c03282310c5e1c5e44f8bef0b2a19f607187168c5f08c44278065113e16543398bef1136019c836879701ea101c0af8cb5040e41fa254c2f50f16435c5cd85cd088f0f4c3c1423180ca1cf4010823114c90b563c38fd28463289c44f8a6b01c229b42d7823112520c2c5d2852304f6149485b423181c208c436f8ba50d7a41ec7b8869d0d3e063c043c525010d08c66618bef0f8e038453685af113e29ac1ca8995139a25541ab85730616249c496892f171a1eec45e87ad157a166c2cc844714220cb42548649149a038c4fc81b71e2e244c6cd85e11b9e0b6411883c3035e0b5426e862e8953330c5f785af139a25542fb8c430952293416d80e3122627e2223c0e114da2fbc2d78c43149a0d24071844689531f04031881f11d2223c35b85eb1bc2259c6658f3b089231c2070c2f50f16435c070818f0b9a1e0a235c1b10bc10a566288ef90a7d097612e81551f4909be2b4867d08d50976387827704de12cc35240e187a2248a032c73d0042019405cc78d1815019614a825d00ca02e45478a6b14f241b42cb8a970bc627a44d88971154a136c39e80210ae6164c29284a9214a2a743b78e351252249c17382e917de1eec07040b9a242165405c44a989621be42918b07012902e60328e0704ba1cf40108a6514c602e425886f9160e42fa14dc323187e0ca212ec25d052b4144513425d80ca09745478a6b14f241b42cb8a97154a1cf40108525052a24a485c8a9d04f6148c47e42958a4a29ac2c985e314f227a44d8897111361f1c5f78f271046019c29d82e901ea11245628c530a4623f4252832306560d2c5d7852b0f2d09762ca825c84f71dcc3b783b90dbe255a12ec0651c0e1cf40108a5f14ca298c05c852304ba249c5c68abd0d4e149485b8cd104f20a6a12ecbeb06160ee436f852512ae23fa093c5691835019639e802105ea1e2c86b80650b9a38fc5e5801504f501963c582f50f060f4c0328bca81c314ec2248799111a1ef424f86ad0d1d02e65d28a67072a0c2c6108c94810f12cc13c809080cb1e2c17a878321560f4c82c402180ca021c5198a47152a29a405c802101c2178c2f58595151a2a6c2548aa081c329dc55190e5152a29a41df8da1124e24a45f7853b1bb2165c49787ad0ae611244198a69135a27944b6859310c20bb41758ac50f32314c3fb83831daa0dac141825d07ce06c44f340b980ca021c51980b920762a8205cd0f500cb021c09380e1010e178c2f5806514462904522866b068a0a54849406581c2021c2f180b90fa226cc5ea87dd1d220194395866b068a3c8455b84d7044d1f765139051113e239a3e8c5eb0172172c2e687dd11ce28c44c58b9a81c3021c0708127945e2994748911e81c3021c0708a231d22441a070c087024e0382243c7d501b5049e05c8487024e091674887d0824f26cc5ea85a320a22e6407a81a3192613cc280812714f22a947608c0f00cd049e5cc8f21068a43bc12285810886338431e86410eae44ec2b68ab7024e089c3ffc1fb0af5091607a86770eae15a429f8f69114a074c5c682271ede09146804487817217342e584870fbb23cc649808b1631121e5cd8cd90e5103860438a270fba3a44032c0b90ffe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16b429d45cd90c22aa22e5c03d00723e2c4cc45c7882a192c657801303b6032c7d8457d842e3db223ec41500250b2e0188d5883f31f4c0fc8076843f2dd4018c5170b961734018821f19b2012210fc5cd0b9600c428b818f19aa00c42e585cd043e11b45c180171a42005443c8853006a171c8098517031e168c1188e0120762e6c1728c3106620e044828903121e43345658bcd16621eb4180853f0a7603442258cef01f60eec3f08faf1cd90aae5cd8b6916f1087e01886fd1bed00c61558031043e1ca212ec03919dd087e28b80490e1e17342e585c7059e0b2c607888b0d4a199465440318a2e171c2be91210a2e171c23e857d0556097401080310e16420c10f873f0e86191432383311bf2393c512421f8b46172c2e683d512062cc429f80f5043d1c2e28b85a30b8e0aac12e802107aa17345328a6b14761c2c39f8905171a3dbc3538cd1213d1c2e322863f0c8e29345318a110d7a3cf48048f9313f2289c2828c4f036e408a2bed0e9055511f62e382ab0e1e17342e58f71044a1c2c31a42ab8b96145c38282ab00921ca43c5865f059e0b145c3863909aa11f461242ab8b8e145c15588b322410aae38985c70a2e15f401089090062168c4598c6b1c060aac3a1873f196a191c6fccc9d0b2a287c79e8a06996b327419d8a011e7a2862155c9051206243465a8b31117a420c29f8e0b1bf22d845cf85eb10c2165405d80f50556292417583d513ce0c8c07c8343140d380e4aa89cd132a299c84a8a65147629ac4d3874306760cf45088f3d13f1269e4828903171a2cc42cd8f6f0d621abc62988610a760bb417589a698d7145c45987130b8e15f401087050b46380c57b8ddd0e860cac6358c7495ef240c8418df90bd6165473b49eb920a28bc52182e515ee27aa269c9cd14ce42545328a6b14c61fbc482863f09a5380e4aa89cd132a299c84a8a65144e29ac1ca83311862364448186b10d5e2cc42cd8c53104214ec17482e7134f112456249098a2e171c4d3903b2242145c2d185c70e26269c81d857d0042380c484873f223e19142ca8a5a9213240c59889090b01380e52f8a65149a363e32290dc9a9b384452a8ae78c962a222bec3d10af9269e2e387130a2e168c4d380211a9a2b9c2ca8e0c95cf1c4c01887050b961e2426a82c515cd353652f8a65149a380c51349a78e26171c2d1851707a235347ae90b30a4a171c3828d8f134e37726c7c5171eba168c2e3871307a235344818b310b8e168c2ca831c934f08644d34d4d94d2297c84a8a65149a289c3228d4d088630c407a890b15d63e243154cb592062cc429d9120985b29a45338a3b14c62844535833b070e363a57dca6914ce298c6c78a6a8e271c4c7bb8c2d0a4a32d2389c5c70b9a172c389909e81ab0354576421b8cd2086a2bec57d15f6427a7f3cac907763b427edcf0b1ede2a3a7d2cf3f0e813ca610e8f289f2f09f47954d598e0a35627bbc66100613dc611283da9ed70f548794f3d868e013c12a4f13920a419a774c9c11dd226f26d3c04f1b4d3be65478bf9152d399633a8e649dab0f5481946d38cb61b4a761c1f50c2d3a5e2f290889cef29248448a349cb32a742f28a8e9cab184c39882c1034d393e70886450c8e1af479b8a0e9c7f0d0c1914e2f952e29e452d8a9d1c22335a70ac055025d07ce0f986129c2318fc3228a529c1b2a5c53c8a5b146a380e2218df118612bbe3f78aef1e152d261a684d688ef2d2423b4dfb951e28d44e98a1e811f0f5c047470b8e0e1c2c259845f1116023c164802f0e461a7a385c70b13560b2c0174df78b9617340564de395362a343548aa09bc3192c3268a0e9b67079c519421b843618e26cec78b1c21366637e8afe9a2f0f5468b4d6d8bca361a6aec0af065135661ea87849a6f0cb44f84c6b8b9617343bd8c6b221d34862e585cd00312d7e2b18b5e99c7338c2f04d05a246290a66cc65f19b12b5e22f8ad69a0308741a48ce196ba3542385c70b0d49336637e8f1a8e27007c00b845f0e2636ca49fc351127d32d6389809308a218ca623c3d11a51310638884590c652ffe04b867c8bf330b400b416f82de012432f8c3f17fe30b42fc8016987f13f428086328cfb19f41be4c3b98d21dc20b7c0490cbe2ffc0b782231ed910162028b2980e62ca20b7c16f0092197c1e68c0e985f13ec27b8ca09843148c2928946981f2b5c0478b010c6905be29280490cbe05bc37f8f6d0c661164111809482df02e4024865f17fe30b40b780170dea054c79e837906fa075c60780730809303e79083b697ff1494024865f0a46251e02180450c6d0886812894682df18d411081d702de3c6a5eac3491aa12e965388a9120d614ea56bc63715ae18ca59dc4fb09ee18ca583cc4714a90aa61548376960717ac3484ae99676294c5748a88852f0b8c14b82a106ed26ce00f8e2e93173ddc54449238a46054c2929071012123665d28a64916b25a44d489e110150b7e4b089a113b2202a12ac2df04320952438c7370e5a0b1c171481d8d5228c23fbc10d1925012628e80488fbb32444f947619ed628e2126ca4b14da28dc172824c8e9f0d246ae472ba1aa259a154c2a9076d151e0838c2e882f1d3c3b042378082010c19240e18bc619045ff40659fb635a2024c04922423a4403240498e7a0084032823700923a442a3841714ca298c5338a6b1422) (q (ReplayFast.packedGroup 6 0x2fac72190288443005c00c8015008a2c2c32f822087b30ca460583d8961701244eb801700320054585418f8696063a585c58511fd063e00c8017031d2bde3a1833b12fb0cc415549478032005c00a8beb170222ae809851d1155135626a897d05451fde028849288b72aac22d821d0cba3db43898dad128e353c6d587f695af126c371868e9597275401089ec92fb144c03a82e281df3cb4649404381de145c1a281b901de214c4be865f1826156466e8c871b3a371c49f84f515962d74111851900852b2e1a28f211732088c07a897301962b2c3f38b5716621dbc637854295972b5c2c48a071596287a56bc9fd142a2b2e19c8c84927f3e0453c40ef868a321c32f8c13116603bc2b0893f0a463084111875481df0d1464380ef11652afe6cf8aa4884329f454286a915010a7652d8415151d06e60dc865f068a2ada0dcc65f157e007456b8c13068a34042108def013e2c2c22d83fb08b208942b680550c220a740dc894288432b2c55f871908412b5e28c8abe9597197c8184abf8cbe40c43c6865f128e146c29288b29553026c17144218cbe184438086ff1e6e1c5c20f84210032015403b8c13068a05d455f851f15512afe0828abe837304140dc8abf81ce04ba554c519083e15b2241c48300ed27ae0fe8076934f074c3aa4993843a2caa491c6cf19fd1c8624985150a361c8458589ae921310a42b18535019618540ed830691f32dec16d80d31591110621e8441157523d628f8dd5062122ce711861c911f16145354879958a0e4c62948538cce34023b4cc830a591cde0d185d48e5b1e8c43d853f0a7633bc004844e8e4f178c65245d98c7e1fbc5a98bf48bab175401085d88e1b07bc10a82528b030b641dd8e868afb196c308456f8a32146c47c44f5950e13a62c48aa4890303b41a885671dae04e2163c4890c22026c16384810e59122630884f50e6e12062408e1688c71d9438c876688c329b46d28a90880b1b0c4cf872e8557324c04582aa815b40fc1ea80ac8743197479b43718d5e1ac43de431b879e1e0a165c019002a005c47a40318c8e1d12010c0310042145c6cc8048853b006456b41818802117a06ac8331dbd008628e80310a2e060420280d500421c1c3bf829d08c5035620281810d02145c16580310ae60c6c231870d09621dfc291907b053a14947fb83a106e21a9c39387251b2611842448743120a2e34890884901a912261958dcd163a2afa06aca6b13d225c44d88a9714922a3c06a8a3486e312c438680990d4a069c292837081ab1fbc4818b3112162bac4828bcd179224342f1863f06620b941c08c5b0b2e035214ec4b1160a0a744d586cd0c69118e01882cb0302145c18d8ceb0a4642741eb90ba86e30dc484540ada07e1c1c1eb80ac880b060416583cf1fa2248c118431b80621da40c0421f828a0db20c0c517043e060485a427f8dfa3fea11bc3d7205e063e00a82368303063c2ca840500620604274821f05962a5c23187030f0a0c6c3f78c31151e09fc51a431b806215cc165821f0a2e063c0c08a79080a292423187030f0a0ee426d8a9d152e13a457b85930b2e122413fc717217e09fc0fa8ab706360762269c34109ad12262f5890510c20bac176890321122e345e489b112e227a4547863f116612247ed8f5b0d5a43b2244c9050f76103c244800d112a21e2244c40f001a1e544478ab9097e09843728afc88c7087c1658bcb07ae118c64e8c31140e1c3c51a446380620b2c10f8517031e06042028bcb07ae1e0c3c287210e321b7c54b8a9d09d2242c57b8aeb0e1e15bc2318d4320ae03bc1948341040e287c323909688c7184454e8a970bd62a3c717863f164a12220c0c517043e44840c78595031e087c20282cb00621bf43c283d71796214c28b8463059600c437e878507ae2f2c62084d30e86243c3d6890516c22f24481890b09b60ee454e8a49136225c44f48e59151e3cd417282ed05d6164c2cb857d1892287c3e58e6d18a61ef403787d9081e26dc29686a701b63a1c16b82d90e622ae428281808afb15f485f44d3867a0cc419d8a07146a287c808857d0205118e54e8a49136225c44f4863d0e7e2414485890316c2220c33086570cc6160472c8a8f143e32bc43090890b2610543e582ed21d614b43de806d0fb21e4c02380da831f087c2028517006225544e6899514be29ac5338a3b031e13a453290950b32166c23184d3067a139e198833b13f2289c5a48a1089a70e1c3a18d91134e1ac47f38bd888c729ac13584e714c5063e28b82cb00621bf43c283d7031e118c2698853813e088c85f44d3974230b2231c6570cc630b2202c517043e0b2c01885731ff60f3c36f87830e3a1bf438182311326054c429801f06fa10141d1846303aa075c38787d318c615bc269832b06821d0c028890b091e2bac2ca8e2e90a7054c1e9837889cf2e3c3f7421f8062139c1658031043e2bd457983d7213a40bc00a88f4843f087c0188af310a522ce39f89051792322448787ad12162bac19d87cb1ef6018c44a887920923a3a43cc903166216c47aa818090a7214c2f58031059640b481d90b115ea0f5c700837586ea30c2429c0311eba1e2481d90b113d630c214cc29904f91ca60fd834d0621199622586648303243445e8903166216c429f81810bc11c4e10e903c8e1f041471f470b807a00e42a089988ccb) (ReplayFast.packedGroup 6 0x1143c6875306561d443008c790eca0dfc61b8c0b0d7e1a9c44f876b0a72321c2b087611982122432787dd144e299c6b68a3a8fbb10547a988cd107e1eb43ee8d9b132e27d23b0c7611499321e3c687530696321a649cbbf0bca00145224c878f1a01142b687508a7301143c68751181637d429c4ae9941a0b9450545398ada14e428e88d48a730efc2c28a3a808b1e343a887530656180463c889d0eca0dfc61b8c0b02ba1afc353889f0a2e15642b185670a72011488a891d21be179446a8ae91452284c6c38a3c95d324741df83c3144627144c6894d141a27d4643885912521a344898587098a391a46ac3bf147d14e6300878d18f21d442b185590a2e1b5c35f86a7113e324c6e88a711522294c63e82e311aa135436f86fd20ca2ba429c4c938a2e32a46498a151442283c50985a518fa0b8c46a84d50dbe1bf45748d1f1431324e28b8c37192628dc5148ddf144a31f432782e311aa135436f86fd1a3e28ba649c5171816079c65a8a4b147a28fc51c8c9318fa180c17188c311aa2cc426a887f0dfa290a654d0650bca32a454f4cb59202361c52e8a55195331f437e8b75187e1352022c76b1b8e01143b94c878f8e079c69c8c931e6532165f58a12808b0cac4948927125e1fac41987ad12821f746428045190e324e506864f1471321e74a864f1dda27c2642ce5f14811f763ee8a22808b204c77487c7118e3ccc86081e103d2079c7a982e506d23a5402289850826102c70e4c839436283c8428a12977f2efc5164c6f8f0206943bf4c6b802a17543828afe98d328b4520808b85ca022a46acd9715e5205652582e5146d042663e86fd16ea205400a81a50f01010608480408913282c50689f111aa2842163c489058e184a3cbc66d0f2d308e50d86a9142d21e60118baf10f20c1a60ec5b91b41238e6118c1d11c6005262fca291bbe16bc0108a369883007c83142c7858e0a7c1714c3385c61cc2616c703002930860738343062523ae47586ba983f30cc4384c0988f2414a5e5c43715552ec607a83d8974314042ea4b9b93d60c425ccc5af01ea307a5cac6bd1c791cd627e81a3002915be331821d17060cac1a4856f065203d455186370c6a10dc380810d1f1a29ea2b7cb7917060d245518347152228dc4578a9f0bca087433183b90c6e18d469e8a4b07020b944118821108a20d41b38c5b0e6a09640ed8a6d03b215ba5c1c21d0cc633825bcc21d0cc62d8e1a08b5996ba40525a9c3471ffd2cf600f87549673317c5524b2b84f21844585857f1a29037e09181250166037a4d9cf6d0c6e1d5485e89b2964b1be437d8014963b1814571890b0a521d1455180491bad10363ca840d1591044e089892696171a7c27d86a29603147c28e84d18d3e1a9426884b495ef148428f8090949f0f2c7d449d787a60f4400a497d8ba200524a3c27906f5251637683c50ee123fe28d8519012223f62148e649183184c30881fd085601da34cc65d09ad14962688db10d3102565b189608127149429180918122025404980148d331a6431945718a6a14542b848af843a198c78747018e0222ba45fc5b9150922be37f80148f8727ec5098a4f14be00445384791868637f238ac6cf173911b67ea8b2d1f1d116e3ca83ef0a590d4e1ea83d71e520052165c71308b608745558b0103420c92118c64b0e7d073e3b782bf0ee506f62dc88c0831f0f5c00a408b904220d401ac2f107020bfc01a899712d5011650a893714f900d60e78a62805b056c0de817a80331e341d28764802f1d542018636802b1f0c80f801700320054022822108da022c118803516f2063c59e8b390dfa0d4c7098651117e1d144828bcd165623f43c4802d186e2e6a016c789005a079c5d882fe8557193438a4221811608841dc8c93065108860c78b3d006a2de419d86470442407c3a3890316ae251a110c18f167a00d45bc864704621d141108904846300d45bc818f06762cf2110c2ab0032005c00a8231117e178c81d82208463005c00c8015046223fc0108f62846308c4155cb25179508c601a8b79031e2cf4323833b0e8e240c598892306a600844eb815790fe0eb201ac01700320054022808b0556055c4be846d16162c7416587c3203e006400b8015005a063c59e8743121e1eb44828bcd1f5e20cc1788229006a08c4457894507023b7c4308301016a1e424bec65d0c6d0b2e114818f12fa2cf2155c7c3203e08a40c78b3d0032005c00a82cb17962bdc1558905179a2e34198802d072a2af456c886085971f0c80f8019002e00543c48c37173600b40c78b3d0662379416585e51e692cae3e1901f164b008476e4b1d87723022250c5b9185214ec1fa84a0961708a415548ab866237aa3e1c18f167a2bdc3e1890316ae22ac3b689469157240c5ab8c93011631a43b947c3831e2cf43e18b5915ed1f0e00c8017002a16bc2d488aa83271b2c3b340d5827e06b41de85bb01f203540c9414185ca050407b80cd1e2e1f0c41e4ac185ca2e521eccf8f0b7234aa110c861005a2e6a0c7c015002e006411085152026324c0458b19173617540c78c15004233640168f470596275c23683530bd616947a1418f831e2b040db8015002e006411085152026324c0458b1917360cbc80f8b1d16160f6447e4b1da03e063c56081b70442324c0458b1917360cbc3c68bcb0a2a404c585c3290772))) (q (ReplayFast.packedGroup 6 0x1c1c34e409181ca0242099c14b012104be0a780908217042c048410f82aa0242064c0c90121030e0618090816302c4048401d803a056200dc01b02b103ce00d810e81e3287c8038a5a805b14542908af70a3e1d3419283231ed637541e7909d207200b44c788f501e20ec457983b481e3114c2af8554805b2bdc3a6832503ae0c8c84e802d01e20f5c2908021079e056c7b59039077208541118515045a03cc0dd8179025e04cc2af805482f300840bc8e6f0426008439d87430bd6240c6ed9089145642c4216c589146905e65338a03148a386451840f18d8e2c2a016c74d06460f5c2908021079e0c9457b8f6b2072427428f8dd50a2a01cc0bc83110762114c2aa855f01e200b21d8c52f085a185c391814082f31d341928af71ed640e4191909d079e148428f8dd502f20c5457983b08ec31af4585474d821a148408380c70e9a402c3c2474d95ee145484e802115e622ca39dca2f152a29945008e710e9a290a105c09b012e17541054601809e2ac22deca850b4a29e22bdc1b7140d146e28d8519012115a67658dae8abb03ac2bd4197864604dc09a819701d206ea29cc1a5181d143e2b18c1a8a1306d42f044b7a2122faa244c55917090a7e187856300a61564333829e88e71c0431c43e18a1e1242199c85300910a7e1a4821d1e3230d459e829f04050c6e0218048861f0d247ce4295869e2a9a122c3d3002908b628a851d002222ca109c1bd1a6e27ca0dec32f0672282a0a0c5cf15e1035657b85bd160102e684e845d194101160658950806b16a46b4402f893636da00cc02f0e0e34b40d285d5137613f4650401180220a5402286770cbe19e431e878d006a14dc25b8e67017200641a28bd31d4a15645a88935149a284451d89f9107a076c1df8047067206dc7b38772817302e401a8011008a197c33c889f0a2a122201ac78d1816004414a80450cbe19e431e889f0f1a00d406a8a41138a25345068a3f148628ec51e85e31c4e27d402383391d22288c86081410ad208b43b28c6b06fe136c2d281b710fe022c45288ad17922f343f8830f1d721f720a0c047088616e40de8d1f17ee291436f880f10fa1afc63b87a708e9035600880450cbe19e444f80d51d22122206ac295008a197c33c889f1d22035453e8a1514fe2b0451540d5806a3a443c68e27008a197c33c863d113e157406a89651512269450c8a01224628bc02381e7066620ec41f838105ca2e5c39d8141209a31dc2f48ea905b2084a06ac89f008a19e432f80351d2215743c68e270cee18f422182450eca0dfc1168c6b09b61c0c57987810b460ee462188a5115222b44188bcd11062bac3f887ad08de0c6c2398a2d142e011c19980d5036e162c23a83e10a120b6416d82de88e7110c2f18bf508e6282c4a48047067206dc3c98125024602cc3e1447385ca20ba18dc9ff13e224dc4f9422d888631bc1eb86df0dee2bd483285a31a39022e2218d1b188500d602286770cbe19e444f853880230044022878d18fa00d47e68af3031d00d6008878d017208b423984b70a52011433b865f0cf218f444f85a30ada2f4c01a808a845b00443c6831b08e6004425b80450cbe19e444f878d1d220d2c300822d0ab91806022865f113e1e346bc422d98fa18f430084430ec21b7c3bf85a3196208b451682e514811d8631e8d1f0b463f345798237a13a08da300ca2f15122864521832d1a3111ce00880450cee197c33c889f08e6180429cce910a7118063c6831b86360d2c1e7832303463fe2239c011096e14a43c68c0b008a197c33b8679113e1e34300853881c32d5c64d4011808a19dc14a8adf0a520a54022865f0f1a004400c84730b0a29fc54388d501c22b746b08a6e81c30a5400c8a3f150e011432f8a7f0cf2285420a852913fa0ce41a28b3301c2076c1bf8ecf20ba3242300c56d17a511ce00c80450cbe227c3c68a891522437c2398e671ac229c2239c89f0032290414a8a7d008a19e450b865f0c7a27fc0238a1713fe0ce41a28b3303b62332008c529052a227c6f9878d08e6399c14a80450cf2161450a8a2b002227f2239c529052a011433b865f0cf218f444f860108e628dc5488a21153211840f3832d0bc62c72300ca7d14de285453f8a2b082a079c76788c31b8e33b2239c78d1816011432f86790c7a227c2ae85b9190208b45178761143100d64c58529188622945e6822d145a29044ff82e5065e00d2116cc4311522bac44188a51792110c20a85e30c022fd42398b11045a2ba2466cc9b036e3d9a41ec5a914c11f7609187c381f2277a3b0cb8b148518062f18f428ad328dc5488a4b14422b0454c455d94e228f45148a13158229ca29cca53144a28e45078ac114a912265318a3b142229945608a26852b011432f824d8a2e0122084c93717a23bb2045c7c31451011644f878d18f21afc6058c370eca0dfc30087530ea20cac022824d0aba15a4045876b1902324c0848a29000a28f2084c76b048e288c51d8ca3138a26344a689f50b5e0a5406b80f701f20c1c41a883d16ae2cc44108ba716ce073c29d82e708b62ae2045c6010f1a30dc3a98c790ea209342b480450656302c36b86bf0d4e227c045802118fa0b8c084906518d2376c6e98e69120238cc53f408b946e2a4454f8a4b0bca022a126c0450f1a1d443a98601186e302c244834b0ada227c25b824c8913) (q (ReplayFast.packedGroup 6 0x245c2658bcd05ca0c14013821f0bee05ac1438adb18a61a9c69c832b10660efc1968cf5110a397450e8263016a2a54054866f158a086c16583ed0ea90a1e5e68c5b05ca20cc5c68edb08f613d41df8aa284cf0cbc06e421f979a0b941c68305171a05ac48b84cb004e34e427a8c7510c2087c19b80cd135a2a347b28f86843f0b944308b8d122e11fc3408bcd071a0c140b584cb004e34e423d84f518ea20cc1788267151a26845488adb050e3b6c6e688af06da2a2405a85ef0bda1e743cf87f90fb6207c10f83c58b1a0372133cb8d071a05ac48b84cb004e31d441982e507363c8c3d087c10ff21f6c40f89bb04ce16345c6859f122e20cc17280d110c205140c48520843f0f141e387a9043d148667a88850a421ea22fec5a30af111ee2c4802109ea3714198802108f62e342cd895d122e132c63a8bcd162a0a4417281db13461a9c73e8adb11ee29fa23dc02109ea31d44198bcd171a0e3417285891506257423d859b122e0e6c64a84cb0b2a2b243e087bd104e207c3ec833118b60c042fe89bb0e822ed458f44f5901620fc27a8833171a245c35381a508fd2b66148901b18c906963c58c150dee1e041dc81a519ea096435084f90a2a31aa405c80b09fe36f241fc80b1c4513d627a880b89fe00845c54539987e14e227ac4ff0eb213d4335878b109e1d4c6fa832b100b2f3458a81db172a0e341728b3518ea2e342c48a15133a27f454089170b36132c75c8e531d5d1486041814489ff20cc5c682e5157a0efc3538cf504b213fc2fb847f0b2a2ac42908c7314c9148628b8b8d157a1a9c41983bf19ea096427f85f708fe2ac429085f7179a0b94178835718e63412290c5210acf19e441f45218cf20b945c68abd0d4e20cc1df8cf504b213fc2fb847f156222140b184cb1db61dac63a8bc90eb20bc41ab8dc7127e3684494892f17de330c3d68b011f923b9c74a84430c823f1c2f182bd0a86348c5a5899d13fa03e440544ff971a2af41728833077e3b6c2658c75110a058c5e684ff166a1f0458a8cf5100a070c0f68229000913fe178832b065a165427f8a110426285c2b38d2689ff2e3455e86a70b2a0cbc1958833077e22140b184cb19ea0b9476d838d0eb219e456c8c1704de148453188b309fe012256ccb1311d21adc77b8689104513fe555871315b20fec27f4c7598ea32062c48aca98eb16544e680a501460e341df83e710aa2d5c63a4c798ace300a63ac51517d62742639c5e310c131a62c489d498cb17ec7814c47868e02ba43ac44f10ea10622f4c5e905d6208261ad127045e0c8a47ac6af11e9308e74686ed078231ca2bfc1a7013615fa607c7b90d8a4154308857f084e107c04d81a709f52ffe7878bd18446146a5c5c011167241da5c3cab115312e160db833902452ca628c851b04f213ec5858b2889f71a7c35184fb09692ca65948b6786ee0f341e58014957703e407b8aba963b2c746834b518136025c2ea8c4686a70d4c80a4b1d8852146c0e9861496030d2c2904af19dde326a574cfb5165a3eaa573c4371af52b7e77d8f8e8ed32f245b087690c092b761a881948f070d14321878295b319643084ad78ab214747114ab18dea1a7a553c40f0c09283e2fb8dbb0c7e22bc54c49f18b7e1f142628f06937703740039078932f3e546668730931f18ec1948711031d262e367882c811b01d436c808c92fb168c7b042d385a6423a4a5cc6f18ea0052468c9fd01ae29823c1c39f11a2249c3d58cfd0bad091638182450f051d5e2b3847f0696389c66e8757024e1e2c832863d0cf201540ca894b12fa159c1a587570c7a336c5178a370f9e3b1a4bec56706961d5c31e847f157a246c661897d152208b4843497d957a246c661856706961d5c31e83af1432288428a8c829297294c50783af144916ee2dd80f90a7d18ae1e18d7e857b18ac15e8624926b0d0c7a849018b9e25f247ac6b11ad2175c78f8966919b159c5c3489f99422bda31cc663043a18e223fc75908fe162428b8420903b145c0b7447f8b2a207210dc21d1e5a19846a88c270342005438082c504aa086c23f873090933844573483f8ab23f1241ec347020e309a354c6b10d520b7a417c5c31f85207653386a914c512063e1832b0902287c19d832d1bc628d4021812700aa06543eec049116512063e1832b1846120419d832d1bc62074021812700aa065402487dd14c5120661187c306561aa419d832d1bc62074021812700aa20bc533819581d6159c2408194905f14a402487dd8b1a10823e1c7dd18460ce43e1481d903a28b23eeca1f0672281a3e1ca030d5227fa062c0c50336006a062c0c503360072375cc190dd63e9a3d3cb5d064116fe2df83c30ee5122e21b869a8033122c00c478d869633723a6c34506422c640d08d308e77068407947078e0e28ec0088a490b12145c51f41ff83a607fa383c5290022441a235c5b508d512de48d8251125212da2aacd611e4a022a297c5af1252166c2e08fb5039e202a290c5670ead13b627682b30f89114e20d8d750a150eae1d583f383ea146a1dac59f0b3a314c63284c50ee10ec668990e11015045619a811506060c1c7ab87390526274a135c3350c9a392c302905f1cc20a4c56c41bb85d20344181408b8bc6022a0bcce8b07e5056e3ac884882b31d6413541558bd62b5a0a7c12f17fd052e37a894a81cb) (ReplayFast.packedGroup 6 0x40521b6c0a3014e0b2c4e885af0bc222ec5dc833113820cac01f89bd0fde135c4ec42cb867a26e4195803f137a0aae2a38af6847719d426b4195938607bc28d403f807e279419d807900f6016403e805700b608ec4e7803f13ca191c05280a101461d04485890d121e2e5c5e187ad0482081c0ca89b907d20ee43188328832b01e403d805900fa015c02d823b139e029401f89e50c8e1d0448787ad01460fa403c807b00b201f402b805b0476273c05280a1007e279432382ab13d21d044858b970482081c48787ad077206544e0834306410aae03c807b00b201f402b805b0476273c01f89e50c8e2c8401f89e50556270403c807b00b201f402b805b0476273c323838b00f201ec02c807d00ae016c11d89cf014200fc4f286471d32076c0518311062e0d0c06589b9178e1d1a155c07900f6016403e805700b608ec4e7803f13ca191c11480a305e20aac485890f172e1eb477486cf16b50aae01f89e500f201ec02c807d00ae016c11d8031139d0a9e35e8ea11afa1a74267800e807f00fc3444195872a432a01fc23b04520a9c4e0803f06560ce44dc812700aa06544e680490b1a275201fc2a7138208ec114803f21960d641bf83870772271444c8f2103a6089c04d82c916cd00fe15389c100f201ec02c807d00ae016c11d89cf10b2217445e803f0c7a19244e48c130eb20b2c2b1811d804222ca01fc88110261fac4e0807900f6016403e805700b608ec4e780a50142028c74c824103b6081c1a28b19062a03d4065811d1372049c5f1803e854f01e403d805900fa015c02d823b139e08a4178832d072a432c42c8813054e0b7c3218ee8854f0aac4f08395065a432c42c87c710261d6403c807b00b201f402b805b0476273c5ca81db1d32192415389c885570e5419690cb10b222043e388130eb201e403d805900fa015c02d823b139e183c35386a9054e27243248e9903b60db45c942a78cd624243ee423b84760a9c4f282ab03b6016402d807900f601f402b82df0c9a0cec1c642a7854e016402d807900f601f402b823b116a00444f486a9002227a4021860f138108ee29089e508e20aac0ed86b7037227041e384ff047511c60dc832d138108ee35b81b9138200444f48659139208a405280a1014608ec1038d09136618dc21b8471059615642b088bb139a26e43f58eea88e306e44e0801113d2196405080a70ea21c643088395080e432c42c888108e113fe4f6801113d2204427f89c5103a31a235bc01113d21dac640452186760f1c4e486510556076c1c643c78a420aac35b865b0c6e36a436f81d30dfa27b436d89d1040e27940ed87550b720f1a3aac0a501421dbc4948813067608ea36dc51d0a2a27542c289cc8a4314844f286b7802227a449085fb8cb6383c58e87191bd1148615581db014a028429089c103ea0cec3a1890b12062e5c5ab823b040e115c4e8809f07b61b7c4f6868d078d148622b89d1086e0aac0ed80a501420cd4714890b12062e5c5ab8b310476150410380f5013e0f6c36f8c3b13d90aae02c807d00b601ec02b8079054e22d429089c10bf6279435b89e905561b6c4ec42ab866a079c32682ab17d23a6236dc5fb13ca14844e083350d6e27a467c8e7c8d6f14844e085fb13ca0cd402c807d00b601ec02b807919660b7c0f3864d1d322e5c4858f148bf717ec344c01113d117ee15385211382016403e805b00f6015c03c88b50bf6183e1ca832d1f22432a2fdc07d00f601e402d80570d4e1aa432c86128bdb00444f245218a42010c4f2452180b2016c03c807b00fa015c30782df0c9a0a9c2fd89e90bda22d47eb8521121a0dfc5e1831101960284051832b024a0d0c4dc460f8bda032c05080a30cae315c1958743121a2f0c3e9812501ce26e22fdc33b0bda032c02c807d00b601ec02b80790142028c2fd82df1fae24344878bc30f5a04944dc8aad06fe432a2fdc0cb0142028c3a1890b121a220c5e181251372039c36d86170c26101c31e865b1e1117b619d8743121e1eb47a690ca8a43370439f438b86fe2f04865436d880e3c22165c9ed1c1616bc56b89d0854f0e2c15389e90596279419d836d13b21af473e81db03ea0e3432889c919fe27342c683c7812627521c6c38d0e810db61b682cb80860a9e15382cb1d022762165c9c1071627a41658f0f040e0f1c1ca8b9710b60cb486543c783ce0294050832d04750a9e1148911078e08141538ab0880b1af455843c784522444165815f0c1e2ac21c6cb471d310e2e1c589d905961b141c6882d078b1ee4362861120aa133c82d438d84520b2c1c589d90d8a1ee44888ab0871700441b6c9e50c9a0cec16580a501421d044858b970482081c78742c18d3e1cbc20282c105c50b2e165865f06762792165c2cb0cbe2792165c63d014a028466f890b172e220c12082070c7a028405386f50cc218ec77089c8850f2a948528ef8831339fc62a416385e211ec1238163045206240148c75171a0b9448b84cb15b2218210fc4070a69058e23d816309ea2a8c5e682f122020e2a0b1cb8d122e132c0c48291005231d441982e5077e33d444281630f8223a443082910bf61a2435b4189979a0b941c68305004e34e463a8833171a245c265816b043e17dc14387a115b61fe43ed82cb066e2184344836706da062405a83c502890b2e23d84f5154626b463a8b8d071a)))) (q (q (ReplayFast.packedGroup 6 0x36744ce88cd065616944c0853d115a1fc4630407f807e028c4cc8045134a00444d8808100fe00e4498803d0b5e150c4528bef171a24a42cc830b017e2684021859b13120e6c564839511da325437740bf802226c402289a50372262427a8707103a16244ce40a3802226c42c48218808b02fc1208981135a01144da802101462664097832b06620cec4c48985020e1e4476a823712020e32097c241130226b40518999008a26d4097803b007a2dcc4d0874312162bac15589850c8e33cc2f588e313510aae0518999068e00b2120c9ad067a00dc01c81b7059501160518999008a2bdc155824113090aae1a3854684830cec1204045930201144c2833f0483191c097803b006e00f43a2890b172e220c575824117762fd431682d71352268436f86bd0e5e1ccc33689910a0a11d2022c981008a262419b803b006e00e401e8b73189e2684485890d11062bac5e18bbb024226a406b866f0d7a265467f899102be191416a4045993a24345e1833d007600dc01c803d16e6048402289a0854f1b446c6412f86b226c43c480bf135a0aac4c28647025e26241ac89b106da26841e3803b007a26d4153898d074a1d044858aeb177635f44d442a7817e26d44d682ab130a191c1b689a1025e2624051899906b226c401e8357077e1cac4d483c515ee1c740fa82a68557028c4cc812f13120db44d08359136207ec4b782ab13020e944c6837f12a2032c05f83c7006e00e409087eb10b232443c489b485570d0415543c7935a0cec38a898486db02fc4d6803b007a17621acc359132a0db405f8e4886db00842c6899c86b302fc4d680a3075904be1ac89b5004226743c4812e86b302fc4d680a306b20eb44ca43598ed602fc01e803b135a0cc45b989a10f1e0bc4051899900721d0c485890d15d62f0c5dd8c511352260416f8985048e191c4c6862d0dbe0c3e57b82791aad0b7e1a382aa858b16a410cc51d133902fe051822d1331029e4ca8011014b16544d840a3814a26d405f878b017e02944da80a3014e2684320899100223d1c4d885951329029e053899d007200f405f85a50a8a22b43f880a5136a028c01b874f130a19244c884a303432e144c040bf935a029c4ce812f014618fc4d080a5076626d2052c0a3014e2674052803b007200f42dc8545115220c4575890d177626a40d089ad0c8e18fc4c289a10d7a02fa0d0c0a7133a004409740a3814e2674051812f8b1226c2051c0a3002226b2053c039007a00844da80a7135a16bc2a18831121a1cfc05389ad004226d401e80390b5e150c418890d0fde268401d88a915d62eec4d486bd014a191c4c280bf9e6e30c44c440a78c360932052c03b007200f431e80a713422fd446b8831014a267401089b50b5e150a052c0a5135a19dc4c8803d007618f405389a117ea235c418887e814f029433589ac814b18f4051c8a3158d02863308c25058a2e42047c21d16c501f613c8271025e0524255807680f700445414057917e29e201fc05713ca00fc03d824d13a901ee047858913d100fe02b89e5007e26f405089d100f601f41dc8bd48143023c01f89bd00ae279418789e900ae27942ac8920811f015c2f6407d8146029c2388bdb17d501ee01f89bd00ae279433389ed190227a43c38d4680f32bdc0e9861280b704cc03b40598642311c194405780ae2704047803f137a029405080a30e860164486890f08e22f0c3d689d107d20ee476489b9024a035c28a89cc80b3023c704405780ae023c1b680a50146029c486890f117a1eb42f090cb07d20dfc1dc89350f2227344e8858508dd015e01f89bd011e028405189b905be26e4178808f014201e4051805700b2272405f864b06b214dc3a2890d1786049409180df0166379c0804059937200fc4de8341011e028403e807b00f2016c051805700b2119423b81a1139e433c31f84ff120a242c48689d117922bac5e18125024602cc1e341a1937200fc4de821d202a40440d08f2d043113fe178808f007e028403d805b0146015c867863f0bc62414485890d17922bac5e1812501be032c3ea87db062a201c43381db0c0a10640058449041e2fd223bc9b9011e00fc4de80a100fa01ec03c805b0146015c02c836d120a242c4868bc915d62f0c45e81250246033c07a9011139e18fc1e389d11c1611c62d2846f8b5e2b2a1e3c07900f6016403e805700b600fc4de80f52022273c1788979127214dc0808b690fc21f9410388011d5221bc5fa844d00160fbc0f5860486db023c3a14359811e028405384150c9611dc3a242df93b225440658bde85972f7409140bf9372023c01f89bd014201f403d807900b6028c02b805913920b2c80a9011034203d469880f3024602fc5e18951121a0b7c325874485972724047803f137a028403e807b00f2016c051805700b2273c322846f110e220c3f8890b024a433c065895113b10866047803f137a02840518015201208641dc8b6901ea0d647cd8122811f00fc4de82cb13da023c4ee821d164d023e16589ed00420cc44e0833d13720db44e8879117c60f540479039071b2bcc1c5c51511650db61658acb06622704195803f137a028c05385a50bc222ec5f78bb910fe1fbc4e4823b13b10b2e19889c100fa01ec03c805b0146015c0538059059627442d785e1117622dc5dc8b570716273c39f863d06d90e2e01f89bd197a) (q (ReplayFast.packedGroup 6 0x48c53e85e312ba00443c58a851716371c1ca8e4506920ee41e08213064219042218d23096f081c25b8cc317e9084e39e8a511a82358a091c21302461e2c5c54123871219ac580866b0712140409145078cd614062fd801682470e2409189fc858f244465c4123910e0b1c091876b14fe091c3838a85145612ac54085010d4e2af448a8b571cd635a2280ca7f110e048c1638a150ed6091c38384ab150217ac3708cff14a219243e7851514dd12ae35e8b28824719ac0db82c7142a0ce453f8a150ed61cf41a28c1317122adc6978d4114de371c07a80470886048c5fb87e6858f0b1c1c4ca6105eb221c2ca8a84858f19cc4438a850e9227f41a484d3171228ac53783951c8a0ee4127851a84271cf4442874f0cd637d481889fd145619ac3a88753065628541098b8b0e7a25742ca8a611a82396c5378dc705ea2af435382c685eb0e540db859b0b32246c48a891f0f8e2fbc5ab88bd1e2e38e40e7862b1d7612ac1774213802219ac1098a6f1cb622ca109c011150a084c1228387167e27f40db866b0ea60cac699873d12ba1d3c3e88a15145616544028a610fd2215c45c8d4116f6244c5d685811d76034c16d82cb0b320682122c70705ea09143bf42138426196429c8b908427168c109870705370f3c3c0850111e60e240d1819f0535084e3a78a150e7a2574008866b1a661f445428df51456084c1c3847b13fa16543f48857117206dc5308bad0b02244c76585e11a8218c428382ee910f1cf403d488580f62a12441c09b012e175243cc0cf00d921be47782d490d7269c3094867836e0ce45c2900f024900be130825f005d217669a82a290b710a44d744d58f162bfc26a84f3054520fe1a887fe824f049c02a8adc907b22240d0412d8852249433889af0a6a23fc096482781da22743b3481181361c0c619480b859625fa404c9430c2d1f0680e87c101bd201e1e78d5d17d91ffe07587fe900303ac1a187ffa002146a352c7090d4904d6075834d0aca013c78281348f931b5443540178a36145411180168a2703ac3ff443390e210cc55485128f8b1f1428d475588561d52096c12d00a11f1610b8b3c8f831f6411747bf8ae629e42de831d0d361bf43dec4371c251ea6503857b008e162c06f418f87aa063a3d1c34120850236337808c8f43288464d8a0c8007000c3808cbb00291e7e3368eb48f3b442c51b479987d20a2c26847958aca14d23c3ca2b1b0228fa153c1fb06820a9c65f47558da218623a5c4f30e611cee5518a9120962a62396caa1192a2a32357c6b10d5e0682395ca7721ca16940108a828e1729fc6218a508ddf0e4c7bc46db9aee299235bc30b03411aa616581a0807f00fc56d4037806e00fc55d4689807e23d233ac037007e27c2017c03f006e00ba135c03f04d5045601f8037022913b601f803709d912de01f8037096d0ec601f8037076114be01f80370a5d0ed601b803f0769116e01b845a881b00fc01b840c8ccf00fc01b8878888300dc01f84408c6f00fc01b88aa894300fc01b84a08c6300fc47c462d806e00fc396460f806e00fc7ab45ed807e43b21b8c03f06e1097601f825c8bb300dc01f90f68b9700dc7024561807e3982254c03f095101be01b806e8a8f00fc01b8e2a8a8b00fc01b874a835f00dc0d74543807e00dc75b453d807e00dc61c4521806e00fc70e44ff807e00dc6f544f5806e3d92262c037007e1312268c03f101112ae01f80371d4d128e01b803f185111de01b8b6480db00dc01f806c825300dc01f8128813b00fc01b809c80d700fc01b806a88eb00fc48c4471807e279a237c03f1cd9117601f80371c4105e601f803702f1115e01f803713c50f1e01b803f1d1d0e7601f80371dc50e3601b803f1da1003601b800c86db00dc3ce4359806e1e5219bc0370f310c2e01b8ac485df00dc01f8ab885ab00dc01f87c8859700fc01b87c4858b00dc01f87a2855700dc01f87be811300dc01f8088848300fc3d04237807e1f02031c03f00c508be01f87bc843300fc56441a1807e314a097c03f13bd048601f8037073902fe6629072814f00dc17740819bc2395c50b407f9da62a3c5358e59053a1812022ca1d151a2a547a58a9a807b0c9439d832080771a9427c84d08073291c6dc8a3c806f00dc03f89ad00720cec198833d130a26240ca8980807301fc4d68037075a3bfc563403780fe26b402289a5006e00e44ca803b130a02044c0833d0e86242c481890d11062cc45e1870b024202fc0658989043a254480889a1021a00f44c8870120050206053803b130a01144d28903166220f4385403d80fe26b401b803d0101029e01d898500fe26b402289a50cc6029c4c887430e7e0cac32589a10662135c4c440a78076261403f89ad0e8601144d2866300fe26b41988989043a404479e8f2d045d00ee03f89ad014e2d0c03f89ad007619444c8863d008a2694598870b014b115c64f8af6807701fc4d685cb00fe26b419d803a81472dfc5c0403b80fe26b43a28995008a269401d803712162e5c11f81db014626247798cb3014902fe01b80391df9028e05189b5017e26344818b57077e0b143b940bf806e24345e18039017e1e440d040bf808a26941e583cd002a1174380889e814f01fc19d89ac814726540108585133902063258eac80ff029c0518999008a269401b8039007a01fc4da80210f16) (ReplayFast.packedGroup 6 0x28d41728333143e1214327805701c62a3c52d829b00a60ccc50f864f00c212140b78707146a0b940248a6b053a2a94760832d070224dc5fe883b108a2b8c1b38e4b04b21a9c558406180a60c6a02bca8f153a396477a807e80a739e40308a9701c62a3c03d856314b6190414d8aa50b5e178c69185371fea015c0298a0712e202c450f86790212081c0664109869214dc01e82e104a6080c58c8f2107722e62066c061152e038c547807b0ac6296c320829b154a16bc04540b1836e19042d78339008e2fdc45b880f0fce21f47658501024a1e4c07b80f902d604bc036823e80f70a6c55285af0a6e038c5478061152e178c02b8a0712e215ec6018a1f0c86308c19c807b019a22ec45b881319862d5c5fb8ccb21722fac7da876f1fea188c54e82ef0cee3acc40c8c13146a3b045ab835704f61464058826903ba11c2066c057140e0a6c6018a1f0672018454b80e3151e190c2bd8aa50b5e14dc2f08505019a296c7fa804717ee1f9c43e812507123b92066c05700a2287c0308a9701c62a3c33b8f491826101c2428ece80f716bc46188cb16ae2fdc45e8fb508860332030c057140e038c547829b154a197c0de8a1f00a201843278a5b0ac6077c4af83450a2a28d453c81091492145c28d807b0446129431a8d4f0dbe2ec2116c4c5034106f602b80e300860a7a030c51505362a9402b857b20da08b423280611186232c5ab88bd039e18ac066c5e11d9612aa030c97101c62a3c02b8a070452014414d8aa50af6010c51a81bd090a41b453c822d0ac614a41a580cd16ae11940848a490ede18ac26f806100be117454e850784f6146a26fc62b0ede073c25585e111761f1c4e582ff072608bc22e886d0ac2354a255c4df10150c0e1628894819b22dc41a85e11d96272c17f83030a0a0e4c0668f490342101c27a86048697119439c8ae906961814301840709923d241a8850519c625da1a5c8c311962d5c5d388bd039e1784765880a845b197c00b40578a2e1e341a58b010a2a0a6c54b863d01c62a3c5528a7900ae19dc2aa8a5a81c714e428b829b00f614bc2bd822d140e29e40718a5b0cd62a9425584d3068a2adc0218a1f1a5e0ce402380f515bd12ae29c8507053601ec552822d14f214bc5038a3515e2292429c80e320da2a5c18e8bef125242e42558a9c8a7308b42978a070cd6038c2b68c13025b28d409688b28a5f0a6c3358b010fba010c680852e8a1f02cc12e412d85362a942878a6a81c7038c096851d116504b628a80e3825a17ec071834506920a6c297c247037322cc0b78a4881c70a6c09680e3140e2a944af8a6b037228d4459850f82de39ec383412d825a158c024861c825b19c460d8ff310b60124459856302590a6e14d80210a1e158c459450f9a6619dc14d44d583a6089a25bc3cf12ad0a6e4278a1f0536296c25b8a79004216f42878a97063a19244548aeb11e6135436f86f72231143e37e8d991106135214dca5b096e29e401085bd0f1618f433c866b0cbe287c5478a97063a178c7fa808b115a347410387f10dbe2bfc14d8707158228d41a28b1901ea14045038ec5116514060238b84896f1e2c25b87030e0a240410444b78f1605044a54489812e0f4c33e43fd87fa184222ac17301890f8606880d90d6d084e02385810426219a1c4c0cb043d0d4639c82e705d218140068872866b0cd40f38b6b1e29085e10b8f0e869f0d1c17ac10306490a8e1df8d10848b08dc41542138fc60b520efc45507c104de6e187370baa066409b41a58b523724091c51514c102861cb8dcf1b21024633086fd01420a8a034c213012228540918a7d00222a140348a2b034a10841d741a5812228540348a2b024629f40088a8500f61e2c10986f70f0206941e78706834b0cb44c183af106a388c3538841034901a60218a7f024629f40088a8500f61e2c1098091142a257417a867714a209143838bd3068a0d3c4fe806914de15644594069836e0ce41c385990b3601a442c88bb07ca0fac2c08ebb077a0b6c35440698886011c0db83390bc61fac4408cc300d22e1476c8793057a077c01b434f81220bd433b805500222b744594245808601ec3c583570536091217ad07500f5084e091809100f6285453e864f14a23d1c1c4412782e6293a03dc09104261c1c12382f514c2024403d89fd06a2049a03dcb8b024629f439e807b150a010c53f82130e0e024450a895d1d46231461182958b6616d42cc859b0d51084e39e807b150a048c53e82f514c2024450a82131456079c1ca8295150210843ab85e5192a0ebc028891b0c7a193c4638a511a82181c3a884070e410a5639e807b150a084c51583951716048c53e82f514c2024450a895d052a158c287867706963fcc3a889fd0e42101c28a8a6f1c8a0ee42cc834f14fe1bd44ab851a869f0e5419681e70c8623145fe852e852b024450a8a2b024629f45428a510c9e0ebc3538b2884272e2c39e807b150a0bd4530804314fe0a5454083450a1e084a14ac091142a048c3c18a7c84271454735851b14de09ec596870a81231cf403d88b3012231e44fe40919a8a140451580430a0228ac04882950a35024653f8501145604445af8053069e084c2448a6f110e2a14221812314fa19042f1895d0cf21e2c3868b8b1b8e02443e78d230e9a1bb425b45018222048c1788501053e29fa280c56714de))) (q (q (ReplayFast.packedGroup 6 0xadc4818b57034a09c454386bf112e1a7a15bc0691506111c53f826b0fde29f20d2c27100d22a0c2238a7f04d629f431f827903aa28fc543852900d22a0c02b8a2b034a0cac19e831501d627f20d2c06915061d044818b57034a3682138c789082e301c15b426b807601a45418271076e28fc02b8a2b03ea1014542816104d612267e68612880b1b1424443b784e21bdc4ab4271803e09d451f89571aca41c40b986c704e201d421583d102be1c747e983b684eb2a1c13a8a850d7a1014244c1f520b610ac750427580d22a0c0b08b6d02c201a4541835702c628ac13a874112062d5c28a8a6f11aa2faa13ac44714fe01a4541863d055a18fc7278a1511fa29f2110c173003500ee01d86f704e900ee00f803b03aa255c51f822109f21a7413a878109121b2c3af8fef080912263538a3f00d22a0c54281610f3509d628a85d28443007c01d81d704ea111c53f822103460ca2223c09f088e0ee40348a83150e12243a1890316ae2cc41d68e6b0a761dd421b86df194112260348a830656088c1928b5d075a39ac07a863d1b7d111e6a7822301ea0c84195806915060eb47358f00868b067c244409f813e168c0588a6f00d22a0c1a28a8502c21d0c4818b31088e129e07a853e888f0d144598447147e0f3c6a7851a88bb03a422ac657002d111e0348a83013e0d1454281610e86243c3d68905171a0d5c23d8a2b1ede22cc22383b90ef638ec00c89fd10021082223c345013e02c40568d4f0446054439b4345868a10c63c48b90868b0f3c1a242f588620bd204fcb75013e088c056c51b1165027e13f8a3f0dfa2dd404f8a8514fa05841c382e1120a2e3464a8f6f15021a9c056888b09ee0392218d02f08b218ea206c18d032214fa202c05714550ed686183b487a72ebc29684c7081e068419b82e91d110f4664b842b07e6185a1d7c343174603047d8437596ce0d2e22a837c856f28ac02b8a3e84e3398c27d407d856e0ae202dc27704e201f400a84a7095e016a15cc6910d2617c426084e5107a127a156c06915061944323864d14a229fc0748a7c846b1acc10c416180d22a0c0b0833b14290586711816100d22a0c19e818b832a27f20bfc5e30dd60ec20b0c06915060cc451540b588aa0dda02bc38105ca0d5c0348a8306620d2c54388d502ca33ec6d08bb300ae0f941f18fcf09da1f541c48905179a20cc18081791dbe06d40db8c1080af0e04172885910ae1f1c419830106ce3b7c15c818b016a058402b416587020b941988929124e24bc3e38bb910661eb462d83010e820d9c76f83e51f5e0f8c11a8165055a05fc414434b86ae0dd42d1834a871301a46188a8286eb01a454183310e8624140b1833315090d2651f890502c62a141a485a3066601a45418331147e0b941c08905179a0c0448787ad12062d5c4198a8711aa170c1f183e51dbe059423b80b51d990d2e0348a8306621d0c1a4ca3f120a240c0b18b57150a36845438345947e1e240348a83068a2e443c08a7f0dee2a042f5903b06ea28aa1a2c789068a30dc5154345831e0ee40348a830f1228fc19883811862240c48787ad07c60b5c11f86cf0d7e29f474b8a8086672bd4579818e863714ec53741df879e1c0c5d08737033e077a170c0690e862a0a158c52d14c10a7e29690eb01b507fe3a18903174e167435440e981d223fc214865b053e0ac42fd85350aca0d52074c8ff08521b4c32d8615053e07fc6838bfb0a6210a44a1871b01d21fda158c65b17a21e9a14fc4290a3607d430a429b81122142137c64519ad09ae35386c71b2203b47a642538bc62fd415e886e847f10c4579420387a60f4400a87030d7e2bcc27c86a106de1d8a0efceb11f660ca20a0c1411a920054480844683bb2dd437e8b910c7213f40c741bd8656135c204418387c6060c1f541b985620faa0d6c4050dea265a012c0250052090a024c1b9152a06b4024874312062d5c5c08a7f163636820dcc83f14ca16540dc41ada0fa06b454b83430b2a1ffc53241ad8686021c36c882c809301240d69082809306b45328bd7035a012454a833b0e2a28620d6c513107e286419d8a948197032c08ac1bd1529032e11482f11e7e032c5e68f12819708a479f81ad09961a9c54481e7065a0bc44b28d051e2a032c4828903152e2f245ab8b3103ba29940dd81e70b2e09ac295811483bb25947ae876715320dfc17f8f2f05ce0ba4302862b0a2e29fc1d68e6b1ace14fc4c381cf12ee00dc12e40cb89960cb478a890f0f5a240c5988905179a2f240f38965072a1ad417f8f2f060e0b9c1748605019605ac3078407081a08bc53285350fb20cdc06e840b07de29542ab8a731b36244c29d82d9071906f60088a97223e1624532851700d106b654481e7065a08a417881ad1e66246c0ee8bcd120a1d7483381bc83bb079c1968f2f13a60ebc0deca950373004454b41ad95120dfc1ca8a9700222a544e98ad320c90606044882a82df18fc7a082890e4d05161748142825f2cb46bd412d835a0f0c3d941098b7e3c4416540e3866e2232066cb3b030102e620a864f136d02c62a9890080ff02e457b4057828a1fd417740538022001602b80b1140e09bc14d8aa500a601fc0218a35000a06e2058c05300fe010c096407f80a61f7203dc5bf039e0bba030c21507f1015e02b80531165015e52d805301c62a3c0b7870700c2) (ReplayFast.packedGroup 6 0x2a0413d86bf0d3e2b8402d83791fb2133c0468d8a80fb0584515838912062d5c02b8a3f00761dac10d83b9053e371c3b786df04d629f4389807d0a4e0b1c659426b80761dac14f8dc714de086c1e0806915060584515838912062d5c3158905179a2d84198895d04d63c045d38f2305960b541e987e301a2035c07d42b38a1614242d0429f84360ee414f89fd020e353c57b429f8a6e00ec10d83c102c228ac1c4890316ae18ac48688bd178624145e6895d036e2f3c17782d50fc60404135c07d14c10406628846f02020e4475c421b80760584515838912062d5c315890f0f5a015c51f8beb0ee22ecc53786df04d627f403e80691506257410d8a6084d7041c57b8d4f204e328210dc331036e366c1f4839105660f1a0b0c069150605844fe833d168605844fe81b700d22a0c19e803b12ba2d5c315821b078209ac5428743121a243c45e87ad179e0a5605082cb052a166c76581a084d700ec5ab821b0772058402b8a3f17460a7c3b786df057202bc1dc8057147e2e8c1788787074a05841948d6f05920b845d1860d04d609f215cc21b0772015c51f8ba305e21e1c0b082e105723ec2170c07d01810a7e5ab821b0772015c51f8ba305e21e1c1d2803b02c21dac14f82e100fa0eba170cdc70573075457b429f86260c8c060819b1585086e01d862b02c227f402b87730ee20a7c10d8a84853f06dc0348a83067a00ec4ae874317b2243c1cb87ad07d20acc14a421b836e01a4541833d05e21d643a1890f0f5a0fa41f284ed0516211c647416180fa22cc1a180571f4628fa091c3a512dd015e01d876b00d22a0c02b8a2b02c22a14091832b06760cf450a89fd05720a7c10d890316ae368416f8dc684373eec0348a830e7e18f45a48069150629f43f782311a7e29fc10d8a50853f01a45418057145609d403981fb03de29f414f87ef046229fc528889d04350ae60348a8300ae28ac394831114fa07bc14f873f0fde18f40478a7e853f1dac4818b571b422bdc6e34275801e308424142718686003c6108b9a8457088c57b412380d22a0c01d83bf175601a4541822b07060efc3b5895d1b8e16d42d985dd0e86240c4878b570f5a33ec1f482b305de11bc091422b877e2d145ec8da082c300ec1df806915060584101c38717b22eaa0f6c07d116500ee03e8a610b2a00ec54241b9845e183c3ec829e830706c420683e480fb01f428d403b950e00ec13a4141898e106201dc03b150a2a1c0a0818281c7038c24f41418d02015c51f83cf0f122bd40a081df0f01060e01d8a8500ae28fc5438a81010b1bdc3c482030f0100ee0428e2300762a0204fc2e9066d02161388395150e027c53f81b914fa388c0348a83120a2e3455e86a7010a191467f8a50810b01a45418905171a16644ae859b157a1ac411b882b06e21f64357884d1c460e54543809f14fe243c3d6890d117a2f0c4858aeb179a14a4198805703060bfc18382e901ba06dc6cd897b20920f240428191031a14040d7418392ba01a45418905171a166c55e83711006166435882190d5e1a9c48787ad12162bac4818395037229f42f58e230662076c41082e705d207b418590490f3e294421e86251fe21b8c115818305dd06e60348a830c7e32545c781b8856f0adc2d982ee856f24144818b8d16ae04843b742ad950217ac54385b315021b843b88e830d2e259c84b82bb07ea127c431847484d7016c570403b8076146a0f5c6b1071e36420dcc069150605843a041a595ee09e4585418b9e563fec13b890080fb00ec54081bf00d22a0c4ae83ad03162a140b08743120a240c5c68b310b36166403e853f0a7606943ae8abd072e0684117880303d606e453e41eb979225742f2886101760c2c1f789b70c0e0ab40f541b980d22a0c0c58a8502c21d0c4828b8d034a2af4515875d06fe3e0c0fa853301da20220d2c95d00d22a0c0df803b15020eb428a818b150a058403e874312062cc400f86a7084233fc385865710d501f63a18905171a16b42d881a50e86243c3d689050f76166c2cc85dd0142068440b82cb03721d6c03e83e909da2c3415c407d857e01f20dcc1b917b106962cd83871ede2f642cc86b1077608641c6418b80d22a0c1d6803b150206945438e6b04d6240c0c5426b96ae2cc485c87730a7e29fc1dc80f51a9d06960348a83034a0eb481d8a2b1eba0d220d2c069150640ec6188a2a83171d0c618818b145500ee0d2803b04d628ac02b83cf147d09ae135903b0349062e0348a8306760cf40c58a1484eb40ec515426b80d22a0c54281610e86243c3d6890316622a140b08069150600ec1dc844714fe0eb413a8a7d0c7e178c13585cd147e0b9451583871c760f945ec89fd035214fc3858565068603d44cd4275921e1eb44828a8502c2069401d83b904ea28fc23d8a2b03ea157471d89fc84eb09e43b090aa84d706941e7803a834b00ec1dc844714fe01a4541895d150e069413c826b150a09c4482890b12062e345758b570ee209ec5d986df0b6a256c34f815d0d4e1af43ae8a7d0c7e0ec4147872684e30584170426b8076069413c83cd164a2b520d2c44714fe01a45418a3f04ea29f4483803b07722a1c0348a8317d60eb201dc03b19d601a4541826b14fa111c53f863f034a2a140b0874112062d5c4828b8d12ba2a1c6898b23075a39ac5f5827b0a8e28fa0d2c2711cd6)) (q (ReplayFast.packedGroup 6 0x884124824b02e63ac448081df0e961752110c6dd1b060aa20b9c3cf0652087403c802100463fec2c48a8f062a2a5a0a7c00501e70084064cdc51541007600283cf06460cac194820700f20084011801d044e41940eb8d6f04420df41bf819f1ff61b7c0648a9b151a2a5450e872d0c86234c48d40c9a0ca3e9479f890b15d6189c038c589152d00761e780211a9e19f4064807104fa0ddc0b9801c80e30f3c6a7802100e2007600e834504fd01e60a783cf065201e46b78f2b059209f403a8071079e0ca41b8824b03f101e61e7814f065201e40eb82c906e619f203cc3cf06fa05cc0a7832901e6250c1a582d1071a24047e68078871b053c7b58af685a30f3c194838d06e20b441c7c8831ff50e361e7837d065200840e98221033e12221b8c2270dfa384c32b8ffb09fa3ac478d434b879e0ca410a851b0042388a0a7c3cf0042053c1a58376829f053c1e78021061e0b347fd854f11050c3e33e827d00e203120a7c3cf004209dc139814e84ef413c110414f81e6053c7fd8277021a30b213bc0f300420f3c1708c63065609dc3a18903166224fc07a8021155e008a13bc005004237120a7c00500420f3c1708c63065603d42d189011b8a00843a18903166214fc49f40f3800a0f3c01080231542053c1b88ffb04ee088413981d712020ca46318a7901e603d41a18347155e31146ee4277879e0c3c19482771ad619f213bc3cf061e0ca40a7802104ee0b241bb838982e600740644277879e0c3c1b88ffb029e005427e84f307120ddc0b98e13128609da1c4c3711ff6053c00a84f309fa0f3c1878d831c2609da187c3cf00420c3c1b88ffb0042220c085851911650dc60a783cf06e20e241c68f990cf90e3601080c500e205cc6558f2a87130f3c806832886e3053c1e7802106e208861bb822106f90dc60a782cd18590826174821a829f0f3c0108099012e053c0d183751ff6082414c87191c59053e1e78329029e3fec758819f1f65053e00283cf06460cac194820715422a7436f8371029e08546a78a1f152e191c467909686e31bf400f83cf06460ca404b8227068e147c0264315800a1b7c550832306520cac271405b8d3e016c34e427786460ca4113824b04921cc212dc005154237ec64b8bed1e56062c0b882770626089c1a18806841b31143f741d18af615a2026c005154208a4503833d14f225c401080230af616f43a18903121a243c2c585870b0a2cc45e188bd0f5a16ec29f8c670d36178407b843701162a5c621844900d2142c314889111262254165830b0fae1edc2f7820d04b6074402682e701bd022e37e863880a71d0c13440438c82022a008c5210af1001602983150e0e010c1238853002200121aec0210045010e0088042856f1624126c5170045010e0218005849a0adc002402f8d2200bc347434984be1762029c02100a50c6e01082b68533075414c4315903a014a187c67d018a01c40b98f9685c3075c1a58d6e80a70adc02942b98fe6068215bc589004504be0978fd4826704cc1bd407b9e2201ea158c1b107860f92156c40709b10a7e3838a4684d32e2c551421b893a125c35b41ed8bca242c3e5890f0f5a24144218bc9120606dc2c083e5070a07b4410835d05da0cdc24e85790b56169c49986a883db161c11741e18e86240c5ab81e70f4207844818b571042178c54c907d170107864818b570bee0874331856f0b521dbc36f863482c30cc47ba408d9d9606840b58393060101f62848933034101a610c8f0c80af0e5419887431b22166c2cc890317721ac45ab84ff043218ac1e082b68047008c0f6403b8d7a1a7c67f869d199e4112011c06915060584515833100ae00ec1c4890512062f245e68b570c5601f453f8b231efe0bbc40c808d0bc6086c3408023053e0b9c0f081d11e6209a214fc03b00d22a0c0b08a2b0712240c011895d120a2d5c315807d14fe3dfc04685e306622dcc0e08a6f0c7e2c8c1778b6117922084174835907de181428a82f9056107067e084708047086c3408069150601f453f808d00760584515838912062d5c5988905179a2f243ac895d055a1dcc3b7862300460a7c18d40238c7e178c19882e7004607840e08f3102d63d6c2648560855b02340b08a2b07122414791803b0ed6371c0348a8300fa29fc046816114560e244818b570c563dfc59182d516820bbc48787ad12162bac4828bcd17920cc44ae826b053e1bbc3b88457041d0a7e103816114560e244818b5700d200ec03e8a7f1efe2c8c31583b910de0ca419082291f7d09ae31f85e306623cc40b781e905d21db47ad835907de2fe210dc069150601f453f808d0c7e00ec0b08a2b0712240c5ab862b1efe2c8c177881912162bac48287bb1792015c3b58a811ad21b243d58f3b055902360348a8300760584515838912062d5c315807d14fe3dfc59182d516820bbc43182cb0f6224345e1890b15d624143dd833100ae28fc3b58a7d011a371c10d8771077209ac54085eb053e27f40db82b903921eac3228a51009a248c46881248393083c0e4800b18e10ae6114864706aa27bc3d5429f80d22a0c0838ec90652285410386470f5509ae362851f15ee06944ab8b2b1a2a1c7457c421b807629f4046876b1b8e01f453f8057147e1b7c370830f1501023603e8a7f02c228ac1c4890316ae015c51f803b0ee61dbc6b483b90dbe) (ReplayFast.packedGroup 6 0x4146e6832b184d01e61958dcd04ee1c7c06d81332202013c33d82df18be28a409b80a7018e240c5ab8b31217228c435f81f9144e09f403c849301321be420e8da30f5e040a13ec5111fc507e629485850a76008c21b8523091d029e4a4827f146235a40328e35125202ec5f780a70a7504de16f8a2918be013c33d8a230f3a0efc494892d17de22f4606853f086e03d424886010a0a357a099c67b009e0b7c09b833281b7159451380db146e008601085850045036e2af8a290aca289c62f8949022211946e6827d146235a40328e3505f624a449680bb11362fbc5dc88bd0a76031c3f785970892029c51182eb06b20c2c3f087d501f6036c235852d0b26114a053c6cf089219ec79e8357014e06fc30887970c26107c7ec81f9053204ca13ec55f145215945138c5f1b9a19ec79e832b04fa09fc06385851206008c598853f01ea1afc8738015079a0c8a13fc6bf0f2e3f8a13ec76b0abe317c33d879d12522ee406387b9181e07c4049427784da1654513842d049909be137842d004509ce6738a2484df28c4136833d13e61c7c6e680212202336c16f8a29217216544948a2719862ee413780c711fe2892136ca35066204aa12dc1b7067a17842a483ea800b001475e424b800a1cea124c0050e55089e00285708073001401c4221800a3bc2108c00515f508360028de28417001449d41d7800a40da0d3c0051ff902a600280a88347001469d4197800a15aa0c5c00506a905de0028a1c82e700144b64151800a2a6a0a1c0050f1d04ae0028aa0824f001452c411d800a29da083c00514d103960028a328193001450240b5800a2a32056c005216901ae31581cf059501160e7825c8033008487488b3000a02d400c90e9008a00840118071015a03940648f3f018e24145e48be10042008c340893f063601aa072d0e9016a039418d804c81cb001401090e9019202b40108023008a43a400c80b500e2031c4818b31127e0c6c06a8aaf009e159407a8347032d031e3a187ef066228b2056c04521d2006405a80ad032a031a06acff50189031e010802321d2011405a8019015a162402640ad800a00840648021004601c43408f3f0e7e24145e48be1127e1624035408588920214317406b8e7e240c59885b7121e1eb44858aeb172e24145e48a8f143e162c2c3869b155e178c19d84490b9a02ec04e806b031a3d042b0409b800a2a845248a8f1c3e287a04bc2b90285006600c86f70d3e43a4010809703ae02b204bc01901ca43a41ed888b080213dc04d845e803300843618097018e006439185251e1e1b3458240c7812e24f40ae86a721d201140108023016a031c06a858914922a3c53c85bd152e013431f85e30fde2bbc50f87270b9a240c2c382ed166203ce4bb806c81ab001406440c7800a0084011804521d21a9c04b80b5127a031c06440cd81f611241b687e4818f16240ae8a49151e29e42de8a970fde2bbc31f85e312061c9c2e68b3103b60b941768aaf12ee0c742638a3501ea01b41a180e7143e35c40bb8318816b43a404dc0210715025e49e86f7012e02d404d90e9008a008401180cd0b1243a4353809b0dee3fec25b820b018e339439287230d8224f40228a8f152e2bbc2f18ff5080e096c246804f009903362c48a8f14f22a5c106869a818f0f3c39a84fd06520c8c00a822706560d1c6c48953009902d604d86c10d4e43a402286f716a202d406389d71e361e140cf81a317da22bc191837f192e0cac6ee8d91120a2a3c6248a35090a047a063c6f7016a18cc27e8ffa818b29e452d869b106224341188a8e816b1bdc3918ce48137001487480f2812f3fec0c581271201021615e86f080f319ec6d340458dee1af402287af0a360114042811c808b1bdc35e869d008a008403c866d0c2615fc0af40798dee1af434e8045199e395431e86f70d7a1a7404d8079199e025c02290450f1202d439f8903166200840118589063902d601080230b1216f204dc6f701361e141e786f701361e1420886bd0d3a01140d386130c2e19b428a90d081371bdc2e885cf01a9025e37b86bd0d3a008404b84cd09de333c25a866d07f9025e0a780450d7a1bdc3c4904480f3384c32b80cc808b1af4568401d879e008400e8097008a0ca47b582c906ee0e241be4045803a026c1e7802106ea09cc57b801d0042026c1e78375059a0e3a00ec005079e03141bc837f003a008405a827702e609641708079018e2a845468de3143a09243ae86df12363fec46389010e6e05440228c991b65031e01083cf003a02d41708c63018a0de41bf832b02e603d403c8023020e0d0c0638ffb0e0600540868527075a092c5478a1f04223f5a083c00500420f3c00e80b505c2318c195827702e6075407a807906aa041408390ad0a4e0eb47ac8fa50e06240c7fd8b310b4614fa062c021079e007405a82e118c60cac13b817303aa09b407a80790336031485680730dba05c47ac90a10e063fec2d18901018e13cc293812b0a6a2044203863d04423e9465383ac844300145508a9b151a42046da417382e608845f64173879e093c1a380c71ff61b7c195802105c209dc12c81d500f20dfc0b9810d04920134125c47f1b2109260028aa1153623745464221879e093c1a380c71ff60084170827703aa066c0b9c703215902d633e830f0169007600e83cf00f20c8c1a08329042a))))) (q (q (q (ReplayFast.packedGroup 6 0x20b40b980e5030a063e072832d114205da0c2c6ef04320bbc65682b0802305ec134818502f609a41df85f7041a0544353883300221a2c2bb876706fe0daa008c17b04d20efc2d4817302a21aac35681a70eea24a43dd884310660d5c2fb820d0bca1a9c34b826104c6162c00885790ece08641f6813f06ca0d7c177818f033e136c007812706a61f220d3c8430b521b9c37486850b160864177813f0af1067e35586ad043217941b383690d160984131813f0a420bbc20584390ff5063e134829f077e179407282e5031e20cc1b386870eed063e134829f030b249c64d417b8bee3d7c10640f188fe03c481d8a7881e311fc35380f1159a2a3a078c47f06ba03c40bd81851ebe2a74447835d0aba03ac0ed80d520be159410f41858d4e06120bdc6a702f503c623f86a701e205ee31f818481e311fc39f890517922f8435380f1159a281a078c73f121a22f44818b3112162bac48286a706ba2abc34d80f701e21aac356817b030b2b3454b417b8b4a162c0d0887f0896112447b81af0dca0c2c0e58fe881e32b3454e40c5803211fc137820d06ba14dc2c283ad14d5030e2d280f081171a9c03c808b0186063c1ea80c481e31794118864b120a240c2e68843166217a4176858b1c72086c008407f831e1c4403f40c583ba1e2411f87ed05c5030e218808b803201e40618b911a2e0ee40c7871117ce2f9427e84f31c261c44353835d0e66022c171817b054224d417040c380320074353807906ba03c40c7877900fe0614061820d08fe2a3c4508257153a29244b88e5914f2296c35686ab020612040628ab508760bb4175830b0333162c0d040c386860f5c3bc83d5031e0d741d088011fda0dc417a831f034e030c22c8e12830b1de403f818f07721a9c0bd8e1309e20e8432b8717102105ee23f8a0712e200745248a9d041a2a3c1ae804d0f86040c50f8c7b03da17a448140f181e202c60588f1d1a52406400a40f180f2405400c801d0d4e0d740c28207044a1bf43c280f11cfa083423f8103151e2a745248a1f12e2396435686ab09021d04482890316c205ec2e6858b0bd204442ae82ed037229aa0bdc741121a2f0c53c89710b1605ec11785851b521f643d48a5a82f7168c21b873506460cac30540f18b4640540ed828301e218cc61f84370e6a0054191819f03320cac1868309080604f422f817b08fe1e5c4f540f18cae198423f80f0850740541a18c3504ae30fc31e8657041a11fc2408a8f153a287c52d80c520be11a45be40f181e2281a0c2cc991f5904f653c8db9025501e6072809916da0e3403c8019177e218203cc35d085a01e40728099027a243c3d68903166206141ae87891eba2e443b28a2304de07741dc837f05da28a450583e30a9a433455782d904b9061603c835d09b610b43c4818f172104f63a180e480f300641ae842d030a0394517838d145a18fc03c874112062cc4482884317921e2451888e711ee0a0c36f86e30dca0bbc16a813d136e180c0e2828519ca288a142c94906ba0bb419b826f07de1a6c514413d86ba252435586ad0d0a08647ae8a23027a17f4199428381ca28bc1c68a2d0c7e01e43a0890514620d7447b818512162bac3dd8bc911ce25248258bf903960a0c35586ad050a3d74511428592162bac0728a2f071a28b431f894906ba0bb41378a290b1618bc35b4283839626dc30181550d220fbc15a828505de20641ac82ed04c906160728a2f071a28b431f80790e8224143dd8f5d030901e603c80e484df1e241998c7d120106ae7ae801c830b0e345168a2306ba04fc51880e5145e18fc4a48741120a240c487883310861eb40c28a23070a0e0c421838d145a09bc1ae8a3111ce28bc4a488f70bd20bb41ad821b0d2e15e436f897c830b0ef409f836b06d20f8c1f2828304c60bb40d58185043615e2137ca3101ca28bc31f8a3504de1df46868c94876317ac7de9046871f17ac3718b4c871b0ecc18d8a3487170e5c10c43898cc21e9a1bac2230f4d0dce325847c859f2f8c1678790835b195c0d6405b8f5e016a0eec78903b9006e2b9801a86e315cc293436d8ae612e21aac57309690d4e2b984ba821f15cc2e94023821e008a0a6c14d0045054e0a980228697172401143458962008a193c5c500450c762598022863312b401140938126008a18ac51d0045009601284a881ab035409540c5818a04aa0d6c6bd03590c3e00f886a847f1e2411f42e18ae622ca078c0f102550b466fd812a859b18fc3934027804e0f82153c66d054d06261f78874823319440c44037823200da015c02b0c1d00a601485ec859300ac2e542b9a1520472154c73f02550a66851826884eb0d0c13a427f8a2a1f1213ec66906a509de1a0870c84af1bfc12b423b869a08ea139c46510910956507826883f31c7c08a4137a20209a2099cfb902a1040e624812a81df36ec13440db87f63022053c5830045026619880799b9a0cac19e89f3020628a462f80a70132036c512804f00f219a4613825501dd036e0818a29014e036a081c33d13e60b7c6e640db9b9a14dc62f80991b1e28bc06d8903046228b4380871281b737341958b310a7e03d461340a78a6e317c6e6821d0e3e029c6c78a24814f373410e80a681330cc419e89f3020a0cac815832701321c7c19883cd0f3a24a45dc82730662029e19e807913e50266198833d13e6) (q (ReplayFast.packedGroup 6 0xce40228269000e02d40a88173099604b414f83bf02f621540928b57008e175c09380e9022905ee19c81b71b9e38ec1f2838500c504960db885910aa1fac5ab8125034e05ac3ea80de825b001c05a801b0996034c0f880c9024605dc19c804502a205cc353898b0256050c358875b0b360684096811501d239f44e3865702f504b613481b70f6604b41e082cb05f6083628a811c81a707c40918177008a09a400d80c9036e1ce40a881730d4e039412382e705d2132c1068115046639ac069423386fe0e543b3812a841b001c05a845d03e1034e19c86e11ad21ecc0968929124e24bc1e087eb0f8e1eec3d68dcf07d60834069822f03420cdc40b82cb04ca126434b420d824a08cc18341f1803603240918177067206dc003810703e2039406b82370996083211bc291052630046e7420d8b2a05cc11f41f1800e02d408381f103ea161404941f1800e02d400d8123008a05443538e7d022a041c0648177067209a40db86a70b2a04ac0f88cad0f6507c613483b9077e099c14f4123824607c42ca810683e3001c05a86a703e22dda091c007016a1a9c0958123041a19bc11b81f183e2146a091c0070256006c06481b7016a05cc353810702460394172832f01ae0a7c5bb81db0ece0dfc7ec8307097a2f3442b85971b9e018a091c01b020e001c095804504d203240db80b502e61a9c1d081fb000a048c14f83bf19f625bc497837f001e1eb41f384bd051a08fe2cb8062846f3f9430c422b829e0d72022c35d000e02d4022814f8b0a041a022c14f1eba083200dc007016a1a9c022810704560d7400d81058b1204aa00dc20d06ba0f3c28d8feb03a607543b3832906fa0ea4082801a8457011408382370a2a08aa11bc045020e001c05a86a719fd08ae08e8045020e09a40d18007016a054409381fd08aa0452106c29f05ca0eac07241fd914e42e20bdc1fd0865011610f8044817f09647ec8376805b0d0c0164045808a008413440458222165402280e5000e04ac12486a7017e24a46d0882d053d02fe0958249023a1a9c5f7853f105a03d4265812b049214a405a829f077e36841a18271125e165c3d6812b016a05cc03187150f2e0a34149819700aa2fc41f34045800e04ac124811d016a1a9c17882e5053e02fc44888e503be09a426586bb008a05ec494892f11362fbc3d6853b09ba142c233852d0bbe0bcc6e7417b823a18ac5f5876f039e0ee436f800509561c4c32b8e7d08ca0c3c163404585d20b9414f81df04d20114124811d0b0a11ac3b38fd902f62fbc494876f000a195c0498797061d05ee17482e702e614ec29f80fb0fc20d6471c8449024e0454213857c808b047445d88b717de2d5c5d3882f008902fe172829f049204742cb82e90256001c0a880bf07220a340bd826903bf1e2419981df19c905ee035885502f60f0c0d883e682f71f7c07d84c51a563762035cb57174e01aa05fc1730996018e03188ea808b047412480450a7d001e11580bf000e05440bd82690bee083435686ab0bca05cc3538283047e0b9c17482851252249c497889b17de1eec3d682a105ee0bcc06c80d7004e0ac41f18241046e068426287e5103e03ec5868dd90d2e047424e83148543165c015852c850b05cc2378284847f1a9c2fb820d017e08fc14f42858ee21ba43158bb305dd0a0e14f826902a208fc0b982e705d20f0c1e083c70dce16cc3b789270f76165c11b81a1103e0c2c132849915f903061d28d81174603041898317068231b2133c3af166508fe41680e4845b0bbc43185e515fa31c400583f512ce2eec321886e8457001c2c2800702a205ec13486ad0d5617940b98315023a092441189291f6a165c116876e834f18ac2628770817f05ec13481a7017d08962d48314834f16a404140bf8d4e054435586ad0bee08340bd8007017e17940d3410ba02a4044331821d2136043416985f92042042a10fc585062908261a58327002907b61158be2834f386c13440bf82a202fc17582ed0b0a09a41df8115030b0c540b9811d181a165c22486b6817f0b9407282690bca161405f8929124e24b44978bef117a1eb4041818506860c54049811d044617fc29f418584d20efc17280e505d60d5c17681730192165c0db82370056178441587670a0a0dfc64883e706560ce416b876902ee07b431e901121360b4c39840bf9b42020e18a8248800f041c003824c8023054408a8005017e42e2003c5f7041a041c0a8817b0d5a1aac3538011030a020c0034145874a24d2041c2690b520f043ba8927108624a414f815102e6162c416824101ca1fe42c585e501063c9c10488228107020c2bc81451045001e0c285f7041a041c008829f02f609a42d481510d5a1aac2f281730d4e069c24d876f1252249c3e387bb0d2e162c3b3882d048208dc1bf80e50fb6207c132800705ce070c17f82670609069e0c2810700220a7c0bd82690b5217dc10681510d5a1aac35381a7022a35a449787ad02e6162c3b3882d046e08641bf80e510560bbc1e181b105620f9c19682dc834f17dc1068011053e05ec13481510d5a1aac35381a683db05dc4bd832b1aa1069e2d481730b161d9c416821906fe0bbc0be83c303621c043ba818f10bd06160a8817b04d21ba400286e70dbe17dc106810700220a7c35686ab02e606141e1819f898a06620c2c2690b521a9c3b9892f0f5a) (ReplayFast.packedGroup 6 0x240c0088b3104f21afc6218b868087146c28a800f0086049c072811d015e0cac1968177049e2e0c07b40af808602d428a811d001e0394093851b1cd6093460580af12522fbc6bd8c43086e045400b871d194102be28a811d049a146c67b8fd504f61b7c1dc8007000a005c6a788a10c7a1c8c07a817704663e3c0f3811f1149010e28a851b1cd6093400780990e86240c5ab827b17020ee41d68b311f1e03d46bd843719ee1b7c1948ca1040e085405781f7160e0b0c02180ca8037006c364819882d70aec125410f92ea0fa437781a109da0b2c157824a815728dc1348137102a292c5488c31070224140f080aa81ef04541dc8d60818708ac0a98b24815f28c45128a29145e16e44ed405184d2039408e829f04420b94151401182d62a7a007d03b00a2003c00880f71f0a043c07583a506fe02bc1a187431206243c5ab8b310f5a030c126820d17020f9452e8a7b035221fc5578a9901ea22bc70a40c3815e0044028800f075603dc0878f850e86240c5988b570aba076c1a184bd074a0934061820d877208041068a7b1b4228f2106ce25155d030e4828903121e2f245ab87ad170225d45488a4b14ba29ec54f80c30c96179471b40f7a0760934028800f052e145423283ab097a0e941bf8011015e1d0c4828903121a243c149884316ae2cc445e87ad050a083434080f7149629ec1dd90cd040206dc633880b0bc108365ab8515041a2a445258a9f0bca1f241008821092a0d8c2bc420d99ee083436f876d0cc21b5412d42a5877e440c56742a1a1a62b3a14bc51500a2003c25e83a506fe0044057851b037e09343a182970d02240c5988b57120a210c1498285054203de67b83bf01ee13ac6bd8a3c852f240c5988b57037e0a4c14282970543292c52e8a7b0776169434d8aaf1c7210fc01b4297877233dc10683bf0eda353c2538a3c8527240c4878b570f5a3234142c9fb13ea307450440f787860f041df82ef147a218c7c780f7094101465698050844f2d3c3044145985e1a92028d03b126a00447c28145104e09341d58011015e1d943b384631aaa1a9c39286d7062e0c4c0ed83411fba0144203863520ca3cfc7d28069194a240c1008ba911bd0146028848d075a39ac21b86350a7631147d2420d959e44145c042018b4a16a453d41f794a629c443f8a88828b1d9c1d58935044d01a65488aef15310046057801106fe0e94034410f81d607da034d03b053e09a41df8515023a09245f58929125e2fbc3d68c91019215741a1851b0a7e074c2ff401195a601a42ae80eb028a0d0c49a83ab0a2a0a94007811d03ee049c05a829f207609a4008824d050a03d4808820c80d30324057903b04d20a5c14983ab016a119481d8269019206dc0a881730ece1b5c44e86d502ba03b418b8313068205dc1008c6d003e145408e824900d20a7c60584630e4a043a034cda1125224ac4968bef0f9622f476585e118ce01a2087cb6706f636040a683b906da043c572812e852740ec13480c9015e0a4c14bc37f074a0a7c648885516ae326c126429387561d9c113c89d01da089c1ff842e82e30cf44fb40af865602bc0b8803d08110a161df846c82e30cac01e817101d607dc0578f8507560514040903b05060cec5098a0d0b5e405a141c33b144109c612683ad1cd60c9419080f5077214fc236883115222974486823083ef10943ca4171815e0cac007893506260c44076807703ee1022057c3ab065602bc07a81710aba24d41528193041b3f741924193865600f20b8c32b01920ce401e8176815f40ec057403d8a2a146c0ca8215007902be10682690656093429b83d908da0ee41df829f074a05141bc8d8106260c44057817118da40440c9800482d70bc409b8a910bca09a43a0890510c20ba45e486c912062cc43dd8bcd171a1a0428d81bf075a25d414182711442274c0f386a70d5618143b3837f1cd60c1c4bb816b0d6d09c6178881505d22a442f28269075a0934294897504e2076c30186050d5615bc7358a9912ee21fc1a842718a36085454886c9049a09a41d681d904b209c41b7832901ea2aba141cabf157a2a92138c5e5049a146c0df89750ece1a9c34a821b02ba2272133c2f104d22bb41838c5d102a076c0308a2084cb088c01e42418b52393202cc05906f108fe34a86910dce127a11bc3190d4505d60ba8942845705340d3895b004507c60ce80a6834f0c7434e419b8e12066a0d1c69d063201da0cdc3450d3905ee36f869c803b007452441239fb20de2082c19b065102fe32b88a11c260a5c06d87308163195c38088a11c2632ec07e90bd08b2352a043c343010d006e0e786748007195c0014007803609a41ae8007016a0ecc082407f803608ac134406380fe02c200dc007017e041c091801b01ca02d435385851cfa01060fa80928037001c0a8801b017e01040bb817b044a05dc031810682f7041c1248063899605ec41a859702e616544e5806282f72d5c41086830edd04b657b8c9f0aa2353a020c6a7000e02d405f81230742039432e81070e261c042a58611043a2aac1fd8041069e0ca406483b91a7a386414f4125849238d2091c151003604542f58823125200d40418d6881a7108c30840bf800e054405f8115016a1a9c0d18cff024e14540fe811c817f001c22e80b4808b12f405f8e828037034c17881f10a52006c064812302ee))) (q (ReplayFast.packedGroup 6 0x289c26286e70dbe17944aa861b0d9201f429d84370c7228444b5839d20be017c233818880a70e94029408f8b52023a0a0cc9d0e7e27fc16f8f3e827705bc237408f862a023a06ecc8901b9023e2da85b30b5e29d45388e9d011e41a4370863f0fde2d54482890b12062f243dd8aeb16ae425c2eb8f7f19f6032e23a8089045a2064431880d1e7619fc0e4408f8b5e25640008a5f14e216d42d9808f0132317c3a1890512062f343dd8b570b2e032c67d877122060ee41e082d5059601140d081610d5a0144207812e819702643a1890f0f5a240c5ab8905179216bc4ac85b50b661b7c374876d05de04ec32688a11909023e00085af14be29c40479103028233ec4948bb904621d0c065850302af0cac09f41418b5e1b7c0a088a11e8905062da84c5104a16cc37482ef077e16bc4ac8743120a240c4878bc916ae1eb409d864b0c9a140c642809f036e27ec1a6813f843a0e22047c5af14e204fc3a1808f12062d5c3b883b91746053440d413f96f23d12047c5b30b6a1ba4177876d0b5e25640008a5f0e862414481890f17922d5c3d6813b0c7a19340478c84827711bc35682890c0504de362869f0d3a24448688ea080d716bc356806b034104be5e48b6110c2431430340f7881a0a6c15f816a81570b541778843179a2f24791863f02c209ac12980ab00a100c619d803081bb1b240d040d38e86031c0fc40cb857229c2060c65b0149027e1f48d0f07c90046365801100ea416a04bc1cb041d02465a28cfa811b05e467d406980020ee400740539b0240540608c6d155900be5e48b6110c2431458840118d96068a007c7910181000600083b30002248c0178269001e039400080530d8a3904008829f05ca0e041df824d1936249c419836704b21a8c34f8b0b0e3a034c308842b06a9004628a802f04d2014c12685a90002004408a86c5024e003c08e844310fe04bc5f783b9125233dc3b3827b0119014e01782690022049c01781150a2a054408e824903f900be0178acd0d9e000201ad04f065100be00086cf19fe00d401780010022003c126805314ba292c5598815153219bc6738905179a316c0ed87b911ee2a7a029c00f01322d0c5ab8b311936290c0ab8a38806b00043678cff049a00bc008800f0132000428a86cf04021d0c4818b57166200d402980690d9e1dcc67b876704f60ee4046c6df074e3f641d489631b1619bc1634053806a1d0c4818b570402141c54c40358e86240c5988b570402014c21a803500d3297443f8a7a80a71d0c4818b3116ae24145e68201153225945498a5514e618ac67b86e70b0e162c71c81cf139e0b541c8805105fe076c7f5405185ce027a017c001001e1b3c0088099049a00bc67f8a24805f28bc322874712062cc40ab401188ba0006007800106ba01e4028801102e602d414f82e500a604542f18019066609bc00381510b460474566886110461ff444e88a5108a2384571815d0a7616dc034802f0dca187c17788c90d92131c10c4069827e43c2029c0010022014c00c822080a7000400780790022014414f80b50f1200645ba86fd18de001c28a85d503ba13cc0bb80911b0e049a008c0010032003c00080790022014404c835d0a5209bc02940118022003c04c80510002006403c90650e8624145e68b3700d237fc03c4069a0ca290c31f8741120a2184522863f0e8224145e486c9121e1eb44818b3112162bac421835d05ce0ba43c4826f06661d9451e85a306fe1a6c557858b0762086c71881c08023003c04c80010e86240c598851b075a0d7434d8aaf086e03d47b5801080a71d0c4828bcd166e243c3d6890d117a240c5988a7114822a2c2d2858b05ca316c1c090891ca60c040e38ebf06161f5406e81b70c520232028cf5d00010046111898e8003003c0348001146e09a409b881514962a440298905179a316c0f0824c800301a40088465001e093428a851b0002039405a829f00a204741df82e5048e34442f181150cd2085a000ce6b0a3602641d680010e86091c4818b5716621dcc29f83b9042a130a034c01108ca003c2948357049a145428d8e6b037e025c51b826912ea04dc5488a7b18622414481890d121e2f3459888bd0f5a1a6c0348a9f04aa1afc3b387af06fe1b7c37a8b2504ce092c54c817d1d7e3ef423840979cd6146c126809704f609e449386bf108634545858495094a15e409d9070812f003c008846506ae39ac00080b501ca05cc126851b037e14a400381510442025c08a80051ad238d4494892705d2231c3dd8cd30d221a3c0bb8259093a08540ec830b03b621a41f840978022093428d801f0446095c33083530c6a1f247ec84628003093428d81bf01320eb43a189051206210c5ab8b31174e073c3b9876f105e35ec29f82ef05aa02ac000835910ee02ec227862110c101a6134853f0d36210c5e48a9112ea1794791886105d2025c54c863f0b6e112436483590616224c434807d0282142c3558068812f2a444ba861b0ade26fc07785790d92161c2c58187012d02be6bd8f8f086e03d407d8639064604440c540ab80120fd42514043811223c2008c00f049a004405585150086049c08e829f077e091c6b081150cc609fa021c24d0a3602641d6874312062d5c5988cf7170235ec36f9115086e110c650907c80231454735851b001e010c51b82691522297453d8c310c96) (q (ReplayFast.packedGroup 6 0x2cc418a809314be327c2d78d02801f003c00081070b0a006a029c001029d006e00782690036001408a822102a2000403f8107062a05cc08e8249024a019485c82fb017624a44938bef0f76164c29d8b030d1e11240e680e28037014c007822102a2000403f83150c3609a405a8001020e047400d80e500b22294493882f1bb214ec3b78773039e10dc36f86e707720aac0c7863902f21f940bb811101f618b4059823880b3165c0b98bc9179a2184791812f0b260ba420784150252003430188db0ca60cb429586668037047413480b50002041c00d8929118e2fbc6ec853b01ea10dc80881770172049c3308c9f0125014e0078082803736843b9829f0772014a007c00f1522006c14c87ef00b1006e000800f14da161400d40598ade2a62015c6ad0c52180a00dc9050002003c5368a91153e165c00d8a3700b22a6431f8bc90d922d842f28f2300550166007801b146e00045368597120a2a7c5e48a910bca3c8c43082e90ade03bc0358a208037006c0078a91153e179402c809d92062cc4482800114da2a441958283067a28242b78275153218fc18a8a7b0ed214ec2038461086e19ec027865480b3003c00d8a9f015e0c544828bc9000229b45488a990c7e3224178859716c2240c2f2897514f6218478080bb00b2292c06985e9036203e407e81b880b32a640008a6d1b72112478080bb12062cc4332890517922a4431f8c8905e2165c48787ad12162bac5cb89750eb20d5c05b8a0900b2288433f8157013902de07c80b6815f006c000800f015e15bc07740af862a24145e48a6d153e2a4464482f10b2e243c3d68b61120617944ba8a7b10c23c046dc80bb015e292c175856f1442023c0d081b900de03e42c08445059502be54885e5015d00ae43082e9005614b417c905e8037003c54f801b062a03da07ec90f0f5a24145e486ad0c522c3a07bc905179200045368a91153218fc644890f0f5a240c598897514f616c433280d3016e026462f80f70d92177408740b794960004536890316622a64332875905e202dc141833d00b22822069c5e50c7e240c5988665120a21844858aeb0f762f2417682eb017a0af412982ef0cfe11ba05ec44908e20cdc13086e5111a31c205bc90517922a4454c863f1912243c3d689031662242c575897501ee05bc7bd84d103420ec416540af94da2a4402985c7079a0f2c52e87010cc203f2047c5e50d5a05aa00dc00f153e00042b78283062a15bc51080ef120a2f245368a910bca29ec430801b18be165c79182e900d71b240f3802b20bd006e2d685b1120a2f245368a910ade03bc6448a2116c217944ba82f100d62974330801b14120d0c0c3401b921e1eb44858a6d152225d400d8a4b0f9616041e3401b85e2243c3d6875906ae014c1dc8f7b003501ae20a8caf06e643ac0e281e50bb602dc08c81b880b30d347d1401b836e1e642a6400f801e000402c801b0002023c00785851fae01ac5088c9d046227e45268347027d006e0078001003601662c28a628037003c047800100361614533401b8b0a240c5ab85bf039e1dbc37382ab0fca35a42f28da10ee60ee436f8b31120a2f24000895514ca28ec0298a2700b202bc0db89f905be3aac0408587003502be4818b57039e19d4448876f0dce243445e890517921784765850b0c96006a02cca2714be3f04057400f80b24194047800100d6003c64e87430e7e034c198863d1e7e09cc6a680bd0c7e2584545814113fe35a453882751252019425e86d511362fbc411882d0a7602ec2cb8a4108920bac164830b090e14b205eca0100d3013c13b8092801f0164047890316ae003c5458d691511003e0be853712062d5c0478059000241940358acf001e2a4c864863f12d2165c6d0890b15d6243c48287730c561bac03482ab05aa0bbc51887f90fca0404791814701fe0f1c05e81e9066e103c7ad417d92062d5c0478059000241940358acf001e2a4c864890d117a2cc44828a751d3e1994621859301b9055e268818281bb18ac43084ab017617840db825c801f243445e859712062d5c4828bc91ad21dcc3b781cf0c5625941dc86e7098a0aac17787e502ae14dc0078a2f01ba040479f8ec91401055e5ab876f0dce35a44b2862b039e165c5988bc914e6055c894406b94ce298c53289071ad101660c4808f00b201ac545800112062d5c6d087730ede073c3158a4107721b7c3738053062a28b404c82ab0fca0bbc4818b31120a2f344b08a7102fa2e946ec8111086e097431c81bb142e078c1e3406b80d606263a1873f065618f40c3c375012501ae02c8315011e240c30d806b14ea2d5c3b781cf0c562e9c021406b920a2d845cf859712062d5c6d08b31179200043b9876f039e18ac1dc86df0dce131415582ef0fca01ac04c817d0bca04440c38a2901ba19344508a12830f376479a80bb01f505f64828b61173e240c5988179145204044fd41799bb214ec07a8437064618e40c5406b8bca2e7c80a8053141a28f4326859300d606840b5c1e50c0504064868bc3120a2f34080415790c2164c05d806b04ba31340db807d8956178202cc08f0002299c18a800114c601641188fd70e8629340ab8a1080b3000452f8a63120a240c4868bc916ae2cc445e8da10ede3ed45f58a3b0dce13141dc88911162014c03e87590c9619341598a11097a08747ec805880fb) (ReplayFast.packedGroup 6 0x1dcc49688bd125204540b9811d104630346b082fb05da0bac224800d112a142c23585e1036e1dcc4948bef022a05cc08e8823181a14fc17682eb0199006e00286bf20b5004600280350d0200043ac804f12ea29b45488a4b04aa011439f8a99120a2f245e680110132205451b81611d120e0418080d10a8a164c2b04011809e0004002803514960114034801b0772016400886df0df6092c104909080231afc00840598d7e004402c86df040e092a034c04f1522001401a8a4b008a2a642f182550e7e0a0c19e809d1412168c05b827480372a4412a873f121e1eb44828bc9153200d4525801b02de2a444ba86bf0d021d6482d84bd0632158478584071b0a118202cc6bf20b601cc008831903e22c92027c005006a000402783bf21be0f041e1894d1476016404c8a2300ea290c007c5e30c7e1d0c4818b5712162bac4828bc90dd6003c16a83c700a207a45534059806a0efc51d86bf00d6290c31f85e30fde24144818b3100b20cac19d833d141a27d413a83150632440c62587690a220ab202cc3bf006a01ac521805900d101ce35f905b00220c645928105014d01a631f86bf00e6393202cc3152205013e002803500b2013c0348099018e240c4878b570f5a01fc1238da11efa25145d98229059620942ee809e80ff02340634069809e186c02c800500fe0cec19e80b3015e285c4ff8275016e168c830863d00d23532057c0050d7e02bc3f740b3806a1afc5208a0d13ea1fbc13a8903063202dc5ab85a302f61dd203fc0350d7e1d0c4818b5700fe0236520890f0f5a05bc4a6890316ae2ecc3158f7f078d013e02c8005006a013c04c8743120a240c5e6883316ae01d45178a43070202346d04075806a1bd402283150126440c01c84371941013e00280350d7e01ac52180b306760cf450c8a0104ea01d418c80b70b46418431e8d4d009e09dc72840b786321afc00880a7164a067438740b38e8602be4818b5700ff33ec039c6df002101ae35f86f50023416c039801080b3001401a800114c628ec0228a650c7e016483040458d7e1bd4457869d048e010618c905a806b1afc06180350632345404940359fb2251c049401b836a0e141f2400f8bc618fc2e6400580360004083858500360544134800100fe041c0b9800f0bee00d414f83bf000a03941728381008204542eb8929124e1f1c749883306ce165c2c98263069101061348315023a091c5e58c0c800b09a414f83bf02a2010408a80050bd6175c49489270f761a44131825f008204541df810710460bb42c9818480830104659403580360544134800100fe041c0b9800f0166039401a8115000a0c542f5811d0492049485c8929124e0bec5f787bb0a761a3c2248051111a164c24f4035862a00d200dc01b00020124022801b001e0004025c585147616a41df8c9b20c224a431e8bb90e86327427340458036000402280498b0a29b2022c01b0b0a006c00780010b52011446c8a651ace1dbc3238645125228445268bb9054e02643a14045803616a400786cf0002195c678882d01321d0c4818b5717021dbc1dc86df197602fa00dc00f00362a7c022891d00920c544a74049948a24a40b28bb914621d0c38a833b1435011618a801b0002299c54f8969001e1b3c53a80350b5e2a4c416809914621d0c6dc89051206243c2258449179a2d5c59887ad2192034c03582d5143601444e583c680370c5400d80450bd6003c0258a9920d2290c83e80b720c224a40b2863d177228bc3a180490379012e3678cb30082076c04c8743120a240c5e68b570ece0dfc7978a3718be442a00dc315008a17ac0078035153201142f5800f006a259453985f10be61ce400d90690166026451787431e0224144818bcd16ae2e9c7da81cf006e0f1c12e83911a4900d636780351965011618a80450036003c53d80af153202e452580bd0e2a012a05ec9750d9e0a0c51087431e6a191c482890b1206243c17682eb0f762bac59887ad209202f406984711b7102f62d885ad017a150412e83c707060bf205cc045003602bc54c8a7b12ea003c367898b013228dc3a189051216240c4878bcd15d62cc43d68665017236e4224806b1442191c82480d305de0b5402889cb08dd034e656818281731d0c4818b310cca24144858aeb06ae25d42d8806b1442191c824829b1e6a0b9c17481c1078e3e2c1c8854d04b902be00786cf196600d4020804b902a026479a4045862a006c00780af017202643a1890316ae02dc3a1890516c22e7c4818b3116ae01140e78d690ede18ac5399129145e1b9c79a8db90176097417782e701ae116a022c743120a2d845cf890f0f5a240c5ab890b15d62e5c3dd8bcd18be41a403586e10bae3dfc1dc8191008a16bc50985b30b2e191c17782d50432259c73a87b5009502e600780af016602dc4948bb90e7e1d0c31e832b156e024a05bc2a5054102ce4c5800e815f1b3c659804103b602643a1890512062f345ab8035015e1dbc6d0803901631b7c3de40af98be316c881403599e2195c049822303e6075464f8635016234f401a406b8d9e0196337854b0125012e1c889cb03c60b6c174824312261104025401b800229b4007801b11b2299403280990e86240c5ab90b91b95019602c876f12522ee464e803119ce27e4508823b149901662d78dca803700045368cb30cae010404c87431206)))) (q (q (ReplayFast.packedGroup 6 0x1d0c4818b57001e0adc05680d780e202cc6b4808281ab07ac2cc8218815b19bc35e854b0a35003e0078021804201ea028c05100f5000600080ac81a7000406a40d180020742026c0010099033600082e0818f00043df40c380023fd205fc001050d02f6000857a8173000483b40b78002396205ac001222102ce000906c815f000485240ab80020aa2053c0012241027e0009106813b0004760409b8002040a033c00100cd023600089708107000454e407f8002050a03dc001025501d60008a0680e70004535407180022a5a035c001154901a60008a5a80cb000453c405f80022a3a02ec001143d01160008a48805f1ad411a400f8002003c54780218b1200ba007c0010042003c1ae8071001e00642f1863f00f20d743a085890039003e0008021001e2a5c5178a99008a000454b80518b120c52007c0010042003c31f8741120a2f245f08b39000218fc3a0890316ae242c5758905171a2f242f18051146a0104315805b8b3605fa028c05b00ca18fc3a0890316ae242c57585f50bc61bac31582cb104a0bbc43282d5121e1eb44828bcd1792017402f8393036a25ec0f38cd31d9e0bfc35c805107de259a032c63f0e82240c5ab890b15d617d42f186eb0c560bbc3eb890f0f5a24145e68bc90a5201941c881e91e622ebc08f82e916de373a032c63f0e82240c5ab890b15d617d42f186eb0c560bbc4828bc91266086202dc05b0c7e1d044828bcd0086079c5de405b8c7e1d044828b8d0bc62f24020890316ae242c5758bb902fe0f0c31b4045a0d229cc3a1890512062e345ab859b0b320e6c0e78b3116ae20bc86c40438c7e1d044818b5712162bac2fa89051a26178c5e48b8d0082243c3d680431f9e0f0c6ad8245013d010e31f85e30dd617d40bf80890732059a020c6b50eba0a3c301401d80020072010c04106360082020c001004201e400c8e590e8600764819089003900de1e0883680430084017c24d001d0086010856f0042003c3a18903075a2cc45ab85b90d1a3f5436f83b9043a18e46748328804300840008589151d00860108025800213a2010c025005e3f2c01040278b7e009a010c001005e009430d800f0a5225c40818a1f090a0b443a082270e7217944828903066a2f245e6811f02d2131c0b0822f10da354c01083ac805f16240008025020612143a0809b120a242c481890f179a2e5c5ab87ad099600dc5de802e806f000450f81030d4e0a043568f411d66081454e83b9040e0fe437a863b1b2a075a017c0010b7e25c42b081a1004f131462c8674804b003c1268001085900865988b571faa1a344178f9f057e010a007c001015a02640008021144e29ac531800f149a08c4482816314762e345dc8955008200645368abd0b1218dc35383b9018641c404940218132000489d800f00b616540008743120a2f3452d829d0c963c8c1b98593005e1ce42f38161004d003e04c8001001e29ac5318a2712aa1d0c020890512062ee400c8b8d16ae29b41cd85990b3608642c4862b0c6e0f04022854305de3064532400f800244ec010805b004a1654000874312062d5c4b88aa5152e3dfc315800e804b165430d805b08ca01940128993006d01963308743121a22f4482890308ca1ce42c980a500022a945988b5720da29e403381cf174e037201bc001154a1d0c4818b3116ae24148368a7900ce04f40e78f2310c22e9c41783f7006e18b2012c0010e8624145e690fb12162e5c0818a1f090a3c8c19a82ff10c233240dd80d90bce164c27a80250516009a02dc00120a10166000826c80a7053449e80c2809f1d0c4818b3116ae20bc0ff404b8dea01145738da88093066c0d3845f1942024a022c6611e1e088c0494041800229ac1ca8210807316cc3738e4c806b3cfc8328ab4803716bc6dc8743086e240c8718632802b0b3c26a8be2801b290451d8c4d147100162678354800300041d98004800300141ae8053002a006c00086db001a02643a18903000a01e400c826f03be422451d401b800a0d742c2800114c6000400680990e86240c00280790f12006437e8ce514ce3a5c51d401580420012008c3410d31003681d8005800200340a7800d00020124000801101321d0c4818b57001a001435f80150b522e043b783b90dbe006c025805b0245006e3cb8d8b0cde04da00ac0990b0e162c3a1890316ae326c2c28a3b14c6289c4aa85bf0b521dbc0e78b81121e1eb44858aeb120a2f3400a8a650db618fc788807b0b9a1f5c10c82e9175e0e4405582db11f500561dc8743121a22f44818b5712162e5c340861b115e156c0218a1112d6136c5d38bcf0c9a005452f83df021a3e2411e4011801a00040a7800d0002012400d833b001a001400085850d7e004450884e1115e298c3f78a648037003400286bf00021d0c2c2801192062d5c64d882d14750036002800d006a004401c824700360a7a01cc6bf00c9006e0008005001a00d40088099062a1d0c48787ad12062cc45ab8905179a1afc5258a23220628f403a80d31486432451d85971486253451e80391896164c33284490cda0bbc16a80510f7208640ed8f7280231afc60383c5008226aa006c005002202d400680e5008a00d414f82e504d20efc00d81150ee6178c6f640458022020a00dc035008a0a7a006c011000a00d414f80b504d201ac08a85e30106006c25e8315077e) (q (ReplayFast.packedGroup 6 0x12202dc8af002900fe3a1890316ae00fa025c717000d00fe2c68a6d1476307452f4035800e08741a08388805b0c6c003807f002a198401680350e8624144818b8d16ae056c353803f02b20044678871710e2381c23c8bb70dbe384a01fc6610dea22bc65d872f133e0b8a01ac0150cc20292016c0150cc2119407485150e862414481890d171a2d5c5e188bd006200b44a0803508fe1d74584816d1ede292c8818a4104a22edc2cc81cf0dce06ba01ac66117fd00c600380e9026a03ac1a1837512e500b600a85150e8624345e1894112062cc45ab8905171a03a450489f513fe27ec7da884b0b32166c025883903421314501401b800e10a40758794802b003c018801b0032020c0228071011a0d7401f805d0c8e005403a80bd0156242c481890d121e2e5c5758b31178622f43d69049005a01a4023838f10fe084c2c283bd0b0e162c3e0402d817a01d423280570a2a01942d285bb18ce0c0c0684015806200fc02e807100360d7400a803500d230144818b3110fe00b40324035802a19b40038015007e00c400d835d068600b455b80651a5e169407a8f00802b00fc018801b06ba00d400a80cc806b001c7d289031662017c02e807100320d7403280f10b4a2abc2c58aef059a00d44bb84c7017601b201fc03f009b19bc02c403f800e00c402d80bd00ea08a400d801901060114038835d00be01343a1863f120a242c48780fd17921eec57587ad018a0d04587815503b60c441bf803f076206044bd405b800e00c400d835d00b6144c02b405b806201c400d835d00b6034c7c280cc80b7001c09a805680b3134c003403ba086001a016c02d000d00c618d801b80b200ec035804500e2006c00387a300ba00c4070890280b300ec022801b00d601c402c800709c202bc048405980ba00c4028c90316ae368418a80b280830b6c14882428077162401d403f877a3d3a01dc03b017201fc01d801b00820c540038743120a240c5c68b5702b62edc35386df0dc2253c270869f0d3a0b04822866d199d00ee00d803b1532001c525838712ea1e8c5108647006224144858903121e166c5c68aeb16621eb47b78f8514f6433401f8a9f20920354177844b0b5a2fda01fc6a70b3616644ba85f70d0200fc67f80a114ba1774621403b80760106521907d040500ee00d807f1f0a1d0c4818b57176e1b7c370803b129d00be3708240803b297c46c88388037007400d8071008a01ac02f863f0e82240c5ab80b31b41006e00e801b153225d453d8a4b1522178c31f83870e822414485890317922e345758b3112663dbc64a8041056e29b42f4859f165e00bc0d088ed010a01ba00dc01b15121d0c86f896114822414481890f00b22e345ab87ad1ede175c7a084cb007d006e00d8965148641f41c387431f423644481890f00b200bc5ab87ad08ee0f8a00dc63f0e82240c5ab85e312162bac4828bc9171a01045f0801b00a101661df8d5a80a318fc3a0890316ae178c4858aeb120a2f245c6804117c2007451e8fb500b5007628a801d011a01c4022806b00be01cc31f873f1206243c5ab87ad128a3df459182ef013a04ea00ec515003a3cfc7d2890517922f84645908d017224145c6815b00431ad44818b5712162bac00d809e803b14541148743120a322c846863f211a322c5e48be1008602e200ac007002a1572007c2f1000f003c010861b00b20074072818f065a0cbc36f86f50dfa1c040bb80a90192001c1348b53079a331c14f402180420d74007858900b10086028801d023a045413480e500f6003c010832d02ee02b40004021803a008203cc0b300ca01c46c7806880a3014400ec099001d006e2cd8f7d02fd003e00d835d001e162403d400f80360d74007801d0dfa384c21b80790e86240c598831b0d36019203cc01b06ba03fc2c280fa803b006c03c801901fe01c43a180830bd6007207fc31b003503ee28a80728163019434680b11af503663809004814f02747ea8064804b17ac48289030f762d5c34785751ad1006e00d807b0b12006c12680008037006c01280cc80af161403940258036009400780d901d2271c00d807f0cae16a43a1890316ae1dbc36f871319762174709401b849a02e406c800f0cae006c06c824d0e86029c03f800f0cae43fc4828b8d157a1a9c07d859521b6255402b40fb8dea0b02053c24d0172093400780d90cae029c00dc31500360192053c31521fe003c457874312062cc45ab8905171a029a07bc58f0341029e2ca90db014e255441c85af17d61b7c0908e13031a35ca077cf7f01c70c5406e40d981b2000406c80b9001e03642fb80e30b2a01c43a1890512062d5c598890d117a3dfc10f80dd9646019405980670a76310c3b785930c420372071c743121e1eb44818b57120a2f345c68a2700e625545328abd0b362c8c1ca80571efe18ac2cc82cb007e1f540508291036e31fa06cc00f01b201ec0728269022a03bc123829f00fe145408e80e300f600ec37c820b0b12014c838851a81df0454134807b0a2a0474056c0ad01c7054400381132171036607180d9048e003c07785150e8624144818b8d16ae03dc06b810101f603fc5988a57223a29d207dc4290cda03ea080c965145e015c54940fb81f603fe85c8a2912b2015a07dca31157a1a9c30840f78a3639ac13d40ef856e011206cc0d901c70adc03540d99f0a) (ReplayFast.packedGroup 6 0x2d5c3dd80b50172423400585e5136e023c49981a111120c548778fb5098a2e9c25f868e801705b423f8095016a02e48468ed30bca0a3c49981a10052222400581c3047d028e2c480308047054c3308f2d08e604c42288022813f0a341488c76813b163418a4099803206ac00640919ab61aa2008c00d0022022e00c81aa800f3b0c0034087973a001a040ccb7000d00f601e800680ff3e0c003407d854e001a007c00f01bd01e6460800680df31040034029801e00a2033d0a1000d018e80a800680b7325c00340579ed2001a02ac00f0f990146076800680870e8c003403f8612001a016c1f5000d006e0fd8006802b0d040034011800e0154006801100a200b402e8015003601c432b804b0086019a00dc64700ae006c28a806900ca1d1c622887e802b00340088051002a018c01f8657009601ba01fc00d0022015400a803e80ab001c02d800d0022021c36880550171019e03786d1010d016e2c4800700860034008805100b6195c38b806f00c7001c35e8943074605340738f831e710186539882f16ae29cc5328a93174e0ed202dc007062a00340088051010e1b4402a8e73067600842ca801c80ab001c1e8893480a3001c1a6803a809b28443238a64808700440068015800e1e5c04340118022005402e805f005a3c54481804d008603340358b570c5601cc0348b3102220c5403280b300ce0dcc5d381cf0a1d010e00a804d00e6017c008802d00ba3c5448688bd12062cc45ab890500d60034021807100ae03ba026c0150022001c075805f005a017478a890316ae01ac1a1855d12e6074c5f180651a162faa021c051000d00562c480070022013404080150e7e24145e48b8d0686010a00ac011009a020400380eb001a0d0c49a897306fe005423f87a4809b162402640518cc20142026c011000e0034026863d1e7e014606c83cd0e1d01360038343049a1cfc4828bc9171a010e01890db1fc24232018c00d004300540494011800e0084035805f00220d3401880690c96028c1dc8d510f2201e2018c0210062017a010c5890023004402f8031004200fe18a80788063001c09a807300d6008416f8071016618fc3f79061120a240c48683c116ae2cc445e80dc8043001c1a6805a802b001c02980148023001c008834d00a200fc0108030807f001c1a6863d1a9a354410e8b5c8063001c39f8905211a0e7c05a4021801a024c00381ef00c1005613c8947192e1b0411b4011800e04d4232822905be00d42ca895514da298c0188a5f14ca1cfc2d78043120a240c48690611a262d5c45e83dd07860f0403e400d801a0154204804d00220154006833d00e90046008801908fe003402a803f02661794195802102e2192c00a4021800e003402a8011003204cc2f28409065609f4010863f00290156006805500220c6c016405580220d740668051832a001a018ca650c7e298a00ac0070f4a3f7c6524011800e0044006832b00a22e0c20480630cae012c00a805500de250c0ba80e7027220040cb40158cae00b420480310029018e003800d065600445c1802d08120054075897304460e24138405b8cc608745ac4051800e0044006805103da1022028c10b000d011602e833f00e900fe19e89fe80430cf45004011801a0044010802d86760172010c00d00220adc00ac33b1ce50046003800d002201c4035809d067a01d400a80650166303483080c30c7e08ec02f40158022003419e82df00e900462c4800d0656004418a80150076005e645863f21190056003873f12062d5c6458e07176e0054370908d09c2253a00ac73f120a2e340ad8b6117e60082008c00703260036006803f008a005c00a802d000e01a41ae801100ba30144818b31018d011600b800d007e019400a874312062cc41ae86fd091636a201fc01500c6005a016c00d008a005400b800f000e017c01680690c961d0448189051792243c3d6806300ca17a459887bb01161dac046861b0032020c05b89b7189a2ad43018413081601cc17681db06b20cdc2ae88ed00ea00fc144822f070a06cc1f2403f86c21a4415f89870de500b6003805f04fa017478a890512062cc4031800f000e0d740328bc904fa026c02e808b00be006404180b7136e218430182ed0b4a162c26380f2802f00340358015005a195c028803f000e003403480150022017400b865118821d1457b890316ae029a028c015005a0034035809d007e3a140608064805b0034022805f005a01a4325874112062d5c0358da1044a02ca016c00d007e00b402b403f801a01ac02280510e8500b6006806b013a005403580350a2a026c0599060801b0c6c0038015005a003403f805b0cae310457b803e810b0044003407f800e0034016805b002a195c620809280df01fc60f843280b7001c00680150cae012c4e3807701da016c61e80070eba0dfc7c1851a80b7001c00a800d0d4e0fcc73e40499442194452e400d86360124016805b16da11fc5e48b8d0eba2c241c38a410bca003202dc04908fe00b402d824d009211fc3a08905120616445e48b8d16ae02543ae8b091ede292c013839701ed016e3cd805a80db4234325850c80b728e43258a4080931624016805b01021d044828bc916c22e3412680490d4e24f43ae800706fe05740408387147228ec520800d141a30842ce8fb71d36179c43c89f48093005437a8315005a))) (q (q (ReplayFast.packedGroup 5 0x6e32b8093005a088c0378c9f0fa6008c31a80431a7a0de2009c0850cae1bd40d6815f01b618ca003c02b000e00743a0890516c22e7c48787ad12162bac005801315322a7c53d859f162e00c400d8024806341241d88a2106fe020200dc011141203e42d88f0080271d044828b61173e14a44818b3116ae2e3400980610e82240c5ab80370b3e242c57585eb0bae1bac1e1802480271d04482859f00222d845cf8529121e1eb44818b3116ae242c5cb800b0bee280c5498a751efe17042ce882f009e0b2c1cb80a110d21e947a083b90036286c04f80410236045c0098f8b0892106a00dc0110036005402b83228057001c2c68030804b0b2c17786af1b2216741c5401d813a001e0518007004a00745364025804a0034005801f000e028c0088975153228245108a9f14f61d044858aeb162e412448787ad001a0d5c0db8599014200ac221859b16e21aa2015c02b0b620a6c048402b921a22f42cd81ae804b001c0518741121e1eb44818b57005600945498039006e166431581b70b3602844e740258e82240c5ab802b002224345e18941121e1eb445e8024805700445008a03217227ea012cf7f164606dc3158294803f006c33780870eaa250c0288066800f028c3a0851514ca29b44aa88d914ce0c542c8890316ae242c5758f7f0d120092002c6bd001a0c5457b81a5003e001c0028d1480170034045800b00d600fc039801100ea32744818b5700a6020c01b805f120a2f2405b890f0f5a0cf404680bd0c5600e401583c680a70034340800b007e01cc0088075193a243c3d6890316ae0cf403580bd0b0a18ac029806300e2023c1dc837900b6010c18c814a811f1dc4615853c80c7002c035803f00e6004403a8c9d121a22f44818b570b0a2cc44858aeb120a017c2fa80e2807f003401f81ab001600fc041824d00d6004403a833d0e8224145e4805f012a240c5ab806300ba023c005801100ea0cf43a0890316ae16fc48688bd011a02f46b385a91d96067a031c06b17020ee40314095807e003404a81ab0022002c03a833d00d602bc1204095801601c401f80b70106017c0088075001a0d5c1ae806b015e0cf43a08e4d20962414485890317921eec5758b570bea02fc37585d70322032a01fc029049a002c00c806b00be004403a80710bc60cf43a0890b120624345758b57117a17d4375810911220064038824d00d600442d480d108ca1454069400b8132002a014c00d0a2a004428d8279044609940a283f9007e2d9a005c0a308fe0adc39f87a5120a240c5e48b57012a05b4005858f0b1a0e5c5368a67004e0682005c0a308fe0adc3d2873f120a05b45e480951206) (ReplayFast.packedGroup 4 0x146a007c00b000a0adc739864d2119002e00582b7000a01b401a8007800e0014006800f00e2191c322805d00fa01a2007c00f056e00142ca804c801f001c005c0050c7a0162004c051128601e2003c009000a001c00b4009800a017c31f8070800f001479f801500790016003800d03560012003c019000b00140088007001e002c04280450e8a000e4818b57166201ac006801b0162195c00183cd02590016003807100d6002c0078073002201d464e890316ae3dfc4858aeb120a00341ab8005010602bc2f587ab12ce175c37583c301120b1416a880d10f6008434688f70396015404b8009019e02ec5e2844c8043001c035800b001e004403a8c9d12062d5c002831501ad0016038806b002201d464e890316ae3dfc48688bd16622414002807301ba01aa007c007004200a4041801100160214022874712062d5c126806b006e19d43ea890d178603a4034807500ba011c2948657138e012c03b815d017a003a010c0210022001c03a833d00e200940418007005e01aa012c021000e002c038806b002201d435e800519fe01940618c7b0b7237c2010c00d000e01ac00880750042145463d890316ae035a003c00700160cac008803b0811007600e858d14cd001e2c48006804705241bc401d804e03dc3578032800f001c126800b001a)) (q (ReplayFast.packedGroup 2 0x34074801f00d2194402e400b800e0024002809b00be192c01a80688013001400780070012002c0068013003606ac00a80490022002c2048743121a2f0c4a0890316ae24145c680090b22007200ac00f000e0034002863d00961e5c06c805b00ee0f340114009801a001c0078005138e016c31e800900fe) (ReplayFast.packedGroup 1 0xc00082b700f6000e006808b0022002403a833d000e002c00280030e8500160048007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2441140 : (runProg 6 (evenMask 217) (s2441140,get4 s2441140 0) p2441140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h46 h48 h58 h59 h61 h64 h91 h105 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2441140 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z894,Z4026,Z894,Z894⟩,(R u65 Z1679 65),(R Z2562 u58 58)⟩,⟨⟨(R u7 Z294 7),Z3654,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1057,Z4135,Z1057,Z1057⟩,Z1836,Z2700⟩,⟨⟨(R Z500 u27 27),Z3854,(R Z500 u27 27),(R Z500 u27 27)⟩,(R Z1292 u58 58),(R u71 Z2004 71),(R u120 Z2839 120)⟩,⟨⟨(R u7 Z691 7),Z3943,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1482 32),(R u105 Z2320 105),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3531,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z937,Z4047,Z937,Z937⟩,Z1725,Z2606⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3715,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1097 70),Z4165,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1875 u5 5),(R Z2750 u125 125)⟩,⟨⟨(R Z551 u44 44),Z3879,(R Z551 u44 44),(R Z551 u44 44)⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R u121 (R u105 Z2106 105) 121),(R u120 Z2893 120)⟩,⟨⟨(R u71 Z729 71),Z3965,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1512,(R u46 Z2354 46),Z3327⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3589,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z976,Z4083,Z976,Z976⟩,Z1752,Z2650⟩,⟨⟨(R u65 Z399 65),Z3773,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1139 71),(R u46 (R u6 Z1914 6) 46),(R u120 Z2782 120)⟩,⟨⟨Z599,Z3903,Z599,Z599⟩,(R u91 Z1403 91),(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z795 1),Z3983,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1543 32),Z2399,Z3378⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3620,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1019,Z4114,Z1019,Z1019⟩,Z1796,(R u120 Z2679 120)⟩,⟨⟨Z448,Z3805,Z448,Z448⟩,(R u120 Z1202 120),(R u7 Z1968 7),Z2817⟩,⟨⟨(R u6 Z638 6),Z3925,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1439,Z2259,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨Z854,Z4005,Z854,Z854⟩,(R u32 Z1608 32),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3500,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z902,Z4031,Z902,Z902⟩,Z1695,(R Z2567 u58 58)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3661,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1069 6),Z4147,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1846,Z2707⟩,⟨⟨(R u91 Z512 91),Z3861,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1306,(R u48 Z2022 48),Z2844⟩,⟨⟨(R u7 Z700 7),Z3947,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1486,(R u48 (R u46 Z2332 46) 48),(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3548,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z951,Z4053,Z951,Z951⟩,Z1733,Z2617⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3721,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1103 70),Z1883,Z2758⟩,⟨⟨Z560,Z3883,Z560,Z560⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),Z2117,(R u120 Z2902 120)⟩,⟨⟨Z739,Z3969,Z739,Z739⟩,Z1517,(R u48 Z2385 48),Z3335⟩⟩,⟨⟨⟨Z162,Z3602,Z162,Z162⟩,⟨Z982,Z4088,Z982,Z982⟩,Z1760,Z2657⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3780,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R u71 Z1148 71),(R u6 Z1924 6),Z2786⟩,⟨⟨Z609,Z3907,Z609,Z609⟩,(R u91 Z1410 91),(R u105 Z2200 105),Z3095⟩,⟨⟨(R u1 Z804 1),Z3991,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1560 u27 27),Z2421,Z3385⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3632,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1028 u5 5),Z4120,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1803,Z2683⟩,⟨⟨Z460,Z3816,Z460,Z460⟩,(R u57 Z1226 57),(R u7 Z1976 7),Z2821⟩,⟨⟨(R u6 Z650 6),Z3929,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1451 u61 61),Z2269,(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z863,Z4011,Z863,Z863⟩,(R (R u32 Z1612 32) u64 64),(R u57 Z2497 57),Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3509,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z923 u27 27),Z4037,(R Z923 u27 27),(R Z923 u27 27)⟩,Z1704,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 Z308 71),Z3689,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1076 6),Z4152,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1850,(R Z2722 u61 61)⟩,⟨⟨Z527,Z3866,Z527,Z527⟩,(R (R Z1317 u89 89) u122 122),(R u120 Z2049 120),Z2849⟩,⟨⟨(R u7 Z706 7),Z3955,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1492 32),(R u46 Z2339 46),Z3317⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3557,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z958,Z4058,Z958,Z958⟩,Z1743,Z2630⟩,⟨⟨Z368,Z3742,Z368,Z368⟩,(R u7 Z1118 7),Z1892,Z2762⟩,⟨⟨Z575,Z3895,Z575,Z575⟩,(R u32 Z1388 32),(R u105 Z2147 105),(R u120 Z2908 120)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3975,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R Z1529 u96 96),(R u48 Z2389 48),Z3351⟩⟩,⟨⟨⟨Z188,Z3611,Z188,Z188⟩,⟨Z1000,Z4104,Z1000,Z1000⟩,Z1775,Z2667⟩,⟨⟨Z431,Z3786,Z431,Z431⟩,(R u71 Z1155 71),(R u70 Z1941 70),(R u120 Z2791 120)⟩,⟨⟨Z619,Z3915,Z619,Z619⟩,Z1417,(R u105 Z2211 105),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z814,Z3995,Z814,Z814⟩,Z1575,Z2427,Z3408⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3639,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1039,Z4125,Z1039,Z1039⟩,(R Z1821 u44 44),Z2687⟩,⟨⟨Z471,Z3824,Z471,Z471⟩,Z1269,(R u71 Z1991 71),(R Z2830 u56 56)⟩,⟨⟨(R u70 Z664 70),Z3935,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1457,(R Z2274 u112 112),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z875,Z4015,Z875,Z875⟩,(R u1 Z1647 1),(R u57 Z2505 57),Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3519,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z929 91),Z4042,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1715,(R Z2593 u122 122)⟩,⟨⟨(R u71 Z312 71),Z3708,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1089 70),Z4157,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1864,Z2729⟩,⟨⟨Z533,Z3875,Z533,Z533⟩,(R Z1321 u122 122),(R u121 (R u105 Z2098 105) 121),(R u120 Z2887 120)⟩,⟨⟨(R u71 Z721 71),Z3959,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1497 32),(R u48 (R u46 Z2343 46) 48),Z3321⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3566,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z970,Z4078,Z970,Z970⟩,Z1747,(R Z2645 u123 123)⟩,⟨⟨(R u1 Z379 1),Z3759,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1126 7),(R Z1903 u69 69),(R Z2777 u56 56)⟩,⟨⟨Z579,Z3899,Z579,Z579⟩,(R u32 Z1392 32),Z2188,(R u57 Z2927 57)⟩,⟨⟨Z766,Z3979,Z766,Z766⟩,Z1534,Z2394,Z3372⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3616,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1004,Z4110,Z1004,Z1004⟩,Z1784,Z2675⟩,⟨⟨Z440,Z3799,Z440,Z440⟩,(R u32 Z1168 32),(R Z1952 u110 110),Z2796⟩,⟨⟨(R Z628 u69 69),Z3919,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1429,Z2252,Z3158⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4001,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1584 u96 96),(R Z2433 u112 112),Z3415⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3647,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1048,Z4130,Z1048,Z1048⟩,Z1826,(R u120 Z2691 120)⟩,⟨⟨Z481,Z3837,Z481,Z481⟩,Z1277,(R u71 Z1999 71),(R u120 Z2835 120)⟩,⟨⟨(R u70 Z676 70),Z3939,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2302 u41 41) u61 61),Z3246⟩,⟨⟨Z884,Z4021,Z884,Z884⟩,(R Z1661 u41 41),Z2545,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3491,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z896,Z4027,Z896,Z896⟩,(R u105 (R u65 Z1681 65) 105),(R Z2563 u58 58)⟩,⟨⟨(R u7 Z295 7),Z3656,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1060 6),Z4137,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1837,Z2701⟩,⟨⟨(R u91 Z503 91),Z3858,(R u91 Z503 91),(R u91 Z503 91)⟩,(R Z1293 u58 58),Z2005,(R u120 Z2840 120)⟩,⟨⟨(R u7 Z694 7),Z3944,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1483 32),(R (R Z2326 u110 110) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨Z35,Z3534,Z35,Z35⟩,⟨(R u91 Z939 91),Z4049,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1727,Z2613⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3716,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1099 70),Z4166,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1876 u5 5),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R Z552 u44 44),Z3880,(R Z552 u44 44),(R Z552 u44 44)⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R u121 (R u105 Z2107 105) 121),(R u120 Z2896 120)⟩,⟨⟨(R u71 Z730 71),Z3966,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1513,Z2382,Z3328⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3591,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z977,Z4084,Z977,Z977⟩,Z1754,Z2651⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3775,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R u71 Z1142 71),(R u6 Z1915 6),(R u120 Z2783 120)⟩,⟨⟨(R Z601 u5 5),Z3904,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u91 Z1404 91),(R (R Z2195 u44 44) u59 59),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z798 1),Z3984,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1544 32),Z2401,Z3380⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3623,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1022,Z4116,Z1022,Z1022⟩,Z1798,(R u120 Z2680 120)⟩,⟨⟨Z450,Z3806,Z450,Z450⟩,(R Z1210 u96 96),(R u7 Z1971 7),Z2818⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3926,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,Z1440,Z2263,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z856,Z4006,Z856,Z856⟩,(R (R u32 Z1609 32) u64 64),(R u57 Z2490 57),Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3501,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z905,Z4032,Z905,Z905⟩,Z1696,Z2579⟩,⟨⟨(R u71 Z301 71),Z3663,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1071 6),Z4148,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1847,Z2710⟩,⟨⟨(R u91 Z516 91),Z3862,(R u91 Z516 91),(R u91 Z516 91)⟩,Z1307,(R Z2034 u56 56),Z2845⟩,⟨⟨(R u7 Z701 7),Z3948,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1487,(R u48 (R u46 Z2333 46) 48),(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3550,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z952,Z4054,Z952,Z952⟩,Z1736,(R Z2618 u59 59)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3722,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1110,Z1884,Z2759⟩,⟨⟨Z563,Z3884,Z563,Z563⟩,Z1375,(R u46 Z2135 46),(R u120 Z2903 120)⟩,⟨⟨(R u32 Z742 32),Z3970,(R u32 Z742 32),(R u32 Z742 32)⟩,Z1525,(R u48 Z2386 48),Z3337⟩⟩,⟨⟨⟨Z163,Z3603,Z163,Z163⟩,⟨Z986,Z4089,Z986,Z986⟩,Z1763,Z2661⟩,⟨⟨Z421,Z3782,Z421,Z421⟩,(R u71 Z1150 71),(R u46 (R u6 Z1925 6) 46),Z2787⟩,⟨⟨Z612,Z3908,Z612,Z612⟩,(R u91 Z1411 91),Z2201,Z3096⟩,⟨⟨(R u1 Z806 1),Z3992,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u91 Z1571 91),Z2422,Z3386⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3633,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1034,Z4121,Z1034,Z1034⟩,Z1812,(R u120 Z2684 120)⟩,⟨⟨Z463,Z3817,Z463,Z463⟩,(R u57 Z1234 57),(R u7 Z1977 7),Z2823⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3930,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,(R Z1452 u61 61),(R Z2270 u112 112),Z3211⟩,⟨⟨Z866,Z4012,Z866,Z866⟩,(R (R u32 Z1613 32) u64 64),(R u57 Z2499 57),Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3510,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z924 u27 27),Z4038,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1705,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 Z309 71),Z3690,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1077 6),Z4153,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1851,(R Z2724 u61 61)⟩,⟨⟨Z529,Z3868,Z529,Z529⟩,(R (R Z1318 u89 89) u122 122),(R Z2059 u112 112),Z2850⟩,⟨⟨Z709,Z3956,Z709,Z709⟩,(R u32 Z1493 32),(R u48 (R u46 Z2340 46) 48),Z3318⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3559,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z963,Z4060,Z963,Z963⟩,Z1744,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u1 Z370 1),Z3746,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1120 7),Z1895,Z2770⟩,⟨⟨Z576,Z3896,Z576,Z576⟩,Z1389,(R u105 Z2152 105),(R u120 Z2909 120)⟩,⟨⟨(R u32 Z751 32),Z3976,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1530 u96 96),(R u48 Z2390 48),Z3352⟩⟩,⟨⟨⟨Z189,Z3613,Z189,Z189⟩,⟨Z1001,Z4106,Z1001,Z1001⟩,Z1777,(R Z2672 u56 56)⟩,⟨⟨Z433,Z3787,Z433,Z433⟩,(R u71 Z1156 71),(R u70 Z1944 70),(R u120 Z2792 120)⟩,⟨⟨Z622,Z3916,Z622,Z622⟩,Z1421,Z2214,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u65 Z821 65),Z3996,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1576,(R Z2429 u112 112),Z3410⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3641,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1041,Z4126,Z1041,Z1041⟩,(R Z1823 u44 44),Z2688⟩,⟨⟨Z472,Z3830,Z472,Z472⟩,Z1272,(R u71 Z1993 71),(R Z2831 u56 56)⟩,⟨⟨(R u70 Z667 70),Z3936,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1462,Z2276,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z878,Z4016,Z878,Z878⟩,(R u1 Z1650 1),(R u57 Z2506 57),Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3521,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z931,Z4043,Z931,Z931⟩,Z1716,Z2594⟩,⟨⟨(R u71 Z313 71),Z3710,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1091 70),Z4159,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1866,Z2730⟩,⟨⟨Z538,Z3876,Z538,Z538⟩,(R u91 Z1353 91),(R u121 (R u105 Z2100 105) 121),(R u120 Z2888 120)⟩,⟨⟨(R u71 Z723 71),Z3960,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1499,(R u48 (R u46 Z2345 46) 48),Z3322⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3568,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z972,Z4079,Z972,Z972⟩,Z1748,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u1 Z382 1),Z3760,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1127 7),(R Z1904 u69 69),(R Z2779 u56 56)⟩,⟨⟨Z580,Z3900,Z580,Z580⟩,(R u32 Z1393 32),(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3980,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u32 Z1536 32),Z2395,Z3373⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3617,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1005,Z4111,Z1005,Z1005⟩,Z1786,Z2676⟩,⟨⟨Z442,Z3800,Z442,Z442⟩,(R u32 Z1174 32),Z1958,Z2797⟩,⟨⟨(R Z632 u69 69),Z3920,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1433,Z2253,(R u46 Z3178 46)⟩,⟨⟨Z845,Z4002,Z845,Z845⟩,(R u32 Z1589 32),(R u48 (R u46 Z2437 46) 48),Z3417⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3651,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1051 u69 69),Z4131,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1828,(R u120 Z2692 120)⟩,⟨⟨(R Z495 u27 27),Z3839,(R Z495 u27 27),(R Z495 u27 27)⟩,Z1280,(R u71 Z2000 71),(R u120 Z2836 120)⟩,⟨⟨(R Z682 u110 110),Z3940,(R Z682 u110 110),(R Z682 u110 110)⟩,(R (R Z1479 u89 89) u125 125),(R u105 Z2313 105),Z3247⟩,⟨⟨Z886,Z4022,Z886,Z886⟩,(R u65 Z1670 65),Z2548,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3495,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z897,Z4029,Z897,Z897⟩,(R u105 (R u65 Z1684 65) 105),(R Z2565 u58 58)⟩,⟨⟨(R u7 Z296 7),Z3658,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1063 6),Z4138,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1839,Z2703⟩,⟨⟨(R u91 Z506 91),Z3859,(R u91 Z506 91),(R u91 Z506 91)⟩,(R Z1294 u58 58),Z2011,(R u120 Z2841 120)⟩,⟨⟨(R u7 Z695 7),Z3945,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1484 32),(R u48 (R u46 Z2330 46) 48),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3545,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u91 Z942 91),Z4051,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1730,(R Z2615 u59 59)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3718,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1100 70),Z4167,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1880,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R Z553 u44 44),Z3881,(R Z553 u44 44),(R Z553 u44 44)⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R u121 (R u105 Z2109 105) 121),(R u120 Z2899 120)⟩,⟨⟨(R u71 Z732 71),Z3967,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1514,(R u48 Z2383 48),Z3331⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3593,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z978,Z4085,Z978,Z978⟩,Z1757,Z2655⟩,⟨⟨(R u65 Z405 65),Z3776,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1144 71),(R u46 (R u6 Z1920 6) 46),Z2784⟩,⟨⟨(R Z602 u5 5),Z3905,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u91 Z1405 91),(R (R Z2196 u41 41) u59 59),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨(R u1 Z800 1),Z3987,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1549,Z2419,Z3382⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3625,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1025 u5 5),Z4117,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1799,Z2681⟩,⟨⟨Z457,Z3810,Z457,Z457⟩,(R u57 Z1223 57),(R u7 Z1973 7),Z2819⟩,⟨⟨(R u6 Z644 6),Z3927,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1445,Z2264,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨Z858,Z4009,Z858,Z858⟩,(R (R u32 Z1610 32) u64 64),(R u57 Z2493 57),Z3427⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3505,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z911,Z4034,Z911,Z911⟩,Z1699,Z2583⟩,⟨⟨(R u71 Z302 71),Z3665,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1073 6),Z4150,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1848,Z2713⟩,⟨⟨(R u91 Z519 91),Z3863,(R u91 Z519 91),(R u91 Z519 91)⟩,Z1309,(R u120 Z2040 120),Z2846⟩,⟨⟨(R u7 Z703 7),Z3951,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1488,(R u46 Z2335 46),(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3553,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z954,Z4056,Z954,Z954⟩,Z1741,(R Z2619 u59 59)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3724,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1113 7),Z1886,Z2760⟩,⟨⟨Z567,Z3885,Z567,Z567⟩,(R u32 Z1386 32),(R (R (R Z2141 u41 41) u44 44) u58 58),(R u120 Z2906 120)⟩,⟨⟨(R u32 Z745 32),Z3973,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1526,(R u48 Z2387 48),Z3339⟩⟩,⟨⟨⟨Z164,Z3606,Z164,Z164⟩,⟨Z994,Z4102,Z994,Z994⟩,Z1768,Z2662⟩,⟨⟨Z424,Z3783,Z424,Z424⟩,(R u71 Z1152 71),(R u70 Z1935 70),Z2788⟩,⟨⟨Z616,Z3911,Z616,Z616⟩,Z1415,Z2203,Z3097⟩,⟨⟨(R u1 Z809 1),Z3993,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u91 Z1572 91),Z2424,Z3388⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3635,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1035,Z4122,Z1035,Z1035⟩,Z1815,(R u120 Z2685 120)⟩,⟨⟨Z466,Z3820,Z466,Z466⟩,(R u57 Z1235 57),(R u7 Z1978 7),Z2824⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3933,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,(R Z1453 u61 61),(R Z2271 u112 112),Z3231⟩,⟨⟨Z868,Z4013,Z868,Z868⟩,Z1640,(R u57 Z2502 57),Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3512,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z926 91),Z4039,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1707,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 Z310 71),Z3696,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1079,Z4155,Z1079,Z1079⟩,Z1852,(R Z2725 u61 61)⟩,⟨⟨Z530,Z3873,Z530,Z530⟩,(R (R Z1319 u89 89) u122 122),(R u121 (R u105 Z2093 105) 121),Z2858⟩,⟨⟨(R u71 Z717 71),Z3957,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1494 32),(R u48 (R u46 Z2341 46) 48),Z3319⟩⟩,⟨⟨⟨Z88,Z3563,Z88,Z88⟩,⟨Z964,Z4061,Z964,Z964⟩,Z1745,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u1 Z373 1),Z3756,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1122 7),(R Z1900 u69 69),Z2771⟩,⟨⟨Z577,Z3897,Z577,Z577⟩,Z1390,(R (R Z2169 u110 110) u122 122),(R u120 Z2910 120)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3977,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R Z1531 u96 96),(R u48 Z2392 48),Z3353⟩⟩,⟨⟨⟨Z190,Z3614,Z190,Z190⟩,⟨Z1002,Z4107,Z1002,Z1002⟩,Z1778,(R Z2673 u56 56)⟩,⟨⟨Z434,Z3789,Z434,Z434⟩,Z1158,(R u70 Z1947 70),(R u120 Z2793 120)⟩,⟨⟨Z625,Z3917,Z625,Z625⟩,(R Z1427 u96 96),(R Z2221 u123 123),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u65 Z824 65),Z3997,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u91 Z1578 91),(R Z2430 u112 112),Z3412⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3642,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1043,Z4127,Z1043,Z1043⟩,(R Z1824 u44 44),Z2689⟩,⟨⟨Z474,Z3833,Z474,Z474⟩,Z1274,(R u71 Z1994 71),(R u120 Z2833 120)⟩,⟨⟨(R u70 Z670 70),Z3937,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1468,(R u46 Z2278 46),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z880,Z4018,Z880,Z880⟩,(R u1 Z1653 1),Z2511,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3522,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z933 91),Z4045,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1721,Z2595⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3712,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1093 70),Z4160,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1869,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z548,Z3877,Z548,Z548⟩,(R u91 Z1356 91),(R u121 (R u105 Z2102 105) 121),(R u120 Z2890 120)⟩,⟨⟨(R u71 Z726 71),Z3961,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1500,(R u46 Z2346 46),Z3323⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3569,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z973,Z4080,Z973,Z973⟩,Z1749,Z2647⟩,⟨⟨(R Z391 u41 41),Z3762,(R Z391 u41 41),(R Z391 u41 41)⟩,(R u7 Z1129 7),Z1905,(R u120 Z2780 120)⟩,⟨⟨Z590,Z3901,Z590,Z590⟩,(R u32 Z1394 32),(R (R Z2192 u41 41) u44 44),Z3052⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3981,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u32 Z1537 32),Z2396,Z3375⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3618,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1006,Z4112,Z1006,Z1006⟩,Z1789,Z2677⟩,⟨⟨Z443,Z3801,Z443,Z443⟩,(R Z1186 u56 56),(R u7 Z1965 7),Z2804⟩,⟨⟨Z633,Z3921,Z633,Z633⟩,Z1434,Z2257,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z847,Z4003,Z847,Z847⟩,(R u32 Z1593 32),(R u48 (R u46 Z2439 46) 48),Z3418⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3652,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1053 u69 69),Z4133,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1830,Z2693⟩,⟨⟨(R Z498 u27 27),Z3840,(R Z498 u27 27),(R Z498 u27 27)⟩,Z1286,(R u71 Z2002 71),(R u120 Z2837 120)⟩,⟨⟨Z686,Z3941,Z686,Z686⟩,(R (R Z1480 u89 89) u125 125),(R u105 Z2315 105),Z3257⟩,⟨⟨Z889,Z4023,Z889,Z889⟩,(R u65 Z1673 65),Z2554,Z3477⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3498,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z898,Z4030,Z898,Z898⟩,Z1693,(R Z2566 u58 58)⟩,⟨⟨(R u7 Z297 7),Z3660,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1067 6),Z4139,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1840,Z2704⟩,⟨⟨(R u91 Z510 91),Z3860,(R u91 Z510 91),(R u91 Z510 91)⟩,(R Z1295 u58 58),(R u48 Z2016 48),Z2843⟩,⟨⟨(R u7 Z697 7),Z3946,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1485 32),(R u48 (R u46 Z2331 46) 48),Z3291⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3546,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z947,Z4052,Z947,Z947⟩,Z1731,(R Z2616 u59 59)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3719,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1102 70),Z1881,Z2753⟩,⟨⟨Z557,Z3882,Z557,Z557⟩,(R (R u91 Z1373 91) u123 123),(R u105 Z2112 105),(R u120 Z2900 120)⟩,⟨⟨Z735,Z3968,Z735,Z735⟩,Z1516,(R u48 Z2384 48),Z3333⟩⟩,⟨⟨⟨Z161,Z3598,Z161,Z161⟩,⟨Z981,Z4087,Z981,Z981⟩,Z1758,Z2656⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3778,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R u71 Z1146 71),(R u46 (R u6 Z1923 6) 46),Z2785⟩,⟨⟨(R Z604 u5 5),Z3906,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u91 Z1409 91),(R u105 Z2197 105),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨(R u1 Z802 1),Z3988,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1550,Z2420,Z3384⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3629,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1027 u5 5),Z4118,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1800,Z2682⟩,⟨⟨Z459,Z3811,Z459,Z459⟩,(R u57 Z1225 57),(R u7 Z1974 7),Z2820⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3928,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,(R Z1450 u61 61),Z2265,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨Z860,Z4010,Z860,Z860⟩,(R (R u32 Z1611 32) u64 64),(R u57 Z2496 57),Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3508,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z919 u27 27),Z4036,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1701,Z2586⟩,⟨⟨(R u71 Z303 71),Z3670,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1074 6),Z4151,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1849,(R Z2721 u61 61)⟩,⟨⟨Z522,Z3864,Z522,Z522⟩,(R Z1316 u89 89),(R u120 Z2043 120),Z2847⟩,⟨⟨(R u7 Z704 7),Z3952,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1490,(R u46 Z2337 46),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3555,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z957,Z4057,Z957,Z957⟩,Z1742,(R Z2620 u59 59)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3735,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1116 7),Z1890,Z2761⟩,⟨⟨Z574,Z3886,Z574,Z574⟩,(R u32 Z1387 32),(R u105 Z2145 105),(R u120 Z2907 120)⟩,⟨⟨(R u48 Z746 48),Z3974,(R u48 Z746 48),(R u48 Z746 48)⟩,(R Z1528 u96 96),(R u48 Z2388 48),Z3341⟩⟩,⟨⟨⟨Z187,Z3609,Z187,Z187⟩,⟨Z998,Z4103,Z998,Z998⟩,Z1769,Z2663⟩,⟨⟨Z425,Z3784,Z425,Z425⟩,(R u71 Z1153 71),(R u70 Z1938 70),(R u120 Z2790 120)⟩,⟨⟨Z618,Z3912,Z618,Z618⟩,Z1416,(R u105 Z2209 105),Z3098⟩,⟨⟨(R u1 Z811 1),Z3994,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u91 Z1573 91),Z2425,Z3390⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3637,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1037,Z4123,Z1037,Z1037⟩,(R Z1820 u44 44),(R u120 Z2686 120)⟩,⟨⟨Z469,Z3823,Z469,Z469⟩,(R Z1237 u27 27),(R u71 Z1988 71),(R Z2829 u56 56)⟩,⟨⟨(R u70 Z661 70),Z3934,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1456,(R Z2272 u112 112),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z873,Z4014,Z873,Z873⟩,(R u1 Z1644 1),(R u57 Z2503 57),Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3517,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z928,Z4041,Z928,Z928⟩,Z1710,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 Z311 71),Z3707,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1086 70),Z4156,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1860,(R Z2726 u61 61)⟩,⟨⟨Z532,Z3874,Z532,Z532⟩,(R (R Z1320 u89 89) u122 122),(R u121 (R u105 Z2096 105) 121),(R u120 Z2886 120)⟩,⟨⟨(R u71 Z720 71),Z3958,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1496 32),(R u48 (R u46 Z2342 46) 48),Z3320⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3564,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z967,Z4062,Z967,Z967⟩,Z1746,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u1 Z376 1),Z3758,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1124 7),(R Z1901 u69 69),(R Z2776 u56 56)⟩,⟨⟨Z578,Z3898,Z578,Z578⟩,Z1391,Z2170,(R u120 Z2911 120)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3978,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R Z1533 u96 96),Z2393,Z3359⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3615,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1003,Z4108,Z1003,Z1003⟩,Z1780,(R u120 Z2674 120)⟩,⟨⟨Z437,Z3791,Z437,Z437⟩,Z1163,(R u70 Z1950 70),(R u120 Z2794 120)⟩,⟨⟨(R Z627 u69 69),Z3918,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1428,Z2251,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u65 Z830 65),Z3998,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u91 Z1579 91),(R Z2431 u112 112),Z3413⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3645,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1045,Z4129,Z1045,Z1045⟩,(R Z1825 u44 44),(R u120 Z2690 120)⟩,⟨⟨Z478,Z3835,Z478,Z478⟩,Z1275,(R u71 Z1997 71),(R u120 Z2834 120)⟩,⟨⟨(R u70 Z673 70),Z3938,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1476 u89 89) u125 125),(R u46 Z2285 46),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z882,Z4020,Z882,Z882⟩,(R u1 Z1656 1),Z2541,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3524,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z935 91),Z4046,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1722,Z2600⟩,⟨⟨Z315,Z3713,Z315,Z315⟩,⟨(R u70 Z1095 70),Z4161,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1874 u5 5),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z550 u44 44),Z3878,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u91 Z1365 91),(R u121 (R u105 Z2104 105) 121),(R u120 Z2891 120)⟩,⟨⟨(R u71 Z727 71),Z3962,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1506,(R u46 Z2348 46),Z3325⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3570,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z975,Z4081,Z975,Z975⟩,Z1751,Z2649⟩,⟨⟨(R u65 Z396 65),Z3763,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1130 7),(R u6 Z1912 6),(R u120 Z2781 120)⟩,⟨⟨Z596,Z3902,Z596,Z596⟩,Z1395,(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z792,Z3982,Z792,Z792⟩,(R u32 Z1538 32),Z2398,Z3376⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3619,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1013,Z4113,Z1013,Z1013⟩,Z1794,(R u120 Z2678 120)⟩,⟨⟨Z446,Z3803,Z446,Z446⟩,(R u120 Z1196 120),(R u7 Z1967 7),Z2806⟩,⟨⟨(R u6 Z635 6),Z3922,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1436,Z2258,Z3199⟩,⟨⟨Z849,Z4004,Z849,Z849⟩,(R u32 Z1595 32),(R u48 (R u46 Z2450 46) 48),Z3422⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3653,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z1054 u69 69),Z4134,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1832,Z2697⟩,⟨⟨(R Z499 u27 27),Z3841,(R Z499 u27 27),(R Z499 u27 27)⟩,(R Z1291 u58 58),(R u71 Z2003 71),(R u120 Z2838 120)⟩,⟨⟨(R u7 Z688 7),Z3942,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1481,Z2317,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z892,Z4025,Z892,Z892⟩,(R u105 (R u65 Z1675 65) 105),Z2557,Z3488⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2441140 ok2441140)
