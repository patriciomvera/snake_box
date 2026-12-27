import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2466244 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3318163) (lf 286739) (lf 286739)) (lf 127005875314855) (lf 1597507) (lf 140202699579551)) (node (node (lf 3422773267) (lf 14630469649) (lf 3422773267) (lf 3422773267)) (lf 12684992677) (lf 43985364631560) (lf 131407277777095)) (node (node (lf 101715094462613) (lf 14631305306) (lf 101715094462613) (lf 101715094462613)) (lf 103366241058964) (lf 16040730831) (lf 1135037413930598572)) (node (lf 8191210140627843104918) (lf 68723570860085) (lf 119311441666201) (lf 1148553160883421374))) (node (node (node (lf 1220741) (lf 12214902838) (lf 1220741) (lf 1220741)) (lf 252227970163572744) (lf 46734412161093) (lf 6778806307)) (node (node (lf 83417800140907063963435012) (lf 17046896664) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11879702699) (lf 8560262142083443753096) (lf 128108608430249)) (node (node (lf 50029859659795) (lf 125358553464916) (lf 50029859659795) (lf 50029859659795)) (lf 1107986675685179542) (lf 5839167571) (lf 140203773452495)) (node (lf 3422871587) (lf 106115557138589) (lf 121510733373595) (lf 3350935))) (node (node (node (lf 7379382255801213173892) (lf 16643981317) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 10994736874783114616866) (lf 8412634141899923931268) (lf 8634112179769926238370)) (node (node (lf 7822230220957885309060) (lf 109963242962996) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 106114751783081) (lf 981897982156300482) (lf 130307900334283)) (node (node (lf 1286173) (lf 126459138850916) (lf 1286173) (lf 1286173)) (lf 106115288719529) (lf 46734747664404) (lf 6577340466)) (node (lf 55528894308389) (lf 1432179320012783646) (lf 14832853205) (lf 3277079))) (node (node (node (lf 1695903) (lf 14362001415) (lf 1695903) (lf 1695903)) (lf 1417261) (lf 118211393167559) (lf 1062977070778040484)) (node (node (lf 118208171532435) (lf 136351656640566) (lf 118208171532435) (lf 118208171532435)) (lf 31339638579221) (lf 15906513101) (lf 59930565189709)) (node (lf 4228128799) (lf 279256166205636650) (lf 47834259308566) (lf 136905775456441)) (node (lf 8412526037914533249156) (lf 7084410014100092207262) (lf 1576312102422429726) (lf 3277117)))) (node (node (node (node (lf 1335431) (lf 3309935) (lf 1335431) (lf 1335431)) (lf 127005875364007) (lf 6644359235) (lf 1827033)) (node (node (lf 10403094675) (lf 92369177608216) (lf 10403094675) (lf 10403094675)) (lf 1433647) (lf 114912455614601) (lf 128108608413863)) (node (node (lf 101715631349909) (lf 16644571256) (lf 101715631349909) (lf 101715631349909)) (lf 34638307581975) (lf 14966972615) (lf 7449960551)) (node (lf 12953329823) (lf 68723570810909) (lf 119311307448473) (lf 17114800321))) (node (node (node (lf 188423) (lf 1572997) (lf 188423) (lf 188423)) (lf 128105521160357) (lf 97926681079912863791333380) (lf 7181459523)) (node (node (lf 99516071190675) (lf 12886278184) (lf 99516071190675) (lf 99516071190675)) (lf 11745452199) (lf 58829979607107) (lf 136904835670185)) (node (node (lf 102815008792731) (lf 138552693194836) (lf 102815008792731) (lf 102815008792731)) (lf 66524279136309) (lf 6107619411) (lf 1076488969238724782)) (node (lf 11476967587) (lf 139100905971885) (lf 999920078253801626) (lf 3244301))) (node (node (node (lf 1679517) (lf 2080773) (lf 1679517) (lf 1679517)) (lf 102815948431523) (lf 1630279) (lf 59380406698052)) (node (node (lf 47830836387863) (lf 128654940913716) (lf 47830836387863) (lf 47830836387863)) (lf 3691421747) (lf 6241755211) (lf 131407411765419)) (node (node (lf 6241624093) (lf 17047519332) (lf 6241624093) (lf 6241624093)) (lf 106115288703129) (lf 119311307415701) (lf 16712130791)) (node (lf 95119098552483) (lf 140200686117051) (lf 121510733455565) (lf 3277089))) (node (node (node (lf 270353) (lf 15704580202) (lf 270353) (lf 270353)) (lf 3288703013) (lf 127007486173379) (lf 1892455)) (node (node (lf 7895918115861830975622) (lf 109963645616186) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 33538930286629) (lf 8707854109071898132676) (lf 7315693645)) (node (lf 6375596059) (lf 105016045559979) (lf 122609976533143) (lf 8389492796)) (node (lf 30239724216359) (lf 9371810785588483047582) (lf 14967070879) (lf 3350935)))) (node (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (lf 8486322024707295297670) (lf 15235326147) (lf 1810641)) (node (node (lf 29138736029715) (lf 12886147096) (lf 29138736029715) (lf 29138736029715)) (lf 7449485359) (lf 128107668906181) (lf 9076870068535266394310)) (node (node (lf 7969714099905612644488) (lf 117661166649416) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 279253966913847318) (lf 1712209) (lf 7449927727)) (node (lf 12953329817) (lf 106115557187741) (lf 51133398278219) (lf 2040001))) (node (node (node (lf 1237127) (lf 14362001413) (lf 1237127) (lf 1237127)) (lf 8560118009301034123428) (lf 117111747289283) (lf 15772459235)) (node (node (lf 117110136283283) (lf 126455112319016) (lf 117110136283283) (lf 117110136283283)) (lf 16040452263) (lf 129206509478091) (lf 1117020815994978472)) (node (node (lf 120409073885339) (lf 126458199326806) (lf 120409073885339) (lf 120409073885339)) (lf 31339638497305) (lf 6107586579) (lf 7315529777)) (node (lf 15235113123) (lf 9298023808194401697948) (lf 51133398294605) (lf 3162383))) (node (node (node (lf 385055) (lf 11275395112) (lf 385055) (lf 385055)) (lf 129204361715875) (lf 56630687899719) (lf 130307766132963)) (node (node (lf 84022336846697872777953286) (lf 102266795671606) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3959873587) (lf 6241755205) (lf 1071986469458493610)) (node (node (lf 14832345243) (lf 136355146301546) (lf 14832345243) (lf 14832345243)) (lf 9150449853405433594024) (lf 120960776315028) (lf 17114783927)) (node (lf 125905692565667) (lf 140200686117039) (lf 139103053766813) (lf 3162407))) (node (node (node (lf 1319057) (lf 2080903) (lf 1319057) (lf 1319057)) (lf 7315234853) (lf 8486430125394151096454) (lf 60480052543558)) (node (node (lf 13745439023113) (lf 126456320278586) (lf 13745439023113) (lf 13745439023113)) (lf 252230719546621972) (lf 7449747535) (lf 68726792429645)) (node (lf 10805829787) (lf 104466222637226) (lf 1108004270018969750) (lf 17114783967)) (node (lf 56628540203047) (lf 12953575609) (lf 17114587343) (lf 3227975)))) (node (node (node (node (lf 172037) (lf 11275378728) (lf 172037) (lf 172037)) (lf 26940786647049) (lf 1613893) (lf 1859683)) (node (node (lf 29139004497941) (lf 125354526933016) (lf 29139004497941) (lf 29139004497941)) (lf 4228243495) (lf 7969930299079227113608) (lf 9076870068535266164902)) (node (node (lf 7969822190145161560200) (lf 138551887888456) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 135802505322663) (lf 114912858317001) (lf 131407411994831)) (node (lf 2885984291) (lf 139100906021045) (lf 414381199000682522) (lf 3195139))) (node (node (node (lf 79790579942186610048679940) (lf 15435874309) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8560118009301034107016) (lf 125907840344261) (lf 15504007363)) (node (node (lf 117110136348821) (lf 17047027752) (lf 117110136348821) (lf 117110136348821)) (lf 3288719401) (lf 120410416439491) (lf 495455339820105770)) (node (node (lf 120409073868947) (lf 17047404630) (lf 120409073868947) (lf 120409073868947)) (lf 11511025036863824265240) (lf 46734814781461) (lf 7248412720)) (node (lf 55528088969251) (lf 1564735) (lf 68725718605853) (lf 3326223))) (node (node (node (lf 1302663) (lf 1572871) (lf 1302663) (lf 1302663)) (lf 1053937981860438178) (lf 98531217785703672605851654) (lf 130307766132901)) (node (node (lf 100615985504407) (lf 117659958689846) (lf 100615985504407) (lf 100615985504407)) (lf 3959840787) (lf 13758980293) (lf 7315742821)) (node (node (lf 14832607389) (lf 17047683192) (lf 14832607389) (lf 14832607389)) (lf 1531963) (lf 1761367) (lf 9372063017957162926262)) (node (lf 125906229469349) (lf 140200551866543) (lf 9298154428528259072156) (lf 3309867))) (node (node (node (lf 1543675923) (lf 1572881) (lf 1543675923) (lf 1543675923)) (lf 12684992683) (lf 1646665) (lf 131407277777123)) (node (node (lf 252219172996694024) (lf 17047175226) (lf 252219172996694024) (lf 252219172996694024)) (lf 103915996881045) (lf 7449862223) (lf 130307900350637)) (node (lf 14966579355) (lf 104466155389082) (lf 119311441764553) (lf 17114587327)) (node (lf 100616656707747) (lf 12953526449) (lf 122610245099679) (lf 3342673))))) (node (node (node (node (node (lf 548883) (lf 3228003) (lf 548883) (lf 548883)) (lf 100617059360931) (lf 4765294659) (lf 14967087313)) (node (node (lf 5570256915) (lf 15435874321) (lf 5570256915) (lf 5570256915)) (lf 15906218149) (lf 43985364615176) (lf 131407277777063)) (node (node (lf 119307280507017) (lf 15302393956) (lf 119307280507017) (lf 119307280507017)) (lf 846777897163456660) (lf 13893198023) (lf 1135037413930401964)) (node (lf 1297054836638056464) (lf 68723570860077) (lf 14564368585) (lf 2089213))) (node (node (node (lf 1351813) (lf 12482723845) (lf 1351813) (lf 1351813)) (lf 97318121824421) (lf 55530505183301) (lf 7181492323)) (node (node (lf 83418980732527781374738436) (lf 98967321215016) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11879702695) (lf 1663051) (lf 136904835899593)) (node (node (lf 50031738707987) (lf 126458065109076) (lf 50031738707987) (lf 50031738707987)) (lf 1107989974220062870) (lf 6107603027) (lf 140203773452463)) (node (lf 6644097059) (lf 139101174472885) (lf 122610245001371) (lf 3178761))) (node (node (node (lf 7379454313395251101828) (lf 16644087928) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 10994736881380184383522) (lf 8412670170696942895236) (lf 1876069)) (node (node (lf 1237015) (lf 117659824472116) (lf 1237015) (lf 1237015)) (lf 106114751766697) (lf 1053955576194228418) (lf 130307900334251)) (node (node (lf 6241361947) (lf 128658162139236) (lf 6241361947) (lf 6241361947)) (lf 106115288719513) (lf 414377900465750036) (lf 2023651)) (node (lf 55528894341157) (lf 106115691405495) (lf 14832853197) (lf 3162395))) (node (node (node (lf 1695919) (lf 14362402902) (lf 1695919) (lf 1695919)) (lf 3020251173) (lf 127007486189767) (lf 1044961022799544484)) (node (node (lf 118209782145171) (lf 138550679928886) (lf 118209782145171) (lf 118209782145171)) (lf 33538661834789) (lf 14832738501) (lf 59930565189677)) (node (lf 6375612447) (lf 279256166205636634) (lf 51682885550102) (lf 2072701)) (node (lf 8412526040113757855876) (lf 9371810785588751548590) (lf 14967070935) (lf 3162431)))) (node (node (node (node (lf 1597575) (lf 3342703) (lf 1597575) (lf 1597575)) (lf 6715398561535624495238) (lf 6644392003) (lf 1827025)) (node (node (lf 10403111059) (lf 98966247473176) (lf 10403111059) (lf 10403111059)) (lf 3288719403) (lf 128106595147913) (lf 131407143526567)) (node (node (lf 119307280490633) (lf 16913006716) (lf 119307280490633) (lf 119307280490633)) (lf 279253966913945638) (lf 16040714439) (lf 7449960527)) (node (lf 106113677893785) (lf 11658617006051033448476) (lf 14564270233) (lf 2089153))) (node (node (node (lf 319495) (lf 13422862408) (lf 319495) (lf 319495)) (lf 128105521225897) (lf 112713432342723) (lf 7181459491)) (node (node (lf 117108257235091) (lf 116559507521576) (lf 117108257235091) (lf 117108257235091)) (lf 12819226795) (lf 12175256455500821782594) (lf 1117020816129425608)) (node (node (lf 120407194837147) (lf 17047388244) (lf 120407194837147) (lf 120407194837147)) (lf 31339772715033) (lf 5839151171) (lf 1144045712696787118)) (node (lf 15235063971) (lf 139100905971869) (lf 120960977551514) (lf 3260685))) (node (node (node (lf 1679533) (lf 2080901) (lf 1679533) (lf 1679533)) (lf 129204227498147) (lf 47833655337027) (lf 59380406698020)) (node (node (lf 47832447000599) (lf 136351522422836) (lf 47832447000599) (lf 47832447000599)) (lf 3959857203) (lf 5436448837) (lf 129207851638955)) (node (node (lf 10805813403) (lf 128658296356966) (lf 10805813403) (lf 10805813403)) (lf 136902151184565) (lf 121510330671253) (lf 16712130743)) (node (lf 99517145063587) (lf 106115691372719) (lf 139103053766869) (lf 3178789))) (node (node (node (lf 401425) (lf 16644104312) (lf 401425) (lf 401425)) (lf 4094042157) (lf 127008023044291) (lf 61029808365639)) (node (node (lf 7896026205551489900678) (lf 116560715481146) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 31339638464533) (lf 1695823) (lf 7315693613)) (node (lf 4228112407) (lf 105016045559963) (lf 1108007568621101254) (lf 8389361724)) (node (lf 56628003282983) (lf 9371806279240076607646) (lf 14967038159) (lf 3227973)))) (node (node (node (node (lf 873787397950718084) (lf 1105925) (lf 873787397950718084) (lf 873787397950718084)) (lf 1384489) (lf 13624729795) (lf 1777873)) (node (node (lf 46730922074131) (lf 109961363914776) (lf 46730922074131) (lf 46730922074131)) (lf 3154468903) (lf 128106595131529) (lf 9076870068535266394278)) (node (node (lf 7969822190145161576596) (lf 125357748158536) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 279253416822489110) (lf 5436465225) (lf 61030076833839)) (node (lf 7084274890716363292816) (lf 139101174472891) (lf 51133398278171) (lf 139654890193088))) (node (node (node (lf 1368199) (lf 14362386518) (lf 1368199) (lf 1368199)) (lf 8560081976655523119240) (lf 125907840311491) (lf 15369789635)) (node (node (lf 99516339658901) (lf 128654135607336) (lf 99516339658901) (lf 99516339658901)) (lf 16040583343) (lf 120410282221763) (lf 1925227)) (node (node (lf 102815008776339) (lf 128657222615126) (lf 102815008776339) (lf 102815008776339)) (lf 66524279119913) (lf 1744981) (lf 7382859856)) (node (lf 1017906985415508131) (lf 9298023808194401632412) (lf 68725718605909) (lf 3211535))) (node (node (node (lf 647199) (lf 12080701492) (lf 647199) (lf 647199)) (lf 129205167055019) (lf 56630687883331) (lf 128108474425541)) (node (node (lf 87421443301523) (lf 12886392886) (lf 87421443301523) (lf 87421443301523)) (lf 3691405347) (lf 7315497029) (lf 1062978719843958954)) (node (node (lf 10805813397) (lf 138554169589866) (lf 10805813397) (lf 10805813397)) (lf 9150418326558640242840) (lf 118761551593620) (lf 16577781975)) (node (lf 125906229436579) (lf 105015911309487) (lf 14832804045) (lf 3227943))) (node (node (node (lf 1450129) (lf 10201735192) (lf 1450129) (lf 1450129)) (lf 7315365933) (lf 8486466154191170060422) (lf 60480052543526)) (node (node (lf 31337759301653) (lf 128655343566906) (lf 31337759301653) (lf 31337759301653)) (lf 270245118056103956) (lf 6375989323) (lf 68726792429613)) (node (lf 10805829783) (lf 104466222637210) (lf 9076798002144061472918) (lf 17114783935)) (node (lf 88858040197222780681601030) (lf 12953575585) (lf 17114587295) (lf 3162443)))) (node (node (node (node (lf 303109) (lf 12080021509) (lf 303109) (lf 303109)) (lf 252227970163589156) (lf 46734143692867) (lf 6913040483)) (node (node (lf 46731190542357) (lf 128653061865496) (lf 46731190542357) (lf 46731190542357)) (lf 7449468967) (lf 8560226109437932765320) (lf 9076870067985174806694)) (node (node (lf 1269787) (lf 17047289928) (lf 1269787) (lf 1269787)) (lf 855785096552431766) (lf 14027448521) (lf 131407411994799)) (node (lf 3422855203) (lf 139100906021037) (lf 423388398255423514) (lf 3219847))) (node (node (node (lf 79791760533807327459983364) (lf 15436128358) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1400875) (lf 125908377215173) (lf 15504007331)) (node (node (lf 6641530511650192507012) (lf 100067638165556) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3288703017) (lf 129206509461699) (lf 486447590205374506)) (node (node (lf 837756402579759250) (lf 125358956118106) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288719541) (lf 51132995510293) (lf 811091)) (node (lf 55528894275619) (lf 34638576148527) (lf 68725718556749) (lf 3227925))) (node (node (node (lf 1433735) (lf 1572999) (lf 1433735) (lf 1433735)) (lf 1053944579064430763) (lf 113812943986883) (lf 128108474179749)) (node (node (lf 118208171548823) (lf 125356540198966) (lf 118208171548823) (lf 118208171548823)) (lf 1482805) (lf 14832738507) (lf 8389501035)) (node (node (lf 8117414157133615939732) (lf 17047715964) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 34638710399003) (lf 47834326425623) (lf 2039929)) (node (lf 125906229502117) (lf 140200551866527) (lf 1826911) (lf 3178801))) (node (node (node (lf 1812111379) (lf 1573009) (lf 1812111379) (lf 1812111379)) (lf 15906218155) (lf 44535120453641) (lf 128108608643271)) (node (node (lf 252219172996677640) (lf 13423345736) (lf 252219172996677640) (lf 252219172996677640)) (lf 103366442524836) (lf 14027448523) (lf 139104127639757)) (node (lf 12819095703) (lf 1548349) (lf 119311441764505) (lf 140204310388927)) (node (lf 127004935774371) (lf 12953526433) (lf 140202699612367) (lf 3277149))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3162479) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005338427555) (lf 5570601027) (lf 1827037)) (node (node (lf 3025491222364862709779) (lf 2080785) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 15906349229) (lf 114912455614661) (lf 135805324288199)) (node (node (lf 119309428007063) (lf 15436611686) (lf 119309428007063) (lf 119309428007063)) (lf 1499191) (lf 14966972619) (lf 1135037413527748780)) (node (lf 106113677910169) (lf 68723570860061) (lf 16711885013) (lf 17114833089))) (node (node (node (lf 1613957) (lf 12483338298) (lf 1613957) (lf 1613957)) (lf 128105521160359) (lf 55531042054213) (lf 6913024067)) (node (node (lf 83418980840616371454885892) (lf 100066832859176) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12819243183) (lf 58829979623499) (lf 136904835899561)) (node (node (lf 10404224882845128286226) (lf 128657088397396) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1515577) (lf 5704933443) (lf 1144045712696983758)) (node (lf 6644129827) (lf 139101174472877) (lf 122060556427466) (lf 3178765))) (node (node (node (lf 9887797121271134814212) (lf 16912449541) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 102816082665643) (lf 8412670172895966150788) (lf 59930162520101)) (node (node (lf 30238247673875) (lf 125356405981236) (lf 30238247673875) (lf 30238247673875)) (lf 797232803100295312) (lf 1053962173398221003) (lf 130307900137643)) (node (node (lf 4093878293) (lf 136354743648356) (lf 4093878293) (lf 4093878293)) (lf 101717107875993) (lf 50583239688212) (lf 2015458)) (node (lf 88253503491431971867082756) (lf 106115691405487) (lf 16980353243) (lf 3277083))) (node (node (node (lf 927837191354318982) (lf 15301927012) (lf 927837191354318982) (lf 927837191354318982)) (lf 4094009387) (lf 127008023060679) (lf 1062975421309026468)) (node (node (lf 118209782210711) (lf 17047142454) (lf 118209782210711) (lf 118209782210711)) (lf 33538661834773) (lf 15906480325) (lf 68726792478797)) (node (lf 2080595991) (lf 270248416591036442) (lf 122610110881991) (lf 68726792364093)) (node (lf 1368103) (lf 9371810785588751548574) (lf 14967070927) (lf 3211583)))) (node (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (lf 8486285992611741450374) (lf 13356277955) (lf 1826977)) (node (node (lf 84672462880915) (lf 100065759117336) (lf 84672462880915) (lf 84672462880915)) (lf 3288719399) (lf 128107132035269) (lf 135805726941383)) (node (node (lf 119309428007061) (lf 2080960) (lf 119309428007061) (lf 119309428007061)) (lf 279253966913945622) (lf 16040845519) (lf 7449960495)) (node (lf 10805813401) (lf 106115557187765) (lf 9150562459341049888920) (lf 2072825))) (node (node (node (lf 581639) (lf 14227767301) (lf 581639) (lf 581639)) (lf 128104984289417) (lf 117111478853827) (lf 106993846205060452603936802)) (node (node (lf 99516339626131) (lf 119858042454056) (lf 99516339626131) (lf 99516339626131)) (lf 16040452267) (lf 12175328513094859710530) (lf 1117020816129425576)) (node (node (lf 102814874558611) (lf 119861129461846) (lf 102814874558611) (lf 102814874558611)) (lf 66524279136297) (lf 5839151123) (lf 1144045712428351662)) (node (lf 11476983971) (lf 7084401006900703232156) (lf 122060489179290) (lf 3293453))) (node (node (node (lf 918828892453732484) (lf 1105937) (lf 918828892453732484) (lf 918828892453732484)) (lf 129205167038635) (lf 47834058006599) (lf 55531914428452)) (node (node (lf 47832446984211) (lf 138550545711156) (lf 47832446984211) (lf 47832446984211)) (lf 3557187619) (lf 6241787981) (lf 1071986469458690250)) (node (node (lf 10537361557) (lf 138553901154406) (lf 10537361557) (lf 10537361557)) (lf 101716973658265) (lf 120960776315076) (lf 17114783975)) (node (lf 125905424130211) (lf 106115691372703) (lf 121510733455517) (lf 3227941))) (node (node (node (lf 663569) (lf 16912539772) (lf 663569) (lf 663569)) (lf 7315267629) (lf 127008023109831) (lf 56631493189671)) (node (node (lf 7896026205551422750854) (lf 117660227125306) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 270246767524986916) (lf 5436465223) (lf 8389501005)) (node (lf 6375596055) (lf 103916399583387) (lf 999917878962077846) (lf 139104060407996)) (node (lf 56628540153895) (lf 106115691421881) (lf 17114587351) (lf 3342661)))) (node (node (node (node (lf 1089541) (lf 1089553) (lf 1089541) (lf 1089541)) (lf 26940786663461) (lf 15235342531) (lf 1777825)) (node (node (lf 46731190509587) (lf 116558433779736) (lf 46731190509587) (lf 46731190509587)) (lf 4228243499) (lf 128107132035209) (lf 8781695141208057757862)) (node (node (lf 7969822186296669536392) (lf 126457259802696) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 135802505339063) (lf 5436448841) (lf 13503516619794991923246)) (node (lf 1335331) (lf 103916399665325) (lf 423388948615282762) (lf 3162371))) (node (node (node (lf 1630343) (lf 15301640197) (lf 1630343) (lf 1630343)) (lf 8560118005452542083208) (lf 125908377182403) (lf 15369789603)) (node (node (lf 117108525703317) (lf 136350717116456) (lf 117108525703317) (lf 117108525703317)) (lf 8781505959783715651750) (lf 129206375243971) (lf 59930565173291)) (node (node (lf 120407194820755) (lf 136353804124246) (lf 120407194820755) (lf 120407194820755)) (lf 66524279119897) (lf 51132995625029) (lf 7382859824)) (node (lf 1351717) (lf 9298010295745849426076) (lf 51133398294557) (lf 3244303))) (node (node (node (lf 647215) (lf 12214919222) (lf 647215) (lf 647215)) (lf 129205167022243) (lf 56630687948871) (lf 125909316706469)) (node (node (lf 100615582834835) (lf 109963377180726) (lf 100615582834835) (lf 100615582834835)) (lf 3691405331) (lf 7315628109) (lf 1071985919098699946)) (node (node (lf 12684861589) (lf 17047568490) (lf 12684861589) (lf 12684861589)) (lf 9150449853405433495704) (lf 120960574849172) (lf 16577781943)) (node (lf 99517413531813) (lf 105015911309471) (lf 16980353237) (lf 3162411))) (node (node (node (lf 1712273) (lf 12080783412) (lf 1712273) (lf 1712273)) (lf 11879686315) (lf 8486466157489772093574) (lf 56631426072614)) (node (node (lf 252219172996694036) (lf 136351925076026) (lf 252219172996694036) (lf 252219172996694036)) (lf 103916265447589) (lf 6375989319) (lf 139104127639781)) (node (lf 10671579287) (lf 855787295844155546) (lf 1108007568553853078) (lf 17114718431)) (node (lf 88859811084653856798556166) (lf 12953559225) (lf 122610245099727) (lf 3342667)))) (node (node (node (node (lf 565253) (lf 12080685108) (lf 565253) (lf 565253)) (lf 252224121671548936) (lf 55530236715075) (lf 7181475939)) (node (node (lf 46732801155093) (lf 136349643374616) (lf 46732801155093) (lf 46732801155093)) (lf 7449600047) (lf 8560262138234951729288) (lf 128108608659657)) (node (node (lf 32437539397651) (lf 117661971955796) (lf 32437539397651) (lf 32437539397651)) (lf 1107989974287311014) (lf 14027432137) (lf 140203773485263)) (node (lf 6644080675) (lf 139100906021021) (lf 122610379350219) (lf 3227907))) (node (node (node (lf 110512261243017) (lf 15704342533) (lf 110512261243017) (lf 110512261243017)) (lf 58827831861283) (lf 125908377247941) (lf 15772442819)) (node (node (lf 7822122132367603810436) (lf 102266661453876) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11215841098488869093392) (lf 129207314800843) (lf 131407546245323)) (node (node (lf 981871590655615122) (lf 128657491050586) (lf 981871590655615122) (lf 981871590655615122)) (lf 101717107974313) (lf 50583239802948) (lf 811059)) (node (lf 29140078370853) (lf 34638576148511) (lf 68725718556701) (lf 3277077))) (node (node (node (lf 1695879) (lf 13422878792) (lf 1695879) (lf 1695879)) (lf 1053944578930204834) (lf 118210990497987) (lf 130307497435301)) (node (node (lf 118209782161559) (lf 126456051843126) (lf 118209782161559) (lf 118209782161559)) (lf 33538930286643) (lf 15906480331) (lf 7315742797)) (node (lf 1302559) (lf 33539064487979) (lf 51682885648454) (lf 16712130793)) (node (lf 6641602578041397330052) (lf 140200551833775) (lf 52232909938767) (lf 3211569))) (node (node (node (lf 3422724115) (lf 13422362641) (lf 3422724115) (lf 3422724115)) (lf 12685025453) (lf 43985364631620) (lf 128108608643239)) (node (node (lf 88520954929301) (lf 14228652116) (lf 88520954929301) (lf 88520954929301)) (lf 103366442524820) (lf 14027448519) (lf 139104127639725)) (node (lf 14966579351) (lf 33539064504365) (lf 14564384969) (lf 140204310257855)) (node (lf 100617059377319) (lf 12953460897) (lf 140202699612319) (lf 3162463))))) (node (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (lf 127005875298467) (lf 6644342851) (lf 14967054545)) (node (node (lf 10134659219) (lf 2080913) (lf 10134659219) (lf 10134659219)) (lf 8707709976289488486564) (lf 128106595147973) (lf 135805324288167)) (node (node (lf 88520954912905) (lf 15705047146) (lf 88520954912905) (lf 88520954912905)) (lf 30239992635415) (lf 16040714443) (lf 1957999)) (node (lf 10805829785) (lf 68723570810925) (lf 14564368537) (lf 2089209))) (node (node (node (lf 73735) (lf 1572869) (lf 73735) (lf 73735)) (lf 128104984289445) (lf 55531042086981) (lf 6913024035)) (node (node (lf 86321931657363) (lf 102265856147496) (lf 86321931657363) (lf 86321931657363)) (lf 16040468655) (lf 58829979639883) (lf 128108474212521)) (node (node (lf 10404368998033204142098) (lf 136353669906516) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339772813337) (lf 5704933395) (lf 1144045712696983726)) (node (lf 11208532131) (lf 139101174472861) (lf 122060556427418) (lf 3195149))) (node (node (node (lf 1417373) (lf 16912523388) (lf 1417373) (lf 1417373)) (lf 129204361732267) (lf 8412670172896167501956) (lf 55531981545509)) (node (node (lf 30238650343447) (lf 126455917625396) (lf 30238650343447) (lf 30238650343447)) (lf 864788446912512144) (lf 1679437) (lf 131407411962059)) (node (node (lf 6241361941) (lf 138553766936676) (lf 6241361941) (lf 6241361941)) (lf 106115288703145) (lf 121510599237829) (lf 17114800375)) (node (lf 88255274378863047984037892) (lf 106115691405471) (lf 14832853149) (lf 3211553))) (node (node (node (lf 139273) (lf 15436144742) (lf 139273) (lf 139273)) (lf 7315234859) (lf 118211393151171) (lf 1062977070777794724)) (node (node (lf 6715326495144419672198) (lf 12886425658) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 29140480991253) (lf 15906611405) (lf 8389501029)) (node (lf 4228112411) (lf 279255615845777434) (lf 135804653084887) (lf 8389492828)) (node (lf 56627600613411) (lf 9371810785588751483038) (lf 17114587355) (lf 3277119)))) (node (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (lf 8486322024707362447494) (lf 13624713411) (lf 1810649)) (node (node (lf 1220629) (lf 102264782405656) (lf 1220629) (lf 1220629)) (lf 4228259887) (lf 114912455598217) (lf 135805726941351)) (node (node (lf 6789122479188201341064) (lf 116561655005256) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 252231819058266134) (lf 8781650092566125297862) (lf 7449927759)) (node (lf 12953329821) (lf 106115557187757) (lf 1794139) (lf 2072769))) (node (node (node (lf 1122439) (lf 14228168788) (lf 1122439) (lf 1122439)) (lf 6789194545579406164104) (lf 125907571876035) (lf 15504023779)) (node (node (lf 117108525670547) (lf 125355600674856) (lf 117108525670547) (lf 117108525670547)) (lf 12819226791) (lf 120410416455883) (lf 1117020816129196200)) (node (node (lf 120407060603027) (lf 125358687682646) (lf 120407060603027) (lf 120407060603027)) (lf 66524279136281) (lf 6107586627) (lf 7449976913)) (node (lf 15235080355) (lf 9298023808194401697964) (lf 1810525) (lf 3326221))) (node (node (node (lf 253959) (lf 10201653272) (lf 253959) (lf 253959)) (lf 102816082649251) (lf 56630151028807) (lf 59380406452260)) (node (node (lf 47832447049751) (lf 17047126068) (lf 47832447049751) (lf 47832447049751)) (lf 3557187603) (lf 7315529805) (lf 1071986469458690218)) (node (node (lf 12684861595) (lf 17047535718) (lf 12684861595) (lf 12684861595)) (lf 106115288604825) (lf 990910679573102740) (lf 17114783959)) (node (lf 99517413499043) (lf 140200686117047) (lf 139103053766861) (lf 3309861))) (node (node (node (lf 1187977) (lf 2080775) (lf 1187977) (lf 1187977)) (lf 4094009381) (lf 7896134315035445444742) (lf 61029808136231)) (node (node (lf 1253401) (lf 125356808634426) (lf 1253401) (lf 1253401)) (lf 270246767524986900) (lf 6376005711) (lf 8389500973)) (node (lf 6375858207) (lf 105015911211163) (lf 1108007568621101206) (lf 17114783983)) (node (lf 56628540137507) (lf 12953575613) (lf 14967038111) (lf 3211591)))) (node (node (node (node (lf 73733) (lf 10201636888) (lf 73733) (lf 73733)) (lf 31339370061861) (lf 1017924579749298371) (lf 999920078052524192)) (node (node (lf 46732801122323) (lf 117657945423896) (lf 46732801122323) (lf 46732801122323)) (lf 7449468971) (lf 8560262142083443769540) (lf 9076843046387410583718)) (node (node (lf 7969822190145161576584) (lf 128656283091016) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015642742935) (lf 12396576851988690042896) (lf 140203773485287)) (node (lf 2617548835) (lf 103916399665309) (lf 423388948615282714) (lf 3187075))) (node (node (node (lf 40134926082057) (lf 15301910628) (lf 40134926082057) (lf 40134926082057)) (lf 8560118009301034123400) (lf 117111747322053) (lf 15772475619)) (node (node (lf 117110136316053) (lf 138549740404776) (lf 117110136316053) (lf 117110136316053)) (lf 1450033) (lf 129207314784459) (lf 495455339820105802)) (node (node (lf 120409073901723) (lf 138552827412566) (lf 120409073901723) (lf 120409073901723)) (lf 66524279021593) (lf 51132995624981) (lf 7382630448)) (node (lf 29139809902627) (lf 9298023808193998979228) (lf 68725718605901) (lf 3260687))) (node (node (node (lf 9961593105864873607174) (lf 12483354682) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 837765199746654370) (lf 98530627489893313900199942) (lf 130307766132933)) (node (node (lf 118207768879251) (lf 116560447045686) (lf 118207768879251) (lf 118207768879251)) (lf 3959840803) (lf 14027432139) (lf 1941613)) (node (node (lf 14832345237) (lf 138555109113976) (lf 14832345237) (lf 14832345237)) (lf 9150449853405299277976) (lf 990910679573102740) (lf 16577650871)) (node (lf 125905692598437) (lf 140200551866551) (lf 14832803997) (lf 3244331))) (node (node (node (lf 1204243) (lf 12215001142) (lf 1204243) (lf 1204243)) (lf 11611234469) (lf 8486466157489704943750) (lf 60480052314150)) (node (node (lf 252215324504653832) (lf 138550948364346) (lf 252215324504653832) (lf 252215324504653832)) (lf 103916265447573) (lf 7449731143) (lf 130307900350669)) (node (lf 12819095707) (lf 103366643761306) (lf 14564384981) (lf 17114718399)) (node (lf 96218610196643) (lf 12953559201) (lf 140202699612375) (lf 3211601)))) (node (node (node (node (lf 1122437) (lf 12214255621) (lf 1122437) (lf 1122437)) (lf 252227970163589128) (lf 55531042021443) (lf 6778806339)) (node (node (lf 46732801187861) (lf 138548666662936) (lf 46732801187861) (lf 46732801187861)) (lf 4058562945784431853606) (lf 8560262142083443769480) (lf 128108608659625)) (node (node (lf 50031738724379) (lf 119860995244116) (lf 50031738724379) (lf 50031738724379)) (lf 1107989974287310998) (lf 941365585509941392) (lf 140203773485231)) (node (lf 2886000675) (lf 106115557138605) (lf 122610379350171) (lf 3326211))) (node (node (node (lf 6198790635083801870468) (lf 15704563818) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 10994520702001000833058) (lf 7822338331541218279556) (lf 15772442787)) (node (node (lf 7822230220957683957892) (lf 12886376500) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 106114751783085) (lf 129207314768067) (lf 131407546245291)) (node (node (lf 981886983952629915) (lf 17047437402) (lf 981886983952629915) (lf 981886983952629915)) (lf 101717107974297) (lf 50583239802900) (lf 679987)) (node (lf 55528357437477) (lf 1432179320012849182) (lf 12839352759550854397980) (lf 3162391))) (node (node (node (lf 1433759) (lf 14228185172) (lf 1433759) (lf 1433759)) (lf 1053944579064422562) (lf 127007083520195) (lf 1062977070778040516)) (node (node (lf 100615985488019) (lf 128655075131446) (lf 100615985488019) (lf 100615985488019)) (lf 31339638579237) (lf 14027432133) (lf 68726792478821)) (node (lf 2214846487) (lf 33539064487963) (lf 51682885648406) (lf 136905775456473)) (node (lf 8412490009117514285188) (lf 140200551833759) (lf 52232909938719) (lf 3211577))) (node (node (node (lf 1812127763) (lf 14362001425) (lf 1812127763) (lf 1812127763)) (lf 15906250925) (lf 40136872591368) (lf 135805726957799)) (node (node (lf 84122774184073) (lf 14362869846) (lf 84122774184073) (lf 84122774184073)) (lf 101167217803412) (lf 14966989007) (lf 1135037413930598604)) (node (lf 14966841503) (lf 33539064504349) (lf 14564384921) (lf 140203773386943)) (node (lf 127005338443943) (lf 7121298999747529801888) (lf 140202699579599) (lf 3211615))))))
set_option maxRecDepth 524288 in
private def p2466244 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x110a021c02f008501d603a851e8043008405d40bd804202f205fc021017d01ce03982c4832701cc163407180e2064a01fc02f007d01060178040887f00d44cf40e78062039a074c03101d103ae01880ea841f00cc107420b8066082a076c03101d9078e012843e8183008406040238046078a108c03304210836019820c888b00942224441804a1102223c025088d077e01181de83c3008c0f041dd80460772402c4d910090ebe01283ae95ff00f408b4afd8a32126257dc46d0d352be625e85a495ef12f431b87190d992bd6053815a95e712f42874af1807a04624f4c75313d12bbe36285aa95db1bdc36684d90cbd2bae0bc837295d314a448e47b1849a0dc202bc7b100ad2b9e13d825895cb0e243b54ae3853a0a6c185409981320e241774ae185920ca456fc3890ed620060a382ee8f5b011440087ac95bb14a42ae4adb8e76192256cc6db0ed12b5e20c847c8f331e640024ad58b5e16923cdc2bd008a1e6c3ee47eb901a1faa569c28f051a0c2a278c4f10e712b460d68370959f09dc1b84acd8e2e1e02565c60d07fd2b260f786270ce51f9e387871100ae1f9c1e04ac789ba1c0a562c25506e12b0e0ec8a0295831e2c4954abf8bee1e0255ec5af1465277e4ef8a32930b26143384abb86f61da248fc529123d261639d85608e030de41b8814f13091bfe37f804b0e012ae6100831c87cb081c19143e387ca017c1f149ef8eaa27ba2b1c4510ac52ade276855c956b0fd41f7831c95670bfc17d815501792ac61e680d9063d269e4d380250cc527ae01989ea955f0b2c16488d0955b186c30e894a8f63203c3d84805881e130a3e0c80f10091ede02b80d10f6e201c3e04aab85960bb2554c3d706452a9e164898c954b1b7c3b34aa38c3629e2550c4250a792a462bc8a90953f02c417e4a49801e022c5244a9d8d960de254dc62f0e892a663a9800f08d6039c2ba4a978c361b9c43d4a958c6e2a4e3a9874495231d4c4ba4a8f83820bc2546c5af14d92a2e01b821c910f00dc23f47978f2e221a544c75d0e892a1e3a7856a950b18bc0ec869f0cc52a0e36c8a4a86130c2433b47b58f6a015a540c4510ac129fe0078139149129f62d7876694f71b5c3b34a798dce192253bc52914a929d63ba86cc94e70e043b54a7186f61daa537c1ed061d29b6373876694d7186c51e4a69816e0462533c7090c4619c2532c0b10601298e1a880b706a91906320874494c307044d74a5f813a0bc252ec1ed0ce5296e06e8a598686045a52bc6370d991906006800f0c812956065855e94a7148429e4a518b961692527c5210a7d2936103869a949718743254a49898616b24dec74f1379291e3208744948b032c168830c8847108c3244a438a561e52520c6d910f528fe36f8768947b07b433a46e18c3a1b84213864894770b443a04a398c3a204636c86488f3320443cc47b38f66015a51bc0cb0ac128d604c82ee93ab02744ea47a58f4a0112519c6db0ecd28c62908a2f813a14fa43dc4250c911e5e3c5887a8f2b1e5c3ca4a2d88a215723f9c09d05dd0ec640787f2875f103c26c8444874f0ec402383ae874b0e9c1d24a2b89c2137c32f4a2986820c72513c4e3087d28962718444944718bc33145d1866200dc07d45cf8ba2173a510c34f0322045a50fc3a305f928762318690943707dc11a4a198afe045a50bc1f9064128564ec88308ae717ac230857294271b5c32f4a1188921a6a1fbc3f705f9283e0f283208f731ee441c47e78f6e201c3f34a0d8c46282e2288670941318c43a24a07803600644fe47fd901e1ff24e6c9cd104d281616083fe94070e3417d47b9937e20d23d0c0570f421ee2500c38106c527fe39f854093fb0b2417849fb8cca27e636b876893ef10ec32f49f58c3619c24f9c61b0ce927c61e1831e93df080434949ed87ae0dca4f4c4650d2121064f4884093d70abc03249e98f22209a4f3c5e30add27962e989e3886e15323e1c80f0f8527860bf83e893bf16bc2d349dd8dce26ba4edc5e5097a16a24ecc01d003227524ebc43d00992756290854093a717d44e8c4bd0b59273e218854c938f1d3c4e349cd8f1621224e5c3c912ed272619d831e938f15dc2f6856e938b17e42ba49c38b82169a1d2c3a5009926fe30d89be93831b9c41a49bf803a006c32649bd8bee15d23e9c80d0fa526ee00d801905e126d623289b4937311542ae84f90ce11fc640687f0936f14a42ee84550ab926d62bc857093670b2c1c082ec9363109432649af8c36192a4d6c0b10aa126ae21e854906020e844d4c39f0099269e331866109ca10fa4cfc50b133d2696391850b00c9268e12a86d48e931d243a249a18c3a1b7c35b499f856601924cec4dd0b55266e31a87449333033c066896e932f06d433249958e9e0f6c300878093270dcc0bf85a6932304e42d3498f878e0dca4c6c0cb0619262e0f6830a93131d344c3c6370e89173e2e7804c930b1b3c36a828509ba01324c1c2af03651ece3d987a7808a1e6e3cd87a693031c2433947958f2a00124bfc63d097e1b4a4bec005008a1e5440787a48df71bf437d804c92f712f44bcc5fb0b4925de1c6837292eb11942b5497388b625c625c841692df07bc0f8896d800a015c3cc88110f6525ae3d9805692d3104420786cc92cf0d1408b496581ba15c24b1c2010d2d25860ec866292bf234c4aec329117d) (q (ReplayFast.packedGroup 6 0x11544b643a987520eac0264bdf881a11c25edc44908a22f6a5eec37306f209e41db4bdb893a246a5ecc37304f20de25ebc1710c2d067e149819f047d2f560ec866097a718645d9864897a30f5c1b84bcf83b21be437b82fb05fe05540264bcd870e1bcc3b44bcb8c420b343a04bc1805a1e9c5e04bc98aee15325e3c34914052f160ba80e6978718e431d880e978313d40b7896a977f0c3414c830e977b14ac22585609777024416782ee93af15442a9815913ad26a655c89a897731a9c01e849c9303188c4c04bb78cb2196c2744b77886e2dda5dac009001600c2592c33316492ece20c854c969b01b40338b4c9763148c2cb4baf810e008245ac8b50f2222a2131c19904c609025d6c19d038d2eae04e80f697531b9c3994ba78c4a1d025d2c487081a11025d1c5c10aa12e86209850308dd2e7e0e08a82973b1e3c45b4b9b8bde17ac5954b99811e1502035c06d00d52e5e0af806894b706442bf8a5a972b00b4014856080771e8c01d4b938c461d02400c62f10012c662bf8b1897230ccc4844b8f8b0617045a549758afa25d25c6c6710e7615725c5c3850ed52e261c18b878dde1da210fc2910536087a5c2c62703ce19ca5c1c40f170313642204b7f8b4e2d5c2aa4b7d8ea616044ba4b7b88962daa5bcc43b16ef15e42a64b758c36253a5b9c57b0aa10a3e147821e96e3172c2a846b5834a1ad25b7c6610cca1a8c0f14b6d8876154a5b5c52b0ab92da615d86ef0e6901ae035873696cf102c2564b6581862cba5b1c5210ab90df61988a3506fa1e9a5b0c449082d2d7e43285aa96bb2d742d246dd8a2a1b74399459b895a166a508c1e514212d760bc85aa96b7082434d4b5984060c725abc14d011200821bfc2cb06fd200634e89e886ff0dfc40041b7836e0bc251ac2cb06fe28d2412c6f3104921d643a800700160024403416582ca01fc09347fb806e03e22dfc5bf0f3e1fea5aac0090fa92d4e0048814934b269440f4b5180f214b42af46b58d6a09025a7c43b0ccd2d36241887c969710ec2a64b4995560df45a3c1b712f92d1621a854c8a4f13dc2ae45258a4a149c3cc4b43835a095a5a0c52112712cfe103846d16552cf608d85a696770a4414d821a9673101c3a04b378a4e025c29f4b198eae2c6259ac53d0c3210643324b33884a193a598c63f04961b3a597c5210abd2cb6165837f013e0bba595c00b000e00ca594c6310df21992593c03709052c960e08aaa964707043274b218a0a201258fc62712d92c7615b873686fb0b2c1be453985e21cec29c864c9637149429387948a6314c43ce49658eae259258cc0dd0add2c5e2978740962b198c32f828303b92c4e06e831e86fb0df40de82ec96230ec43d24b0f8a1611ba586c12312f92c2e16587409613109c29e4b078a52157a582c8a9066622fa451c8a3065a0ccc45d48a391460ca44524b0385a20c2a580c2470da12bb627f8509093d2b0e12a8700957302e41d082fc91132224452833711192226197832d1111088619b803704412ac615682b1036529ae102869a9357018c28286d5105e095a438c035006215c2436c17d01d521ae284847090c7218c4aa86df129121a64aa894f10cf1c2435b486582f204ea431c95510b6252242fcaad0dbe192242ec80f0fc6216e30e864890af252445c894f14d6239242ac63f0e89214e31e874480df10dc24c404380de010a428c6db0dce250a427c13b0b5521362a981570a99211e071831e9087012409d483f806a00cc34d455b8ab60c3a41dc6cd105e1c12415c1a9105520de17f82fd0502077a419c4bf082d20be366827b0da920ae13b81dc904b06fc4d740139066004a410c82f10b92076414885a9033208442a4817908e215a40ac84310a5204e4258850901f20fc427480d90562132403c81d1025200e40b880e8fd320ec40647e3906e201a3eac81910050f9641287e880cb1d541f2402f902a1f8a00fc01f005d005600a87d48087007c021403f803e00fa020c01f008100ee033803a8073019c01c403b804e00ea01cc0270071002e0058064801300240324007800e0192009c8630025217642f801290b7216c009485590aa004a42bc86d0025214e435801290a321c4009484f90d2004a426c85d0025204e4298012901f213c009480d90ce004a403c8650025200e42880128fd3215c00947e3909a004a02dc05b0025016602c8012806b00d400940338066004a017c02f00251f56409801280bb017400940318062004a022c7e9008900163f480048f3f201c3cf462d901a18b23cec80d0f391f3640687cc8f7720343dd47d1901e1f8a3dfc80f0fa91ebe40787d08f57203c3df462d900618b2022c7af00891ea63d480448f3f1eac02240058f3e00123cec79d0009268e31f89a2804b00944d54999805226624b7c02b12dd2a660058a98944f18c45764a0d8e122832512c7551571281e1a18ab0936b1d5454d49a58652281a0c1c035134901a603481828147006405140a58032029215ec06b0579071600d81c4838f006c0e340d1805203420fac02b03e907ce01581f288af00b422b4459805a1162214c01d0851145e03685168077005c01d4039802e00e2050c0190141267e1a58a028a3f0d1c5614477804a289a23ac025144911ce3a989b488e300d423b446f806a11ba221c03508e50b1e01a8474858b00d423840bb804a) (ReplayFast.packedGroup 6 0x18fc3ccc2ab04ad12ee3cb843b1696197c331884d09ce0a0c026411d802212ec12c40958f2e12dc02685c70256169a042c7a70f32025408e80849a63038c1914d2f839a2ac2696c00f01d134ae39187809a0305d46804d2982fe348a693c42508f9349634e86929a4705dc2d34d2182620dda68fc24d0d9d3476230856a9a370cbc45d4d1983da07bc0e24d17833e1efc3d24c0d8b3216540b48c0c9477148451d4d1581c20162689c1fd1451020604081249a2307ec11a4d0f85020dc2686c2050365342e22889f49a1322f416888ba9a0f136c2614d058b5a16940a8813a9a071b9c4774d01811604ea67fc76719fb1b9c4814cfb8f2e001c5da4c5398a6231a67cc24f06e133de0fe831c99eb05541db4cf38f2e00240058007102d11c62388cf1893a127c26f844499df05ec21f4c6f807a08e2595c2b114c12a9e072856e94c31e5c5954a4b8dce298242fc6b310bd1c9e1938aa68dc71b8c52546998f2e053402646958d321a52392c72500c61c9a4bec01b12f90eae01683aa98d7187463749ab8a1a26aa520c61d148129ae31d8a6a908f1d5c4234c458c7e31aa5fec71718891ad61a08bfc84cf099c35a4b4385522d0a65bc503196d31260d48c48978b022c5e24bc38c6e2f0a676c7970012001c00587e899d71e5c00480070016207250eca1d19d130ee0458c3a99d31e5c003800b001220fa4f5c79713d52cae0048b2a99cf1d443a24ce5811e0bf2559c00d03a62aca671c09105e1338640285a499bf1d441eb831c99bb1d5c06e833f0641336e55989ff001a30a266cc74f0e891dc63b885a499af027419382ee99ab02dc669c34d05fd33460ec8ccf868e0bea666c74d0e89332e137826b0435086610c8482999306a40ef439987321db2663c5890aa1331612a86ce998702dc1804cc183f20c7265fc34d0b1202dc57847af85920c3a0fac1f50f5e1f6c15e47a18f421c5265ec61b0c9132ee30d86728dbf1b7c30e8a3f0c960dec0da82fa9973069c0ef4cb788260b12534c58714d132d63ab8744996711444c24cb1801a04ea657c16b0abd32b62de876a995716ec210853c995317b430b4ca78b2a1d9c25186d70d993296377876904d61cd2293c341144913e627c85269947074c1804a138832284a650c6e7190d327e05e8300993b076417d4c9b89de13e43994c99897e16924b1c69f12c527fe17f808715651fce19a87f3013a27fa20ac41508e1325e16c8740992b0c8c112831e992704e41bb4c91811e212a647c5b70ecd3236071857499171b7c3254c898b6628ca643c5b30ecd32162088444990704e42d54c81882211020dbc2cd036d31fe08c8117010e03b234cc7430d3103de19b803701ed2a3e1998a8e98fb1d543a24c7b8eaa261a63cc0b70aa131de326873d05e12f7e24f8bdf094131d61e18c73029a25da639c33b05f931c61cc837098df1b6435b455b8e7e156a5c0c969170130a61908c29063d31b600780bc98d70954369480b85fe0bec0aa880a98d30bec633c395072e0132632c63505fe0bec330866302aa1394405c28500991e863d0880a930718fc35e828313061c02631c3d904a61c7c3c087430d9d3186129837105661b3a62fc7670ed61bb41c287a498bb0dcc1bc815904f2013262dc6350cc914c62738159009914be297853098b3155432e830098af07fc34944238de2108a43bc8770012001c005881898ab17045f24873803a006c327480390e6002400580071005314e38488c896d7124423b49a988062daa414c82913510ea641483a8973720a45cd4bb590522ed25f1c82917c52f3e4148bce93af20a44eb4b3f90522cfa595c82916552b0e4148ac280b720a402d405990520162018c82900610176414805c806720a40194871905221c201ac829006920fe414883e8e0320a43804ab390522aca1d2c8290749173e41485ce809b20a402646fb90521bea628c15902a20dd2627c5831695313630e87409897053c09d4c4984ee095a623c32905920bb2622c6370e9a1a6a27ac56109ea157a0b1c0c90abe058c07a497d837e06e44be4c4386820f0c5124c41905200cc01882c9059620641f28751155130fe0dd82cd05e130f61a0831a97f718dc38d8bfa987705d40744c398b721daa60bc20d0562305a61bc5b30a79283e0618a0e986b14842b04c338c4a189c3ce4c318b4a30be28686cc985b1c742fd878098570d0c06e89f098530abc1064c27868606441ff4c258312185a611c33d05fd308655d830097e310945f8887a983f16cc3b5484b8a4616cc29f4829909620a260ec3d906e1306e129837898331f340e34c1785521b3a60ac2b307d1304e12983d906f12d1e067830c837b06f45a3485d8dbe2172608c5030d35303e3788b2309a21d9a606c07b02492e1e1c38b869817031c1864c098c6219923f0c5bb0ecd0fb617f83ed06010e2e3cf87e10715301e2fe85a4980b0e341b84c038f1e2072600cad30e6d132e26584cd14a5293e0a48145149d212e3c5884a97ff0e043b44be997d2169a5fec1fd07960c6a5fdc2530d9d2fe629a874097ef191c2a0453b8a760bc25fac1c10c952fce30f86210f292fc639d854097df148452a4bed8f1220725f5c427083e25f25f4c5050b552f9e0bb83e097cb15dc2a84a4b8386292a5f1c6f90dee01325f0c1ed0c4a0c3c066879c92db02dc17e43ab88a6))) (q (q (ReplayFast.packedGroup 6 0x5dc2d4425b801a213a0d5c1ab1c1e096c2488061001a2fa42a88319829a04ea12dc1ab1b0e38b432d85e515f2018403183eb0c6a31f40068be90e8a04ec3a58757008e096c18c41038d5e35d46d783410642010407f81030aa136be3578d75068206cc6d7822e9c5b01840d58011001a1104024813b17d1361e70781ab00c200342fd85a517d212bc09d814d1b0e38ae248855094030b2c5004d878022361c2204e298f160f8270bc74503661d441074e0f8356018c03080111c1e18d470b84af09f614140f184910ee60f9c713c3f30c2d38963ab856a9c47239c4838dd1117d054e08a811702a602fa710c6230ce5387e4a988b711c6253470ec7090c46297270bc1ab0bca385a1d2c3a50ed9386e6c28e1986760bea709c01103c635d47094e1780c2004400685a9027601240a581e30922123430b4e158922121c2b54e138366012c12d4e11920a19cc31189069c1f06ac03083af001a00442228049109d38361f7876c9c1717ec2d4485f92aa256c42f89489c130d244b64aad90c6256a221c64d12910c663a281b306321d620d5c06308862fa41b78749035618d432d86a58d4a2ab43a24d3f928e253445b8d3f1199381e45c8949129e292c46747498c761d226f8c677122e11444994aad8e96083c0d948c3955a250c31189408887230c03081ab0c6a196c2218be9087610f41b7836b02621d140d9804d0d0e35d46f882871c0b0b0c35744438356196c31a88c3088617d42828e050e8a381c2d54e058c6a1d142d5868706de06ca221c1ab0cb618d44618e0508861a743a285a71c0f1d641b783190365110e702865b0c6a230c00881e30886136462285a90e4a0dbc34181b29c0b196c31a8063002232d43a285a50b4e1d4c257836f03c606cc353820e8357230c0088be91c0212bc2d184fb0882124430b83f30355380e4a98a83128d38062f285a49bff254c51c89469bfb248451c89249adf24bc51c8932918717ec4618dfd095e35ba6fec5a91bf70dac3b64bd38c761d12461cd8717a5230646388c3119228344604d878c6a1dce3b987448d130b244c544438cb618d400881e309b2137c2d4850f06de110c34481b297a717ec2d287730792004425784bd075e11042c18745121621445e989028ebb232451c88c4835712bc00685a706de0dac098876d0f261d7435186a90e8a06ac6c34df98ea615c26fbc13102aa0dda6fac3c919d525be4b7830a9a43319c6904df382f605d41bc4df1855e0fa26f7c175011603b21dac04900960ed26f6c3bb077a25aa6f5c1d9068e0c0a6f4c0091b69379e373864a9bcb2fa440285aa9bc701346c28d8a9bc3072c6884ddf89c636126eac5831ba9284e3998a1308f915ee2bd8c789bbb07541814ddb816e357a586c62f0d3e1a4a08fc11f161935c63178d709bb303541ab4dd787be17cc3c04dd58c5e1a7425d4dd38f1624126e8c38115b1373e2bc8d1c9b9b01041174dcb83fa0c8a6e4c1fd0635371e1a28dc29b8b0b041174dc387be370606c831a9b6f11ac01a4db19b6236da4b1c62f12c536fe1a08b129b7b0f0c1b94dbb88e6038c6cb4db999de149a6dbc17f0a1a0acc6dac0071b67002c4094db18a1a05fc15980089b5f0b0c12d4dad870a1e6a6d5c3cd13d60cec1e58cfb064136a638d871919f5369e3e687a89b4b0cf45124da388d611b400380349b43002c00380090025367e19e8b128cf7358c674867b0ae92cfe1048b3f0ae9367638e878099ef0cf467b4d9b809a10f42a64d998092054c03a86169b2f18ec31c803095170cdc5454d958b0e34e42a84d9387ba0c726c8c1db101619926c7c3d70f0102562f480949b1b0a8c0394d8b81660bf2589c2010eaa0c822b9c58b0eae337406e8b13140e15cc4f54d898b6616626c3c06300c2013409e84bd03261bfc1434d8587420e7c0264d838b4e169409884b70099360619e880a9aff224419788d29afb07343314d7b83960bea587c693161e1a5a6bcc251001135de34d86930d3a11ba6bac20703f21aba6b9c391071e01326b8c69d143935be3b6839d873a35b61cd804c9ad712943d94a6385f6298c1804d6987860c72663c24906e1260e0558cc68f2f1e5c4c145318f2e14c262ec79718b9202e3cb880a98d31e5c6344c658f2e3192414c79710510ea63cb83a897371e5c5cd4bb58f2e2ed25f1c79717c52f3e3cb8bce93af1e5c4eb4b3f8f2e2cfa561c797158500263cb8008800f1e5c003400b8f2e002a380c7970e010e963cb83a48b9f1e5c2e740258f2e00920c1c797030500fe3cb803e80831e5c020443f8f2e10fa026c79700991bee3cb86fa9acf09cc1c54d658a421d026b1c79714c2001c0058009006a1a526b0c7970b9a17240264d5f8af6154a6aec2ff039600c2645c61d1915356e1a28b129ab30a0c1804b538f2e002c5a94d578f2e07645ea866309ca202a6aaca3d0e7a0c3a6a9c7430975319e3cb8c669aa30a040ac83b29a9f0a1414183029a9b02cc1a482fc9a971e5c37d86ce9a9315ac2ba858101cd2d563cb800b16a933be3cb875506421a5c67786929a8f16b44de85a51a8b05446804d438ade021c0734d4187b20dc4156878095d705fc5754d3f8c3607043264d3d8562082a69dc5510aaa160c2204d398f2e174c2eb804c9a6f17242d54d358da61b3415682569a671e5c004800700160f92426c6cd0da2) (ReplayFast.packedGroup 6 0xf8e0ab8159060103060d585c10ef2196c32981ab09c611dc5b58b6f09261a743538e290b8a138c1dc80c107c60fc442783ed9b0a0bea060c4e307da055c3c98e1b017e0304043819114b139760d9805a87db0fb43c94e479cc21d9a714c5c509c6171c02685af19ce204470f8e2905560a9471fca71050d38c619f82fe9c5714340054e07870222fa6e8c08d00b11de60d585c10ef136d66c282fc9b6715b468085ac90bb33cc0058009000e2172691c00f081e07821f2ce0f07c920460308177100a16b23beca5312411de60d5860503560ebc23a800f03c307842d643e79252294c49b43e58ece20420f0c15102ee04ea0d5c1ab1ba207841f286531b5e0f9c21a8d290e961de4724805d0eed1de63a58daf1322360c02e824d0d9e282433f872c8e971d2c3be87448e97360c12686cf0ef628221f3cdd107ca194c6d781e103561de43a5817f1c920f9c217881287cf1d2c0bf81e11ba20f943298daf0ef206ac73c83e697d3264440943f398ce0c021f2c77907e634a40f0874b07ca39246e881ab1c6234a45c183e787ce14346da47798ef21d2a1f2c3f303c237440d5841905660f141ec82ab17f60f941f38139096e2e0c1bb849118ce1544057804d07361e4c3548e071a7d1d2e0f08dd1035632644c88813035637440f0899119320f2440e43f383c237440d583af0e96320c2d283e507ce1dfc2868db287cf1b441b785aa87cb0acc4b4805a83c307841f98435035634a46e886531b5e196c21e83e513560f9c3bbc00710250f9e1f98d291ba2078432981ab0cb610d421e877907cb36bc1dc85a70b4a2be408d813b097a0f94023814f0f321db436788170eee0f9c1f58829140221d21f9cdd103c2194c6d781ab07e626ac0bf800700162e062f3881287e737440f086531b5e06ac64c884d0922123469183f315f32be400343f38c2e0fcc40e484d9cf2391c0f143a58b4a169c73c813b092212340a5861683c307840d58dd11c7e34a4114884d001e001c5f4850d063238ac1d2484d8356374471f8d29109a2e04718c42d10252e065c185ab027601240238c811a6921360d58dd11c7e34a43bc8228874b2e044268440845316942d38b83063238aa0f0c1ab1ba238fc694841905660aac1528daf1c6225a45c086190e8618dc25b805b0922124c4c18551063202c42d3877904521aa40f087910f1a39b2114c551010e02c404782af04521db41d2837b07c60c8472cc325088723e446782cb05dd08a615282af04520f8c1f886ad045e06d42214229810e02c415282ab055e0f2c1908e6d04520d5a71fc3af0e9638c471f85a513561434642884d8096213271fc3af1c7d391e0258d349c630acc580884c9c1b206440787d51c3a1fa26e8c1ab1c62196c6e88e591cba38347138e491c8e204a706c3c91c19396603182ab054a201464185ab00b60dac09884331cd5392600385051905389e4c88e3b0b4938362f383d91cba264471d8e489ba339647068e311c4e10f421a8e731cb2397432d81ab1d060fac02d8a651ce9232e47a895112ae37444654e838876194c73e8e81996a39fe4aa891b129e283449c4e7d8ca631f2532cd8514c920a619d882905f539a62908e689cf72b644924e279ce6397471383eb00c6201472c8e310cb616ac18c83ed87da39d647c8e7512b5213e47c88e505a2213a713ce731cb239741e58e7b1c4e169273dc5e51bd11cae3958ce89c4f201427d8e790922389a73cc4d9081e078a73bc6530e8939d64aa8dd1119d39ce7188e718ca61dca737cd85060139b605880af074e39ae143804c9cd31b6c4994e6788a22d8a72cce59121939964ff83209cc71b6c4794e618db6255272cc7791cb1397e48388ff11f628344824e5d80c220143a54e599cb2169c2d28177100a396e03183e09cb338c43298ce69c6338c46f2836b0eda39641e48e409cb338c40d58de5027238ec1b5876d1a52106455683d91c9325e46754e3b900a103c02e4e319c7634a47248de506322dc42488b831c61395e4728329119d395619d88369c9339247204e5386323792728c4871c99393e1bd8e329c9b10342374e4b811603a2724c7791c7637940bb83190b4a13642078e2b0881391e2f2800a9c8b203c51c87e290bb203c42e87e29c87257c4844e4188322ab271fc5ab1087002c0038843088938f6625876c9c770ebc2d287791c73106471a4e37829e340218cc089063104660458bc506320462408c9471022254a719c8510ed1361e24684df088d0ece024804b07652d7e243840d0175096e0e782868357096c0d58d2916bd096e0d5825b1a52002415582b31b0e18d43678e33100a38c630485a48acb15942374d879b0e38c271ac94914722552719c00d1c6538c602f825b001a38c42488e338aa20c646f24e3180be00440068441009204ec6f24e0f90a2383c4a34d878c7e36ba12dc1ab0022096c6c386350cb638b47188009026e05fc2d48805096e09540f186cf0d3a1cb2718c2af1c5f093c0d94e2d87b20f6c0044d8784b606ac1d78d870b49383e36c89529b0f05fc5afc00907b20f14486425b8022003412d8653088a0ebc0248b5f0b49096e0d5825b0cb6361c4028daf001205fc6d78d23001136be15982ab0d9d361e2d2817f001227ac15581b2909f22e44ac88cf066622e44a7898b11c9096e0088445075e012412d874b82fe)) (q (ReplayFast.packedGroup 6 0x194c63e8ce100ee0ea432d865316ca1abc72c83b51c0239745a98dcd8682001c0fe86b5058203546e64e5d9c0217a475985a69cb3361461184d91d312d9603b8ce107521244243843b12562d942f18e2496cb106449c8e010a4215040478b649c0312f47004b658a4212442468d370d4e196c3298b53001a305c72c812f0b4e02342ed8b649cb303046e48d0107ea0c6a6e4c5a7011a176c061855f12712d4e6a58d7904f22d4a6a5c6cf165639743964d378bd23092670c79300ef1e0c03b4c07941a23b25b8c5a70b5617ec40248dd86c2059c093426d8e6e09b4399436586ca0d8c14a824080ef01dc2fe88dd180e169c26c8e970ede2dc25ebc4510ced2dc673b83a891bb17f40308ce080ef0ea432980c100ee10f421d85e70b4e0c6462a88dd12f62dd43c58b7096eb001c0978eaf009923762f38e410e9a1e2c72f48d991aa237446f8a0d11b12dc675c8cea908726ec40d477995b2241a03bc5e70752196c32984191086260c2d285a709b239e418c84910926123435386170f16052c038804d02763404077811504c201dc3a287510ef2387c1a882db06020dec3b488fd0ed616ec2de8e690a82006405087bd10f21e7a3bcc65312f62c9421c85a70ede3a7c3678b71009a3abc3bc4b71808e04bc5a9c05b04ad2c9673c884d1d7e00224c1c6531999210e2fb874f0b4a385473c48119b4e07123b9c541028e14f2221cce914d620fa1d4c77310220ea45ae8b83092212342f48bd70b4d0eb606683aa87531dcc40880c1075a2dd4421876d04521e3c1bd86090bca2e8c0478e9902aa12dc5c1804d0752124c13e828104f22c943568b531d3e352c3208743192a256440e89831afe110a5a9cb2b1cb208ba592c7731022210c3b683ad045218245d18e99096e0ea42f2837b1a6e3a6c00380091a6621d45a98b55164a1f8a421c3ad16ea1dcc40880c1088a02ec1d78ea70092012c24884930b4a16ac74c86ad027634042ed85e50bc6003469a8743176a1834088867d927224ac4728bef114119060438030875b1dcc40880c11d02179c2f285e3100a16ac74c8b71088a210c33e804900961ab409d8d010eda19043c78759075a0cf46e44b718c122dc233ec44501760124025849109261a8409d8d01001a1db433e878f0c1a0eb40888355106d3b165f7889c9d870d1c17f4ec1827635e428685a88ee706ac3b985e912d2169c248848d17ad1dce5ba8773083229e275fc6cd055a1b4a3b9c77316ea3afc2f281ab1d4e34dc3588491086e37a474dc6370e363a7c36782471d36154275fc1ab0b4a08a41d74ebd86520cd44464b758356179c4b485a50b4e124424683af0c2e05c41144a7992922dd453c4ebb83ee06ca551c00715453ae638f8eb79d3e016a551ccf319da002455187e29d6b07240d94eb380be1cb474b4eb180be1cb2757c71f048e1b3a756c13500b13aae3738bfe9a6f1a8457b86371d4e2e0c22089690d9a34dc024871b02f21de2566c74d15993a9e31b8af708ea11141d7804b0da62d746bc8d34976b2ed4725c1fd063a0c8c1a28e4a9c831e0475485a48ee73a9c3b98e409d4b075417d4e718bc615aa3b9c4190ee616bc27184410d4239c23b9cea50bce1dca753cea71c813aa628388049d4f1ac42488ea503561dcc6f285510bfa0c62752c475075e3a8e2f385a49d4323e44ad88cf10e30e041b245718ae2021c4384e9f8c7e35e43674e9d8bd2169a74bc12b026a3a5c0264dd986460c746ec80309d37013412b80af00b53a662d28e930b553a5e59880589a130c641804aaf955e342274ac31f063a00c41018cfa96e337945b88e9382f20c6233ec7550e8a19f41914bb5800e2ed453083229d0316943b983ae9c0b15dc4f349699706110427185a49023172c23a477b8bf617f442e4779800e04ea3b9c5a50452018440240c18ef2104454480c086d7194c54441ab89c6170422240c18ef21dec21a842f0cb603044b488110822103c0d584e30832171c02687731d020dac7024e9185560a941434e058b5e39ca1b5c5e30b5a0dbc1b582870e8a0a943a98e0507d13a06208842f18fa3a02715c6db120d1dee060877912d206ac2e0877a92d3104420786d31b5e25a41b785ad02fe38aa3bdc1ab0b8a1dea6b7cdfd14a635ba3bdc0c10ef220440d58d870822103420785af08321814738877b0f260f14005850f1d1f19fc3a24e8d8ea615aa3bdc3d90016143c3bd87449d172484529892e8efb383c6b786490ef93a2612686d28ef306ac2e0877894f3252453c895a9d0f2554519895a902305fc4084e83978a15b2579c5fb0e3a2bca738c8c307c92dbe2fb8a868ef306ac06084e3083211d423b86530d3a1a9c3bc85c7009a2dbc736cdaf049a1b3c36984bd0e592dbe2e285af16de391c70f4b6f878632d44958b6b94a623fa4d5c6db11bd1de60d58e7108e9004e4108012818306ac27187790ca6196c0608daf13562dac2e08b6e935700440f089ab02fe002a5b5c1ab0b8206ac2a38e6d01821de43298daf0b5e106423b84870d3a2dac74183eb02f615b4742c7590e893a0e7128e739256294c49c4b6b8b3a1b34286872c8a8f151c5b54e6d9ce21de2410ca53104139ae196898a83c3003c25f81e09c5311dc5b58487150d030606086050355348e2e3804c94b324a42908936818306ac69180c0909f0c0417d833f0179) (ReplayFast.packedGroup 6 0x2bdc06080bb044e13642d1837306f209e4026839102aa33ac0be8dd0844f320c40940bb804601dc4c48be8804720b403b80c10046379409b81390176110c60186a112d207ec31d85e50012267c12782271c49300e6f281310d6210dc0268acf84920dc41cd877b871e1e4a221c4191c8902ee20c874d1c8217dc2fd8e51017618ec0048723088502ee02d8c030ef5008e41680770026106422280bb075e012c3508c8316ba16940118e450bca267e31d8d37040a0022416c0770182194c32d899f1bca10f409b81390262013456787450d0e20b464fc249036520b602e882c959f1d342f38e40933f1a7403b86530cb639e46418b5d0b4a179c2f2882d8e8a1a1c64f4761844e0ad22a5c9d9105911de12a8378802701dc060801308ee138c2a58d610b0b319c56783f288ef004c23b8585174602c405c80c10f0e01dc3b084191c522e0c4098399133d38a621b8c67009a331c40947618ca6196c21e87450ec231a2427c38d1c1111de0098477092201dc2a4884f0c1225a22b1c0cb0ac5213e32d859f887a0fca2a3c0cb01ed11de0608077002611dc2a885470162167c5c186b112d22d742f385e5102618ec0e581fb1a6d167e2a88547016202e420c843718ce01341b8824d0492391223bc5510a8e02c405c86ab086e11da2a3c0b1017210f423bcc67009a0dc412682491702389a009c0770182106442785af09c6151c23a847718ce196c243837106e60c0417d83e30272167c34c80bd020209242b6801281e703cc2d2410d8602043417d4e259d1e0ad2709c009040634da537c05b00ba0164551484f80ee0304537884f0732320c20c8ea31026267e6228aac909f01dc32d884f133e37363c3890c909f196c3298077018229bc6418399109e1a740f1804917ae33343c94d379c5e002264fc8131c5e37a25ebc38d178e327a427c077073203045378c83109e1abc28f8bd70f253386622805d185f1b3475f872c97af01dc0608a6f1d45213e32d86a70872319c1f9837106e604c434c884f049a09247064a6f89b20ebc633865b06e20dcc1f981390d3209341248e3a9147082418e40878c8230a203bc0770f22021c48643a986d601da043c78700ef01dc2e280770752021c34e88a2810f2f5c4ac8bd700ee0ea404388a38b8211da043c54709c616bc32d8419090e10ec3538e730f26228c2f18d85185e15b40ab808705f6040405e48a392b6178c2b68e2501862abc4518c31114e23c453788d0986329cc4674c2f89c639ba5ebc0770b82179c7148bd6982f1e2c4844c0781b233ea5ebc4190b822d663c58b5896d738ac3b34b598b5e2c965b588fc8acf016467540f38ace1d1203bc07701e621363c7890c87f7161c63c4103925629942a040f3909a03cc03b83a902062c941fd8e5318a90fee59283fb1cf22d462f185a496831b6c39a4b2587f62c945a083fb0f2610f420c858f0a66221442488f912b622e448d8e611cea1da46c28e8707060e1470485bf114213345934b258cb610644ad892b1cc2299473a87690a820dec047830087f71a743538955129e22e470e88e4820703cc03b83a90cb6194c06083fb0eae2c9473e86af16a21e4c1a088470ee62d640814b9597fe233a5a8c6af0eae1e4c1a088470ee62d647094b258eae178c70a43fb875201dc0798b2507f62d0634f8e7e9053273474d43fb81e601dc1d480c10ca6196c4268b2507f610f467088291ce91cae045803087f71e4c0f184df009239e435783fb1a0216aa1fdc04b0eaa2d044e4872b00e60ed42f28c27063e16341fd861696831d541048322964b01dc07983a90cb610e43c98e1b1ce92136079884c95f323cc4748c0711e129965a0892a909b01844028b5c9087253c48d8bd7127103ce03b83a90cb6194c079884d0d3a1a7c57b8b25087a2be457b87930a66163c3a2867f0d9e3a7c11d8a65155e256c4ac88a310862abc44288f9119e3a841c08a7302863a9a532ca6510252be61d48653109a2bdc34e8b25087a17a42d38e8f1d2d213603b80f30752194c57c884d087a39745ca8b510b4d2e5618c8c551d092d9625e8c3096a7091c15fc2bf050d2be61d4807701e6194c57c8b518bc63a1257cce01075201dc3298e8508722d9424384910cb6194c2d3856d011600c42aecd791a9503ce03b83a90cb6194c06080f30aba2134670843d0d5e380472e8dcd0ee635d46bc81b28ee700c40198c3c8abb39f41d443fd897a30ba1d2c33d05f503ce5a9807707521e4c4ad86a70872196c70d843b12561a7424684930922194c06084191a6e0e942ed85e30bca24e42908a530a821dcc2dd8019011e2d445ca855d0abe030c1fe832501e6045418d88030406305a1fec8f9119e0e0471b43a5891a124469b84390876196c30b818f07fa0134143824715f20e9271bc88511f2253c46788b908a62d225a9c0770752194c5a98ce11c6e1a7434f8af708322c94299843d1b0a2abc4ad89591146210c1bd876b155e163c5a68ea7028e3aba592ce7916ba2c9271bcb5300ee0ea43298e811c6e2132757c2ef119d38de70082c51c6e3a12753c7690ed6135437785be9d370dfc2df4e378bc615dc71b484d9cf2078c42686cd0da63afc024800d1d8201843964e8180ee2d4c1d48491090e3a043ac8e769d03178c71b4e599b2a0d5271bc5a71c6e15b25b2c0611d6617e42d34b538752)))) (q (q (q (ReplayFast.packedGroup 6 0xea409d8db300c230bc461877c8753004c2718443017632141d785c7009a3a2446185af08320f9205dc0bb0f0e02ec12fc791121902ee00985c501760ea4206840f0886124c00985af04be351c243c78b08322c9212fc0bb0752103c24985ad001e004c0a8813b00be0184271804d088610bc20680110cb6194c2d784190d5e30bc12f848707ce2c941618e3e890f0544680860f0ad902ee05d8443002610642d18491090e2dbc5ac45a38176110c00984e30b5e10640f1840d088309243c58b2484bb1a9449942498c1e2dba05dc0130b8a004c27180c101760134098815906e502ee32984930026030412e8487091a19fc39280bb0c1a143a05dc0c10026194c12e842f0cfe011c221865b0926138c2d7841914fe09241f38b6b0176168c09b844100b1168e00488211b410926353842f0922194c65a85a31c3e0924538837084bb030400984930886138c73c81e30ca63a243928bd9026e09742d7874684bb1034023825d00161844287474796d6242a352ca5312491a8e13e82b48cff3a24306c5a117b1168e01a80310ad915766b983748927181400944438b82004a220c24906f10dae2f285e90015004e00982bf8f22373212ec65b086602ee6b982bf0099004e009840f0176169205fcc4b1a1102ee009840f001e02ec05f85ab16ba38f205fc5e70026103c05d84110046030405f8e38845b1d545ad40bf8022003c20785ab10ca011c12e814b16ba312c2ed865b085e10d405f890d1d322d4449c8a651cea26d41818349044b239452a88a0817f1c9435785e500161e4c16083ff044a0ad205dc36b0182004c208840f004602ec2d58131088210ac3b6836d06f610642218399001e02fc5ae85e50bc6002c2ed86ab0d6207fc1cc874518fa1824306867f056a08b43ae44438eda10c46b640bb8026103c2d5813101760daa220c43301750dae2f38013081e104401185ab16ba1064098836b15590e6e122837086d7196c219804d12b639842f2876900160dec48682bf848a0afa0c9c8d302a70cb4454402396ba2d9475f800a8027008c03b80130832054c221837b032616942d38e27118220141b6874907360a04031836b092625a21b5c6530d49064e011878d00ee110c0a98b210b5604c4011801303261d241b587471cee0dec20c844109271aa47198d3e888311040258789076d0dae03b802302a6064c3a4841906d6217a0c9cb2119062fb40c9444382a6008c03b80c10886389c66388c088872c846418b5d088617ec5f68cf90011110e0c9837103622a220c9cb21044d054e01180770182054c0c989910b4a169c6c181370502110c3a387810d8e2a22221c4bd00ee204c31f899f0ab9064e011878d02a6008c3c380c100ee1fcc1138193018201dc00984d90b460ebc5c18d73092215440aa8bdc8327030403b80230026194c35184431cf213642d18379141235cc126875f17ba05544eb415380ee03040a987b11b05054e0118787018201dc5628493044d008e0a9802300ee03040c987710fe6207446c877b190616ac02d805d06da1b443ba872c91b3106422184d9073a1fcc1c9829d14dd20760118771018201dc0a981930fe6106440e877b0eda320c537481d8046054c0c98b65103a29d4617481d818201dc24981928fe731142d184768ef7168c54e47718326054c01180770182194c5b28771088613642f383938886168c23b8379049a094c026815510260e4c72447718bce1d8661784938b460dca221c5ab06da1b4a1c9c17d01190a762fe8139182639220c9c153004601dc06084190b4a169c6c18443097a09340c98371049a04dc4c88281053a352c31f8812853b04dc6318aa28327054c03b8d83049a0304329819306e2169425e85a7026e360c12686cf165626441c78eb51039064e03b81531b06093432986cf0cb6169425e8023053a0a1c153872d0f16064a14ec15300ee169425e85a7026e360c12686530d9e2cac32d8991071e327c40e4153853a1dc403b8b8101821dec5908b5d0fe61db4060807700460a745c087710ef62c845ae85ab0e4a1ab41b681530e8617942f180090eb207dc3b08e1282a701dc060801300460a745c087710ef62c842d581310d562d743f9839b009a10dc1c9836d06f6124c24887250d5a106400680bf0bb617942f18009176a07dc6f782b50456054c038875c8fe710646ff8e3306f60dc412785e500111dee56788c08ee301dc5c0829d0182179c3b8475d9bde1d74088877b124e238476289348ef737f43f9889b147222623b8c8c104920dc41bd839b071e38cc485429d80ee194c5c087450cb6008c060829d0ee21db41cd88c10bca178c2f48e130eb11dc632987450cb61dc4353877b11822c845ae88d90bca34da46ccd7503ee1d642fa8a60918316942d384d9026201323b8c6af08721dc459085ab026201343bdc24906e20e3c48647718b4e04c402682490ef60dc214ec0770ca62e043a28023002603043b88b710262194c3a2874f0ea2065432d864308321364402804d00c613ac1308249193e385c1b881e504261a9c1bd839b071e23644a88e4311821ebc1648c4700520c2c0e3816b0f962d3402b829d1c2125464a88ad912ad2e0603b8e271642320c5c040bb84f20132011c0770182008c57b8bfb01760954004882d826e0de2221c0771b0609e61cd876c8177008c03b8bfb1312) (ReplayFast.packedGroup 6 0x25244ad86e7129e186c42488850b1e29e44ee8b6f12b6021c4a4894f13ba29e4373861b10de2124442858f05b61da43b3826f0292134456785be96df233c0e187690ece0e2417184d117f216fa567c7690ece09bc2de838b159e1e925adcddb167a377c7044b598a22185a0fbc1f71b892d5631f81b2969b0d041e1831a967b162463c4b259636325c3ca4acf883e14d43a082d905ae1e52561c1e519750aae15583728a7314e43a04aad801a02f243fc34703aa08ba3b9c7570682330442387728de71bcc325826f0ed101b62e08b51170617045e4406780da019c43f84510901229e6b988a68847108c39d8caa953b0b9c2a04a99872a3a9240ac05d09851dde6b087770b4a12dc40a41c98392092c1434a898c7a12fc4174a7f94ea12dc3694a759a420132538c63f158529566228ac5138b12dc6b9499f9ac2360a12dc24b04b5265e3ab8c2a9317001c5aa498389da19c24bcc5bd171525ce63388a786e60dc409888a692a30cec3ab846108ba36ac4238e94906718f441948e189aa192246ccd85078631d41b888a7849a0132432c5c309d100ae016802b0ce9217e1c48cac8887160c221484384ee33223bdc5bd149e1daa213c4270de219223b8cdab063d05660258d9081e736041d983a4810f213405d895b114e021c07981d9067a0e94432837b15b22552079c0870d4e229c4ad80f311f2253c4378849110a233c73a82cb0c6205645c48bff14e61b5c37685af0ef61dc438387110e1e1b3c11d8ea106c2059c0a187b28ee3246c4a7893908a2210c5c68cb303ca176c06187708ef70d04486477186360ee459e8a0082b303cc73a8821114d021e45380f3129e1abc46c88e10ee218c465a80bb10be1dec04381db03a634d440984b7009a1d7c056812f14ca0bf40ac8dc891c322e44ad88f912b221bc4248885119e0b2c199838105de2e3c495809f012e1da453986ed0a6e2e9c5a448d992b6253c4aa8e611cea1c24486833b15b228cc1bd85af05fa188c35b84a31d31229e4ad80f311f202ec48688a711b218c44708935868e2192470c959119e395c40e48d9921a256c4a789551cc21c243118e7503b20d1c35b84a315b228cc1bd85af1d320c0a453c0f311f22394168895912b6253c4378849110a1abc45c832d13160ef41dd8b89114e1c3c02b8c5f171e24ac460c5bd0b761e92453c94f03da0cb447c82d1061e262c1dd83bd1092221456486770892229c1d68938914f030c434c5e30afa15b2432c1d90c622f3c33240d581aa00c2043c66505fe1d0c3198635010d217e32c86f710152176312867090532ffc45f48218c6232d240ecbff13661b5c4cb48198b5e29ea184c451061232ca40ac6990aa91fce2d78b508fd30cac187475f81721d7a1b0c38105960d823eac62717c11e3626a8828851f07ac147477186762432329c5c107f51946453832d11a102ee32b80ba872735cc6de40f3872603cc5f186f90dee04c43c98d73088a16ac362837681e70e4c32c877101e61e4c19d8a0281e71dc41c986590cae19443c686a70f26194c381804909ba139c64180f317ad194e1c6827b0f12324c1e383c5041e327c706865300151e363b8878d0d5d03ce2a6874501e61d623c6c51f0f251e261c7827b06e11df627385a48ee3256c1ac8771119d1dde6b085a68eeb04c41db47619c9226421f3c3e712f10e4e42683928b3b0de415a81370011124e633837287271dd4318849307fa30bc25f83931b5e05fc004877687270ff461784bf0b3a12dc1c987608927004c3ba8c090c621dec2498ce10efa12dc25e825503a21b3c6c1804d0e5a36bc6284493827219fc4c885ad1cda36bc25b84bd009a124c003477d80261dec02e805b0e5a1b3c12684868ef712fc20b86cd0a1630ba3bac95b0eea18cc31a8813129e25543118e61146621a42d784a319051dd61ac8771119e004c33281d9117225544a787090c463984424888514662b6443486b916d219cc0a484c91a2d1dc64aa894f0e12188c7308849110a28cc56c8b8710d21ae40a484c90f5a1f640cf89808ebf35842aa475d888a1d1a3a4c4450b4d1d1e2d385a5026212cc02646a5888a1692344c5af0ed51a062d784a30b4919fe09c899117b21112329c97300b918361c78ad1193d168e1a48de2892705ec0ab808c8923148454044879b0611162e18d2283bb343c0ee44438b821532220c1db07e5103e154831a87cf12e402e43e58972002a1d4c37306ee0aac12c40c1900e20643f488150faa0cb434440778c1e15aa009c0bb0926004c27185af0182106403b8acd0e9a0f942e583a9088e38546b743e5818202ec2498077159a1d343c08ea90e421a0469580130b5e0ea41f28d470b82121a1f2c4190b5a04dc42e43a98176260c03b425d801604dc2d640778026171405d84930026138c2d7825d174a0f9403b800f081e16b40a88d0102760ea42e0841907ce29b474543e58886097400984e3174a02ec24985af08320ebc642844709223a341f385c7009a3a24707876684bb004c2e080bb0d3a194c249801309c616bc20c8e7903c6003c20685ad02a20974680813b1ce60ea63a989c484bb01342d68c7d1d1204dc1d483e7146609721d4ce8d0afe2a6205dc0130b8a110c05d801309c62e942d784190882004c27184430176111424985c7075e16b40078447092232145d285af0832)) (q (ReplayFast.packedGroup 6 0xb6c5ee8a38901f0f94251874d101e29ac0fd87211821203e3a683e7101e20fc38389a08cf31d34666863b0cf220543c084dd1bf52f5e2f3874d153639743a685c1138616944c8813709460f947408e3f1ac6203c383878313432f5c4d08cf29d031d3471d863b07cd39f66b98370898733242618d070092340273bc3f3072a09dc1bb41ab8e4206aa73acd0507ca293440a4e7398760c8a5f4c5fb0e3a12f444185ad0c7a2e024e8c0070016007a403cbc917d2201c43a813913a139c631884ba93a317ec4e84c578e36315a567c719159d39b638d86d494d70044004846f0e4629aa71fc63b001238b43918e3e9cbb0f646954e5b80be36ba729c5090a1a1a426d7cdaf06f1394615482ad0d251c9e49c88cf11ca1c9c4504a31925628c449c4e4b920626844834a4d8a0e140c5264e4988d2105a722ce3d13d610fc3494033806600d434b497188d225c2720c00b0012375a36cc6d9120538fe3498205035a20b46b14e3d8d2e2cac3484e3b8a0e140c34847758d26142c34b459d8b3a0dc41bc827d0ee938de4a7891b152f2a5c4a44e2f8c461ae2714c6330c6a016a713c2530c621c02712c2530e011d1e4c8824f048a1d1c02d4e1f831e056a70ac631049a2f8c3694e1388ee197c26e804c99af0b2466b4e118df2121a706c53106ed11de33182830cbd097612e81370cfe11dc02c425d80be018412e4dff8c661d126fec6e71291379602480470e09378e15886d49bbf139c3814dd7806a00c42ba4a5f864e297a6e8c1fd046d0aae15583769b9b039467d4dc9808a1fb42144d078b5a341c2d34dc5893a10446784a1781ba285a223c4e5088d0b5616a879c9b13363c6c48cea9b1f2f240048e2d1b1d26763828d2313392fa62fe8be89b6b012402387029b67319c63482fd03b602cc0264a758dee29d26d8c66500261982554ca6119f62aa443b4daf97b2096242ec45310b936666798d9187b6363a6a2cd451b1e2f5c5e4cbc90272304a6c7c13708ee36226a2c3d91c5a0f6c0058d449b13017c2fe8be904bb12fc12e4bc98e3e094c5e4863d097e1b521d6c449092d0a8e06783ac847308e411a82a3042128c651888a0901b001c0058009101931be16181d718dd317e5c48c5e8cf71d4c33d4d4d8742353263ac5231b1129363aa8a4c92df0e5c63a4525861a033c066896e810b14940424ac78c662b1a551c00b15452bbe577804c8e9718c43a5414d8c1e053208cc1750231360e02f8e4a967f1d5c59f467b99f619ea6c0c1571b3135560f68d548f2f09543cb4c2b801630aa352c5e90d49161602585848ae70cfc2b94d478bee351a5b7c58716dd2f2638f8bc890ff0b0c43f429d853a2642451c755114521c616588709aeb15dc73841e183c232626b7c7511bad25d63a98974949b18ec5264d258c5e3492697c6351a5d356e3ab8d5a9a571d346954d318eae34c20dbc333036d15962848564991b1d5c64649638eaa258a08ec06302391dfe3bf8db08a630a142984c6f869e31ba6b6c70f12d51c4e38981f11c410d9603d8364992f10944744ac78cbe2b1c20b4a4398ca076411c8235058208421d2c1d9074914b62968a4298cb074c63246119d7e312436941ab992e1e020a6c6110942127c20681aa817b02240a680bc9a970e840ab82fc9a8b001c3f14d3f80c23ac2691c4e70e09348638489549a2f299c48347918f22239a687c4fb09ae01d2684c425123533e625b85c30b4902ee05d878704be02ea5ebc00717ad33860d3803281cf003c0734c8396a2320c664c5a51a8a16b23f4c0cb0fd1331e0ed8664996707646114cad9506240a64fcd6511fd325e0308e5a990b1d441ee8780817702ec3c1808698a3186c48248e189a2238205dc087017626fa53cc33f01d102ee043878b01762dac2d785a50946241448386230db62fb2394c06100be1ca23a4c57f01cd02ee04380bb0ede3212352cbe30d7a171c62842298f1633aa05dc087045202ec35289be817702ec02f8a790df2318a352c087045218c435280bb0e921b5c32c8be30b8e169c18c814f0602324e3c588288e9318c433286cd0d9e29e425b84bf04ee2dd43a44c85941208a2352c71d097a312c3524c838c1e279a631c445012a1692628c12b0b5129260458a490b5a136c2d347778eee075c5944a798c6229e25bace9f16ea016a433c62310cd312e25e882e959f12f441d42298452021c4dfc78b121508a6043878b120a021c3c582291206186c4df8a6d0056239c37389dd197a2ffc2688879159e23f2615c00700121b9c3f14c0984de0e2a601c3471b6912361a382fc84531aac2c189c30b8208a40b88617091a110a114c5c104512fe616183fe845308a45da4bed90ce241a2a7c3190a9d2fa61ed867f00b12e9e1e48ba697c3169c2aa817706312ed65da85a6957f18c46d78a798d9e31243324883897a29e243ec74f157d019e441806710f92f76268826f02920e2a5ebc00900161f8a183c675060e1d025e7c7511b1d2f261ec8a7100b520a641488e6976b0c642aa40238c7a12fc0114ba787b20f6c675475f808e1d7a5d2c0d700612e2e3888cbb051a1cd2409c24d171625fc4094087909a021a45ece990aa9223e45e8335111d2e2e1268c92970304e402e46d98db2241a5b8c28104fa08ba5b7c0b517451bee37d876c95df04c45778a7494f320bc4cf4087810e) (ReplayFast.packedGroup 6 0x1d740e282450d4521d63c587238f06242a2b3c0130f16017c03185e70e9a39743918d2b190a0abc2b384f710e9261616888e692fb241c626890292f718dc40a84bd15ee1df45674971882611ba261c06108da130c2578d46918310642a24007800e39023bbc4bd0e86312c36a8777001a095a43bcb891182317a0f8c2d11592217429688770f2a07c41dd80cd0625231e38888c692d306b410548158ea22b3438b863707be33a212ec3050ea20f5c616825d1029248636d82d10a4235943b486290c560e141c18a330b76243c1de8b46921f1ea43d2879d10ee03345df48f18c7620da13bc27704b123360ec834d05f5231e0f88cba918b06d46d8488b84022c323f1c0d90fc5220e16b8b2490ef015c3ca80cd09e921d647e890711fe234c48188e70a4221861688c4c907f00b40148c3510c120ee31d81fb0ee9205e2128540901b1d2c48347b78592359233cc00f0cf11e3668c830a8e9723ec52089028cf311746a445cb8b96292419145cb863a29e41914567801e18e434d84131a0913de3178d76888700a43db42a38a421d043138b6305462cba1d3c41f12fa322a1a8ca83173e3022194c925124228fc49441c9802623f20b8c4490d2904ee48e890f141a248a033c3290b5900d612c8bd0802b1d441ee82030645004e2f380151386160c00980891745004e00985e70b82169425b8015171e1e0c4e18c9912f600d42218d3b0832019c02c8d2910aa2b343b7878b1d2e1b5c33c890480cf04ec3a58318806b004c2f389c3002a2e3c3c185c112f6326409d858309ee106401a80591a5205c45668617091e179c3c180130b8225ec6c880150b06270c0b8878b074e185c2888787171e05d463185a5096e326469d878d16ae045c1a880670b961c1c35e8b1d039100d65308009006a2ff4537413b80be1c7c09d805b0c7e159a403c6e7116d172e31f8b310dae32f446288ef0b96251a1a9c35307fd200e2988d588f1b1d4442a477780c212f4682474b9bea25ca09dc05f179204ea2b3c049008e20ec38284bf1d6d153e3538d7c8a4b0f746e541079d7a346c4454013802a17042f3858313862e3c3c185a50dfe13dc402801300c2146c2818617093e1e2c0a58071020e2e8a27bc44300290e6e34e862f08ed0ca628184131a0d0a7639481770f0109f61a78afe84f3074c62d41c587b20e6a0d8c747183903062a788f0811706c43a2406d882621aa033c27d129900be22f841680571aec49940218c32333446140158f0e305c04585e70b8232644e180210056005401780bb00ce1704017808b0bce169425b8c9912f6270c5da80c10e3e01b2060c08b0b8225ec2f38c99000e00243c5856680db18c45ba8be30cba04bc05f402f8116179c2d284b7133e25cc37c874a802b00ac04585e70b8232644e18021002a02ec017806798c604d437c867b00b100be01085e7002a02ec045802b0c6217042d2897b0f06270c18c8ba30b0e00bc38f86bd19e634cc43a88030cc20cd40da89b2805f179c2e085a5002a270c18c8ba30b0e00ac62a80210f06022c4bd84b7193214cc2c789bf00ce00bc699887510062e245398bff066a1e32017c63116ea1b5c64940158f0e179c045802b0c62170464c897b138600844cf8bc9053a04dc6c78815049a1be467d8ced101a00bc00a83050d9e271c3838da108a22e344c2867710ba0c244cc80c109de2b5c3bb402b811617042f38c9913860084036827900be0574631813504c201643c58195049618fc033832905b621540e7876f0366385c48286cf03ca084c36b89030c36192c65d89f30056071427b87cb0e22015a194c5e7011617044bd85a5096e01d44e1827902e2185c2c38c9912d22dfa13ec8c711e23aac4a042798bce022c2e085a5096e25ec13c8817174e25ca13cc5e70b8209e440b808a84f31e1c01086ab00da022c2f385c1193225ec3c1899f179209e414e8d8f100e351440a824d14c233b440689d11b4230ac01780151882186c1948a4b0c96262c0da82331546342c13e841d0e1e0dc41dc8524902f32644b48bb48dfb076c59442798bce022c4cf8bc90dfa09e46cc46fd8e3a12f44d18be88b972ffc53986d70b5e1b3464c85a7096e3a5a13cc5cb0dfa09e240acaa90ea221da3f1c33f063d022e2f380210b82169465b808b0e9e35d2045c78b011519ee31a81d10cc119e665e89028bef0d346ab454f918e0e044a6408b9cbe0086010808b0cf217dc2a785c1159a18dc3a6897b0b4e2f840bb85fd1c89153e04580210bee2b3433c81e10e9a25a42e08e05138615dc0bd854e8cf31c5c31b85f71cba220c4ca867a898717dc3a6806308da06ac6468e748307251c4668bf5116d022e01085f70e9a38144e18d75011605d4236846b030600d42618e2d10f9008601085c10bce270c4bd8c99159a05dc23789eb17f9195e3178e3b100a197c6da8e1280430f9401045fd8cae004a010c5c10bce00842d284a317061e0c3c585fd0e0e392c4a98c6b128d17f63a68be10f0117ee4858bff11cd00863a680210c6e1c5c5e485fb11062b341ed8ce88bf71d342fd85fd19d1002e31c89710015008601083e58c5e3332010c5e717ae00840098b8314a21bfa010cbd70f0e1ac42f38e5d06b217044e185a5132204dc09883e50cf2383c40786190c762f0c2aa854d0fc600bc00a88170b0e28cc6f380210ed2))) (q (q (ReplayFast.packedGroup 6 0x27a407640d38d420d3c01e8de10b16034c0bd818500b22bc422f80b3093e127426f82a59b0a2fe4026423783fe0b0411b429784d208dc1ff8317042109a6031805f058208dc4f583fe84bb0d3c01e8af1093e12740c584df048336146ee804c846b00c40768229839607e411a41f5869e07d42c58af083eb0d3c1fb41e3866a0b3c67141e1991606ec371861d154a28fc47082e307121d043d4852f0b7d0716317869d0cbd06c60da86110c3219320d5c523127d001e2b780db000d069617e8c6901720a0c0264161832e0a3413481f482bf23445ff88ba82a72d74004410d8c5e2a4a042c08500261e3c4ad410982c2057c18640bb8c521d02042c0131219019e4958d091291004e3c38013182d007e0ed86608027019c00f84bd010a179c031871d0eee02ec27580130f061e2c2c7887511fe239c43c88fd104e042448288770ffa08a447d851b15e6112461a810d16c50426031808500c2179c38e8777185a0f840d5897a8177179c6414085897a1c742f389a3090e16b45448b80803f019c00f81090bce03843c180850176004c3c5890b11fe239c43c88fd10b2209c4828ceb1ade1c1c43b885d02a61cf44414153802623f429087510e82186c50489028213179c07080bb0ea20424072800681c31c7c64240bb959a0f7440a40858bce2f2412e401f80ce054c3c588d30026179c3c58783036202ec0428109199212fc061890b11ce241416880e119f61c7c43e83b913d60a9473588a9061a0c944af8d7f046e08c406b81cb003d03863a785e702ea03842d38dd70b5e29b44cd890282131d3c2f389e7137a15f43078c990589021648588d311fe239c43c88fd10b2209c482852105a21d045c48877039218943138795019a30d404284f50211059626984d514a5054e033878b02a6234c3c581b110ea179c56681e119f2004c4ba81e30e2e239c43c88fd104e23ec168887717121efc0b286d70dce2afc481416591ce004c47e85e7159a0ee43a686b30ece16bc2d3811b17ce0d9c144824104c606944d88a9b1205054e3c588d30026019c3c587830362179c56683b903c2242c31b87170e9a19a4359858f11fe239c47e81c512be054c19681650dae1b9c48182498d3e2f520b2c52105a2209c43c8877171207243b487c30f820e143d387dd04921cd415e828d05160592124c2d109f21c5414b829b02cb0d9c0b28312838b23fc29082d1104e216443c8c9f10ee2c0c1ec81e5019a13dc5f9890283632f246c441358db61b841d3885a80cf019c60b41098cda37b418940678f16019c48340778f16241a033c10900ce1e2c43a81b1038a04d403b8904826b004c47e874f0bce25d42618ceb02ea04d44de8db713361d2a0e2c10900ce1d3c43a81b10bce04e409b8007049207142818abd16a109262f3824882131e2c483878b11fe21d4084878b0026239c47e86db0a420d4448286230e121d04717835d15b10d460d88875002604241a8878b11fa148425585cb19d621d43c5882710b2004c47e88e710f221dc0d583e68b971d3419283df0b9622fc58283350402370c44845cb9b4a1f8c2cec8a9066e2242255c74d0f16004c47e88e70ec6179c4af88d305a2054c4be869f150a195c20c8ad50a790d46009878b11fa148436d882710b2239c43c87691242381c1c1838511a6072443b87a70fee12ac1a889050c461c2450689b90acf145c399435180261e2c47e852106a206ac67544ab904e216447383e792fa240c16c82d71472107c3ca43518f161b6c42c887902ba35bc1ef87071b4a22a41328b4104d70ae402b41ab8bce1d343178ce70355099664d8ab70e6504263c58109120d08a6733810d0921072637687e082131e2c47f8875021208a4275878b0026163c47e890510f2209c36d86230e1219c42298a3315b2219c71785bd0b7612ac1328b10821b05b42f041098f16241c3c588ff10ea2af42f382290e422f3c3c588750ec604244af8193036201843b083e70c761c842f3874d0f0220ec0fd81cb0d3e1a840d9880f06de382a084c229039220fc0d8887503922764030876107ce18ec0ca85210e42179c3a6878107722f3c1ac878b0db62b64519837b149e16ec43c88d307b2033c065889106a2159c45f838b03a609ac18082fb021a1ce40848b588acf14845c382c91aca18a4487435190f2240c4068351143a1a8445443d98ac2284418841c98f160722114c8750f1606c41148907026e179c4ef4249979e141c285824916a101de36d85e714661a0443340678e9e179c2d3806700ed06c60d887830f16242c1ec89070db624143118bed16d6128c3f943d98e9e179c009897511fa2a6c40641c58e9e179c4de87490ad506c63c1878b038a06c41ec8e2312150f662f38c8505620f743a8805f00c6172a0d8c7830f16242c0d88906838b159c009878b038a23fc47e890511a614844838985172507163c58783038a1dbc2f3859d07b219fc71487448b3b242c7278d40838b262c1ec85e70f021e0c33f859d05520dc40e286a30a620a1438184dd0b491a8e3a18db0838b179c67081c50eb916761ec85e70f0619fc3c580630d4607143ae844500b61d1c0e9859c838b0a040e241b18bce28cc56c85af06f606c24c5c8750f161e0c2b385e707b219fc707890311860f6432581b50d460aa472783708d470f642f387810e86017c0318d3700b6) (ReplayFast.packedGroup 6 0x1ce1ff807304ea0dc2039c07305420dc2175c2eb0a8106863138741034219d2238c4710d21220625f80588be702b402c45f18be217cc2b440fb868a3702052c0f901f601e4052487d812a2d72439c70f13061cca2eac0610ba920fe36785070da520ee38c8afa902b0d044f8480f87a6306a1f4c37706e205dc1f446018c0215a20a8cc5d0f120544026480d815e01623f9c2c914bd1f8e64c899100b11f8612a83768fbb189458b454f8876153a3e0c5ef184911d631c846b1d1a17ac6fc84751d191d2e69c8d9a82e705cc30b46858cc2197c0ed843d0099175e05c85d70aa11236317869d088d11a614181de888f394c71e405b8d3e016a209c76712b508e6005837b005e034c3c7846917c608e21d3c873106908e636b8239082627e44a3835115b60e9a209c6d70472023c4fc8919128e2ccc0da8ec284731da4494400b868e123405487c10fba123401780d30f1e11a45f184470c6e1b5c2358413199e0a0c69189890fc21b5411c8b5d1d32094c0054239836a08e4342874a8fc318dc34687448fbb1234054802f01a61e3c2348be3088e18dc1a387dd05f50e9e1d389288fbb0a0c0e5870500b2137420b47c185f6072c02c47878e321c6c2b447618b6624b23aec3c70ad11d2e48c8947166624a2342c93f1256019c61b44698092011c1d080b31bd61c1212ec8a1065e239202dc62f1aad00be3c7802f06f601742728a850dae1bfc4c4805a846f1d546d58da480b71da44ad402f80ba139426e834705fa0bec05881cb00b218e420b802f0d0a1d1202cc05900b500be02e84e5150a0d1c4b684dd0c7200bc27382fd01620bec0e584171b6e010411b84690ad21bfc4c484490e8a1d545ae88a1127e239449c80cb0a52158202ec3471572361412e405b80ba016c2b4474982ee0ffa26bc4d70d9904ae09585aa8e8f16cc49547258322162c13e46e5925616cc49f46a9973615d2351c27500e51a0605c804c8a270b4439987350a262b4c6f68c0b12d5082e0d3820a8cff023c42588fc8cf3243400989008bef321c47e443f8d4e17da019c753111600cc1008963087e05ec19046299ac222f2307c6a713ed0f7e1ef85688bcf13942a645d580c60fa21d5c5bb0dca1d9a01dc1ed065a19cc39e830f061605ac3128677170a0c2406580cd07561e5401d828e8b972cd43a045698ad233aa245c9b70a5228b42288a810bbe122a2b4c78b1bd1146605a818d022101be28e806e8a1f1a7434a45018b0617545a544fb8e8613ce37c8d1e898b161c5d140bb8a5602ea261c17d135a03a2255c57d08ca15b2245c0cd133219dc33a8711163d11d63a9856902fa38f2238cd3d0d2d00ce4b1846b04021a7c3a9862f0eea222c698803300ca34bc6e6444f868e355a1fbc0b918b10fb619b85a311410fae1a38a98844f008c113407b9102004c4424003800601ec63a8bb107cf13cc25643e18c3a241a1ecca65002608e218bc37706e205dc60a4239862e08e448e43d190960e9e2a08351923210944a343178472247a189c90b058b16cc47e42c183da113c3878676854b2f6467a837284bb3a94026423591ca253c0f687ae845f076c02642118916010a0fbc62b0e8107d65a18de2831718bc4f78963079a10fa07ec639005d034e2c580d3007a2882069c78f01fa07dc12e80db01ae034c0fa86a9010e162c0c5813d01ba0d3c01e8211054a0b04157822f10fe072c0268031085612d422e8235082d0a9667d83eb08c20e341bb824d04aa0134018842b15f908461e88cfb08c20a920fbc0fd0b1607d4069825d0d4e2d6c06d80d7069e00f437f821100620b140e58d8716be0ebc0fb8cfb054a1c942f5850e854b17fc54342118b16062c12e80dd16b6034c0fa86a9010e1a9c01e801108ba08d415284990856361402681d510fe3a44108418b869e02cc0c58af0854b361c20b84d709f6131211ac25d08ba036c06e858b007a1d0c2088679093213fc4f5887f0a3a168a07ec25d01b6035c2c5834f007a08d4162845d093214742c5834f01fa2bc40c5824081fb0d3c05980fd05490b1601881cb03ee33ec23084990a320fb211ac25d01b6037406b80d3069e00f411a80fd03160b1467d8241085600c40e581f6858b018c6ae80110856084443f804c846b09745ad81f50d4e2d7c06d858b069e00f457880b3054a10ac32081cb03ee33ec2f5823484bb034c0fa86a9010e0d3c12e80d906260c5c04780b301fa0d4416284190f1624ac11c854086a3146c28e8cfb07960a92162c03d0b160c4c06182c509310c5e2c5834f03222bc2189c58b062509762c5825d062702dc2a98b3d09c6300a12ec58b069e00f412e819118fd021e009808684bb07d42c580c3069e00f40c28af101660974162c4490f160a5e4958c35127109760bd82a504ba1904215851d093109760bd82a502fa1a9c00882348473148c290892c846b147424c84750c2d07d6069858b069e00f40fa806101b603640c28a43197e08d40088470846b162c1a781f5030a2bc405980db01a6036401e806117be08e40ea851d009907d60fa80d30b160d3c01e80b7015202cc07e82350c82097424e845b08ba33ec07682c11ba108d600881cb18ca286c004823508c233c212ec6410856361402682c3052d034e2c5834f007a1a846f0823701a633ec231825d093e127405b80a90c8214042178dc513de)) (q (ReplayFast.packedGroup 6 0x25b2255c5ff0c0112262dc8ae4890b14a43a043fd8ea60ff2241c0cb0ff5111e2fc85f50ad107de16981f681af1d4c6fc856b01b6035c223446f886e154a236c3cb079a15a20bac46d02ea0032236c72b02ea003a22ac6030a9a121472643fd8aee11b42b543e399de0c720e1c4250e76193443d81c1038606ec58d87a30f4a135426785450906027401c43cf8afe25921dec5870aad0eee30d874113ba0b8c3b4417b8c8e14ea074c17b01d10d4e42a8058869711942f18e8c862b18cc02c42b78e7a19b418742278376089c5e542b599ba2c640fe8b9a8567148c2cb85950006049402984ac855f17bc06d84aa853b16f4116c09b0a7d089e39d873f0a71084631c863b0c81082e5f18684840b15e425d420383b610e42d141ff8b0e15445a280aa83eb01d427e85eb0ad5063639e87d482bf186c43941538026089a0a5c013102504f60bc829c8273004c6174133825e396a058c71714ad01660588058825b04b402c412f82660162071c0e300b1029e0538058815702ac02c40a981520162095c13900b102260448058801f003c09e400d801a04f2074c00d01d1046e45685b311550456189890081db0f3c48540c18dea26fc4ad40af807a259a04ac08f01860452046c1d3036500463ab884719820162004c6f900122f8c10581f50022016409780af138618245d1401197c61be42228e01002201ec2b486310e8a03b4046407b888a21f2008c6c5025635e2004c2bf0026256400482bf0022021c37a820b0df21bdc31886d7064a004c47c895b17fe243446783ed1aae22e2004c009002624ac49c86d70dea2f8c0a080130416004404a858f0a42276447c895b00f6253c0e48b8910ee1e9c3fe87f70236326c2f0816d0ac21244060411b96c6399c22a80c18cde159a004c6f9088a2f8c5a885e30012169c25f80ad825e016204ac0950022004c4a74095802624ac009820b11f21b5c37a8be30b1e004c10582bf0022025404386f9088a256c3b48bff06f62434467833b18ca0bf405688811d3102fe63285f305f9025647c895b10de01ec42488e505a20c2c1de83bb10ee015c387873309da19da046c2510012003415f80130022021c37a86f9088a082c5f186d70c621d6410181b30cba074c4ad8939011a1c1c35e82b3054e16942d585db029e1da441480c1184e182401f8bdb171902360098939011a2dbc495882907960d0c15a831b056e030c3b480c1186a114439c8b2f0a22176c4c8891a811b017c074808d079620a2046c31b064a23e440e88ce80130afc00886f9088a082c0098be30dee1bd436b863116a2178c70080950d8a169c0048699029e052c3c98821017e03b408d81d30119046e0d98e6f055e36341a940ed839a3aea05fc7930b4602364ad8b9511f1004637a86f904162f8c37b8631011a063405f84bd0d8a1af408d8009040a00443a981ff0d25004600482050022003400984450dae13dc3aa81b301da074c32c895b12561a5449c8521089211bc1f185610bb6169c34c814b02be032c450858b0c2e1224088411b817e1be404a40bf831a023400686f500260afc37c844504162f8c37b863116a208b418a86d5047631245a1815300c217942d4877702361a640a580bf0d361a4c5868d71089213f4108892b0c2e24e43c9858d186a030c0878343155e3a8218ac08d0e321a94004422d84a239b20c6c08d0df211145f186311c020634095834b0011063637c84451c022f8c5b78b8f011a004431880950d8a1af40048205031a15343af8b7f0aca1a540ffc65903650636318865d0365023637c844504162f8c318818d171e2dbc70081f500b204bc05785ab13862e8c5f280950d7a15942b4822d10da02320fac4bf086a18a20c6c6f9088a082c318818d00b2326425f836b0bb6178c2d581f50e36046c18a89b503fd0c5641985fd0d2907fe37c80130dee11240ff867d0b4623fc5b188fc83ff082c31884bf1cda004c37a8aaf04763a820c6c6f9088a38045f1812f0b4e17a42b485e30b561af400786f50dae18c40ff869d08de08b400985e30bb604bc4ad876906f619f40c68af483ff04bc22285a70bd215a400985e30bb61d143aa81ff015a0234075818d02b60dec2f485e30bb61da418a41ff87c61a540ff8b15125624e420c8521165e030c5cc808c87c7112449c8b6312550d2e6bc8e6c84170afc70885db04162f8c09880130df218c42f184450bd217942b482530b5612fc35e82ab0e02203c6fb837b13d62564467893911ca0d2c02c808d018603ac59784c512550d2e69b81b5188d0c5649b80c301d62cbc262892884172f8c09886f907fa1b142d686f907fa1afc5f181310dee319c155801315d615a44e9831513b61424504851f11b2352c1f1820b0696196434a875887fb18c453a8a7e862b18c400983fd14121bdc5f18c6712e62bbc0ab82fd062a17524c8c1910b16185a29ac73b0ece14d4324498b865a00ec6aa8a3d019e1cec39e87d509f22b8c3da4985889210c420b4983805e09224bec0b71c61035e06b8d9682ff05fc722492d953e24b24bdc9551292019c51c492d8c7218ec02c42af855e083a491c71d0e3e15a2490c9231c5e2492253c4a71ad5247e45685231155037e04680588063037c01841ab835624aa45ec76b0b2e0dec08d8374917710d4332415189ce0542441c58112c909d6582878b1171) (ReplayFast.packedGroup 6 0x52c00487631092221470081670e0a01ec02484b70efa139418c85691a022d442ed8289127218a4495867d05460d240c8894f047200b20b3c05102a6052c141827b073e059c1a3834911420c0445c88f911ca0b4474c8319097e1b0402f87451d5a06cc0f2820f0ea61a220b3c27f073e353c18c81890e91054e0a5876300a20cec700815302ce0a0c1cf82fa82cf0cec004870500f6012465883190ad2340435a883682a70cec0048e010b4e2674236839f04fe2b2a0a5c05111f2050e01488ce80a301440a1863d0c7e1b04361812b1c1a16aa0a1c0510dae050c12983c515760dc20a1c0510286052c0a888a70fc612dc2d5836b0255052e0a180510dae1d8c1e38de9097a052c36a836906de2074295414b897a01443bf85ad090e052c095414384aa050c6f485c51c01051e0e58cce82870f1c416405180a218fc52a8c450fd20f1c25e8de880a3051c0a18445025601444e2852a829712fc54487890efe17142d24147871e052a0a1c63d097e008c7448444824f0d1c501411f8b062792041c04d1a72278a028cc4502a5013e3958574805b043c089858b008500a601482bf06fa0e041658bff0ed62b645c384d500a214cc04185b9005a2aac17980190f3e1eb43de87d906ca0cd44ac402d81060e040148ad9170e1dac5ff84d506fa16e400d87ad0fb200b409185930f9e1e7c3de80510a661b9c16587410662084c437881312922d241778409080a023c1b2804f110e246a041c0510a660e043b58bff09aa2e1c1be811f028e006c04183331d35020e08f814717fe1b9c1c0876b170e2b64041411f857e047a028c2bf00a2047e014895880a3047c01480511255020e041814310e200b40cc8c190fad020e00d8bff0dce0e043b584d5170e2b641be82cb0f3e1eb432287c50f9e1f643a081c7005a020c0934051828e006c5ff86e707021dac26a8b8715b20df4165885f10ee1eb43e187bf0f9e00b402882ef0666071c000812783322372028c85f07021dac5ff82cb0a6e025c3a0812702ce01420a3c38100521dac5ff84d5170e2b641be82cb05b62aac179832506660cd400c814704ea1e7c3d687a90f8a1ef43ec83650a6e025c3a08051077221bc72b8a251866253a028c36114020144133411f870200a460f892a80530e043b180130f161dac08a83810f161dac009860705da0dfc1be82cb13762ffc26a89b304e21eb43ec8ad9005200b61c082cb06c621c414a826280531e2c5ff80130c0e0bb44d9827107021dac1bf82cb137613541be879f0f7a1eb43ec82ef0a662b641b285bf0f9e164c3a08331033a00b408f8027005100b61c080130f16181c1768bff136609c43b5837f059626ec26a837d0f3e1ef43d687d905de14cc56c8365177600b43e783310dce023c20288871206013c47d402d8f162ffc009860705da26cc13883810ed60dfc26a837d059626ec3d687cf066200b42048b4885db0e043b585af17fe1b5c3b182db160a0cd408a889115b21b9c2c3890712061634318860f11fe0bb447d4607857e305a22ac60708a908f611e86ba8c8b09c46d3833082ff394c0bf405180a2049a1bec8790f162212198c6451759013e21d85830aa500a61988381177628d41be8b490f8e013c014833100d203e2202c4051671176602580470bb1171600985c50cf7256c009828185022a344a442818026074433d82810b8a256a33dc01304be021a140c5af00260a043188e4685030a042d7844503ae20ca140c0130b5e11145198a7b12aa36c433d81b503b60a040a586f483a3004c48681d10c5e16bc00984450b8a076c4ad883394f636c235fcbfb0ad1074631780130b5e11142e2895b0d7e28cc1c78955001207446d848299cae203a40eca7d12b5204e12f88b906662562407c25f12b11fee472832d11711fde09b898e8fd30f1475f84b7114d07460e8814a88ef197c23b87028fab1a74043478d8c420b5e16b87408eef1f3c0e3475f8eaa228c603831e8deb22e412f88f9119e256419989b28d7f30c447c46a5927a16cc49246998a3a10e42504407816e101a34ac37107aa0f4c2b4469380b20bf2344c9390fd22392337c63b0c720164478466d8c7218ec02c411193e230ec6de40ab81560442323cd21129d180e4a6870912a517fe009895b11f21b9c2ff876917fe23941bd88cf129e004c4ee890d0c0306d470c45ff802629b45c486e7074e1da45ff8385129e0b444ee870f0c3621bc44288e10f4e1ea46f687cd0f1901ae47c88e5129201ac424895b129e29b45c486e70c36231c47087350ed229746d645fd884a216a295c52b0556169c2d585050ad114ae09b8992889711b42b48bf903fa2dc2203c2ff03b6275c17e42ed859614cc5398bff15b22e1c36b86e70dda241c481863105da051c2dc82f3118a2402176c903120e18c4165882710f21e943d487bf0f761f34203836505da14ac0788740880f240c16582ef05e60ccc0da8407038d0d96051800106c90bb61658859104e0cd45dd82ed0f2a06d4203c19d1b62121448040f18896101c5de80f108fd17562ee85df0f6916361928c7917ca2d144af80ab0eae285a2b3c37b0d11159607b8a0f15150c5631a83148467075c119453b8b22219a29cc7111ad901d65158074827704ec49240c98a52177c064855e8a1317ac6e744f78eae17bc553429b8cea0a6c33844c5867e))))) (q (q (q (ReplayFast.packedGroup 6 0x21c1a5878f0ea611941578b5b16fa12341404087869200240c8858116b61d6c14485e3010e09c46c2826b022621a417e80ff093a05341d78b50851300243c78b5b05460e343c582890c0a09ac14042898f1e00241a482a3071a1e2c0c88b5b0b02034c144851d0f82185c2ed85eb0ad20f141ff893f12b606ac372806d11790a263c7800906920a8c3c58b5b05110a8e004878f16b60a8c6c282a70c1609ac3c58280854f099c0048b5b0f1e1e2c4ad82a31b0a034c1a482d3054e176c4c885d905410b4e169895a85471e3c004819116b6160413380d30a3a1e2c4ad82a30c2e176c15382d38dca1daa153c8b9127e23e44a781ab0dca165c168835b1cd50a8e004878f0a3a1e2c4ad875b0b02034c2d784e30ed60dec302826b0d5a0eb442b42a19b160132089c0130012160406983490eb61124232845d010e044c6328856822702a45d2811280131e2c004411b81520bf2036c2a10d450026133847900121e3c15184c702360b6c036835912b61b94153428386fa276414142a786fa21244ad892b1272104c141876a85473614704800904ce11e41a4806d051336cc140c93f12b602164958ca1129101b649c837d109224fc4ad892b11f216cc60f81c914a62e2453682d1070a10146e440098b16064404282710f1e194c133806d050200242b4851b0cf6185a004cd8502ba1fdc47c837d03620b44424895b1256002449c83d91cc225540e48d6517121d9c3b480bb0c56052448742818b160644042878f04ce0d2402f8c7f069206442c582711b0a0a8c329895b1256002449c83d9050223e44aa899105a2218424a848f1aca252430c8476810b0214144826685470f1414ac37105420ffa144c37d03621d6c3b183490bb6194c2c5819101a622e44958009127239844aa8b63165e1da43b38449018603340a48e1d022604d44a7808f1292040c3ea84190736319456380a88507293c6b3427b99ca212a138c51d0b86185a135c58b03220d2417d82fd03b6074c05485a30c6610ac22e851d082e136c30b406d80da0cb4133c78b11c9046e05b8e09073e3652085c5eb0bde15a2036c0d304c60d24036810b115e09c408d88b7143e0bec6a6808f036a073c13385cf0df609aa133c0d304cd046e085826301a622bc08d80131171046e08d8a6c84e301b41a482fd0152023c069810b115e01b4131834905f606d4421846904ce25fc135ca831165099e45688ab10962e72085c0d300da098c45583490eb60bec17e81d303b6023c05980a90b46099c328810b116209ac0438659115a247c425853f116e16bc1cc426b885e18cc32f8e1317c622cc5b08a66821710bc319869d08be28ac24b810b0935099e45c88a505a20d64009891f04ce22c41348b93116509a631986f7096a1842133c6330d3a117c3a6847080db098c1338d8501a60e8c45b837b0eb610e43b4876b0dae16bc08d81c50faa064428e858b10ca185c24b85e300d9099e06983a3116e0dec45788070ed1098e2c480b71c1211bc6c242478bd60ff2019c3410065084619a8baa841f1d5c1a28a16836321643c5886e833b0b4c16a41898402369419e8d9f19de084417e4167925e226451b88da82530954126812f025212d402641578cc610344d340278b762c2200bc37d002e009c3d941538d4e354a096c12d0099052e2d98a52828f161c6ca80b50e95050e0c883410b161a9c392803d15e231bc06c8699009a05540ab82690ad2146c5768990827302dc66a81d51b2901ee04e85d080d710b42a6405190a21d9a011c6370d3636a4190400980a20024140806b00f618c431f89490272008c47c8029119e017402c84b71d86155420c81b082732214424805111f201ac109807b0c62252431b894f125600a430c84270dce1da44d78535070a0e0c3c6881080f7014447c814300d60024140802300a201ec09c81d50c2212dc6c2814a82730a04004807b16ca01ac1a38023031237a475f84b71b0a0c0c5a985f3009901ee03580090502072c03d8e01027101ee0a3839f00f504e674f8ab11bd101ae00482810046014447c876304be256445c8029119e059c0438139041e1b3436784b7097a067459881a902a60fb470d806b129106766c2819c841f008c3b186190c6218fc7008949031237a41078e990be612dc0268d8516a606d46f3420f906e3954192806b8bfe01aa09cc167129e014447c88b90052233c140870702721864318863f0d8e297474c8e5511c904e60b3805100120a0447c8029119e380439682a7055a008c09c84b71b0a083c1438ab10295083e12f805111f200a4467816700120a0469f8e01027212dc6c2872d055a2cac043894f004606d410782471292007c0a54247836a059c4ee894e841f02344ee894882cf0024140802300a223e401488cf0c6e2bdc0b3871b0ad2083c03d8189039e06cc347874484731cd4132826a841f002457b81670e3615a42f482810d9216920b3c00915ee18dc02888f90052233c14080230d9a1b3c25b8d8502ce06760c48de9048e052a0c4cead1d39059e598807b1af1054e36684b71b0a1b3c0118661003e06a40a5c04d0be602b470f401f8c62007a004c6d714fa002412f87630296054c0b38e010b56169c4ce84b7097e1b1436085db0bd2178c1418569031234ec3a280591a1a1d620c4c2830cfa0d24405416780a223e40a988e505a2) (q (ReplayFast.packedGroup 6 0x1d44096832303ba06b4154836d1b5d07763a883d7025a0c7c19182b1050a1c0c27282f500ca08041db81dd14450bd600983d70ea20de409e86c5029e003c04482b1050a1c0c2728ddf06f626fc2aa81150ea20f5c09683f5063d0ac609682f505620ede3a883d706461a0c10486e485630afc09683d70ea20bd464a837906f60c7c19189bf002604f435786c5041a0ac45e783f50c0a313c08a42f587ae0de40a7837b0ea204b418f832303ca26fc17a852504020cf440a813d076e1b942b487070a1a142c2ba852f03ae2b642a9894a8a5f004c3b58ad90d490bd61eb8379029e0dec3a8812d063e0c8c4df801305ea14bc09e86c5001e2cac0448bcf07ea18143048551022914be1eb8751025a0c7c032862f03ba198217ac3d70ea2004c03080630d8a0834390862f1ca62f3a0eec2f503b904b61eb80130a5e04b41b8452f8ea2004c1eb872d02ea0ab4154875b06e62ad41bd8cdf179e176c12280c3137e181430485ed0a5e33dc15289d707b21dac2af86448a5f004c29780d5168a045608a876a8a5f0afc02f80c3002619f469683570a5e1dac58386448eb71cb43a88dff0e5505d66d78259008e05d23a4cdf30d891cb63a8899a8e1b241c009867d146616cc36d89208e0b17c45e746c586e21b141bc46fb8e0e1d4456183228deb1b3c08e86cc8dcb17c43c044158b121052300c2bf1211179e15f8792842b0dec3004161842a058213bc0130cf906a60d482768a0f042c2b544e789ce179a254c923182900d6023814f0069069663381a4894b1e4447a432b8952129419543e998c21b4c36783e90a0e1a52365c1ab05a5195659d83ae826718fc66241178eaa32d463d863b0c7204cc0718b3f064501f603e81168b3f0c5432a859e8d9315e45b646c78e762fda230c4610ad119ce31988ba856f1d0415b85608a0b0b3c17645038ea618dc100883b08da149a22bc6730cee189422b41df871a0c0417e834703bd013e31f863d0d961414281804f06ed0c7619d831c8d8b053c00642f998ce10f433282f90aa91b0e2c3833f080d10de18082fd03b23962035c06b086d075e35381d68bab01ac29744e18d2a04b62ea837882530d0c3af411d84a6093409485690962047409644d789c2135a360c3c50eb91aee05e8dbc8213042403445eb868e17aa29cc0b71b2a0e7c29c46ad939e14ba351c04314b502be0c280ae8d371b9c32582e985d21da234cc10b163119f633e8900887f0764246843e8d2f031c02b46818ae6021a33ec78b127d19ee266845c89f305141b544598d4e39c2223c5d506e1100e31382ec84cb024c2a0425f89f209920e8c93b002625220d5c0cf061a05bc59741079baa11e449581ab03a20f6408341d183a21a7431787531002119434b82b1088e15d45e285a6820f239445089390196233c04e825f12b2041c33487270c26089427a856102de0abc3f88459080615020d5c84d1baa24ac46781ab11420274495895b0dca14fa2a7c6350a9d198e0e6869f1a2105ce0be8172886f15342a88437101a013232ec4f90e1a0b4a329c78b11a519465cb80f68c8b1d8448e462b8dde332c3b4462983220cfc1c683c300e5123624682fe8c270b245df46118f16253a0ebc1d7169d183e5e682708c17232404e889a8c0f38ec4b841878c7618e405488f0822f01e418640d9830e036408b45ff8b6628cc50489068a87007400c85428bd7327454284391b0911160fc84448a2f145c02287f88bb30aa44b441a7834e08322eac14f02e9027e04b809f0655173e693872f10f517161a082011b7116fe1a280d5064102be06c80ae8b270d14578458d95a60dfa0eec82b03b907ce15787d303e5154e7108df089fb184c5db44bb926a10f402e407180e232a43c9449d81c630a220ac43b093a128427e84150975151e0648056841718c41054539869a377229bc3d71ce627b2297c0590aa114b631b87190da914ae05b834d03b20bfa289c5af17c909fe2b78d81175d08ce13f8232845f08bc70d43df87ba0f7a253c0b9062a331c026449b83b21a9c5a744978c62184433244958a8e2392247c4e50cba386a246c6330c6a02a2245c7551115121e031834108da2812237c1cb024d11760a482f2820b24bc489854711b5040608281010aa5111612a8b548887074c5e3432d8e7a0cb401d818d15c60aba183c3070ac10df6125804c86570b54138431180ae09c20d8c0cb06560c420cec1b1033908e60d8837d047110ae1be8644838706c41be81c2882706c41be85d4881306c41be853887fb0df40d884a6837b0df40d881bc87db0df40d88512807706c41be803a878f0df40d8848a875f0df40d887a0875b06c41be8bea83c30df40d881e087470df440841f183620df40f8439b83620df4487439986fa21da09ac1b106fa04d21c5c37d08850e060d8852c86ff0df43cd436f83622c921b5c37d07150da61be81b11bd90d960d88bf286c70df46b34361836214ba1adc37d18bd06360d8818c86970df45e0433183622c6a179c37d0b7d00160d8800485db06c43ce42d583621e52169c1b106fa25aa157c1b106fa1ed202bc37d0362015a153c37d0f3d0a8e1be87ac808b0df4022428986fa1ea2140c37d0f4d09c61be87a484d706c41be87e681d30c84074831c829b34e43408d3a82270df40d88451131503fe69c8be4810f1e2c004c0090b02) (ReplayFast.packedGroup 6 0xf1e09580de873b19cc02c4357955a328a191c4a306410bde007800d01510aae1bb82ab03510aa62ca84ff0ad106be1908e930b5504fe31d8a9281db0d8414440e185c60a6407686d701c20d5c3a883dd19ee017c03182770e3e3a7c3a2863d01c6127419182a918e21b44260804909b604fc3b682f701bd038670785ed01c103b63c180ed0f1633f2076c4ab05c61d4470781af01da36720d7c4ab0ea20f7c2b4878101ca06ba1b3c9330db624da171c2e3131226d41abc7850db10d562d987651cf50cb631d8639067e035458980d085c72624673862f1c1d0b861628b6a85bf17b412389951cba15a214cc78b117d0a4e3538666851b16cc2918ca684db14a4516423b86d239aa0fec625078d07ce32e8238830f033c19640d985b60cd41bc8029113d03463178186812b1d5431d820707c501fe39a84cf0e6d015e2be810b1a3a15a201cc675053607cc000838a800b22fc19a889106aa2414156800511f600e42248451079e23fa01cc8bf066a224458282ad00720b8c47f4039864a22fc156895d160a08ec19a8355120a001447d803906ae09b451685db01c2243201cc8910d3223fc506890704da28b454080950ad200e44db8678807305b444880570f4600e4240807f0cee07946e3890c812b030c0b684eb00ae1e8c01c848108fe106403f8a0b13ea19dc313890303ca07cc18d828d0e6a1b5c486871d19be2afa03fc5db0e0e1cbc4868bcf0f0617ea02bc0c30f56015c0688711059e01fc33b81e505260a6418d836711ce0f5c4864005917e0cd44488b05055a0d54192800503fa025434c88fe812b162c01e80d90ad20b8420c826d05be10ec47e8c35012a150216fc90d120a240c2f882df0e0e27d2170c5590a36241424c84a10a16116c43586a71206186c16f873f0a5216b4286854c85bf2414481861b121a2f3c58588e6800b0ab445f83351122162c1928b05007a036422483cf11fe09b400284990a3607f42b4426d8a5219e2002c0050876240c20c8355120a186c45f864d05be1d02002c355120a0ab458288bf066a224422483cf11fe114c2c5803d11fa1484002861b0cd6189c48186a71772127c20c85110a7a1504399826d09aa027a002c2ad117e0cd4448800508920f3c2d6400586aa24141568b05117e0cd44488449079e23fc47e852108a6162c192803d01b211e441382cf05960b3416f82e1000a239c29f85410fda1064268842909322774541851d0a36242c483839d0ad2094c34a45ad91fe359447e408b8e76022a040c73f010105ee39e817a80e70f0c03943d18a460f4229bc7510a6d04ce09986f48b1f011c70a400d8b1e0032007c58f001d13062c784c0827f163c09f45ab8b5619f22d3c5a70cf904ae095867c815b02b433e44b9897219f22d4c5c90cf916962e6867c8b43168433e4131826219f209bc1370cf912ce259867c8b2b17e433e455f8bd219f22a9c5e50cf914be2f1867c8a4b171c33e45198b8619f2286c5c10cf912f625e867c89ff17d433e44af895e19f225fc4bf0cf912de25b867c81171cf404542b38b660aca039c34300e5000e2d9800280471d54011445589fe1152225c3410895020e2c18082893b1d5c24e409f8032027a0dec01b03790eb600e83ac8747006c1d144e1809639da1e5c3cb1a2504a62368128898718bc4c144a58d421712215c01b0855111e19d8770856b18bc3374229867a08a2107c20f056909061a3824080df160c037443f8b0e14620c5c69f031510de31b8c56882318dc7364329868a0ca21fac34d087d047612a811c876f2694420401f8df2007a046c63501190926317824886f3223c252427584ea22d21b6c42f177107f61568b0503fa0c9448687511b250d5e1aa8d1712090d5619282ad160a22fc486820119be239c01487228653037458943218b4a19f2183c5a90cf90bd62d6867c85c72c6408581fd0eae03741a28320857f18cc31a80e285630afc21b42ad857e390a038c2bf00e10a9615f88ca849f0afc531423b857e2e42106c2bf06a9082615f895683bb0afc49341ad857e22720c1c2bf0eb105d615f86ae82d30afc355414f857e251209ec2bf0d6104b62a68419197904560e58eba810316542cc81690101040630386908117187c310839a806b11441834021857e35fc484401592a6251c49483511471004e09683d70ea2004c01a805f00420c8c00a82a904120dc41bc8a47029e003a010c03500c60f5c00984e1055a2f3c2f6812d0ea200d4009806307ae13841568bcf1c1e182430285db0552337c0618021067e130c29b837b0115008601a812d0ea2004c03183d709c20ab45e78e0f0f16182430285db018600846c18373054a0dec2a8808b86521da4597893680430afc3a880350e8a04b4010801300c60f5c2708e0f0f160aa466f824f047619f46ec8357030618e4208890311fe05d4080864b0a521d0462982e3022900d600983d7006a04f43a8808b0e9105d646186b91166250c5fa88c8827b36bc0ba8446806b04b41eb875100260c8c0d6820103f236bc09e8a47006a003a0d7c9470df625320d6c75107ae0c8c3a281af041a1a2c382412d87ae1d440968323035a2b445e882a903ba0f9410641dd825a0f5c3a88323035a2b445e882a915ce06a411d89ed137e080464a8815027a199c37285690e0e143428585750e1a10ec72f41ad87ae))) (q (q (ReplayFast.packedGroup 6 0x24340148b870ed223e41c480d9099a134460788e117521ce432788b90e7a0a440b08c43057a23943ed830b0f5e1f440b583c081b315c44ad802911f22e1c299884903c229b42d7890d0dce19a413880d91172310c47281c38592070c2c6873483870a8c4048ae306fe13c438a40d9909207045918bf508321cf41b28a8f03c603620aac6ed191d053e3a98475086e042c2b4856f1a2a09546f940e3840a1afa06dc4bf0da903661b688a0815f052432588e104de0bca01ec03d029e203c2b8820903ba328413b40978a46100a01ec03d158223f201ec03d120600f404b80af000a070a057c571007a242a04bc8bf007b1e2c4a4803d01b2233c04b83ab093606b419a80dd114100f6467803d0756252201ec8cf093606b419a88a10b16064406d80af0e4a00f42c989390186023c29082970a82112420c84990a3614742b4844b009a055424340d99292036446783ad093606b462182e90a060ca407142e985d600a46818c9705d10bae2b8891906a2296417588170bc62f2c37486eb0bc900562b88753130e005206cc8cf01b20eb44a440d98ae2126c0d6875518861294100863b0c7216fc06c43ad919e0eae0e182278ae2256a0e1cbcd038617c411341c38e7a1cec310861f004e182206ec0dd0d6a1a6204bc3ad012e186c42f87b907562f2c29081c31221025e4988839122a1484212885f1542205c2dd80970bc60d9430743ad8ae2296448c8351129a186c2f14227844e0eae5e6885f084e09c41988741059e0eb454e864c811706ac04543878a5e15ba166c321097e114a0bdc52f12e9038e071885102f6226c2fe889282f7214419a8769070e0e2431a83ab00a227340bd827081c715c44228953113e0cd404e856b11ee0f4429780e282f7027461f83310a8205ec16646758ae2242a166c741053a0b3416783ac8ae31e3c2b8456b8c3a089c2b58b0a8657188c5c2832b0d6d19c63c589388cdf31b424e466b886a02b2333c46d08fd198e2d788c088c311842d0c46d0ebd118631b8843107e168423440db81ba220c06d86b508c10aa615484808c8b12fc17a44818902169c09b85688c6b250c48b860b17e116c619085a7196e3a0a157c2af05a60bb414085b1166d09f61a7827c8c33148c574427f8ea6091c2bb8a9104fd100e3ee84030e810ebe57183ae8c13027c36382f08c0f1ca44ca43a9978a190427083a880b70cf402d45fb8c621d3438b80b104921b3c2ec8bfd1a4a04345d045f9951602822fac0a905fd17c600e8019003631dc40d43b7876e206a2f4c24d07d10e6e210841b073515ae37086e3165a0cc41384517947623e21e9cd5b07a61a6215fc7570a5e32d415f856e8997132c28b44ef8a5e15aa276c4ed09de2d8a1cdc2d704e101fe03f839a8bcb187c04f45e38e822a744d844d58a2a135439c45cf8c36342c22885ce8b9b04c402645b58abe15a21cdc5170e6d02ee05d839a845b16d41164505833e0f563df8270818b024406280f4822f0b3428240fd897e03f2071ccb50c761d5c65a81170c720f4c1ea80e31b4615d22e4c63d096a1b322e3c555170616aa2e2cb8319021b4a2cac5950aa9113648d8939089a177456e45c38ea619b43a245c189821b522d6c1b50c9e240a2d0ca4d0a5916562d58b210b4d160671c854c87b70f6c00745718f0624322aec4df03e9153e25c82b6846712dc0d782328a771ab402641f990a60d4c18040e983f203a2288c16f195d136610380e8846715442aa860909b20c8203ec07d014503f621680fc83f702e4124869f150a10f421a804d00b207ec11944718c5e1a7423284708a1f35ec02c450b8c7e18f43494501826625da27fc38d040a2fec3608569026e0dca22cc4bf0c7a1b3206dc18501b5104622c815286ef18f4095837682f3081425b8d350b560c840bc84108463093474486c10b4215720e6c1cd03f608c226dc6310322133c36084db071e2fe226dc19107c6136c25b8d73014e013226dcebf0ad2157c19044cf897a163c1934181826e0602102c6370e32081213ec1910b1609f2003c10b000d12ae324864f0c4209bc1d142e985d2193a208c5691af21042175c2eb16650db604783bc814f04c43f0815b014e12fc2d5427d807a2bc413e86630c82117c1b644a18532233a24fc1e50a1d036e06d858104f9126e156878b1051120625e832086f3013409885a6864f0f8c165c4bd056f154c19040b58e9602d407f42a5871e0e443a54275896e0c82102c4bd0d99075e2868c4e835b0b6c199827482a7140462781ad02a6256c2d78d3914f6075a0d6c6a70876126c4b083150aaa200c6ef415384ee37540a98299040a0a940d6852912660d9c29d8766854b3754165894a835b06b46ea81530532105410282a50ca6004c165802911e50a961648b931266226c06582b6835b37540a98299082a08141bc81ad064e194c00982a486f30a6419a8ebd1136004c36d8bff06f110563538dd5007a1052165c6db0ece16bc627420584ee24dc4a9894d0a522e4c16482cb11c6004c47b41538d4e0814364854f0c6619040a989c70c8d054e35382050c321b242bc854f02a618cc2b884490c8219c44e3894e88ff1d5c4518dcd063d116e0ec833d1cc9114e09585a685af0b5c1b743e38a32149402643df826e157c2d343dd8bb6169a1e7c2fd0602076410640bf887210bc6c280bf045d) (ReplayFast.packedGroup 6 0x74430d869a80d714bc58c401989420064308405596f6086c06681bc80a7177c0678b068037311c2158768803301542b8835901da190c5c3809f02aa1224035801904e20a2406283b10ce214a442e811708062e4c3a0805300f2006c0c682668037000400c8289022e0a9c3de82a30f9e0a043f288a5038e05ac0f180cd003627f203cc00100320a2408b82a70f7a0a8c3e782810fca0d643218213038e05ac0f182f1158201e4540801b11aa1054446401b80fa2efc1e040198032006c4fe881e818b027c2b880550ce201ac2448155170e0a0420480c50f16239445c80cf04690316076878b018901ae0768359091205545c3830507861e2c49c88490a520a0413882890fca1efc1d880d9117201ac42e8b85022e0bb45c9824300a60efc09085dd05a60ae40f5829e8243212413689b700ff0b4c15c807e80a714a402985df0242166a035c7071a42102453886310bbe1c04136828d049a246c4958d390b0601aa06cc489170e0554076878b10920a8c3e78289050214a43218213018a217408b84030002071c0f182f1114201e40a18a81123503163838d21081218c42ef826d051a246c2088ac0813f01542b8835904ee036445c89391092027c4728235059200ec067826b1cd5027e13b884900aa24e406c88b9170e15c407686430786031449583d910be07241a08271008a0a243f6815d170a217408b82ed013e2cdc08182ef08521d94733849102da08e20aec2770e0e34842048e270c6205743808569049a0c9a0b7c54b1061036613b8b8700aa15c40768643042624e442480d903062394570816f125607243db862502d505be13b88e512720d64286899b189e07fc48d87271142158c184816f04d5036613b80ed0ae20154424893904262e1c32183c3018a24ac0e480d910ba1dec0b5c2a305121f3c08b8d650c4e027c0e382f081b309dc3838d211c4e029c1c885af146103161e18277127214346278e7f123607841c984510bb61c1c5c640558f16253c2b8878b018a03642ac835902aa2e1c24481f7117208d442488e503da0a04164830b0fca1fbc0b583c104d60154569828f0cee11ec22b41f789122e1c0aa878b01da190c109884911ca0a2416487dd046222840fb84d7125507de2bf82a503ed08c6164856a83ef14cc109864301de06dc3c583b91092239415182a705921f3c3de830b00fa07bc0e389fc836f15dc0c8834f17f202d2062c277018a253a0b0c38f04622b1422940c58a5e15c413b80d906b22e1c0db88491172239411a816103da0b247358ae1018605ac1dc826b03c229745c286771256189422481c9068215b413887c70afe0b5408480c5114106de5c3852f0ae209dc06c80ed0c86084c42488e505922b840b080a7057e228449587f303920d0415180c70eed058613b86471cc20c8c4aa40d98f1603644a741318a46141a06cc571132e03b43c58b8701b204c424481551172228441088490c8e39844aa8b8506560b3c0b041318ae203645c3899701da1e2c29782bf109222e4450892b013a072442f81b704e20cc451785af0642128c0988e6110ce2552098c52f0b4e04c41548275059607da1a0cb870392217c14040d9970e1d5c4cb83c301da1dcc51480d9077a10040f28ac11302072442f89cd0512045c26b8341099e182a2b8c4b90941136e13b88f8897300a43c588f8893309dc28e439187be0b2c2b442bf8aee143462782bf0721119e2c38191054a01ca1a0c341078600441de86330972153c2338663082d10462c18410872315dc2868498814f0d3c0c884db0df22f8c1f18391014d078e15182890f9e078a29bc7510a6d15ae151828905021f3c06381e3838e078c17640c783de2b2418780c70811156e3a88815187627b229bca09002511ee23d873689af16cc59b8096872718c41e18701049a0e4c37b85a9087a12dc26b84e8872717341c9451d805223e2089c94b107a24cc46f8917022622ca283c5b3145d13c61bd8c1f11f90c8e31187670d6e16bc19140f7922e03dc44d44998a5e16c20fbcd73009a091434a40bb83ee02ea23bc5a5009911d62d285a90099036606c83c3077a119c3b9444b86ea2d5c5f2443787860dc21e8c6370a1a0f7c16587870ad21b0471243bd8eae20541e58dcc86cf15c41b340138ae2004a1ddc5711bc901c62b88070876b15c423b43b38ae235421d6c5710c050c4e2b88312875715c470143898ae2195a1b6c5711b6903ce2b880f286cb15c470743518ae20eca1a2c57107690ca62b8884485d715c42f342e98ae2254a16fc57111c50af62b8889e852f15c44a642918ae224da12ac5710dfd08262b888b681db03b4481878b01da25220f0c50d03c2120425b82531cf9078628683208387265c45041bb8ab627ca076c077007a14cc0dd82991ba61ee407685710386242a0eec3d70ea2360c60941c38f1606ee03b803d0a66089c46787b9129e03b630d8bcd0dce29b41dd89dd0ed223840dd814901da11720e0c385187105865c9809901d903662bb87570796141a03bc07701b21e2c481407781b20a6413b803d0a6617c40b086e714da05540148b8709121da42d781e106f609c433480770f161c5c47382df038222a40ee81c311a507761008cdf068a14da0e0c1c117ea2c8c39e836508322a3c0f1808f077a22420b0c87501b315c4334803d119e256c4a486e714da)) (q (ReplayFast.packedGroup 6 0x140ec829281eb0014342866501e307640ba40a7800a10f421a865b014d03b6002850d031e0e8405c815b0aaa328c33540dd800a15cc06e86a281b3012c3188be3096e34d206ac0f711650266002843b16f2026436440a38aee14bc02980a2819b12ec00240bb992231ca053c0591cdd028e28685b0813320642534079921a089c4a48007013201e44a78849127223e4472861b05a21d0437981bb03de0e043e58d1913b9027600285830ba902664a4894f000a1b9c4ee82150ed101ee0038c1f09f2212a03cc2271292253c03c87b9125623e4373861b084e1d9c2d9807a812300143ab857d09ee2544277407b8c361bcc3b38769197a0e1422e841f04e214d416b40538aee1434029855080f301cc1134077800a07540e58d390a7501ce2bb894f1292019653686e70b5e04b2029c52f09ee0c642d3403d8b522dda014c00510aa214c02c8e54800f0b6c002c0070c02001c00280ed00520f944864029800e18040038053055a00f414c82770cea241441388d30592055456f8b87051200a426b88fc8053001c33a890500a6234c156803d053200a45c3882705922b7c13b815504e21efc039890701da015403240738e121b6c7178713159208fa032c03d0532001c33a8053055a24145c388d305922b7c13b87dd02aa209c076864311fe14a403e809f11f622a41188415112101563a78a0880a7001c3008007007a0a6400280ed0cea00a429b88e6807b0bac003c78b000e203a019c52f0c620064025858f0df212fc25e86c102c1006629783e304ea0de2003c78b044e0064003849b119e06b4621851c8037154c00bc51b1321001e003801900ee190c00b801b119e22844248939117200a447c8b8700660f644958a3102620d044ea809d10be07242d787c702c6011403d80690fda246c07a8429020e030c20089a9078601942ed84528067233c0038939003622845c38017117200a447c8849003201dc6ea891b001a00cc226848901920a043e382d300d20ae42e8822101220b9c0de80f1090900ce299884907a226d473088e50ece2b84179401b919e006c0038849127214a40148155170e122402282a70fea1f14019892b0b66212c60f8a3314a630341728405095a177415940339092005c45c8b870036055424482a70f8a0a243dd828104e200a447c8007127214a4077801900ee14cc6ea844d08ce2394164874100a60b4c5718bbf15a607a411c80cd043604940de80a308160bbc3b285988037233c0c880170032001c4248939117200a447c801b170e23941648ae1007a246c03983d9125600cc655834103560b4c3ff8bbf15a607a42f0805480e72b8401488f9109214cc2c3850d07a215442a68e61011e10643b389fd05e613542668218807b005c45c8ae105922e1c01488f9000e24e4424801900ee11e46ea892b068206ac01982d315c601fa019c00712720f6400c84eb09ea097c36080c30dae3984071855f0301006e1a18755032227c409480731ad235cc10385190a9e035200bc8cf0036006403b869f000e2284424893900522e1c47c8c43020e2394393891b0592032c04c87af0c26079400b8033019205542268310802f24e41ec892b1956144427a8017042100ce424853307a239844aa876705e6133436e84d10e0e05c423e401b919e00640038077032209f401982131092239449c82c915be00a45c388f9007a14a40aa844d090a006c140804504e21fd43e1805305a62b8c5df8ad3019a1cd45a081250eca2d9c2cc403d84fa246c49c8849007a029c1ec8ac112aa32ac03ac1ab017500f61a7869f0a1a07fc0e682c3028d00ce34f862f0eaa310c100848b0316258c07d8b0f0eea10343c38569076a0d142434007800e0c9424d8033035a233a019c019006600f41238666800f233c03c8007022e006403b87531142041c424891b11ca04c4164892b02aa2b7c2bb8b8705021f1c0848075117200dc0a14075822e001c03c88a1026224ac2bb801900ee041c01488f9054a091c317869f029e01d44aa8abd01b1050e2e880f9011e030c5f286050add036600c8577048e1b043a987c1089639442b4407980f2233a055c6ef05761da4137822080f3006403b800701b205ec08b83b70a5e190c3a98029170e228448d88e5125623e404e8cd70fe60b24570834103920dec3e38289021201ec3e680f5038e030c0ca81970aea0c2c23583b902560dca006c6ed0a2a1d9c2688b26800f233c00c8077001a045c42488e50592055456f8029170e23e402282a70fea1f14003892b0a4616cc29e8a330a7e101460683e70565001e12380070d8201e2006c01900ee1d4c2bf84ef08d60e1c5d287531335001e2bf81910ea6375412380b5054a010c3608007008e091402f8375001a003c39580aa82430e3c3d84117803226d403b407b813a194403d40d98a5e143413f8be4818b2b8c600409f83da00ec3a0870f030e0c3a03ec1fd090901e62bf82a5036d006600c878b044d00663088019094100e61ad859702460b5200cc01909360c140d68333066a01e425c809f0f16212445089390a5203144a481431cfe246c228826d15022e1c24489b70342177c0618039169a205431281e50cee1c1c38884fb055e01f2062c61b0dce1da416e8740813f1e2c0e1407d828e2b0203cc019066a06b424d8277093222841e98079014e050c73f40798032) (ReplayFast.packedGroup 6 0x21c54a809d0106092c0e781b303ca23e445c88a111ca0b44344401b806a00fc037801b1256148c2d980510a7a10640e2401b800a01bc01f801b006a01ac04f862f0d3a17ac0e28661087210bc0ed81d3009a17cc05680df017e21b40758061100a0bd205fc75308e1027e4a480811272255449588e50c3a145a040c17b006901ae0028035067602040028035007e01bc0bd833b00a238cc0a4837b007201ac4a488b912aa0f64495813501270b6462640398d4200e2037c03f003600d46ea885100de024c04dc0a5000a15e42e18a7d0aa1024e002875506761d1415a892d07de149a042c7551b761d12037c03f006a37542c1850d0b0100fe00d80350c6e024c04d803f00de021430c80a5038a106461b892a810b001401a8753010a1a7433081d308e101be00280350bd6021201fc09b0126006c01a8dd5013e00fc03780a5909223e449c8949114223942948a6d02aa032c1688a770ac216e45df830d17120d2a037c0050b061d4c2328a9108e61424037810b0bde175c04180e709821c6c580409f800a047c02e409b800a024c01a86370036026c34e81c50cc2007c21c842f03a6013408680ad0be6037c43685250b4d026e00d803501362734049847902f623e449c894907b224ac45088e50dce009c5c4825f053a132c1688281018a1b2a04dc005006a18dc6ea80fd0e8a025c2c1814d0a1a175412581cf0d9e1a3c0d940978c6e012c2d481788127001401a801b067600a403e808501031a7405f81c480fb001419d8755040a11b4223831d114611fc61d82070ad200c40be8644805300d431b84a50eaa375401440238eaa136200dc005006a00241a48755065a281c2d0802300fa0204428807100350206002869d038a080c330401b800a002401a83490b4221443b385af003501f603180350eaa1e1c6b88085040901c63a38766804700141a485a108c61d5450380d31baa38244be837b073e32e40118e3280cb06fc1b540398312001201ac03910ea001401c8277006a01940a1807d00e20f6404f85b30a7a2dac3b384190c621b5c33280f10cbd01f60a18065006a00e413b807d00e20f640b7809f0b6614fc29e8c1f03922dac44889050ece026c04984190dae09cc1538289092e1f1404b84a318ea0d7c040409f828600d447e407d800a050c032803500720fd403883d902de01f447f815d120a22a446982d1013d01f60028277067e23f460f837b04f501c60328143006a00e413b874f0bfe23f2032c035007209dc0a18078806b00e413b814300ca057c052803500aa24144e688e711f6234c47f82d100f90156002874f0aee271c2eb874b009607d402a8b6b0b5e05cc0384035800a02940a1815f00ca00e413b852b02ea010c47d80f311fe14a448280351502241c061843f041503ce00280650a56050c2bd809902c50296002814302be019401c82770ea21b0c0aa80e502c203cc052814300ca00e40988b6a814b2e244e6853304ee16e414082890f8e1eec003889111f622a447f8037019201a405240f3800a0764659815b01e60e72072c0050d861d440728a0902c716bc5b541618ea2282457c40e5800a1d442bb89c701ca15342eb855d00e1057e03281430876313c00285af1a721bf45b5415d8286239a032c03904ee050c67f85b90b6e16bc3dc814f11ce2e241388905112209dc03289030dce057c5c5854711fd01962bb80651205056e002833d01d1053e1fd800482871e2c01c41318c62339a091c005016e16245b640cd904623ac0e4807a80f30b1467f403581de00e413b862300f223fc47d852908a226dc5168485006a2a0414d85df05b20e2a03cc8d111da23a4294803480d7001447786df11e5014e00388ef0de60daa01cc2eb044e01e44a7884911f2014c0aa8b8900d61acc066892b0b66148c1cc8c1f12f20ec41bd82890176239416887dd0e82025c313812300720f9c63a40bb81760012066c06b129e212406688b9012223941688099127214a404f4099800a15dc2eb820b022e02640ba4091800a0cec55c8117045d01ae4a78e6112aa191c3b387691c5e219c311835d0b221d02029c8f91092253c03c8b8900a62394168806b125625e40e483990502024449c81ab025b10240f8409191f2253c03c805300d624ac4bc88491712072414482810732239416886430122246c09488b9058208ea094c52f1092253c10980a30a3209d473089550c8e1cd4389837e814700146c28cd0812300143f5884908f21a0445080c706621d04312842904ca0bb2035c00503ae14341fd80a30306282473f4053800a23e44a78b89109201e4029892b12f207241cc828105121ff40358939012211e42288e67092239fc0b6863101f610242f08d8509da0e940ba8a12812301e4029892b11f225e44248b8903920a24035893907b21fac04880fb1cc2191c399825f0995024600286431b0a08bc70d8c7303a6023c2f98103080210a2035c00512560cec424894f0eae0244035891b11422acc09488b919b6127401b81b5080208742b281e701260bb2094c005067601ac559852f01221d5c0ec8cb30796116c70d89ff017a1aa428c8cb7060d014e00281d701da014c73f80fb045d049600281910692286208bc43d009618c437b808301e903ee28c804901f5041e0c18a0881f718c406c84b701f62f8c61740fb80c2154c658830681ef)))) (q (q (q (ReplayFast.packedGroup 6 0x1d449c4037806e0fb407c821f0e161a5a034c0050002008c01480350492009433486b3021a05bc47c88b9125623941ec893907320b4412f81ab012900067308029006a009435986ed0dde01a43b2807f070a04340b78005000e009400d8023005200d412486430cd20a243dd88b9123624ac47283d905a214f429f87410b96106c31681b50002024e0d185f880ff00940148035021a024a034c0050046006c01480350492010c012876b0b5e04340b788f91172246c49588e5127225e416881ab054e1f24034807f0906228203fc005006a043449c892b0692064403f810f018637bc1ee8b2e80ff001404780b30206106413c86fd01b20132011c005003600a401a8249004a1d5419d8097004639843b4876706f616bc63982fb011e06d403f8053800a0cec17d81d303b618bc2d080530b46046c32d84af1c91025e495808d983e0dec05d40878bf60012012c78b011a1b5c0148087006a006c4e680250ece1da42dc85b7136a043404b4095875e08e2046c78b000a006c0148035010e02343b4837b004a1d9c2db85b90b5e273404a8be518e6025e47c8383089a0a04450893911ca0da45224095800a021c261808f0172025c21e822f021a025204bc62f0a9a31f42bb80959172246c4508495127102363c58005005200d400d84c30c5e39840458005087a1064043808d1cde06d445c891b11422c9c3988220811b001421e8d85086a02e402c804d03a6096c1fc82fa8117001413c865f0cca1bf469c85550a9a016425384b509f9021e00283490b0e101a012c00504ee006c01480350986009436b87670ed214341fd89cd0a66022a012c0050a1a0fec01480350036130c13b89cd01da14cc3178685004a025404682790ece1da421e804d04c2021a012c0050aaa154432d8024811b00d401480ed04ee14340468e60812b00142868059014e19cc5a284a7096613f2046c0050c5e1a1404b81af012a013425f80a704960d4c343808c814b02c438b86cf152a17645d08bfc812b001437e84a708ee1552049c00711d60a0c476403f800e1dac27c85448053001c0148851007e09dc0528e330ece052448385b70126084c05f8383120632b430e83a3012a1e32049c01b014a00fc13b802910a21d9c2dc85b7074e1da448380bf070623ec48188a90512322c42d81b9083a0d8404982ec817f239c052c78b007d02562c8823c807f2434014803f003625ea029c00506761d5406885a11c760ada01fc005003600a442887670b5e38cc1bd8035007e02541fd80a50eaa0cec02980e918e636946df8059079a34b204ac02910a202543b3403f8a6600a4719803f070621441d3876708ba134471a40af80ba0012035c53300d5027e0338862812b00142d780350b862f92029c0050eaa1314029406b8c3a02ba029c0050676386463981b5011e014c6458913115e159444c4053922e226c2b288b2807f21441d380510ed2052447988ef0c3a23840294029807e0bac3c5806b003602540408028812b1e2c002806b0052025404f40ad93820e9a04ac005003602b409e80350eaa0cec04a8e55011e02dc6fe876906f60bec0da807e815b01ac00d8029015a1e2c04040ad8f16001401a806b013600a404fc949014a29b42d783fa813700140178755046e0f2c02e8719009612c43688c4904ae25f40ad40819256019c0a5893880ff246c45c8565114100a6014867880fb340c03f402984ee006c01a806b00521b5c1d387690ece0dec0a485af010204f404d809f11f20e0c4a4892b00ce24e447281c900f9027e00286370eaa0cec04a8469060606bc35e8100813700140408277003600a436b876906f61d9c1d385331c12022e26d8383010f117448d88b9001a2282040c005000e09dc00d80290dae1d9c3b48149006a084c01789491256019c0e484aa80ff001c3b38769029223a447588ef03921094255402980d609dc00d8035004600a40b788f9129224ac033893911ca2e240e486e712f201f632482d1011500a601a82770a6601f40148707129229b43738ba9194a0e9c33d876880fb001401a809700b901c605e824080df00141a4857f03220464092406b952a00d2014c0050c6e025c3678459108639bc05c837d00b1008e002833b00fa08142d0401b806a006c0148dd5004609dc17080050e9a09dc34e862f0e2e007c5138d250d222d0c231845f0b8100a6035802910a2008c13b801b0bed01ae01488510036240c3b389070b0616bc5d9885a807f262401a4029806a2624011c2eb00371e2c01a80291baa008c00d86d700e100a6011801b0dae01c40028029010e008c00d86d7013600d2014c01b04aa008c36b87670b6600a44954023800a006c36b8479006a00fc011825506da17ac03580870ed20dec3b389cd029201bc05f88f9127222e44aa83d9125623941c1825f0b760b4414081ab0cba01fa037c357000901ae4da82548047001401f801b0dae00d40118be30df21bdc0a085a30ed21d9c4e689b5021a01aa011c005007e006c36b8023010e1da43b389cd02920204035c8f9070624e41ec892b1142239412f85bb01960b4414081ab177e0b4a011c00500360eec01a8637007e1b5c3aa833b094a1d9c2d7876906f601ac0bd802308d20c0c63681af0c8212f4223406b800a0cec23082fa807f001400d86d7006a375401783bb04aa18dc3b38c7b0b5e) (ReplayFast.packedGroup 6 0x9c01283a506f628243bc4025804e005448180290dce0092014c005002a009c0008017120600440108751064a1b7c67f89070b5e339c429850b06a60d4469d4027802a19d2012c015002217dc13b4017800a000400a8025064a004400b82770cea23f42d9876b190e00a41bd86db03b6074c150811b04d2241a012c0050002005401280150cea001400b852b03b2009c014c005002209dc2d98001064a1dac1bd8c910605009e00a88fc802f005400882770cea01e4002801700020054012c19312fa13141d9814e802f005433a8017004704e40024017802a004403c8276802b1e2c008c2eb00020044014801100021fec11380170046012400a801100020c9401287550b42281c0c88027012e14642a984af060d009e18c8d010059009600b8023002a004406e884911f222e449c892b0732009404680fa804b21244a7864712aa2e1442e862306dd008e002822f008e168a00bc011000200a400880010ff6001400083250022008c06880150b42018c113894912561b9c6438a6d006a00942d78017013d00961938719097a20ba011c0150022000447c8023127203743fd40239256152c2908227129e22e44a489790b9e277430d88250dce085c4dc84cb0e7100560088001005200440008325002a010c002819114d10056131800480230004011825d000a0094008821301a6014c00a8037044d005600280d3002200940298027002900de003893912920f64495891b00ce1dec3738cab00b9009e00280d3004a00442bf80270c5e1a7c01b4027800a001c0698025042623e44a4892b00ce1b9c3b48a6d070a16ec2554025804e008e11380050046004402d802500720804020887f046e36943aa8001064a01540748799013e020425e852c80ab001402d8503013d00e63aa8201156a00e2012c005000e008c008805b060a084c00080ef01a6037419c87df044e05bc03e8939129224ac48d877b08462e241404023800a00446d283cd046e36fc02d875500020c941238023013603a469683650c820bf4611837b036a1da41d5401180020044113825d0002004402b8069004a01540b7894f11f2239449c83d91256246c3bd849119560e645c48281019e04b202ac0010022015c034832500aa23e4472892b1cc225543b48a33070a0e0c2d985bb02510156002857f03b212340c880a30dee199426f84e30866185c2fa810b04a20452012c00503b20c9400486a719a201545598025089e361431982ff0872022404780f709ba14c442585aa80d3001402b80110426000447c825d1256034c48d822712f22a5c003894103921094373805d89561da202bc011004f000412e80238a720012008c227000a00440138023074a36141bd8057087227e407b4057812e03ec73f4011800a009c01183a5074232cc0008325041e31b41f78010804f001401183a51b0a0e84208809100d215dc73f4023842623e402e892b004624e411380070a421dec4a7894913ba186c01386f30f1a0e8a011c7570796008c0308057044e38dc4954071800a0b2c25e85250a3201c417a405d844e001402e85d300020c9455c804b010605a447c807f008208a435687b90aee24e426388a1129e39fc4a4891b0126342c5c487110e1e070406483108127001402e85d3046501fe00280d301ba04e449c892b00eb253c4a485cf123501a60028cb3062a10f427380f480ab0b7c19782bc806b154c2da402991720cdc450402591ae0cbc44a4023800a1d5c6e6844680370014124802f00fd00060008875044e00060008029003600d4012827700aa17dc36b82e3010e008a02ac093004a09dc0008029003600d43b387690b5e0dec034807f120e015403789cd014d01be03a800480ab00142bd805480d3001404a8093004a000401a80290c5e006c03780a517c61be405c8068812b0014049802504ee0004014801b006a016c36180e5139a025448380a78ece16dc2dc88e7115223fc4488b890a52032414081f304e102563a68a088127001401a8025000200a4317801b0dae0b8c12480a51c5501fe002805b04922a14295836d09ca010402681fb050a0f3a03ac0b7194607fa037c0050d3e076410580b9184101a6002876906f626d4158402585d600063c580008047001400382770dae0b8c3768e631356092416883550ed609cc1c286db122e20f4459892506b60a24291884b0b960ec43dd87410a7a000c0da841b00d1000601280010dae1d9c3a38022806f035c0ec81568047212400d80250002008c36b87670b5e00a403f876906f6024c02188f9070605244aa88b9123624ac472839903920b4415382810f92042401b88a100ea0644297857f00de185c687830681273344002407f8002008c36b8025005200d437c86f7021a05bc03f88f91256239445083d912720e641688bef04be06ac3fe85e080ff168c0024053800a18bc34f844e8047001436b8025006a00a431787550676016c247815907c61da41bd8c7300a60bec05e8ab30cb231ec1b6838918da0c1c320817f139100060128023000224ac2d98c1f0ece09cc06686db000a001c00d8029006a09244bc85b30ece307c13985230a861bb41ad83b1051222e448d88e50f7614f4168884b0b96106c1cd8003036a01a604982ec800321240128029006a008c00087670ed2052403488f90706255449588e50b760b44086807587b2)) (q (ReplayFast.packedGroup 6 0x32445c894f007607b413581b08023243401180111272000400a801f004f16bc1c840238002001c008890d008e005c0c187450232210c09340118002009c00c852f004601541268767024e16bc1f482a900221e5c16640278002011c00a82a90b5e1d9c36b8019024209343608127107d005e023843710860342003c01704ee002c003801711fa2b040058276803f24ac3bd87b900020d643b3876b02ca023200bc0171219007600588fc802f001c560801d1186214400083590ed21ee402885bd0b76005a00ec001002a000c0038ac100160e4401a83e300e21b04090400b8b66002c3b3401781421bcc4a44015878a094c06e400b8a4616cc00083590ed614f4139801d09a601ea003c01f04ee005c00a80070426002c4618767120600962dc85b70c961bcc058819b03321d0429485910055002e00f8017002a001c10980010016240c00187b90042314413b87670b7216dc001864b0de602c4140819b0e8214a43298897018e24c2005c02d0016339c1eb875103ba18f418f86e50062248a00fc2eb002f0004023803701ce034c03c80090212005c00f827701860f2400780dd00be06a200fc017000200dc03c80b9002a020c73f4017800202bc023803701ce0024084843100f2005431e8853096a105c00b818304ee030c0078061023e0b1a00bc001006e01e4069804700060f0c6de8c3b187a088c1ff861500ed00560038015002e000c00080130e9e1d9c2d785ed0aee2f943038d42802f1d3c66c863d01e6144c3b34015921a001c00080e7015e1d9c2d7857701ed001e42886e7000e37f4481892f04ee14a40008003008e00dc07380af01860f24004855b01ba043c0848167023a2612003c8511bfa0004001800719b21d3c31e80f301fe271c5e280a2801302e40784003804e026c00480030bee000c00480650b0e1d9c2d785570ed210641bd810100de16b2001c09b002e005400480010dae1b6c37686ef0dce009400f8529014a18bc014854b009e021c49283550005013e004809b002a005c373801f0a521bbc37686db12560c4c001c003183d00a603280290096010c04a402981da34e407c401f8dae24bc1b380871271005e004801f11fa026c00b8c86803f005c00080650b0e007c3b385af00de155c21e8080803f161c032801700121d9c2d7855708321da41bd85ad0201005e00a801f02de026c30c80170db61bb4377876b0006002400f88fc804b02940008537009d007e01280a5002a03a409181750db6044c00f8146804b029436b8015000200a4072803901ea035c07d80970cca023c20c84331cf202a4622813b1cd2150200ac001002a033401280090ece0b1433c40cd8002002400a8679004a1bb436d80170ed609cc47e85230a86000a00ac0a50136005400b8766814b002467e409b84ee013e00482ea804709dc36b83650032093402a812707d10056004800100ca008c00a8b731abe03fc2d785d300aa029404a80cd10861d9c1b280a3013617140bb84a9085a1b3c3688743009e130202bc0a308ea171a022c6d701c60d92001c0ef0a7e051402282890fea1eec0018056824f18fc1bb400587520012092c5c30009046e27f8004823307e400241158a020012087c50b0009042e1d280048213143c00240e1879e0012003c00701c1040e08a80048203330c00240fd8b3e001207dc48d000903e617c800481ef1ab400240f587ea0012079c353000903c60ef800481db0ac400240e98d860012073c46f00090396295800481bf19b400240dd980a001206ccc730009035e6d9800481a7049c00240d19c32001200fc01f0009033e18a8004819b131400240c5856a0012061c9cb000902fe105800480b3016400240a98152001205ec92d000902ee2eb8004805f00bc00240b987d6001205bc493000902d61fb80048167069400240b1800e0e8a053ccb30009029640180048147138400240a1800e0daa04fc6df0009026e2c28004812f334c002409587e60012049c24f000902465598004811b001c1b1408198ce001203fc96f000901f6634800480f32ae400240758a3e0012036ca03000901a619d800480cf02e40024065816e0012031c97700090176180800480b70bf40024057800e028202ac395000901261cb8004808f0e34002404383b60012020c1cf000900fe0e98004807307640024037868e0012016c33d000900a61a68004804f002433a4025800a15fc05b8ddb016a10f4220401780120c4a00ac0050a1a0fea008c52f0641002e00281cb088900260028001071a0d240048db30886233417e80490152002c13b89cb0792003c602818500da0ffa005c227000a0d24000838d05fa023c427800b109624aa005c005069200041c6800905fa110c0548db3032214641ef854f0d820a542b440098002002c0088009044d00460028349071a09dc4e583c9180a210c036830307fe02cc0c282f680132524002800b000218a4004884f125602b448d80110b7a001c211842500020d64373876916660194255400b8f16089c3c5800501a600044278ac1001616cc291800106b229b429e88351226108403d86ef190d002e00280d30002213c04f800501a600044278ac10016005403a8938802b00141a4838d1d4a0062005c005071a002c27f40118ed61d9c139800106b21bc4212803e800300140008011002a005c2ce80210ea2) (ReplayFast.packedGroup 5 0xbac0008005004600640aa88e5129e21241ac8075117202640f6892b0c5601ea00cc6310066006402a824d062e13ca011c023004e285401289390ef6148473f8e610c8e11e4399825f194a132a013c023000a000c012892b127221244a788a11cfe39844aa86470ece38bc39a886703ae32942dc828b01920ff2012c023000a243400080750011008e00280230a6624340018001008e01d4034807f01b202443374023800a2084001800106b224ac424894f1cc2255432387671c5e0afc4c08155194a16e4282401f8096010c03e40158002011c00186bb01b100260008015008e000c0688069078636f40d38c3b06350016002887500110076291822c80130014113400794ba0b7a002c007000a09dc3c5801c800f000400280071312004c001801f0012084c10680c51999002600f8903000e00144c48851003e1d9c2d7800904ee0f84012401f8f160012005c001008e000c3aa8069022100161758007000a02b400083591582002c0088e3300a205242dd80a104de252464589548023000400a811b0dae009c3b3400580020d640148851000a1d9c7198949109225542dc85b70c3a1bcc0504009824a2f92002c029000600240088005041a240c04f8906800b00a400480111c6621443b380070b5e0014000801f0b06027405d863b0106010430683f100d900460008851000e29f40114009800e00a4002825500020bac023803701ce02bc00480bd0b5203dc0848549096613a420b84550641001600080030ea6004409f8745010a11cc01e863901020012014c0070cd2000c00083590d662a54014802d1bfa31ec44487671172212445089390b7216dc294876904be0324050826f0caa3292016c001000e243431b8047006e039c057802f00121d142e980f70212152425a85c90d1a105a014c001000e18dc63d8029005a1da41bd83d10002000c106809310860c5c1f486d5096e02ca016c00718f6000454a8637000614341ef83910f0e03ac129810301b601641e340298c6e31ec36b804502362fec09b80290b52169404085e9009900a624085ab13c212dc05b40238eaa31f45e980df0c7204ac2ca401f8b5e0004023801f011e01742aa88431706037419083c50069007e00183a7003e01ac44c8105115d007e001889b1266237c06580d480231d4c3a28125027e18e40958056800f004413b80070f72007c01187670ed216dc2dc890300020d64014402b81261d4408c40299152241441280a0804733f400fc78b002300444a487b91186214400083590ece1da437988e1002f052405040118022005c005892a802f0bac0088003114200040038359002e23943dc80731272))) (q (q (ReplayFast.packedGroup 4 0x12408b400d8f160022005c3c90c621d14005876f0229002e0238be302a202d2004c2270012002c00282eb0006000403a8015111100260058005000600040068075001226d4444400d864a001400180010b3a008401c80a7021601f4067837b087a27ea004c001064a000c023807500da016c44480cf078632d46de8437001230ec20781a880170044005801d002e002c0088005003227346ea801b000600041ac8907112222a400688fa802f002c0088017003b2554644892a802f0064000800500a6002c0088003139a0d646ea88a112aa22e448d800d82aa2b6451980ab002d002e1758019000a00040868011000627341ac8053001622844aa893911722394065800d12561dec61a844915b207240508b69015618ac383849f1235003600c800500a622e40088955000622844e685331baa246c055800d15b211745194011921a004400280190006228400089cd06b20554011892b183e321c00e808c8047043449c80031142000400588e5019614a4112805311723754011891b07722ef40d8898d03d206742094011803200444864023808e048469c8023016a2f8a011c04706e2018c08e8ac50c5e022c3668435025e1e1a00cc01900020d64424894f1cc2255432387670ed226047178867194a05240cf84c907a900660118005020e) (ReplayFast.packedGroup 3 0xc14b80010012001403a820900160ba400983ad0c46001a001c00f001a002413b80050006004400b867f01c1005e0068009001e13c413b40118012001429b8000801f00340048005000600040088013001e03f406780e10aaa174c040400f8022003400080090026005c0028019001e054c72f401986f602043b485d30dae03e2007c001000a00240098003041a007c13b80e10126019c01f800f05560f6c044400f84ee0dc41b982590112017c007401780060004004800519b203f406785550ace0382008c00d0012001400180010c62004467380e100ce045c05f8be3009a010c126801f050e08ac01540118102)) (q (ReplayFast.packedGroup 1 0x1e2c4078001801200141f280030cea000c0038297065200040048005018601d400a820905be38741748631018204cc66c870700760a42003c0030cea) (ReplayFast.packedGroup 0 0x10c02))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466244 : (runProg 6 (evenMask 217) (s2466244,get4 s2466244 0) p2466244).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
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
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h52 h56 h58 h59 h61 h63 h89 h105 h112 h120 h122 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2466244 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3756,(R u1 Z15 1),(R u1 Z15 1)⟩,Z933,Z1640,Z2427⟩,⟨⟨(R u1 Z385 1),Z3997,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u70 Z1100 70),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2626⟩,⟨⟨Z556,(R Z4093 u32 32),Z556,Z556⟩,(R (R Z1320 u89 89) u122 122),(R u71 Z1994 71),(R Z2801 u120 120)⟩,⟨Z735,Z1488,Z2258,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3910,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R (R Z977 u52 52) u148 148),Z1704,(R u57 Z2497 57)⟩,⟨⟨Z442,(R Z4031 u63 63),Z442,Z442⟩,(R u71 Z1139 71),Z1851,Z2683⟩,⟨⟨Z593,Z4116,Z593,Z593⟩,(R Z1372 u89 89),(R u57 Z2067 57),Z2849⟩,⟨(R u1 Z806 1),Z1519,Z2311,Z3328⟩⟩,⟨⟨⟨Z189,Z3933,Z189,Z189⟩,(R Z1027 u5 5),Z1742,Z2537⟩,⟨⟨Z473,Z4051,Z473,Z473⟩,Z1194,(R Z1900 u69 69),Z2732⟩,⟨⟨Z633,Z4147,Z633,Z633⟩,Z1406,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z860,(R (R Z1558 u32 32) u63 63),(R u112 Z2356 112),Z3427⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3959,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1057,Z1777,(R Z2589 u122 122)⟩,⟨⟨Z513,Z4074,Z513,Z513⟩,Z1272,(R u70 Z1947 70),Z2759⟩,⟨(R u7 Z694 7),(R (R Z1450 u61 61) u157 157),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3087⟩,⟨Z895,Z1581,(R (R Z2406 u48 48) u63 63),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3824,(R u65 Z26 65),(R u65 Z26 65)⟩,Z942,(R u1 Z1656 1),(R u128 (R u112 Z2467 112) 128)⟩,⟨⟨(R u65 Z399 65),Z4015,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1110,Z1832,Z2630⟩,⟨⟨Z565,(R Z4099 u32 32),Z565,Z565⟩,Z1339,(R u71 Z2002 71),(R u56 Z2807 56)⟩,⟨(R u112 Z775 112),Z1500,Z2264,(R u128 Z3297 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3914 u32 32),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z992,Z1716,(R u57 Z2505 57)⟩,⟨⟨Z450,(R Z4035 u32 32),Z450,Z450⟩,(R u71 Z1148 71),Z1869,Z2693⟩,⟨⟨Z609,Z4121,Z609,Z609⟩,Z1379,(R u57 Z2076 57),(R Z2855 u120 120)⟩,⟨(R u65 Z824 65),Z1525,(R Z2326 u125 125),Z3375⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3937 u63 63),(R u70 Z278 70),(R u70 Z278 70)⟩,Z1035,Z1746,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z481,Z4058,Z481,Z481⟩,(R u57 Z1220 57),(R u6 Z1914 6),Z2742⟩,⟨⟨(R u6 Z653 6),(R Z4152 u63 63),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1413,Z2158,(R u121 Z3027 121)⟩,⟨Z872,Z1564,Z2360,Z3472⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3970,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1069 6),Z1784,Z2594⟩,⟨⟨Z522,Z4078,Z522,Z522⟩,Z1280,Z1952,(R u56 Z2765 56)⟩,⟨(R u7 Z701 7),Z1456,Z2214,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z903,Z1585,(R u112 Z2412 112),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3868,(R u65 Z33 65),(R u65 Z33 65)⟩,Z950,(R u65 Z1676 65),(R u128 (R u112 Z2475 112) 128)⟩,⟨⟨Z424,(R Z4019 u32 32),Z424,Z424⟩,(R u7 Z1120 7),Z1839,Z2641⟩,⟨⟨Z575,Z4103,Z575,Z575⟩,(R (R Z1347 u59 59) u155 155),Z2011,(R u56 Z2813 56)⟩,⟨(R u112 Z784 112),Z1510,Z2281,(R u128 (R u112 Z3309 112) 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3919,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z999,Z1724,(R u121 Z2519 121)⟩,⟨⟨Z457,Z4042,Z457,Z457⟩,(R u71 Z1155 71),Z1881,(R Z2699 u120 120)⟩,⟨⟨Z616,Z4126,Z616,Z616⟩,Z1389,(R u57 Z2083 57),(R u56 Z2875 56)⟩,⟨(R u65 Z837 65),Z1530,Z2334,Z3382⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3946,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1043,Z1754,Z2568⟩,⟨⟨Z495,Z4063,Z495,Z495⟩,(R u57 Z1229 57),(R u6 Z1923 6),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z668 70),Z4159,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1423,(R (R Z2166 u105 105) u122 122),(R u121 Z3038 121)⟩,⟨Z878,Z1569,Z2365,Z3498⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3978 u63 63),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u6 Z1076 6),Z1795,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z529,Z4084,Z529,Z529⟩,(R (R Z1293 u58 58) u154 154),(R u7 Z1968 7),Z2770⟩,⟨(R u71 Z714 71),(R (R Z1476 u89 89) u125 125),(R Z2220 u105 105),(R u128 Z3243 128)⟩,⟨Z916,(R u128 Z1620 128),(R u112 Z2416 112),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3906,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z963,Z1693,Z2488⟩,⟨⟨Z433,Z4025,Z433,Z433⟩,(R u7 Z1127 7),Z1847,Z2645⟩,⟨⟨Z579,Z4111,Z579,Z579⟩,Z1366,Z2038,Z2844⟩,⟨(R u1 Z798 1),Z1514,(R (R Z2301 u61 61) u173 173),Z3319⟩⟩,⟨⟨⟨Z162,Z3927,Z162,Z162⟩,Z1003,Z1731,(R u121 Z2528 121)⟩,⟨⟨Z466,(R Z4047 u63 63),Z466,Z466⟩,(R u56 Z1170 56),Z1889,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z625,(R Z4131 u63 63),Z625,Z625⟩,(R Z1396 u32 32),Z2126,(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184)⟩,⟨Z849,Z1534,Z2339,Z3390⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z3953 u32 32),(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1053 u69 69),Z1769,Z2580⟩,⟨⟨Z506,Z4067,Z506,Z506⟩,(R u57 Z1235 57),(R u70 Z1938 70),(R u56 Z2754 56)⟩,⟨⟨(R u70 Z679 70),(R Z4166 u63 63),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1428,Z2170,Z3050⟩,⟨Z886,Z1575,Z2380,Z3524⟩⟩,⟨⟨⟨(R u1 Z370 1),(R Z3989 u32 32),(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1091 70),Z1799,Z2621⟩,⟨⟨(R (R Z552 u44 44) u140 140),(R Z4089 u63 63),(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1312,(R u7 Z1978 7),Z2786⟩,⟨(R u71 Z727 71),(R (R Z1480 u89 89) u125 125),Z2251,(R u128 Z3247 128)⟩,⟨Z926,(R u128 Z1631 128),Z2421,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3769,(R u1 Z16 1),(R u1 Z16 1)⟩,Z935,(R u1 Z1644 1),(R u112 Z2463 112)⟩,⟨⟨(R u1 Z386 1),Z4003,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1102 70),(R (R (R Z1825 u44 44) u52 52) u164 164),Z2627⟩,⟨⟨Z562,(R Z4095 u32 32),Z562,Z562⟩,(R Z1321 u122 122),(R u71 Z1997 71),(R Z2803 u120 120)⟩,⟨(R (R Z763 u32 32) u48 48),Z1490,(R u112 Z2260 112),(R u128 (R u112 Z3293 112) 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3911,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z978,Z1705,(R u57 Z2499 57)⟩,⟨⟨Z443,Z4032,Z443,Z443⟩,(R u71 Z1142 71),Z1852,Z2687⟩,⟨⟨Z599,Z4117,Z599,Z599⟩,(R Z1374 u89 89),(R u57 Z2070 57),Z2850⟩,⟨(R u1 Z808 1),Z1520,Z2317,Z3351⟩⟩,⟨⟨⟨Z190,Z3934,Z190,Z190⟩,(R Z1029 u5 5),Z1743,Z2541⟩,⟨⟨Z474,Z4053,Z474,Z474⟩,Z1200,(R Z1901 u69 69),Z2733⟩,⟨⟨(R u6 Z642 6),Z4148,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1407,(R (R Z2142 u58 58) u170 170),(R u121 Z2936 121)⟩,⟨Z863,Z1561,(R u112 Z2357 112),Z3441⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3960,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1063 6),Z1778,(R Z2591 u122 122)⟩,⟨⟨Z516,Z4075,Z516,Z516⟩,Z1274,(R u70 Z1949 70),Z2760⟩,⟨(R u7 Z695 7),(R (R Z1451 u61 61) u157 157),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3158⟩,⟨Z897,Z1582,(R u112 Z2409 112),Z3606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3825,(R u65 Z27 65),(R u65 Z27 65)⟩,Z945,(R u1 Z1659 1),(R u128 (R u112 Z2469 112) 128)⟩,⟨⟨(R u65 Z405 65),Z4016,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1113 7),Z1835,Z2633⟩,⟨⟨Z568,(R Z4100 u32 32),Z568,Z568⟩,(R (R Z1344 u59 59) u155 155),(R u71 Z2003 71),(R u56 Z2809 56)⟩,⟨Z777,(R Z1502 u32 32),(R u112 Z2267 112),(R u128 (R u112 Z3300 112) 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3916,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z995,Z1720,(R u57 Z2506 57)⟩,⟨⟨Z451,Z4037,Z451,Z451⟩,(R u71 Z1150 71),(R Z1874 u5 5),(R Z2694 u120 120)⟩,⟨⟨Z610,(R Z4122 u63 63),Z610,Z610⟩,Z1383,(R u57 Z2078 57),(R Z2856 u120 120)⟩,⟨(R u65 Z828 65),Z1526,(R (R Z2327 u105 105) u125 125),Z3376⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3938 u63 63),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1037,Z1748,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z484,Z4060,Z484,Z484⟩,(R u57 Z1223 57),(R u6 Z1918 6),Z2745⟩,⟨⟨(R u70 Z661 70),Z4153,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1414,Z2161,(R u121 Z3029 121)⟩,⟨Z873,Z1565,Z2361,Z3488⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3974,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u6 Z1071 6),Z1786,Z2606⟩,⟨⟨Z525,Z4079,Z525,Z525⟩,Z1283,Z1958,(R u56 Z2766 56)⟩,⟨(R u7 Z703 7),Z1457,(R Z2217 u105 105),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z905,Z1586,(R u112 Z2413 112),Z3635⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3896,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z951,(R u65 Z1679 65),(R u128 (R u112 Z2478 112) 128)⟩,⟨⟨Z425,Z4020,Z425,Z425⟩,(R u7 Z1122 7),Z1841,Z2642⟩,⟨⟨Z576,Z4106,Z576,Z576⟩,(R (R Z1348 u59 59) u155 155),(R u56 Z2017 56),Z2819⟩,⟨Z786,Z1511,Z2283,(R u128 (R Z3312 u120 120) 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3920,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1000,Z1725,(R u121 Z2522 121)⟩,⟨⟨Z459,Z4043,Z459,Z459⟩,(R u71 Z1156 71),Z1883,Z2700⟩,⟨⟨Z618,Z4127,Z618,Z618⟩,Z1390,Z2117,(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184)⟩,⟨(R Z840 u89 89),Z1531,Z2335,Z3384⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3948,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1045,Z1760,Z2570⟩,⟨⟨Z501,(R Z4064 u32 32),Z501,Z501⟩,(R u57 Z1231 57),(R u6 Z1924 6),(R Z2751 u125 125)⟩,⟨⟨(R u70 Z670 70),Z4160,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1425,(R (R Z2167 u105 105) u122 122),(R u121 Z3039 121)⟩,⟨Z880,Z1571,(R u112 Z2366 112),Z3501⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3980,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u6 Z1077 6),Z1796,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z530,Z4085,Z530,Z530⟩,(R (R Z1294 u58 58) u154 154),(R u7 Z1973 7),Z2771⟩,⟨(R u71 Z717 71),(R (R Z1477 u89 89) u125 125),Z2221,(R u128 Z3244 128)⟩,⟨Z919,(R u128 Z1623 128),(R u112 Z2418 112),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3907,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R (R Z973 u52 52) u148 148),Z1695,(R u57 Z2490 57)⟩,⟨⟨Z434,Z4027,Z434,Z434⟩,(R u7 Z1129 7),Z1848,Z2646⟩,⟨⟨Z580,(R Z4112 u63 63),Z580,Z580⟩,(R Z1369 u89 89),(R u112 Z2042 112),Z2845⟩,⟨(R u1 Z800 1),Z1516,(R (R Z2302 u61 61) u173 173),Z3320⟩⟩,⟨⟨⟨Z163,Z3928,Z163,Z163⟩,Z1004,Z1733,(R u121 Z2529 121)⟩,⟨⟨Z468,Z4048,Z468,Z468⟩,(R u56 Z1176 56),Z1890,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R Z627 u69 69),Z4133,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1402,Z2135,(R u57 Z2926 57)⟩,⟨Z854,Z1545,Z2346,Z3415⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z3954 u32 32),(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1054 u69 69),Z1773,Z2583⟩,⟨⟨Z507,Z4070,Z507,Z507⟩,Z1269,(R u70 Z1940 70),(R u56 Z2755 56)⟩,⟨⟨Z682,(R Z4167 u63 63),Z682,Z682⟩,Z1431,Z2185,Z3052⟩,⟨Z889,Z1576,Z2382,Z3545⟩⟩,⟨⟨⟨(R u1 Z373 1),(R Z3990 u32 32),(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1093 70),Z1806,Z2623⟩,⟨⟨(R (R Z553 u44 44) u140 140),(R Z4090 u32 32),(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R (R Z1317 u89 89) u122 122),(R u71 Z1988 71),Z2787⟩,⟨(R u71 Z729 71),Z1481,Z2253,Z3255⟩,⟨Z928,(R u128 Z1632 128),Z2422,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3818,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z937,(R u1 Z1649 1),(R u128 (R u112 Z2464 112) 128)⟩,⟨⟨(R Z391 u137 137),(R Z4013 u63 63),(R Z391 u137 137),(R Z391 u137 137)⟩,(R u70 Z1103 70),Z1826,Z2628⟩,⟨⟨Z563,(R Z4096 u32 32),Z563,Z563⟩,Z1322,(R u71 Z1999 71),(R Z2805 u120 120)⟩,⟨Z771,Z1491,(R u112 Z2261 112),(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3912,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z986,Z1707,(R u57 Z2502 57)⟩,⟨⟨Z446,Z4033,Z446,Z446⟩,(R u71 Z1144 71),Z1860,Z2688⟩,⟨⟨(R Z601 u5 5),Z4118,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1375,(R u57 Z2072 57),(R Z2853 u120 120)⟩,⟨(R u1 Z811 1),Z1522,(R (R Z2323 u105 105) u125 125),Z3372⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3935,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1032,Z1744,Z2548⟩,⟨⟨Z477,Z4056,Z477,Z477⟩,(R Z1212 u120 120),(R Z1902 u69 69),Z2736⟩,⟨⟨(R u6 Z650 6),Z4150,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1409,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u125 125)⟩,⟨Z866,Z1562,(R u112 Z2358 112),Z3446⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3966,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u6 Z1065 6),Z1780,(R Z2592 u122 122)⟩,⟨⟨Z519,(R Z4076 u63 63),Z519,Z519⟩,Z1275,(R u70 Z1950 70),Z2761⟩,⟨(R u7 Z697 7),(R (R Z1453 u61 61) u157 157),Z2201,Z3178⟩,⟨Z898,Z1583,(R u112 Z2410 112),Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,Z947,(R u65 Z1670 65),(R u128 (R u112 Z2471 112) 128)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4017,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u7 Z1116 7),Z1837,Z2637⟩,⟨⟨Z569,(R (R Z4101 u32 32) u63 63),Z569,Z569⟩,(R (R Z1345 u59 59) u155 155),(R u71 Z2004 71),(R u56 Z2810 56)⟩,⟨(R u112 Z778 112),Z1508,Z2273,(R u128 (R u112 Z3302 112) 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3917,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z996,Z1721,Z2511⟩,⟨⟨Z453,Z4039,Z453,Z453⟩,(R u71 Z1152 71),(R Z1875 u5 5),(R Z2695 u120 120)⟩,⟨⟨Z612,Z4123,Z612,Z612⟩,Z1384,(R u57 Z2080 57),(R Z2857 u120 120)⟩,⟨(R u65 Z830 65),Z1528,(R (R Z2328 u105 105) u125 125),Z3378⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3941,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1039,Z1751,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z490,Z4061,Z490,Z490⟩,(R u57 Z1225 57),(R u6 Z1920 6),(R Z2747 u125 125)⟩,⟨⟨(R u70 Z664 70),Z4156,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1415,(R (R Z2164 u105 105) u122 122),(R u121 Z3036 121)⟩,⟨Z875,Z1566,Z2362,Z3491⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3976,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u6 Z1073 6),Z1789,Z2610⟩,⟨⟨Z526,Z4080,Z526,Z526⟩,(R (R Z1291 u58 58) u154 154),(R u7 Z1965 7),(R u56 Z2767 56)⟩,⟨(R u7 Z704 7),Z1462,(R Z2218 u105 105),(R (R Z3209 u122 122) u125 125)⟩,⟨Z907,Z1614,(R u112 Z2414 112),Z3641⟩⟩⟩,⟨⟨⟨⟨Z35,Z3901,Z35,Z35⟩,Z952,(R u65 Z1682 65),(R u128 (R u112 Z2480 112) 128)⟩,⟨⟨Z428,Z4021,Z428,Z428⟩,(R u7 Z1124 7),Z1844,Z2643⟩,⟨⟨Z577,Z4107,Z577,Z577⟩,Z1355,(R u56 Z2023 56),(R Z2832 u63 63)⟩,⟨Z792,Z1512,(R (R Z2297 u61 61) u173 173),Z3317⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3925,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1001,Z1727,(R u121 Z2523 121)⟩,⟨⟨Z460,Z4045,Z460,Z460⟩,Z1158,Z1884,Z2707⟩,⟨⟨Z619,Z4129,Z619,Z619⟩,Z1391,Z2122,(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184)⟩,⟨Z845,Z1532,Z2336,Z3385⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3950,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1048,Z1763,Z2577⟩,⟨⟨Z503,Z4065,Z503,Z503⟩,(R u57 Z1232 57),(R u6 Z1925 6),(R Z2752 u125 125)⟩,⟨⟨(R u70 Z676 70),(R Z4161 u63 63),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1426,(R (R Z2168 u105 105) u122 122),(R u121 Z3040 121)⟩,⟨Z882,Z1572,(R u112 Z2367 112),Z3517⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3984,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1086 70),Z1797,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4087,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1306,(R u7 Z1976 7),Z2784⟩,⟨(R u71 Z723 71),(R Z1478 u125 125),(R Z2222 u105 105),(R u128 Z3245 128)⟩,⟨Z921,(R u128 Z1626 128),Z2419,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3908,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R (R Z975 u52 52) u148 148),Z1696,(R u57 Z2493 57)⟩,⟨⟨Z437,Z4029,Z437,Z437⟩,(R u7 Z1130 7),Z1849,Z2676⟩,⟨⟨Z586,Z4113,Z586,Z586⟩,(R Z1370 u89 89),(R u112 Z2048 112),Z2846⟩,⟨(R u1 Z802 1),Z1517,Z2304,Z3321⟩⟩,⟨⟨⟨Z187,Z3929,Z187,Z187⟩,Z1022,Z1736,(R u121 Z2531 121)⟩,⟨⟨Z469,Z4049,Z469,Z469⟩,(R Z1184 u32 32),Z1892,Z2729⟩,⟨⟨(R Z628 u69 69),Z4135,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1403,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2927 57)⟩,⟨Z856,Z1546,Z2348,Z3417⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3956,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1055 u69 69),Z1774,Z2586⟩,⟨⟨Z510,Z4071,Z510,Z510⟩,Z1270,(R u70 Z1941 70),(R u56 Z2756 56)⟩,⟨Z686,Z1433,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u128 Z3083 128)⟩,⟨Z892,Z1578,Z2393,Z3546⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3991,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1097 70),(R (R (R Z1820 u44 44) u52 52) u164 164),Z2624⟩,⟨⟨Z554,(R Z4091 u32 32),Z554,Z554⟩,(R (R Z1318 u89 89) u122 122),(R u71 Z1991 71),Z2788⟩,⟨(R u71 Z730 71),Z1486,(R u112 Z2254 112),Z3256⟩,⟨Z929,(R u128 Z1633 128),Z2424,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,Z939,(R u1 Z1650 1),(R u112 Z2466 112)⟩,⟨⟨(R u65 Z396 65),(R Z4014 u63 63),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1105,Z1828,Z2629⟩,⟨⟨Z564,(R Z4097 u32 32),Z564,Z564⟩,Z1336,(R u71 Z2000 71),Z2806⟩,⟨(R u112 Z772 112),Z1499,(R u112 Z2262 112),(R u128 (R u112 Z3296 112) 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3913 u32 32),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z990,Z1710,(R u57 Z2503 57)⟩,⟨⟨Z448,Z4034,Z448,Z448⟩,(R u71 Z1146 71),Z1866,Z2689⟩,⟨⟨(R Z602 u5 5),Z4120,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1378,(R u57 Z2074 57),(R Z2854 u120 120)⟩,⟨(R u65 Z821 65),Z1523,(R (R Z2325 u105 105) u125 125),Z3373⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3936,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1034,Z1745,Z2551⟩,⟨⟨Z480,Z4057,Z480,Z480⟩,(R Z1214 u120 120),Z1905,Z2738⟩,⟨⟨(R u6 Z651 6),Z4151,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1412,Z2154,(R u121 Z3026 121)⟩,⟨Z868,Z1563,(R u112 Z2359 112),Z3470⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3968,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1067 6),Z1783,(R Z2593 u122 122)⟩,⟨⟨Z521,(R Z4077 u32 32),Z521,Z521⟩,Z1277,(R u70 Z1951 70),(R u56 Z2764 56)⟩,⟨(R u7 Z700 7),(R (R Z1454 u61 61) u157 157),Z2202,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z902,Z1584,(R u112 Z2411 112),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,Z949,(R u65 Z1673 65),(R u128 (R u112 Z2473 112) 128)⟩,⟨⟨Z421,Z4018,Z421,Z421⟩,(R u7 Z1118 7),Z1838,Z2638⟩,⟨⟨Z574,Z4102,Z574,Z574⟩,(R (R Z1346 u59 59) u155 155),Z2005,(R u56 Z2812 56)⟩,⟨(R u112 Z781 112),Z1509,Z2276,(R u128 (R u112 Z3306 112) 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3918,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z998,Z1722,(R u121 Z2516 121)⟩,⟨⟨Z454,Z4041,Z454,Z454⟩,(R u71 Z1153 71),Z1880,(R Z2698 u120 120)⟩,⟨⟨Z613,Z4125,Z613,Z613⟩,Z1385,(R u57 Z2081 57),(R u56 Z2862 56)⟩,⟨(R u65 Z834 65),Z1529,Z2329,Z3380⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3944,(R u7 Z292 7),(R u7 Z292 7)⟩,Z1041,Z1752,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z493,(R Z4062 u63 63),Z493,Z493⟩,(R u57 Z1226 57),(R u6 Z1921 6),(R Z2748 u125 125)⟩,⟨⟨(R u70 Z667 70),(R Z4157 u63 63),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1418,(R Z2165 u105 105),(R u121 Z3037 121)⟩,⟨Z876,Z1567,Z2363,Z3495⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3977 u63 63),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u6 Z1074 6),Z1794,Z2613⟩,⟨⟨Z527,Z4083,Z527,Z527⟩,(R (R Z1292 u58 58) u154 154),(R u7 Z1967 7),(R u56 Z2768 56)⟩,⟨(R u7 Z706 7),Z1468,(R Z2219 u105 105),(R u128 Z3242 128)⟩,⟨Z913,(R u128 Z1617 128),(R u112 Z2415 112),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3904,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z962,(R Z1687 u105 105),(R u112 Z2483 112)⟩,⟨⟨Z431,Z4022,Z431,Z431⟩,(R u7 Z1126 7),Z1846,Z2644⟩,⟨⟨Z578,Z4108,Z578,Z578⟩,Z1365,(R Z2033 u48 48),Z2843⟩,⟨(R u1 Z795 1),Z1513,(R (R Z2299 u61 61) u173 173),Z3318⟩⟩,⟨⟨⟨Z161,Z3926,Z161,Z161⟩,Z1002,Z1730,(R u121 Z2525 121)⟩,⟨⟨Z463,Z4046,Z463,Z463⟩,Z1163,Z1886,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z622,Z4130,Z622,Z622⟩,Z1395,Z2124,(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩,⟨Z847,Z1533,Z2337,Z3386⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3952,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1051 u69 69),Z1768,Z2579⟩,⟨⟨Z504,Z4066,Z504,Z504⟩,(R u57 Z1234 57),(R u70 Z1935 70),Z2753⟩,⟨⟨(R u70 Z677 70),Z4165,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1427,(R Z2169 u122 122),(R u121 Z3041 121)⟩,⟨Z884,Z1573,(R u112 Z2368 112),Z3521⟩⟩,⟨⟨⟨Z368,Z3986,Z368,Z368⟩,(R u70 Z1089 70),Z1798,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4088,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1307,(R u7 Z1977 7),Z2785⟩,⟨(R u71 Z726 71),(R (R Z1479 u89 89) u125 125),(R u112 Z2250 112),(R u128 Z3246 128)⟩,⟨Z925,(R u128 Z1629 128),Z2420,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3909,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R (R Z976 u52 52) u148 148),Z1701,(R u57 Z2496 57)⟩,⟨⟨Z440,Z4030,Z440,Z440⟩,(R Z1132 u151 151),Z1850,Z2677⟩,⟨⟨Z590,Z4114,Z590,Z590⟩,(R Z1371 u89 89),(R Z2060 u120 120),Z2847⟩,⟨(R u1 Z804 1),Z1518,Z2306,Z3327⟩⟩,⟨⟨⟨Z188,Z3930,Z188,Z188⟩,(R Z1025 u5 5),Z1741,(R u121 Z2532 121)⟩,⟨⟨Z472,(R Z4050 u32 32),Z472,Z472⟩,Z1191,Z1895,Z2730⟩,⟨⟨(R Z630 u69 69),(R Z4139 u63 63),(R Z630 u69 69),(R Z630 u69 69)⟩,Z1404,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z2928 57)⟩,⟨Z858,(R (R Z1557 u32 32) u63 63),(R Z2351 u48 48),Z3422⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3958,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1056 u69 69),Z1775,(R Z2588 u122 122)⟩,⟨⟨Z512,Z4072,Z512,Z512⟩,Z1271,(R u70 Z1944 70),Z2758⟩,⟨(R u7 Z691 7),Z1434,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3086⟩,⟨Z894,Z1579,Z2395,Z3582⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3995,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1099 70),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2625⟩,⟨⟨Z555,(R Z4092 u32 32),Z555,Z555⟩,(R (R Z1319 u89 89) u122 122),(R u71 Z1993 71),(R Z2800 u120 120)⟩,⟨(R u71 Z732 71),Z1487,(R u112 Z2256 112),Z3257⟩,⟨Z931,Z1634,Z2425,Z3752⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466244 ok2466244)
