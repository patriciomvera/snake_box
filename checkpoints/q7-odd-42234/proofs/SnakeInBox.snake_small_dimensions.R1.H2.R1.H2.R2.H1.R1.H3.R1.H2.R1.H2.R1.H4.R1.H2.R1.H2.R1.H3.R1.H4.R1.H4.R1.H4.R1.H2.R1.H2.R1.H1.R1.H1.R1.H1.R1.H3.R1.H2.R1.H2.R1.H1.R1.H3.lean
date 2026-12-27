import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2432391 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 62129856929839) (lf 155653) (lf 155653)) (node (lf 8338730055520019054755) (lf 16912449541) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12685041835) (lf 122060287819926)) (node (node (lf 647185) (lf 9445818464107209818288) (lf 647185) (lf 647185)) (node (lf 252227970163572744) (lf 116558433779736) (lf 252227970163572744) (lf 252227970163572744)) (lf 3615931174303144902723) (lf 139103053766813)) (node (node (lf 6641530511650192507012) (lf 3260685) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228243495) (lf 128658296356966) (lf 4228243495) (lf 4228243495)) (lf 396360752573218824) (lf 486444291670442020)) (node (node (lf 4093878293) (lf 3342667) (lf 4093878293) (lf 4093878293)) (lf 103916265447573) (lf 6376005711) (lf 495455339819909162))) (node (node (node (lf 873787397950718084) (lf 110621361574202983892762670) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413499043) (lf 13422362631) (lf 99517413499043) (lf 99517413499043)) (lf 8389107757) (lf 14564368537)) (node (node (lf 139273) (lf 141304224653533) (lf 139273) (lf 139273)) (node (lf 8560118005452542083208) (lf 131952670539816) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55530505183301) (lf 12913288357382577569822)) (node (node (lf 10671562903) (lf 3227927) (lf 10671562903) (lf 10671562903)) (lf 3288719401) (lf 8560262138234951729288) (lf 1062977070777794724)) (node (node (lf 4228128799) (lf 3277151) (lf 4228128799) (lf 4228128799)) (lf 279253966913945622) (lf 16040714439) (lf 1941613))) (node (node (node (lf 1237127) (lf 140203773452463) (lf 1237127) (lf 1237127)) (node (lf 56628003282983) (lf 17046683655) (lf 56628003282983) (lf 56628003282983)) (lf 8523341879) (lf 423388398255423514)) (node (node (lf 3422773267) (lf 141304358887615) (lf 3422773267) (lf 3422773267)) (node (lf 1053937981860438178) (lf 125356540198966) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 7822338331541218279556) (lf 51683221176352)) (node (node (lf 119307280507029) (lf 3195179) (lf 119307280507029) (lf 119307280507029)) (lf 1466419) (lf 129206509461699) (lf 131407143526599)) (node (node (lf 14966579351) (lf 3187075) (lf 14966579351) (lf 14966579351)) (lf 855784546461073558) (lf 941365585509941392) (lf 68726792429613))) (node (node (node (lf 368669) (lf 132507192107241) (lf 368669) (lf 368669)) (node (lf 127005338427555) (lf 15301640209) (lf 127005338427555) (lf 127005338427555)) (lf 4228259873) (lf 68725718605909)) (node (node (lf 46731190542357) (lf 3227907) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906218155) (lf 126458065109076) (lf 15906218155) (lf 15906218155)) (lf 15503794375) (lf 15369789635)) (node (node (lf 10671595675) (lf 3309887) (lf 10671595675) (lf 10671595675)) (lf 1482805) (lf 7315628109) (lf 132506789388457)) (node (node (lf 3422855203) (lf 12214255621) (lf 3422855203) (lf 3422855203)) (lf 3825639449) (lf 414377900465750036) (lf 132507057823949)))) (node (node (node (node (lf 548883) (lf 69826572574799) (lf 548883) (lf 548883)) (node (lf 29140078338083) (lf 139271) (lf 29140078338083) (lf 29140078338083)) (lf 12819259547) (lf 1777753)) (node (node (lf 9961593105864873607174) (lf 811059) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 101716705222823) (lf 128653061865496) (lf 101716705222823) (lf 101716705222823)) (lf 13624729795) (lf 995415378645057692)) (node (node (lf 30238247673875) (lf 3211535) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879702699) (lf 131957099724906) (lf 11879702699) (lf 11879702699)) (lf 110514274869385) (lf 128108474425509)) (node (node (lf 10537361557) (lf 3342673) (lf 10537361557) (lf 10537361557)) (lf 846777897163571364) (lf 7449731147) (lf 130307900334283))) (node (node (node (lf 303109) (lf 132507192090799) (lf 303109) (lf 303109)) (node (lf 125905692598437) (lf 14630469639) (lf 125905692598437) (lf 125905692598437)) (lf 11658900734476825231388) (lf 1794139)) (node (node (lf 1187977) (lf 140754468831452) (lf 1187977) (lf 1187977)) (node (lf 1342097980676988962) (lf 109963242962996) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 97926681079912863791333380) (lf 140202699612367)) (node (node (lf 12282159251) (lf 3244315) (lf 12282159251) (lf 12282159251)) (lf 62125695672361) (lf 58829979623499) (lf 61029808136231)) (node (node (lf 6375596059) (lf 3178861) (lf 6375596059) (lf 6375596059)) (lf 101717107957927) (lf 5436465229) (lf 62129722712109))) (node (node (node (lf 40134926082057) (lf 9372026984762097385646) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628540137507) (lf 11274616849) (lf 56628540137507) (lf 56628540137507)) (lf 69823216672799) (lf 122610245001371)) (node (node (lf 12013707411) (lf 140754603065534) (lf 12013707411) (lf 12013707411)) (node (lf 4094009387) (lf 138550679928886) (lf 4094009387) (lf 4094009387)) (lf 8412670172896167501956) (lf 6913040483)) (node (node (lf 101715094446217) (lf 3178801) (lf 101715094446217) (lf 101715094446217)) (lf 3691405347) (lf 1053955576194228418) (lf 1071984270166999238)) (node (node (lf 2214846489) (lf 1089543) (lf 2214846489) (lf 2214846489)) (lf 31339772813337) (lf 5704933443) (lf 110016824868412175078228012))) (node (node (node (lf 1286289) (lf 141303419363537) (lf 1286289) (lf 1286289)) (node (lf 8486285992611741450374) (lf 15704342545) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 34088887451696) (lf 6241820749)) (node (node (lf 83418980732527781374738436) (lf 3318163) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12684992677) (lf 139652204838996) (lf 12684992677) (lf 12684992677)) (lf 15503843527) (lf 15504007331)) (node (node (lf 14698127515) (lf 3195205) (lf 14698127515) (lf 14698127515)) (lf 33538661720085) (lf 14832738507) (lf 1080992019110461608)) (node (node (lf 6644097059) (lf 14227767301) (lf 6644097059) (lf 6644097059)) (lf 3825541145) (lf 119311307415701) (lf 139104127590605)))) (node (node (node (node (lf 1335429) (lf 61030076833839) (lf 1335429) (lf 1335429)) (node (lf 55528894308389) (lf 10200743943) (lf 55528894308389) (lf 55528894308389)) (lf 104466222563482) (lf 5973385289)) (node (node (lf 1302663) (lf 1851570) (lf 1302663) (lf 1302663)) (node (lf 128104984289445) (lf 98967321215016) (lf 128104984289445) (lf 128104984289445)) (lf 1613893) (lf 1826911)) (node (node (lf 10256524826167014998022) (lf 3326223) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11745452199) (lf 139654083887216) (lf 11745452199) (lf 11745452199)) (lf 128107668906183) (lf 130307766132933)) (node (node (lf 12684894365) (lf 3277139) (lf 12684894365) (lf 12684894365)) (lf 846777897163456660) (lf 14027448523) (lf 131407411962027))) (node (node (node (lf 1351813) (lf 140203907735759) (lf 1351813) (lf 1351813)) (node (lf 8412490009117514285188) (lf 15435874311) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 16980091053) (lf 51133398278171)) (node (node (lf 1204243) (lf 139104060407996) (lf 1204243) (lf 1204243)) (node (lf 129204361732267) (lf 126455917625396) (lf 129204361732267) (lf 129204361732267)) (lf 125907571876035) (lf 1144036915530023070)) (node (node (lf 48930482233367) (lf 3227941) (lf 48930482233367) (lf 48930482233367)) (lf 97318524526761) (lf 12175328513094859710530) (lf 56631426072614)) (node (node (lf 10805829787) (lf 3342701) (lf 10805829787) (lf 10805829787)) (lf 105015642841255) (lf 5436448841) (lf 68726792478797))) (node (node (node (lf 110512261243017) (lf 62129856946225) (lf 110512261243017) (lf 110512261243017)) (node (lf 88859811120685952352403462) (lf 12214255633) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 17114325175) (lf 120960977551514)) (node (node (lf 801725406134829203) (lf 141304359002353) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 7315267629) (lf 125357748158536) (lf 7315267629) (lf 7315267629)) (lf 56630151012419) (lf 7181492323)) (node (node (lf 7969822190145161576596) (lf 3195187) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1482931) (lf 5167996997) (lf 1071983720075411622)) (node (node (lf 2214830105) (lf 1089553) (lf 2214830105) (lf 2214830105)) (lf 466999) (lf 12470404363979179180050) (lf 132507057873101))) (node (node (node (lf 1417349) (lf 141303419347121) (lf 1417349) (lf 1417349)) (node (lf 1384489) (lf 16912449553) (lf 1384489) (lf 1384489)) (lf 32989107322912) (lf 8389369885)) (node (node (lf 117108257235091) (lf 3211529) (lf 117108257235091) (lf 117108257235091)) (node (lf 1433647) (lf 131956025983066) (lf 1433647) (lf 1433647)) (lf 40136939708425) (lf 1876069)) (node (node (lf 14698111123) (lf 3162439) (lf 14698111123) (lf 14698111123)) (lf 270245118056103956) (lf 15906513101) (lf 1925227)) (node (node (lf 11476967587) (lf 15301640197) (lf 11476967587) (lf 11476967587)) (lf 101716973658265) (lf 120960776315028) (lf 8855504637150434525356)))) (node (node (node (node (lf 1597575) (lf 69826438291503) (lf 1597575) (lf 1597575)) (node (lf 88255274414894044026257412) (lf 12080021511) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1548349) (lf 5973286937)) (node (node (lf 1695903) (lf 8389492796) (lf 1695903) (lf 1695903)) (node (lf 128105521160329) (lf 119858042454056) (lf 128105521160329) (lf 128105521160329)) (lf 46734412128323) (lf 8523604047)) (node (node (lf 87421443301523) (lf 3277077) (lf 87421443301523) (lf 87421443301523)) (lf 16040452263) (lf 128107668906181) (lf 1062977070778040516)) (node (node (lf 14832607389) (lf 3277149) (lf 14832607389) (lf 14832607389)) (lf 30239992635415) (lf 13893198023) (lf 1071986469458690218))) (node (node (node (lf 188423) (lf 131407411994799) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 16107044871) (lf 1368103) (lf 1368103)) (lf 1135011022027194524) (lf 3468402267056396386330)) (node (node (lf 5570207763) (lf 8523726910) (lf 5570207763) (lf 5570207763)) (node (lf 11745452195) (lf 139650057355316) (lf 11745452195) (lf 11745452195)) (lf 117111747322053) (lf 6376005665)) (node (node (lf 3246879172297385738248) (lf 3211559) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 797232803100295312) (lf 120410282221763) (lf 128108608643239)) (node (node (lf 10671579287) (lf 3285391) (lf 10671579287) (lf 10671579287)) (lf 855785096552530086) (lf 101553901283135817486237712) (lf 62129722662957))) (node (node (node (lf 237585) (lf 62129789829168) (lf 237585) (lf 237585)) (node (lf 100617059377319) (lf 14227767313) (lf 100617059377319) (lf 100617059377319)) (lf 140200551833759) (lf 6241869901)) (node (node (lf 29139004465171) (lf 3162371) (lf 29139004465171) (lf 29139004465171)) (node (lf 3984766962290204688420) (lf 138551887888456) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 13490512067) (lf 7181459491)) (node (node (lf 1269787) (lf 3244349) (lf 1269787) (lf 1269787)) (lf 12282388643) (lf 6241787981) (lf 132506789404873)) (node (node (lf 88521290481808) (lf 11274616837) (lf 88521290481808) (lf 88521290481808)) (lf 3825639449) (lf 51132995510293) (lf 130307900350637))) (node (node (node (lf 1679533) (lf 132506789224625) (lf 1679533) (lf 1679533)) (node (lf 26940786647049) (lf 92369177608216) (lf 26940786647049) (lf 26940786647049)) (lf 5570601027) (lf 121510733455565)) (node (node (lf 99516339658901) (lf 3326217) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449485359) (lf 128658162139236) (lf 7449485359) (lf 7449485359)) (lf 396360752573235268) (lf 59930162274341)) (node (node (lf 6241361947) (lf 3342663) (lf 6241361947) (lf 6241361947)) (lf 103915996995749) (lf 8707854109071898132676) (lf 59930565173323)) (node (node (lf 12013854883) (lf 15704342533) (lf 12013854883) (lf 12013854883)) (lf 101716906541208) (lf 14967054487) (lf 1957999))))) (node (node (node (node (node (lf 286725) (lf 69826572574823) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 16912523388) (lf 1351717) (lf 1351717)) (lf 12685041819) (lf 14899937430)) (node (node (lf 385031) (lf 9445818464106941382832) (lf 385031) (lf 385031)) (node (lf 101716168335525) (lf 119856968712216) (lf 101716168335525) (lf 101716168335525)) (lf 13356277955) (lf 139103053717709)) (node (node (lf 7822122132367603810436) (lf 3293453) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449468967) (lf 131956831289446) (lf 7449468967) (lf 7449468967)) (lf 114912455614661) (lf 59380406452260)) (node (node (lf 6241361941) (lf 3178833) (lf 6241361941) (lf 6241361941)) (lf 101716973625493) (lf 7449747535) (lf 486447590205374506))) (node (node (node (lf 1089541) (lf 132507192090855) (lf 1089541) (lf 1089541)) (node (lf 125905692565667) (lf 13422878792) (lf 125905692565667) (lf 125905692565667)) (lf 8389107741) (lf 14564270233)) (node (node (lf 270353) (lf 141304224653501) (lf 270353) (lf 270353)) (node (lf 8560118009301034123400) (lf 138549740404776) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55531042054213) (lf 14967070927)) (node (node (lf 12282175639) (lf 3277079) (lf 12282175639) (lf 12282175639)) (lf 62125695688745) (lf 8560262142083443769480) (lf 1892455)) (node (node (lf 6375612447) (lf 3318163) (lf 6375612447) (lf 6375612447)) (lf 252231819058266134) (lf 16040845519) (lf 62129722712165))) (node (node (node (lf 1368199) (lf 9372026984762366017742) (lf 1368199) (lf 1368199)) (node (lf 56628540153895) (lf 17046757502) (lf 56628540153895) (lf 56628540153895)) (lf 8523341871) (lf 122610379350219)) (node (node (lf 3025491222364862709779) (lf 141304358756543) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 1417261) (lf 126456051843126) (lf 1417261) (lf 1417261)) (lf 8412634141899923931268) (lf 51682952740896)) (node (node (lf 101715094462601) (lf 3244331) (lf 101715094462601) (lf 101715094462601)) (lf 3691421747) (lf 129207314800843) (lf 131407143526567)) (node (node (lf 14966841503) (lf 3219847) (lf 14966841503) (lf 14966841503)) (lf 1515577) (lf 1080978823360118928) (lf 110016824881924623630630956))) (node (node (node (lf 630813) (lf 141303419363565) (lf 630813) (lf 630813)) (node (lf 127005875298467) (lf 15302008932) (lf 127005875298467) (lf 127005875298467)) (lf 4094107697) (lf 51133398294557)) (node (node (lf 46732801155093) (lf 3252619) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686309) (lf 128657088397396) (lf 11879686309) (lf 11879686309)) (lf 13893165251) (lf 15369789603)) (node (node (lf 120407194837147) (lf 3326271) (lf 120407194837147) (lf 120407194837147)) (lf 33538661834789) (lf 3984911095072614334532) (lf 128108474212521)) (node (node (lf 6644080675) (lf 12214902838) (lf 6644080675) (lf 6644080675)) (lf 3825541145) (lf 414379549934518292) (lf 132507057823917)))) (node (node (node (node (lf 548899) (lf 69826572574767) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 1187847) (lf 55528894275619) (lf 55528894275619)) (lf 12819194011) (lf 5973385289)) (node (node (lf 1302673) (lf 679987) (lf 1302673) (lf 1302673)) (node (lf 128105521160359) (lf 131951596797976) (lf 128105521160359) (lf 128105521160359)) (lf 15235342531) (lf 1135028616763703452)) (node (node (lf 30238650343447) (lf 3244303) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879702695) (lf 138554169589866) (lf 11879702695) (lf 11879702695)) (lf 119311039013063) (lf 130307497681093)) (node (node (lf 12684861595) (lf 3162451) (lf 12684861595) (lf 12684861595)) (lf 846777897163571348) (lf 6375989319) (lf 130307900334251))) (node (node (node (lf 565253) (lf 140203907735783) (lf 565253) (lf 565253)) (node (lf 125906229469349) (lf 14630838362) (lf 125906229469349) (lf 125906229469349)) (lf 12685058221) (lf 52233044189267)) (node (node (lf 1319057) (lf 140754468831420) (lf 1319057) (lf 1319057)) (node (lf 1342130966160048171) (lf 116560312827956) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 97926681115943859833552900) (lf 140202699612319)) (node (node (lf 12282224791) (lf 3277083) (lf 12282224791) (lf 12282224791)) (lf 7583703085) (lf 58829979639883) (lf 60480052543558)) (node (node (lf 4228112407) (lf 3195245) (lf 4228112407) (lf 4228112407)) (lf 101717107957911) (lf 5436465225) (lf 68726792478821))) (node (node (node (lf 79790579942186610048679940) (lf 9372022478413690945710) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628540203047) (lf 11275477032) (lf 56628540203047) (lf 56628540203047)) (lf 11732696719070564040734) (lf 122060556427466)) (node (node (lf 10403111059) (lf 140754602934462) (lf 10403111059) (lf 10403111059)) (node (lf 7315234859) (lf 139650191573046) (lf 7315234859) (lf 7315234859)) (lf 1630279) (lf 7181475939)) (node (node (lf 119309428007061) (lf 3211569) (lf 119309428007061) (lf 119309428007061)) (lf 3691405331) (lf 1053962173398221003) (lf 1071984270166999206)) (node (node (lf 2214846489) (lf 1106053) (lf 2214846489) (lf 2214846489)) (lf 3825655861) (lf 5704933395) (lf 110016824881924623227781164))) (node (node (node (lf 1417361) (lf 141303419363505) (lf 1417361) (lf 1417361)) (node (lf 8486322021408760414342) (lf 15704662122) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 34088887451680) (lf 8389369941)) (node (node (lf 83418980840616371454885892) (lf 3326211) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 15906218149) (lf 125358956118106) (lf 15906218149) (lf 15906218149)) (lf 8486430125394151096454) (lf 15772442819)) (node (node (lf 10671579283) (lf 3227973) (lf 10671579283) (lf 10671579283)) (lf 270246767524986916) (lf 15906480331) (lf 1049465172316979368)) (node (node (lf 6644129827) (lf 14228168788) (lf 6644129827) (lf 6644129827)) (lf 101717107974313) (lf 121510330671253) (lf 139104127590573)))) (node (node (node (node (lf 1597573) (lf 69826438324303) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 10201653272) (lf 55528894341157) (lf 55528894341157)) (lf 104466222497946) (lf 48933972287513)) (node (node (lf 1433735) (lf 2072701) (lf 1433735) (lf 1433735)) (node (lf 128105521160357) (lf 100066832859176) (lf 128105521160357) (lf 128105521160357)) (lf 42336097181763) (lf 6376087631)) (node (node (lf 10256632912558071889926) (lf 3178773) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12819226795) (lf 139654889193596) (lf 12819226795) (lf 12819226795)) (lf 119310502125705) (lf 130307766132901)) (node (node (lf 14832378013) (lf 3342675) (lf 14832378013) (lf 14832378013)) (lf 1499191) (lf 14027448519) (lf 131407411765419))) (node (node (node (lf 1613957) (lf 140203907735727) (lf 1613957) (lf 1613957)) (node (lf 8412526037914533249156) (lf 15436144742) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 16980091037) (lf 52232909905995)) (node (node (lf 1543675923) (lf 2089087) (lf 1543675923) (lf 1543675923)) (node (lf 11611234467) (lf 128654940913716) (lf 11611234467) (lf 11611234467)) (lf 117111747289283) (lf 6376104017)) (node (node (lf 2066179465188917542920) (lf 3309861) (lf 2066179465188917542920) (lf 2066179465188917542920)) (lf 132503030849709) (lf 113813212455107) (lf 60480052314150)) (node (node (lf 10805829783) (lf 3162479) (lf 10805829783) (lf 10805829783)) (lf 105015642841239) (lf 62127843418185) (lf 68726792478765))) (node (node (node (lf 6198790635083801870468) (lf 62129856716849) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 96218610196643) (lf 12215001142) (lf 96218610196643) (lf 96218610196643)) (lf 17114325167) (lf 122060489179290)) (node (node (lf 1220629) (lf 17249059068) (lf 1220629) (lf 1220629)) (node (lf 4094009381) (lf 126457259802696) (lf 4094009381) (lf 4094009381)) (lf 12027628456416746422278) (lf 6913024067)) (node (node (lf 7969822186296669536392) (lf 3227955) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12148170915) (lf 6241755211) (lf 132506789404901)) (node (node (lf 270365) (lf 1187973) (lf 270365) (lf 270365)) (lf 3825655849) (lf 1744981) (lf 132507057873069))) (node (node (node (lf 1679493) (lf 132507057660081) (lf 1679493) (lf 1679493)) (node (lf 26940786663461) (lf 16912621692) (lf 26940786663461) (lf 26940786663461)) (lf 1597507) (lf 68725718556749)) (node (node (lf 99516339626131) (lf 3227913) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719403) (lf 138553095848026) (lf 3288719403) (lf 3288719403)) (lf 44535120453641) (lf 59930162520133)) (node (node (lf 981871590655615122) (lf 3211591) (lf 981871590655615122) (lf 981871590655615122)) (lf 270246767524872212) (lf 14832738501) (lf 61030211084387)) (node (node (lf 12013838499) (lf 15301910628) (lf 12013838499) (lf 12013838499)) (lf 101717040857256) (lf 118761551593620) (lf 9298240007368015970476)))) (node (node (node (node (lf 1335443) (lf 110620845065368920025317422) (lf 1335443) (lf 1335443)) (node (lf 95119098552483) (lf 12080701492) (lf 95119098552483) (lf 95119098552483)) (lf 4094074925) (lf 729113)) (node (node (lf 1695919) (lf 8389361724) (lf 1695919) (lf 1695919)) (node (lf 6789194545579406164104) (lf 125355600674856) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55530505150531) (lf 8523603999)) (node (node (lf 100615582834835) (lf 3326229) (lf 100615582834835) (lf 100615582834835)) (lf 16040583343) (lf 8560262142083443769540) (lf 1062977070778040484)) (node (node (lf 8117414157133615939732) (lf 3342685) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 34638307581975) (lf 14966972619) (lf 1071986469458493610))) (node (node (node (lf 319495) (lf 140203773485263) (lf 319495) (lf 319495)) (node (lf 30239321546787) (lf 16107233392) (lf 30239321546787) (lf 30239321546787)) (lf 1564735) (lf 423388948615282714)) (node (node (lf 1812127763) (lf 8523595838) (lf 1812127763) (lf 1812127763)) (node (lf 129204361715875) (lf 109963377180726) (lf 129204361715875) (lf 129204361715875)) (lf 125907840344261) (lf 6241787937)) (node (node (lf 3246879176145877778440) (lf 3227943) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 1080961229026328720) (lf 129206375243971) (lf 131407277777095)) (node (node (lf 12819095707) (lf 3309935) (lf 12819095707) (lf 12819095707)) (lf 855785096552530070) (lf 132505178595533) (lf 68727060930637))) (node (node (node (lf 368657) (lf 508967238280806448) (lf 368657) (lf 368657)) (node (lf 127005338443943) (lf 14228267092) (lf 127005338443943) (lf 127005338443943)) (lf 1144019320927797406) (lf 8389369947)) (node (node (lf 46731190509587) (lf 3187075) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879686315) (lf 139651399532616) (lf 11879686315) (lf 11879686315)) (lf 127007083520195) (lf 106993846205060452603936802)) (node (node (lf 1270031589472165906) (lf 3277117) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 12282388627) (lf 7315529805) (lf 132506789404841)) (node (node (lf 1335331) (lf 11275378728) (lf 1335331) (lf 1335331)) (lf 466997) (lf 414379549934633028) (lf 139104127639757))) (node (node (node (lf 918828892453732484) (lf 9445818464107210014928) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 252227970163589156) (lf 98966247473176) (lf 252227970163589156) (lf 252227970163589156)) (lf 6644342851) (lf 139103053766869)) (node (node (lf 117108525703317) (lf 3178765) (lf 117108525703317) (lf 117108525703317)) (node (lf 3154468903) (lf 131956697071716) (lf 3154468903) (lf 3154468903)) (lf 3246987285079943315464) (lf 59380406698052)) (node (node (lf 2214830101) (lf 3162443) (lf 2214830101) (lf 2214830101)) (lf 103915996995733) (lf 1695823) (lf 61030076801099)) (node (node (lf 15235080355) (lf 15704563818) (lf 15235080355) (lf 15235080355)) (lf 12819341491) (lf 14564253847) (lf 62129856929895))))) (node (node (node (node (node (lf 548869) (lf 62129856897103) (lf 548869) (lf 548869)) (node (lf 29139809902627) (lf 17046683653) (lf 29139809902627) (lf 29139809902627)) (lf 12684976283) (lf 14497136790)) (node (node (lf 385055) (lf 9445818463007429755056) (lf 385055) (lf 385055)) (node (lf 92919941079177) (lf 125354526933016) (lf 92919941079177) (lf 92919941079177)) (lf 13624713411) (lf 139103053717661)) (node (node (lf 7822230220957683957892) (lf 3326221) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449600047) (lf 138553901154406) (lf 7449600047) (lf 7449600047)) (lf 119310502125765) (lf 130307766132963)) (node (node (lf 6241624093) (lf 3211601) (lf 6241624093) (lf 6241624093)) (lf 103915996881045) (lf 5302214727) (lf 495454789460115498))) (node (node (node (lf 73733) (lf 140203907735787) (lf 73733) (lf 73733)) (node (lf 125906229436579) (lf 14227767303) (lf 125906229436579) (lf 125906229436579)) (lf 68723570810925) (lf 119311307448473)) (node (node (lf 401425) (lf 141304224522429) (lf 401425) (lf 401425)) (node (lf 8560118009301034107016) (lf 139649252048936) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55531042086981) (lf 17114587355)) (node (node (lf 100615985488019) (lf 3162395) (lf 100615985488019) (lf 100615985488019)) (lf 7583703087) (lf 8560262142083443753096) (lf 61029808365607)) (node (node (lf 2080595991) (lf 3342687) (lf 2080595991) (lf 2080595991)) (lf 279253966913847318) (lf 8781650092566125297862) (lf 68727060930667))) (node (node (node (lf 1630343) (lf 9372026984762366017710) (lf 1630343) (lf 1630343)) (node (lf 30239724199971) (lf 10200743953) (lf 30239724199971) (lf 30239724199971)) (lf 8523341855) (lf 122610379350171)) (node (node (lf 10134659219) (lf 140203773386943) (lf 10134659219) (lf 10134659219)) (node (lf 3288703019) (lf 128655075131446) (lf 3288703019) (lf 3288703019)) (lf 8412670170696942895236) (lf 50583441113120)) (node (node (lf 119307280507017) (lf 3309867) (lf 119307280507017) (lf 119307280507017)) (lf 3557187619) (lf 129207314768067) (lf 127008828350631)) (node (node (lf 8191210140627843104918) (lf 57349) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 3825655861) (lf 1080978823225868432) (lf 110016382146554406048989228))) (node (node (node (lf 630829) (lf 141303419363561) (lf 630829) (lf 630829)) (node (lf 127005875364007) (lf 15435874321) (lf 127005875364007) (lf 127005875364007)) (lf 4094107681) (lf 68725718605901)) (node (node (lf 46732801187861) (lf 3260675) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685025453) (lf 131955623329876) (lf 12685025453) (lf 12685025453)) (lf 127007486173379) (lf 15772475619)) (node (node (lf 10537361555) (lf 3350935) (lf 10537361555) (lf 10537361555)) (lf 33538661834773) (lf 14027432139) (lf 132506789159081)) (node (node (lf 2886000675) (lf 13422362629) (lf 2886000675) (lf 2886000675)) (lf 466985) (lf 121510599237829) (lf 139104396091597)))) (node (node (node (node (lf 9518817198302440767492) (lf 69826438324327) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078370853) (lf 1105937) (lf 29140078370853) (lf 29140078370853)) (lf 12013887643) (lf 729173)) (node (node (lf 1433745) (lf 6577340466) (lf 1433745) (lf 1433745)) (node (lf 101716705222821) (lf 138548666662936) (lf 101716705222821) (lf 101716705222821)) (lf 15235375299) (lf 1135028616763637916)) (node (node (lf 30238650327059) (lf 3260687) (lf 30238650327059) (lf 30238650327059)) (node (lf 12819243183) (lf 139653681234026) (lf 12819243183) (lf 12819243183)) (lf 128107132035271) (lf 130307497681061)) (node (node (lf 14832345243) (lf 3195219) (lf 14832345243) (lf 14832345243)) (lf 828761849185206420) (lf 7449731143) (lf 130307900137643))) (node (node (node (lf 1122437) (lf 132507192058063) (lf 1122437) (lf 1122437)) (node (lf 125906229502117) (lf 15301640199) (lf 125906229502117) (lf 125906229502117)) (lf 12685058205) (lf 52233044189259)) (node (node (lf 1450129) (lf 140754468700348) (lf 1450129) (lf 1450129)) (node (lf 96218878664867) (lf 119858847760436) (lf 96218878664867) (lf 96218878664867)) (lf 112713432342723) (lf 17114587343)) (node (node (lf 6715326495144419672198) (lf 3178789) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 7583703081) (lf 58829979607107) (lf 60480052543526)) (node (node (lf 6375596055) (lf 3244397) (lf 6375596055) (lf 6375596055)) (lf 105015777091735) (lf 62127843434569) (lf 59930565189709))) (node (node (node (lf 79791760533807327459983364) (lf 1974385) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88858040197222780681601030) (lf 12080021521) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12819292335) (lf 122060556427418)) (node (node (lf 12013723795) (lf 1153061708313116862) (lf 12013723795) (lf 12013723795)) (node (lf 3288703013) (lf 116561655005256) (lf 3288703013) (lf 3288703013)) (lf 56629748359235) (lf 6778806339)) (node (node (lf 6789122479188201341064) (lf 3244337) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11289650596080848748562) (lf 1053962173398212802) (lf 1044962122311188646)) (node (node (lf 270367) (lf 139269) (lf 270367) (lf 270367)) (lf 3825655849) (lf 6107586627) (lf 132507057873125))) (node (node (node (lf 1679505) (lf 141303419347177) (lf 1679505) (lf 1679505)) (node (lf 8486322024707362447494) (lf 16107044881) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 34088887386144) (lf 6241820701)) (node (node (lf 86321931657363) (lf 3350935) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906349229) (lf 126458467762266) (lf 15906349229) (lf 15906349229)) (lf 1646665) (lf 15772442787)) (node (node (lf 120407194820755) (lf 3293509) (lf 120407194820755) (lf 120407194820755)) (lf 270246767524986900) (lf 14027432133) (lf 1080992019110232232)) (node (node (lf 3615787041520735256611) (lf 14630469637) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 101717107974297) (lf 120960776315076) (lf 9298240007368016167116)))) (node (node (node (node (lf 1204359) (lf 69826438324271) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 11274616839) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 103366039781530) (lf 5973385241)) (node (node (lf 1695879) (lf 68726792364093) (lf 1695879) (lf 1695879)) (node (lf 101716705222793) (lf 109962437656616) (lf 101716705222793) (lf 101716705222793)) (lf 46734143692867) (lf 8523604059)) (node (node (lf 10256632915856673923078) (lf 3195157) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 16040452267) (lf 119311039013061) (lf 128108474179749)) (node (node (lf 12684861589) (lf 3178845) (lf 12684861589) (lf 12684861589)) (lf 34638307680295) (lf 14966989007) (lf 129207851638955))) (node (node (node (lf 1105927) (lf 140203773485287) (lf 1105927) (lf 1105927)) (node (lf 8412526040113556504708) (lf 15704342535) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139100905971885) (lf 52232909905947)) (node (node (lf 1812111379) (lf 69826438225983) (lf 1812111379) (lf 1812111379)) (node (lf 129204227498147) (lf 131953475846196) (lf 129204227498147) (lf 129204227498147)) (lf 125907840311491) (lf 6376103969)) (node (node (lf 3246771085906328846344) (lf 3326245) (lf 3246771085906328846344) (lf 3246771085906328846344)) (lf 132503030849705) (lf 120410416455883) (lf 131407277777123)) (node (node (lf 12819112095) (lf 3211631) (lf 12819112095) (lf 12819112095)) (lf 100617327796375) (lf 7583965261) (lf 68727060930661))) (node (node (node (lf 7379382255801213173892) (lf 62129722499121) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 100616656707747) (lf 13422362641) (lf 100616656707747) (lf 100616656707747)) (lf 17114325151) (lf 1810525)) (node (node (lf 29138736029715) (lf 17249059056) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315234853) (lf 128656283091016) (lf 7315234853) (lf 7315234853)) (lf 12027736546106338197510) (lf 6913024035)) (node (node (lf 7969822190145161576584) (lf 3178813) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12148170899) (lf 7315497035) (lf 128108608659657)) (node (node (lf 270361) (lf 10200743941) (lf 270361) (lf 270361)) (lf 3825655833) (lf 51132995625029) (lf 139104127639781))) (node (node (node (lf 1417373) (lf 141303419314385) (lf 1417373) (lf 1417373)) (node (lf 22542605918217) (lf 17046683665) (lf 22542605918217) (lf 22542605918217)) (lf 4765294659) (lf 68725718556701)) (node (node (lf 117108525670547) (lf 3260681) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719399) (lf 139652607492186) (lf 3288719399) (lf 3288719399)) (lf 48933166964745) (lf 59930162520101)) (node (node (lf 1286173) (lf 3227975) (lf 1286173) (lf 1286173)) (lf 103916265447603) (lf 15906480325) (lf 61030211084363)) (node (node (lf 15235063971) (lf 15435874309) (lf 15235063971) (lf 15235063971)) (lf 101717040857240) (lf 120960574849172) (lf 9298226494919463764140)))) (node (node (node (node (lf 1597587) (lf 110621361578709332567638062) (lf 1597587) (lf 1597587)) (node (lf 99517145063587) (lf 12214255623) (lf 99517145063587) (lf 99517145063587)) (lf 4094074909) (lf 5973286937)) (node (node (lf 927837191354318982) (lf 68726725247036) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118009301034123428) (lf 126455112319016) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 55531042021443) (lf 69825364451407)) (node (node (lf 10268893331) (lf 3162391) (lf 10268893331) (lf 10268893331)) (lf 8781505959783715651750) (lf 7969930299079227113608) (lf 1044961022799544484)) (node (node (lf 1302559) (lf 3162463) (lf 1302559) (lf 1302559)) (lf 2287648496959042666518) (lf 16040714443) (lf 1062978719843958954))) (node (node (node (lf 581639) (lf 140203773485231) (lf 581639) (lf 581639)) (node (lf 56627600613411) (lf 16912449543) (lf 56627600613411) (lf 56627600613411)) (lf 4228309039) (lf 423388948615217178)) (node (node (lf 3422740499) (lf 69826371108926) (lf 3422740499) (lf 3422740499)) (node (lf 15772016811) (lf 116560447045686) (lf 15772016811) (lf 15772016811)) (lf 125908377215173) (lf 51683221241936)) (node (node (lf 3246879176145877762056) (lf 3309863) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 1080961229026295952) (lf 129207314784459) (lf 131407277777063)) (node (node (lf 14966579355) (lf 3342703) (lf 14966579355) (lf 14966579355)) (lf 828762948696850582) (lf 132505178595529) (lf 68727060930605))) (node (node (node (lf 630801) (lf 62129789599792) (lf 630801) (lf 630801)) (node (lf 127005875314855) (lf 14630469649) (lf 127005875314855) (lf 127005875314855)) (lf 4228358193) (lf 6241869853)) (node (node (lf 46732801122323) (lf 3195139) (lf 46732801122323) (lf 46732801122323)) (node (lf 11611234469) (lf 119860995244116) (lf 11611234469) (lf 11611234469)) (lf 13893181639) (lf 15504023779)) (node (node (lf 1270064574955225115) (lf 3309885) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 1466531) (lf 6241755205) (lf 128108608430249)) (node (node (lf 2617548835) (lf 12080021509) (lf 2617548835) (lf 2617548835)) (lf 31339638497305) (lf 414379549934632980) (lf 139104127639725))) (node (node (node (lf 253969) (lf 9445818464107210014896) (lf 253969) (lf 253969)) (node (lf 252224121671548936) (lf 100065759117336) (lf 252224121671548936) (lf 252224121671548936)) (lf 5033746499) (lf 121510733455517)) (node (node (lf 117110136316053) (lf 3195149) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243499) (lf 138553766936676) (lf 4228243499) (lf 4228243499)) (lf 396356904081195016) (lf 59380406698020)) (node (node (lf 4093911069) (lf 3195211) (lf 4093911069) (lf 4093911069)) (lf 99517816152213) (lf 5436465227) (lf 495455339820105802)) (node (node (lf 12013887651) (lf 16107044869) (lf 12013887651) (lf 12013887651)) (lf 12819341483) (lf 14966907031) (lf 69826572574827))))) (node (node (node (node (node (lf 286739) (lf 62129856897071) (lf 286739) (lf 286739)) (node (lf 55528088969251) (lf 17046741118) (lf 55528088969251) (lf 55528088969251)) (lf 12819259563) (lf 14899789974)) (node (node (lf 647199) (lf 811091) (lf 647199) (lf 647199)) (node (lf 128104447402149) (lf 126454038577176) (lf 128104447402149) (lf 128104447402149)) (lf 15235326147) (lf 1135028616763703500)) (node (node (lf 1237015) (lf 3162383) (lf 1237015) (lf 1237015)) (node (lf 4058562945784431853606) (lf 139653412798566) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 128106595147973) (lf 128108474425541)) (node (node (lf 3394471143134332141588) (lf 3244369) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 6936804533563976614036) (lf 6375989323) (lf 131407546245323))) (node (node (node (lf 172037) (lf 132507192090831) (lf 172037) (lf 172037)) (node (lf 99517413531813) (lf 14228185172) (lf 99517413531813) (lf 99517413531813)) (lf 68723570810909) (lf 119311240331416)) (node (node (lf 663569) (lf 139104127525053) (lf 663569) (lf 663569)) (node (lf 1400875) (lf 100067638165556) (lf 1400875) (lf 1400875)) (lf 97926090784102505085681668) (lf 14967070879)) (node (node (lf 10671546515) (lf 3195163) (lf 10671546515) (lf 10671546515)) (lf 3288703017) (lf 1663051) (lf 56631493189671)) (node (node (lf 4228112411) (lf 3342691) (lf 4228112411) (lf 4228112411)) (lf 105015777091763) (lf 1712209) (lf 62129722712141))) (node (node (node (lf 1122313) (lf 8855513644349823500462) (lf 1122313) (lf 1122313)) (node (lf 56628003266595) (lf 10201735192) (lf 56628003266595) (lf 56628003266595)) (lf 69823216672815) (lf 121510733373595)) (node (node (lf 10403094675) (lf 140754603065566) (lf 10403094675) (lf 10403094675)) (node (lf 3020251173) (lf 131953610063926) (lf 3020251173) (lf 3020251173)) (lf 8412670172895966150788) (lf 1859683)) (node (node (lf 119309428007063) (lf 3326251) (lf 119309428007063) (lf 119309428007063)) (lf 3557187603) (lf 981897982156300482) (lf 131407143297191)) (node (node (lf 1318945) (lf 1105925) (lf 1318945) (lf 1318945)) (lf 31339772813353) (lf 6107603027) (lf 110016824881924623630434348))) (node (node (node (lf 9887797121271134814212) (lf 132507192074417) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 6715398561535624495238) (lf 15436226662) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 4094042145) (lf 68725718605853)) (node (node (lf 83417800140907063963435012) (lf 3293443) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906250925) (lf 138552693194836) (lf 15906250925) (lf 15906250925)) (lf 15503777987) (lf 15504007363)) (node (node (lf 120407060603027) (lf 3178821) (lf 120407060603027) (lf 120407060603027)) (lf 29140480991253) (lf 13758980293) (lf 1080992019110461640)) (node (node (lf 3422871587) (lf 13422862408) (lf 3422871587) (lf 3422871587)) (lf 466969) (lf 121510599237781) (lf 139104396091565)))) (node (node (node (node (lf 1204357) (lf 61030076833871) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 1187975) (lf 55528357437477) (lf 55528357437477)) (lf 104466222563498) (lf 5973385241)) (node (node (lf 1695889) (lf 1859763) (lf 1695889) (lf 1695889)) (node (lf 97318121808009) (lf 139648178307096) (lf 97318121808009) (lf 97318121808009)) (lf 1017924579749298371) (lf 1135028616360984732)) (node (node (lf 84022336846697872777953286) (lf 3293455) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16040468655) (lf 138554572243056) (lf 16040468655) (lf 16040468655)) (lf 114912455614601) (lf 125909316706469)) (node (node (lf 10805813397) (lf 3227987) (lf 10805813397) (lf 10805813397)) (lf 846776247694688404) (lf 7449862223) (lf 131407411962059))) (node (node (node (lf 1220741) (lf 132507192058031) (lf 1220741) (lf 1220741)) (node (lf 6641602578041397330052) (lf 15301927012) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 16980091061) (lf 51133398278219)) (node (node (lf 1712273) (lf 1153060608667254972) (lf 1712273) (lf 1712273)) (node (lf 11745468587) (lf 125356405981236) (lf 11745468587) (lf 11745468587)) (lf 117111478853827) (lf 17114587295)) (node (node (lf 1253401) (lf 3195173) (lf 1253401) (lf 1253401)) (lf 91882494582086001678942224) (lf 12175256455500821782594) (lf 495452590436827174)) (node (node (lf 6375858207) (lf 3309933) (lf 6375858207) (lf 6375858207)) (lf 101717107859607) (lf 7583965263) (lf 59930565189677))) (node (node (node (lf 79791760605864921497911300) (lf 62129856946257) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88859811084653856798556166) (lf 12080783412) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 12819292319) (lf 999920078253801626)) (node (node (lf 12013756563) (lf 140203706269886) (lf 12013756563) (lf 12013756563)) (node (lf 4094042157) (lf 119860189937736) (lf 4094042157) (lf 4094042157)) (lf 56630151028807) (lf 6778806307)) (node (node (lf 7969714099905612644488) (lf 3309873) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12282405043) (lf 1679437) (lf 1071984270166769830)) (node (node (lf 2214830105) (lf 1187845) (lf 2214830105) (lf 2214830105)) (lf 3825655833) (lf 6107586579) (lf 139104396091627))) (node (node (node (lf 1286277) (lf 141303419347153) (lf 1286277) (lf 1286277)) (node (lf 8486322024707295297670) (lf 16107315312) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 34088618950688) (lf 8389369933)) (node (node (lf 99516071190675) (lf 3178761) (lf 99516071190675) (lf 99516071190675)) (node (lf 8707709976289488486564) (lf 128657491050586) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 44535120453701) (lf 8634112179769926238370)) (node (node (lf 14698143899) (lf 3342661) (lf 14698143899) (lf 14698143899)) (lf 252230719546621972) (lf 14832771277) (lf 1080992018976014504)) (node (node (lf 11208532131) (lf 14630821978) (lf 11208532131) (lf 11208532131)) (lf 101717107875993) (lf 990910679573102740) (lf 9298240007368016167084)))) (node (node (node (node (lf 1335431) (lf 69826438291535) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 11275395112) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 104465551409306) (lf 729161)) (node (node (lf 1433759) (lf 8389492828) (lf 1433759) (lf 1433759)) (node (lf 128105521225897) (lf 116559507521576) (lf 128105521225897) (lf 128105521225897)) (lf 55530236715075) (lf 6376087583)) (node (node (lf 10256632915856606773254) (lf 3227925) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12819226791) (lf 128107132035269) (lf 130307497435301)) (node (node (lf 14832345237) (lf 3195229) (lf 14832345237) (lf 14832345237)) (lf 34638307680279) (lf 16040730831) (lf 1071986469458690250))) (node (node (node (lf 73735) (lf 131407411994831) (lf 73735) (lf 73735)) (node (lf 8412526040113757855876) (lf 15704580202) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139100905971869) (lf 423388948615282762)) (node (node (lf 3422724115) (lf 8523726942) (lf 3422724115) (lf 3422724115)) (node (lf 15772000427) (lf 138550545711156) (lf 15772000427) (lf 15772000427)) (lf 125908377182403) (lf 6376071201)) (node (node (lf 3246879176145877778452) (lf 3162407) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 132503030833321) (lf 129206509478091) (lf 128108608643271)) (node (node (lf 14966595743) (lf 3244399) (lf 14966595743) (lf 14966595743)) (lf 105015642742935) (lf 7583965257) (lf 62129722662989))) (node (node (node (lf 7379454313395251101828) (lf 62129789829200) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127004935774371) (lf 13422960712) (lf 127004935774371) (lf 127004935774371)) (lf 140200551833775) (lf 6241869909)) (node (node (lf 46730922074131) (lf 17249042672) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315365933) (lf 131954818023496) (lf 7315365933) (lf 7315365933)) (lf 113812943986883) (lf 7181459523)) (node (node (lf 7969822190145161560200) (lf 3195197) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1499315) (lf 5436448837) (lf 128108608659625)) (node (node (lf 88521290514576) (lf 10201636888) (lf 88521290514576) (lf 88521290514576)) (lf 3825639465) (lf 46734814781461) (lf 130307900350669))) (node (node (node (lf 1679517) (lf 141303419314353) (lf 1679517) (lf 1679517)) (node (lf 26940786663433) (lf 17046839422) (lf 26940786663433) (lf 26940786663433)) (lf 5033730115) (lf 105181121517887267174711324)) (node (node (lf 117110136283283) (lf 3293449) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228259887) (lf 126459138850916) (lf 4228259887) (lf 4228259887)) (lf 44535120437257) (lf 55531981545509)) (node (node (lf 1946378261) (lf 3260743) (lf 1946378261) (lf 1946378261)) (lf 101716973740197) (lf 15906611405) (lf 61030211084331)) (node (node (lf 11476983971) (lf 15436128358) (lf 11476983971) (lf 11476983971)) (lf 101717040758936) (lf 14967054535) (lf 9298240007367613317292)))) (node (node (node (node (lf 1597603) (lf 110621361578709332299202606) (lf 1597603) (lf 1597603)) (node (lf 125905424130211) (lf 12214919222) (lf 125905424130211) (lf 125905424130211)) (lf 8389107765) (lf 14564368585)) (node (node (lf 1187857) (lf 68726725247036) (lf 1187857) (lf 1187857)) (node (lf 8560081976655523119240) (lf 128654135607336) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 46734412161093) (lf 69825364451359)) (node (node (lf 100615985504407) (lf 3211543) (lf 100615985504407) (lf 100615985504407)) (lf 1450033) (lf 8560226109437932765320) (lf 1062975421309026468)) (node (node (lf 2214846487) (lf 3211615) (lf 2214846487) (lf 2214846487)) (lf 279253966913945638) (lf 14966972615) (lf 1071985919098699946))) (node (node (node (lf 1122439) (lf 140203773452495) (lf 1122439) (lf 1122439)) (node (lf 30239724216359) (lf 16912539772) (lf 30239724216359) (lf 30239724216359)) (lf 4228309023) (lf 414381199000682522)) (node (node (lf 5570224147) (lf 141304358887647) (lf 5570224147) (lf 5570224147)) (node (lf 15771984035) (lf 119858981978166) (lf 15771984035) (lf 15771984035)) (lf 125908377247941) (lf 51683221241888)) (node (node (lf 101715094462613) (lf 3162411) (lf 101715094462613) (lf 101715094462613)) (lf 1080961228892078224) (lf 120410416439491) (lf 128108608413863)) (node (node (lf 12819095703) (lf 3252619) (lf 12819095703) (lf 12819095703)) (lf 855785096552431766) (lf 132505178579145) (lf 68726792429645))) (node (node (node (lf 368645) (lf 62129655382064) (lf 368645) (lf 368645)) (node (lf 100617059360931) (lf 14630920282) (lf 100617059360931) (lf 100617059360931)) (lf 4228358177) (lf 51133398294605)) (node (node (lf 29139004497941) (lf 3219847) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992683) (lf 125358553464916) (lf 12684992683) (lf 12684992683)) (lf 127007486189767) (lf 15772459235)) (node (node (lf 1270064574955216914) (lf 3162431) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 1466515) (lf 7315497029) (lf 132506789388489)) (node (node (lf 2885984291) (lf 12080685108) (lf 2885984291) (lf 2885984291)) (lf 3825639465) (lf 396363501956268052) (lf 139104396091621))) (node (node (node (lf 385041) (lf 8892402629997261095088) (lf 385041) (lf 385041)) (node (lf 252227970163589128) (lf 109961363914776) (lf 252227970163589128) (lf 252227970163589128)) (lf 5570617411) (lf 139103053766861)) (node (node (lf 117110136348821) (lf 3244301) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468971) (lf 139653278580836) (lf 7449468971) (lf 7449468971)) (lf 396360752573235208) (lf 55531914428452)) (node (node (lf 6241394717) (lf 3244363) (lf 6241394717) (lf 6241394717)) (lf 103916265447589) (lf 5436465223) (lf 495455339820105770)) (node (node (lf 15235113123) (lf 16107217008) (lf 15235113123) (lf 15235113123)) (lf 12819341467) (lf 14899937478) (lf 62129856929871))))))
set_option maxRecDepth 524288 in
private def p2432391 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x27825e7c1070052009c012836f04fa0d0c11c8bcf13c12ec611c875080032ec43048c6113aa188c31089e513d231bc4f083ed00012ec65d88bf313d218345ed8c9f193627825f9cc9317612f6e63089d5005600941f683f113c227646448c6517e627f44fa823910ca1d4c3ac89f113ca2f6c27e86c709961d42649cc6113aa03f408389cf138e008c30286030be617c4283859f090615cc27584c30eae015c0a7819319052ec66498bb10001271611c839e822727e43d589f08003182463089d5020e00044e286230c4227944f48c6f13c2044c1a783bb124210ec471890b1945329630387451121328e4e6802b004e27142f18c4d18ce28044fe88d1140a22e445d858f035a1ad40448c9d85f211ba637c1070056009c01285e3189a319c50089fd11a2281464086910d6631bc3034c93976232744f08c93193f041c1a783bd07760c5c64f89e91943273c4e38bb513da181430186a70b3e027264fcc6113aa041c07e8c9502a60a141c64c9d9762324c64dc107193627a45da89ed0c061a943488c811409326e63089d5020e03f40a885f10c06071c32a8c998d221afa64bc2e900f5324e5d88c931916325663089d5020e273c4e3802301fa054c2f986050a12015a649cc8b18c2275408380fd02a6014460bc61713c92ec663089d507da0fc44f089d9182e31944fa86091761305e63089d507e227641f689e1182e31945d889f49923110445c4c8f8d8e323611c874a9763041c5f982391761322e30689e8991300a40128c7e982f31844ea83ed13c20fc44ec810700520094302861713ca305c13e4c878dca1d22642c2390779320e0db81d698a700ac014802718a52f361a08bcd0775320622088ba98ff0cb41404c6398c627d235bc6b708dd31f611c873298f708ac3b0871a92af270c4ab4c7988320dca635c9cf004622b44548437086a31aa63bc6df112131d60b880d098e722e45ef8803101a27c44fe89f918e308ac3b086df0f9a1c6a637c4cb09f531861f3861b18c130862c08c2098db1c7c2f5838e98d71f9403d499d93822672634c35116d5319e015802517b931360158027189931961218bf298c72f7c4f84c61804e009462fc1d50279244604488ed1221317645e846f18b7214c3614c598b6e1b0a62bc88f0f3131560b8865298a70dbc628c88b0bbd313e24184ea989b19ac2f14c4b8b6e312634886c2988f05c420b4c458fc201ea621c817116d310634c88bc987f1c7c3d08898987b12f438c4c1f8fca307a61dc80318731b243954c378d921cc261ac25d0e9530ce1ab8451082130c63568c2f907e231a616c4e10e9130ae40c88b898530c5c04e4c2789961caa612c61b0279308e34c86c31843160c45b4c1f8fce01ea60ec4b90bd924964e0892498371a4445d4c1986a2104260bc4e1048627d260ac1c308b5304e45d858f1171249e4e18926982315143284c0f887622ea606c42f0821302e368872c981312fc03d4c078d46150c3294c058fd601ea601c691116d300641588c897ff139c3034bb58056009c5da4bfd8052009c5fdc34306dd2fe61a7889097ef1a5445d4bf58d22180a5f4cbe913b92fce014802504f92fc6353860697df22ec5024bed8a8a194a5f5c6a511952fa6014802706dd2f9e1a783eb07792f962bb868c97c7132c3034be1900622e25efc6c917b52ec601580251762279427e84cb0e9a1b1c36e8bdb13e12f762db850097b700ac01486fe97b31a943034bd78cb6226a5eac4cf0e552f4e1ad835900412f464e68003138a0224128890b127726fc49d4bcf86ae0f045e6c9cf138e113c226809c97970d044464bc989c22eca5e3c4cb17652f1625e852497871f544554bb1805600a401384e1176627a42ef88870dfe2ec25e0c4e10e992efe014802505012ef64df897497771b444464bb9901a22e25dbc6550c6d2ed62e385de9767187c3024bb193e21b743aa874c975f20ac4414bab805600945d54bad8b8e27a25d5c4fd0afe14025d4c57300f52e9e25186fe974b1b2437e4ba38b8e22325c7c569171d0bce17982a897431c7438d85750fc601ea5cfc71d0e3615d42604b958b422e525cec8410b4202725cdc2bf0f3d2e6636587a30efd2e5e36587ab0ef92e5618d809c97271ba40104b918d961e125c5c6e117152e3e2b588a8971b100c3264b8b8dc600825c4c2af08252e1e3718890970b20c45c1c8d1118d2e063d186fa96ff1fec42b4b7d81a617725bdc20306d52de61b58b7784061c7a5bac4550d5e233a5b9c0d306dd2dc60b8864c96df090c1cf4b6d8c1217fa5b5c6e511212da606e85dc968f00341098b4696cf19fc03d4b6588662d025b1c35d06be00825b0c7990f3e0bb42b5807a96bf188c3024b5d862e08025adc90916b3019c5abc8df11f92d563fd872c96a7236c06e8b5191b200325a7c6eb0a8a1e725a6c6eb0dda00825a5c0e5169300345a3c06711b22d164e088fa9687241c4e0898296831f743ed807a967f150c59ec6a90c952cee4478b2496731ed459bc41f11312cd627085fe89af135c599c53f091d2cc6124824b165f003404488dd13862422596c90901112cae24384850f2d2ca62658730964f048c3024b2584ba1d32591c74507812c86112835506fa008425b85f2963f03f42f94b1d81fa0e3258dcb15162e0f441158b1987ca2a4a58bc3c307122c561e883db154d) (ReplayFast.packedGroup 6 0x273c05680a9013e1bec396872b10ae216411c81dd08ea155c277857f059a0a6c58e83c3149e08541f883eb125a24bc4998a4714a6236c46f88e919ca2364478896d001a013c25380d702712c7650589cf015a02a404f872d0e56215c11c84750aae13bc2bf829b07862c7446f88dd11fa25a40068067094e0d1c06d85cb06da06142ee4b1d941625cc269472f840629ac3658b1d0e5e293c105821319da29dc4068a0b139e02b4054809f0e5a1cac11c829f0eca295c26684cf116e22e418081af0112242446f88dd128225f40068347111a0aa42e78cf98f0a1dfc2aa852e99db23445398cd98f562cda397ca6b19b21b2c37880af015a02a4036806b07d6294c6788a7711a229cc3fa87ab19da1bec52b84910eca147c14f872f10fd33c64068c9099db0fac52983c3109a09c43658a0b139e027c3d5889711321bec657855d0846108452d806719da23ec47e8811101e236c46f8907129602241978ce3839a10fc2374cd98d9602b4054829b054a08e4432872d101a29dc4688a730f56225c32d88990caa297c20c841f0d4a193452788cf08120e2258ec723040629ac36580af015a02a4047808d163a1e843d587af0f5a22044428a730ff2212c3b288ab1152336466f829a99b3106452b82710d960f0c145872d0e5607742668cd90cf6188452f8a4719c622346788cf7885e293a678c3410686294c22883c10bf2232a671ca0b139e027c44585cf001a236446d88fb125a019c10a80df06d9336652b84cb0c12296c66c8607028e189a58ec20314d61b2c05680a90df612446718a570946296c67883c3053608e43968a6b0ff2203453b8b1d07a2294a58ec3c311920ec41ed83e7149e2c745234cf194d61b2c101849119c6295c2518a5b0c1202b40548cf1053608e439687310ff220342778a770c42291c67ac8c70d2207543614cf194d61b2c101849119c6295c2518a5b0de202bc056806d00d633b43fc888119e21fd2679ca0b139e027c1cf83a503c20d2c0858b2e99e3203453b87f9040633bc6788a4f085e0d4445685e7071d33c61b0862107e933be22888c899db182439584cb09de13c43108a4703aa1b0c09d8ceb8d2233a6083860699cf075409d4ce59416273c04f810902162cc2671c0af015a02a43b28883053e147c397c7f90472132c3974ce1853e1fe466fc2390e592ebe05780ad11a22eba66ec7a3195d336e270851e99b3128c3528a5f0b8e335e32b85da99ab1d743a44cd38d221932668c8fb00cd333e3958a66998f1a4434a8cc6999b0a7c5254ccb8832226a664c66b112d331e3258a5e85ff0bfc1544cc5868e2d42661c43b081d3306248851e96a3236c5a84cbf94c632f63d588969977038c2ee4cb9910a29ba65bc7a1112d32d620f889a9967038c1b64cb18f4a225a657c4a30df532b645c88bb0b1e1a6c655c0891036243c4d189ba92f727044bd4ca9890a159c2634ca7915a22ac3428c1e994703340964ca18ae215b438c4c9f905e09843a54c9b971e151a649c4e91925322e2b984c098d7139c63287490c0e20bc416812b0139319600f84e70e921d34417826698a715cc2634c17905e220a5e8c6dd0e390f761ee8bcf809204f2285c6030a16181a5b3c68116cd2f36271848e9757137c3a44001979e00044ec8bcd13ca0f9463089d5020e00ac014802504fa0a045d584fd05ea132c5f789e9176a27b430386910d4a281445d88b7190206ac3948bd097df18843024bcf982e2f365e689dd000227641f28bcf000227646298bef13d12f3e6458bcd13ba00044ec83e5020e2ecc26e8bce979b31ac00089d907ca31844ea81070c462f346324c958eb21d2a5e6c00113b2041c0148025179a27841a783bd047209f2635cc6113aa188c1f689e1000227641f28107179a31964fa8bfd89c218125e6c00118ca2762000cbcd000232525e6cbfd0c1231844ea862113d2000462989dc800331844ea8bfd0c4227a43048bcd13ca00040158027189a178c6338a010caa31ac4fe4c838d2232025fecbcd13ca185c0838c9e97e72ff44f04bdb87962ff25e6c9cf020e31844ea862300a22f340aa8153031e320c3014bcd98c227545e689dd0052009c1e18bda979b31844ea81070c46181463089d5020e01441f8862302a603f44f4860d01de13844fa8ca117be025c4f88763139e271c01184dd09b20274010821d04a60a82000c00117e600045e68c9587b62772639c25507792f365e68001078631844ea81071936188c64a83d113c20d3c5f383bb04ba10ec4fa8607118631cc5024c9b979a041c64d8c9f8c0a32564f284cb1929326e00083c318c22754083805102a603bc3028001020e271c01184d90042326c1e889e0993709545f34c958056009427e4c6f8ff222e25e6cbcd19152fce1f289d8979b182400083c3179a27641ef8c9513b92f3608386090c0600041e18c6e800300044ee8bf3179a314c4f44c93905a1d225e6cc93000227745fe89e118c2275408386210c0a180c2cf81070052009c5e6836e992700044ee8bfd13c231844ea83ef13b22fbe63089d5020e18843018691020e00a4013802506de09f41a08343047227841e0843b08a22fba644c7f9116d2fce00089dd020e182430286030b3e2f3c4ec8bf318df31844ea89cf0c2e2794028815502a6063c6414bf38002277463089d50052009c5edc3ef17f6)) (q (ReplayFast.packedGroup 6 0x178c16a817b00cd362605780ad1106228443f4d8594ee35ec52986911a8229ac6c28d878dca35f26c2ca770d22360e6bb8a669b031bac6be4d7f8dbe35f61ab88909af7320c53b4d798f421bea6bbc803116d35d63078d549ae7038c1b74d7184861cb26b7c60b0b6e1af26b6c21106d532ee30a8cba9ad7200c3fe8a6714d635a637287969acf048c0aa4d6580d2274c09181290205358e03680690d1d358603589d303e608ba6afc3431119357600d801d0ddd356e1218a4a9ab3122c243851e9aaf1ebc0334b93941e274c3738b929aab075435f4d53865a09fa6a8ca571a9f1b2c66e4d4d891a151a6a5c0af015a20943e788809a930cb442c4d478946176a6a2c7f910fd350e3fc872a9a831ff445b4d3f8d961e8c37e4d2594d609e46928a470c42296c36586231a7b2e9c52b4d3b883222c269cc1cb0d8534de13187509a6b098c3a64d338b8e34c632b85dc9a5f075462c4d259a463494097860914d6023c036806913a61e843d58a7303aa22c432a85e70d121afc0818691003a031c696c5490ca534ae46888aa9a4b29ac69187ab14e610bc6924d2983aa11aa693c8d11151349620c80d304f23492691c2791a45349652783e106e5348e5358d218d961bf268fc6ef11213476406872a9a37106406983c307020dcc5274bdd89462f7268cc5b710ad34562db885e9a0f203439648e38caa17d246ec4a10df50bfe348864a84f30bfc5258211149e081c1078a6b0d96182413c83c311c6188c31083ed1a0e295c52d8a530f421eac3d686f914e6237464cc65511bf10bc45848dd9416273c04f85e30bb602e42e485c7001a236446e88db11be23ec4cf806703a6060436286bf08d616ac220843f0d41238e13c82ff149608441018a6b11c6296c64c8a7319e71eac6644c9984060bfc5258211041e081c13c88e314b6291c5278a6b0c12023c036806913a6345406983810206007405880c70a92340c50589cf013e33cc24e800d11b2236c47d80670cda07442ee85c714be32643294cf38d961bec67987a11a2f19544584d1585fe292c101821104f2293c217838f069e0fda471ca47149618242e9861f14ae238c1fb4d138caa344624885f49a1f1e844584cff8f562262471c0490786293c50589cf013e0e4c1a781d5027a04ec06980b3071e1064235847103560c8408b891d1242236c4718913121603ac04481830b561b12397c2430e6109e617f8a4b0422293c103820f040629ac36586091416273c04f827914e61eac37d84911a0e291c1f48cff0c3e295c02484a1092e1cbc44b889900ce195420c88fb0bea0e2446d80d3069e236409c8a530212003267fcd0714b633fc20c8d0d8cd62272683c6230c42295c6578a5a84f30bfc5258211149e081c10782030c1229ac50589cf013e09e452386230c42295c52d84a31a06341c06985e31a17177c3368d098b92172c5a44d07885e0e4213cc2ff1496084452782030de229ac13c842f14d60234507806d00d60e241c8888f06a60d3c2f388ad14a6099c45887f110c621b4468874b14ee33c45334279825e08445278207041e080c3048a5b19fe10646818279141e274c069873f071a11cc682c35306aa0082681c6cb0f5a129437d427987d207542388279027933fe03489d307120e441aa810299e71b2c37d85e30bb61eb42e4873e997302bc05687a10f4632e239fca0b139e027c06b80e116911cbe338889685ff1cbc533820314d602b4054808d00d60bfc39f829f0472095c12e82c1054a29ac378873f194a29bc58e8a770786294c05780ad011a022c036806b08b611041cf88b906821fe443f88830fea228c2074ca58d962e0239fc6cb0eb61bec3d18a6e85ff1cbc533820314d61b2c05680a909221be46528a6f05fe294c12e829f05361d741e183eb07de295c5278caf092e082c39f8a5a99b710ec1e0473f948e182450589cf013e01a44e985b703aa217c42b86c50d860c943ff86550bea034c0808137016206b459742ff8df2124453382710d96182450589cf05fe1cfc1e18cdb14ae32bc24b85b714b6217c42b862119e6200452381dd049e0424006893919f7270c46e4cdb815e02a43ae8cda99e70b3430486f90d96282c4e7809f195e128424b85b714b6215c31087ff0ffa20045238a7719e6042c21d8089120e236c47d806703a233ea39fc1070df2080c50589cf015a02a404f829b054a1cfc3ae860714ae1a4425085b70d861af442f8857033e05fc16682f90ffe2d6a17fc6f914ce09c410186cb1416273c05680a919fe340c152875d14ae32bc2db8a5b10be18841668a4707aa0e8c1a182fe9a0709c450589cf07860e8c1a18a4f05fe0fc416982cd148e34060ea847099ff1be453382710406182450589cf015a02a404f823903ba0a7c14d875d0786295c65784a10b6e296c42f88570c420b3417c8a47049e24dc46d88fb125a019c10a8cfd81be074409b4cfb8ff2214c62488ce99db074c5adcb5b01112d160338b45126d3296101872f14ce02b4054875b053e0a9412e83c314a61bc458e8a7704721104640839f074a1a441a081071949251e15484770aa21a6434a88ed928e14bc4768980963b02bc056806d00d620ac5d787f510fd0bfe0f0834b042a24b446d88d9127e003423b877d05fe1e0a474c2d3059a11c2397ca6b0d961cbc53787a30ff609c410186091416) (ReplayFast.packedGroup 6 0x291c30486951be319546aa4cb98c4232e453b8695148e19545944def901a22da6f3c7df110132e630483a70caa187c3108a57148e236c6f688cb118e37bc44886c71bce299c39a88350dba29ac5318cb904f21bf26f7c08b141e0ecc6514ded91a229bc6f5c5b71bd307543624de7948e041c46387f903aa1cac36284f3027537962db86c49bc7294c1e8843b074e180c08383a1068222241a18891149e378c2f9838f0922080c38786ff14c5378e0458a0f01fa03dc0964c6d80da01a4636868c9bbf1b7c6e0c351112131b6539865518da37044484c6d94e6223c034806d0d1e195450789d31bbe29ac44b889b0f5610645318c6d0dc61b8420a81710041377e4478a73074e195450789d3169a05c43298795199610526e5c01d02e234b25c5cb8b14c51e466e583a700da01a43c888d114e61a3c6ef8de1904a233a6efc65518da103c6e0c3511b8131b65358655011a01ac16081ff03fa07c444b8cb50f421eac5278c6d14c537763d08ddb8caa225a6e6c38b071e32de11583f68f23372c1d3808d011601ac03488cf196e103c2088dcd02e6006c3c888909b9b05c46e68890996f0d44527835714a60f2c1af835d141e274c5b1888f06820e9c46787f914de372c32a808d011601b40358069196e22846ed868902e6104c1608793106a09bc6ee84b70e3e1c64101822f06de1d8c0698a570be6185c2db86211b361b126eeca67015a02a403589d314c608d4364872d0e56090c2658a4b091e0a7c25787669bb70d44527835714a60f2c1ae8a0f13a62d8c447834114de0e9c047808d00d619ec52d8dd714d6211c16084130c8e376c5318ca50922128c24784db14ad376e30687f9074e19546ea84b10906295c2db86c510ba181c2308dd9820e0e826ebc545169e10343294cb7941e274c5b183a70caa01b40348a730d1e1a346eb85450ca6103465b8b4e9baf29cc1ae8a0f13a62d8c4478a6f0caa023c046806d00d6211c3f982c1082636c43238a63096e375638c873b091d374e6588a6a9ba31ed437d4dcf8f2615226e6c08f011a283c4e98b93169a211a6e5c8a514e6372620c8dc78caa226a3c8c791058137161088a4a9b871e8438d4dc1996a293a6dfc765149536f612183a29b7729ac41288809b0b20ac4128a670da229aa6bdc7590ebe299c3648a62874f361452983a71af536e60458a0f027e03140964db7815602a41e183cb07aa293c5238dad8c4203f40ab4d859b5a29bc1d38d8514e629dc3488655015e02b445b88970ff21e846dac8d3110136ce5318db18f6a225a6d6c3a714ee1a441ab8dad116d36be1a78a4e9b5b35044018da794d636965b58a669b0b3614047808b0cf61ac21d5cd9d14ad0e9e1d38a6f0d2219546ce8a570756368c6c2861f015e02ac054815502ae17f42f5851c9b3f0d6444843ab9b0a195434883a714de367452b861f015e02a46d28d9f1b4e36b45d9851d02520eac25e889117261da26d6ca6f0996138453387691afe36ae5358da98ff61b443954da787de368a6d2c3a714de19546c28691015e02ac054861f0a4a148c24884bd0bd6132c2fe84e114c6053c53386c9148e186c39586fb109e1af26cfc3a714de19546c286911b3a295c30f86550d22367c6d1cb29148d367e32a8691074e29bc6c28d9d14ae02bc0548a0f13a6367c5d9851d023a124425e84af0042298c6528a6b0dda36865b188909b3f1a9405580a9011e283c03689d3099617f426c84e1029e151c07880211b3e1d8c6ca4d9f94ce29bc53186c90e561fe43fd8a6b17371bb45cd4d9d8b6e185c35e4d9986860daa6a1c4cb1a85355e0698d989a4710ec42c87f91191236e05580a907860f441f38a53148e048c3108154874f01a403686a50d1a36143488655015e02b44688d4b074e221444087f91056236c53348fb82462fba46dca6b0da22ca4523862111b6185c52b876514961cb4395824309962c9c52948db9652291c3688a0b139e027c396872b0d7a1afc265857f03a60734302812314a6090c1258a4b01121d943b0890714ae298c46d84ef0b6223ec6ab86fa874f3614034806d0d4a1a344688d4b0f421f7c5318d230d22195405780ab01520e9c5948a4702aa055c08385fd0246034c2f580fd0a3a294c5278a5707a20d0c30b83a106da117c35f4b298c3635521d3c3c300d201b4352868d0fbe298c4688d4b14d61b2c3d08a5f1b0a1a4432a80af01520e9c6c48baf0ff2299c39586fb0996124429186050be6295c083813f01a6185c2788139148d0e9e3d08a0b139e027c43088c90dfa1bec24885f3074e294c6ca876514ae185c24b8d550d7a1afc52385ab039a03f409f8a4f0c0a36743ad8b291662299a6cec3470b9e22326cac3f301fa0fda1d3c43b07860eb41d386051122132c39b8a671b2a1cc43b28a4b042209cc527846f07da366e0ea8a469b3312442f94d9784222e92594cb2914cd36560478a0f075a0e9c3028891091613aa6c6c4910a39361603680691b0a1a943444d859ac6296c348806d00d229dc34486430c8a36145378d8b0f9e02bc0568d8d1b21364e10886fe9b2332244404d8f8f22105a6c6cd8d0f9e22944328797111e303c2084d8d991236226c5ca6b14ee195450589cf013e22dc45d87f9060a204c4068a670c1a1afc0d08089120e236c47d8d890ea61d645318a570d96340c2518ba7195e))) (q (q (ReplayFast.packedGroup 6 0x296c46588c714ce10ec3fc8d850e561cb426585ff0c0e2e2c2288107047202b4054808b141e294c09683d104860e8431181471496222c52b82a31c061d845314c75899633a25c5c01d019634b23c8c7911b06187c52b85b70c42291c30486551bd11e465908d83074e023c0368dab0f22372c4e98a0f17151e463c88d831ac638f46d5808d0116116c3768a0f011a1b941378a670dd6274c5a6888f0d8e294c59083a7015a02a40478dd70c0e132c27587310c4614441218a4b05460a7c1fa838318e9375e4e98a0f169a223c59083a70196194c3c78795118e229420a47919c7a294c6d58dd71c8a1e4453b4e459c7e22e2721c795082d38fe40187fd14ce1b945354e2383fe2d341604dab9b5622441d38607020e38f4529834106a2293c1e583a11baf10ec3c8844114ed1e461d387909b57274c5078dab09ce36826d5c4cb1c7a2c846b18a5b1b0618241d3865514ce224471184d914ae16dc27c84a314c636ac3ea8dd69c47299c2658a0f011e13ac3118511148e38fc4438cbb1c4538fe52980ad01521cc411c824314960a8c14f837707e938f632a83a71b0638f46be89d3141e38fc3038129169a2e2e7008b8a9c7f223c3638a670c12283c04784cb0bf6122c398872b09d608e431183bd0782291c1e1843b03aa1b14429846e9c7b2c841d3808f00da38f4091860709ce2f4c71f88910ca61b942a44e41894613e25e9c9d3141e2f4a71fc357112205c45c94e3d9b060e9c31384e10c0e04a45c98d7c9c771b745fc4e39803a139c09686069c6f29ac71acb4d1af9367e4e98a0f09ce2e4c6cf80209c671fe442b4e239b4e293a6d7c4a30bc5369e4e98a0f1a0a22426c1cc6d074e180c6c18a770caa0e9c590867b14b618344e98a0f1b4e048c09485ff148e132c7118daf14ce13842738a57004216dc1ac84f9170e128c5314daf90061cac44385dd1122038c6d74e238d8e2e4c7118a669c43200c6484e1d887622e26d3ca531b0629dc1e88a53020e37c41d0834111722f843fe8da69be311045294de38116283c0968ca31b8b032c2084d838caa0e9c590867b14b618342ff8603020e360c091811d14a60f446e283a108761e463c888ca9b8b274c507834111160d0c2ee8a4f01a610bc6dcc891071e122c0fa80209b0718340458a0f011e01b45238d8314a604b465183d5003a032c32985490996075436285b714ae138453388910d8e1e3c39588cf10a636de21d846e9b07041c265860d13a6283c09481d507ce1b1409b85b701c6295c52784e1069e299c44886c7169a1cac65cc7fb14d52c86034806d0d120e9c65c8b2114c602b405489d3141e01b446d85ff0c06360c5338b3509ce130c2f980d3018a2e4c0108891068207e41ac835303e636e4527829b1b8a0dba6c1c3a71972195452f8b2114c638846db8a6f1b0629dc2ff84cb0c06274c50786c90e561fe43fd88cf118e29ac4528de3076604a45a688909b071a546c186951b3a2cd452b4db79642298c7108cb914be0e9c4e9806d1c3a38bc53b86950bfe180c27384e10986295c2f9861701a622dc3fc8d890eb637c45258a47024603f45298a4f1b6e0d0c718c21106dd38be468882b118d38767178e211972297c1d388a51c3938be5338e2114be0e9c7178a77118e1fe45908a630d9232e41d38e0c9c5f1a5445b8e2d815e02b43fc880d11021f3c5354e2b8d2a3202714ca67101a29aa6b5c7f91ad5389e05780ad0f421eac43f882314d5389612b874a9c47200c3954e2180d201b43464b2180d201b4590868c9c3f012413e4de799960e22590ccb914be0e9c6f388a5164229bc70ec8d114ee1a5470e88ba96432c8452b8de7114232e41d380af015201a44e98a0f00da1a2425e851d097a136430185f3018a00846f6c6e3170e07cc38f4b219bce22945908cb9074e01a403686551c3e1a2430b88cf0c0637b452381231bc5387e42688d51bcd387621d808b00d211045298357082205cc06586029bcf2c8465c8a5f074e01a403686550d12379c5378e1d1c3e2f1605780a91789379e05780ad1bcd387670e8a670eaa387e52b88c714ee1a546ce4e1d918e29dc4018e109c1f16dc27c4b219c1e386453787f9197202bc054808d00d2023c0368b210f421f5442386891c3a346452b87550a49387625e8d1914ad386e1e18157148d3866046808f0dbe1b744234e138c22176a590ccb9074e2c845338e130e321cec2ff4e13997201b403483a70d122c8453389d3141e12dc44885ff0c061cec066871b03e60082590c06900da1a240478e0f011a1c8c4238cb9074e283c5908e13189e17fa709c7190e3e1db4101822b149e236c44885f306822dca590c06b13a6283c25e87190e3e1d8c709822f1642224270bc3551121384e047806d003e07c42a3879c9c1f1fe452f8e0f104a384a70ac75f1879383e3fc8a5f1c1e20ac709ca771c231a5445b4e0f94d61fe465c83a714ce1b44706c72b1c17132c2ff4e098dba08ac3ab871c9c0f12442ed4e058fbe22ac65d8cf69c0718246a34e0194d61e8c13c8d209bff1d5c38c4dfd8e6222241cf4dfb921602226fcc7530e3137de0698107029937d61968a4a999f1b644464cb994be01a403686890d1a188465c8cce9be71f7c6954ccf948e19546678a6f0c12187c6f58a56999f37cc53b83a711a2181c46384cb0ff220ac6c28cce9be7) (ReplayFast.packedGroup 6 0x2e760228b9c822300e4088432f814a0cba074c02701d103ae01380ea843300a410c42158052085210bc029042d045e01c8116822b00e408a424f8076093a126c03b0499094601d825089a700f426944d5807a1352254c02b0951129e01584a6809b0094026404b804a012a2dcc0a70b71013e012804e81cf009c0734e9185ba3a42702c0ad1df5352e0578e04989f01146274ca391a2352a645c0331915314e0198c528b8b010465144eb808a13aa262c0330989015e01f80568b8702bc2e245c1815e170219fc0af0b8504060178100820700bc0814105805e041219cc0ad06710cf6056833c85e702b419f41d981560762029c03f00a5015601f8054858b0b141794b95808a2e52096c041025909b6021826c84cf010c13344c18066130219dc0ad067508de018823683af02ac0eb426b808609aa137c04304dd09a60218268898f00cc26344c38066130a264c033099108d60188234846300c41184233806208ca117c031045d3a4e0178e929af7159c6bd4ca9806632a246cc6c90da61b54006821711b227044964efd91120d2410a86fc9df70b6c19d4ef986ae394a77bc1d507b211aa77ac1990d1e3bce03c84389de31ff445c4eef8a86192a776c6a30c953bae27487509dd31f3c4554ee790fa165c4424ee58a861b9441b87969d633ac45724ee389c2181a770c44711713b7e0b4864c9dbb01440ab4edb84723b66265874c9d7f168c2d0860692131e3432848fd9d86204c0448909138623f475f87b30f62019a76bc4bb0e413b563eb87970ace1c62769c1bd08213b4606a81369d9f1f443e9807a9d9b2d044554ecb856e103a764c18311353b1e27485a4920f241c0444ec585c20b02255c4ff0a0211d42554ec38ce23b06213889a9d7f226444b8427084a19bc0334ebd860a0c0c1cf4ebb88921a6c45d4eb981be109c1b64eb7884e226c0c1836c9207019c4d189029d6b221c37d4eb388022242758cae31d5f1e9444c4ead8cb62b72755c2391d53041c1d14ea78d922b7a752c8f119f733ec006496d934625b2751c6910c0d3a8632d8cb096af019c5ab894a98af315c207496b937e25aa74fc2f705ea0e7a74ec2bd081d3a6e3fc88589d3310642074e978832034c1b64969938625a274ac7a315c53a4e063818902093a460f882349d1f01440a64e8d8f6a398a745c1f903ee103a744c88f0dbe1b8c743c2c1081d3a1626587489d070b742074e81906a233a73fc7f9119d39f618884169cf71fe46014e7984921b543964e778d2a37ba5a1c5b91686022273ac2bf081d39ce30d813a9ce312c438c4dc586be3712737c6910bfd39b626c85fe9cd7200c6014e698d4a233a733c65b1b6139962d3851c9cc7106444c4e6198ee2b8a72fc65b112d39762a0848e9cb712ec38c4e59882e103c0c58b60988b1e8442f47ef8fc631123f6c7ed00f21fba4b8c9c112e1395e37e87030d9a129a72ac6c910061cb2729c25d0771394613183c09c9f01dc03a87f09c9b193432582ed03162e3c03d4e4b8ce2226c0be86be9a6b1ba469a4e4983aa04da723c44f1729391618a82c09c7b1a14341807a9c6f195c71ac695165138b62db87fb0f4a215a711c38d071206540814b9f973e00cc38e4e058ae21702701c6c9195d37c61a088909bc7087c38d4c29808630a26ebc45118d936fe4198453119136e601780330be536ae3058da18b8e351a6cfc4590d5e232a6c5c8cb1b1306fc3034d838d921b2c58049079382241a6bdc4850a9135960178195183d358e01780330be934b646b88c6936727044d9410f8112043c48689b91245341622883c099830cb442f4cad88322272636c35707812e2e4e98a0f1a092d363ca8652966b1b246c943a7874e31b24bac61f16691e46046806b13a6283c71147418d8e2fe21dac6d1101a35c21d3cb21171629dc3c883a7076a294c3a08607020e37c44ba83d10e46282c04f808f00da22e41d287f9060608e465687510ee2372c5c949758f2229bc5c58a771642294c1d387410c0e37c4046808b13a6283c5338cc1114a228422d8cf1117229ac3fc8975169a04746f14cc194ce29dc71688b896c70d0c1e583a08e832e2c3c88a6f0e8229dc5b187f919212d8e53384cb164236245b188a10fbe38b461c8a6296c7299c26589d3141e023c6788a6b12ea1b1c375873109d6090c6df497591221e5c2a28b628e83274c50784e70e8236821dac79114de0e9c1da86070c0625d42738bd311221d0639b87411b1125d6507808f12ea188c275848b1af925d63c88a6f14ce132c590867b0c4e13642888bd31b1222443fc890b8d8e1caa1dacb210cf6296c3068b8b0f2229bc4e98a0f020e04a46b28123148e0ed42658d9f121622941f381d5026e038c527834f1b71242e5338b210cf6296c53b86551c5a1cac44386c91c0a298a1dac12302522c8433d879114de0e9c2ff862712162e4c3ac874d076a2242485c12914ce33040918b210cf60e9c2ff862714b618343c88a6f0caa25d44854cc1971629dc4e98a0f101a38da4bac0af0152221c6bd8cc10bb5242e5908b8b14ee19ec52d812314ce0e9c2ff862709da1e445378a0b013e0234047872b0e5a34b46c5884b0d361a646c488b90ebe0c04531808904f2242c37f89bf08ea25d42694d2d8252274c5078e3497171e445378b21074e023c036865518da19ec4688d4b1c5e)) (q (ReplayFast.packedGroup 6 0x402e07280dd19a223fc5a888f3047a013413e500986b20d6c4e1500782462ff63118bfca00b098c2748fdea007128c2ef5001814202941404fff8946176c4438ba69ffb0be4181827a9feb18347fa4ffb88f622327fcc5dd0bc63ee42528cd09fef241c5968cd11f8212942f14ff5920e37ec5968cd11f823fcc4708b698b962da27f9c5c90932176a7b1c3a11d7a3d8c0884ff189221c7a7f7c41911593fb661086bc9fd7128c3814fe995f61ff457c4fe78472341a7f2c6ed056a1e627f1c1cd08d53f86072836c9fbf006400a80429fbb1dfc2aa87849fb71b7c3ec871e9fb316c47ebc0490a013f5636e87530e353f4e27387509fa31edc7e7c5b510ad3f3636587ad0efd3ece10886c91b2e20647d94f758d9620547ba4fcb922a03a27e4cd4114dd3f1e10887029c9b22b472688a89f8b166c6bd4fc3902a22e27e0c66d0cd22d627dfc36f0baf221c2eb86fe9f7b08141068d089f77195c2e38cba9f7317242e58b509f6f19a47ca4fb58b9e23827d9c6ff165a157c5ac4fb18f8e019c4d84faf88ea13527d6ca6514622d6a7d5c2111aad3ea60248ce69aaf1bfc6ab836e9f4f18847d2c1230c053e8e36b8fa18b9a22327cfc241047a2cba7cec1cb120e259a7cdc4911f3318842f64f978cb23e562d886bc9f27080c3904f9192ea2f2461685a303821ac27c7c71d0e320bac1174f8d994217027c5c32d08d13e2609183ba9f0f08341b54f85865a288a64dc7d5193638f44544f83961216dc56a4c9b8fd61b7c45582e905be1c7c3cc879d096e167464d4f8186422d6a7bfc91712513df61968d149ef712dc2474f798b2617027bbc32310b93dd637e8b2d0f5a2d627b9c88f07753dc6365888c9edf03a447289189edb245c47f4f6b8b6e13fa05dc0bb0c813da605380a30d85297e52f8019002a005c4c94f67895200344b74f658d921b2c576883515dd3d767ae815a9ec724846fd4f618cd23d7e25285da9ebb249c5964f5b8d7e308c3348b5a9eb30f941ed8a909eaf3d5c1e983df154d3d5e54883cb15253d56158879a9ea717cc24186049ea31ab435780189e9f16542cf85229e9b0afc72c4f4b8b6a16bc5ad45158a2a146443f4f49934633fc4e04f479e8e2a4c1f48a7c9e8f0f541e98a789e8b2b143d58ac09e870fa402482809e83196c57a4f3f811e022c3584f3d8fde01ec25f871e9e770c5418c82009e7309843a84f37857e3b3c3cc4f359d9e1e5a799c7590e913cc62cf859b091d3cbe039806f0d1a358a796c04500821812795ca8b198229e2683c6d11a0d3c8e7918f29961a1eac57f4f27961a2c445838f258ff61df2791cb0d1e362bfa790cd2514c53c7e6c187ab0df53c764e089a31e371b2c37d4efd9dfa2c243d58afa9e3316dc02484fe9e2f2bfc5528b0715963c56364872e9e2700c4017838c9e231bb4787c35311213c36432886d0f2d3c2e37588909e13185c30d8a7e9e0f12e428e4f05895e1472781c6e70e913c061a9889103ea0e2277fc38b07220d4c11840578152015a77ec7a50f6a2be277dc61b15093a4600f81fd0a8e1e7a702c5f3032e17b2635c2db0f31319632d8992946f006c1aa8a36948700bc01985ee947f0114021875094771c7c50fc1f1143d28de07b8a33871a0e2c1748230945f3344515c19f120d289e3cb82e10f3d288e0ea83e308e1287e16e822e94370f345b74a17841e2e92507c3431df928363738c6a94071b9c632402193fe00824f7c9eb141d274e4f18a0c938f280c4e349c3940e270a4e0c9fb138126fe4f389be9373277c4dc49ab93ae26aa4d3c9f7134d268e4f989a2932f276c4cb499393de264a04ec9d3013926464e98990931f27444c7403f805a00fa01ac9c9006925960118964942700c474849cb8612381202bc02d00ad014e016805280ab00b402a404d81420132025c0a10095013e050804e809b00dc026404b806e012a027c037009d02764e5809c8033006404e4017802e027200ac0150139008651d8020941f289c0104a0d943e00824e3ca3f0041270e5218020938328dc01049bf944600824dcca1b004126ae5098020934f28cc01049a3945e00824cbca170041264e51580209323283c010498f941a0082049c093004102460488020808b011401040438086008201fc03f004100d601a802092cb271c0104095812a0082020c0410041019e4b28066801b2594006496392ca258a49ac965126923e64b288f89237259448d408993460222473c9a311cd23de4d188f6920326e448048eb937223aa472c9b911c925de4dc897691eb26e447a490d937e2432482c9bf120923864df88e0926326fc4984921937e248248bc9bf122d23ce4df88f292a7270c4a9434d93860d324c6c9c31355262e4e1899692fb270c4be494193862502497c9c3125d24564e1891492a327044a8495f9382257a49fc9c1127d24de4e08936923b270448e46db934e1b6a2e8c9910ba1254e4c685d092a3262c2e8490f93261742486c98f0ba10d364a8834c920b254c1a64089921e0222480c90d0111019e482806691ff23fc03348eb9202019a006c8eb0019239e473800c91cb239400648e191c200326eac6e71ba931ae00c8c6a98cb00646324b3180762cc271cc0191c71236601488d89dab1b7c76a4cfd87b233f2723c0451c8d39461ac8e50981b0d446064c9f8dd2327a633c61718cd) (q (ReplayFast.packedGroup 6 0xd444dc917313de467c50391b9802600440078033005e17d432a835713c632d44e391a51901467e8cf8455235246de41886ad118d46ce3ef91ad9132271a8b9c5d3002600440078351137245cc20c841f138e22ac1ab87a10f9e1f7c4f189fb13e646b48d98a06a36b13844fb51b38882004c008800f0d96223c65788b919e226fc3fc901d13ed46c610886fca35f070c8d751ad91561f3c4568071002236fc16091ad013a115446591af837a104a8d6c06f00e62e143548688a35336fc04e51738022003c009835113720f6c1a09173196626aa8b9c011001e004c1a889b92352281c037802f005a465c8d6814d22e245cc0eb51ad8bf204848d088c6a353004c008800f07b60d0465989d7235246ae1ab89d2a3530d04017802d08820e842358107234f071c0a651a5806600bc0098011001e17d433d86951325468e6138606a34320cc418809ca33f2324465883310621abc04e519d9f72466e4968214a3331d243a6882f04cd465e037802f005a46128cac6cd0d9e2d428c9c071005a00c415082a506160cea8c8c32d04f5463e196918d848609ea8c5c09909d546264018858a30f1b3c5a4518582ae054c0d981d6a3071f3c3cb509d8a424274292518193a60d3c4ef517f8486265a8bec4a5093a2d228bdc7a10f6a1c7c4f9517983ae06c48b8864ca2ef166c328517586a2277a8b9c1b5119545c60db81d6a2df1f04210889ea2db084c690516b8fb21f5c03d5169886a10dc03d4ba9915622a421a84371751325e45588a90e36066464b5167886210cc71e807b0aea22a28b2c1690ca1458e0c68414a2c3104416f841685f70bec0f282a8a2bf306420a83131d894576115871aa2b70cb442e51598d8e447e88f86faa2af2244064835d0089455621181cf08e1454e1d09131087e241a8a8c6fd229f22241b5514d88a2103a8a5c551094d452611587d90fae0e241c6819500f52d1e1058b46a28f10943e08898a28b1b3c8a0c345111944f63648803227a1caa89fc03d228144f640188b70b1644fc01e88b9227a06bc36487b5220224444bc86fb0b16450e23a84d2a2832d6489a513f90061b243da885709de1bea89ec3011ca944ee356883f119d44e60dc812ca26f1b9c37489c0a26b162c899c1af165944c61d08301074544be06a912d868e0db2604c5f10be60664604512b8ec644a6028852096ab1b445aa5127897242d2892c0170032010234ec69d1885448e411874aa243167c627511f892217b288ec4bf1bf140fe05380a1207d446e34e88b6a233084469051178b8e18ea88ac0c50201444e0718136a223078c10b4dc38406370a887c7b510ad44361ec8cb2a21704441d051098a0e120c2615107842234fa882c8b71a82200c5805103806e00ec516821104f9440605380a510b943fe40588b8980b1fa460250fda002084453050fb8dbe1f5401880330e3d43e63688d1ca1ef019c4c44b5396a6334287ac4a50f6e3f1a83ac6dd20e943ce24f90f18cbe176a877c0e30bbd3ebe30c8faea1db19bc3dd8896a1d7392c7ca8cd0a1d31ef444c50e7892e33ea872c7b31131438e3728c2ca1c3195469d50df87c643760ea846ea1b713a43034c7d899631f286cc69121af188c7d250d58daa08f439650938dca1f543aa90930f31434e2f690d1890a433e2b384c2a0ab1d5482a50cd8f6e1ee4865c8f311fd43260ea80e8a18f1af4862c1a30d89430e2da855f10ad3fc61018ff0a183135427f50bf8b8e176a85ec6d711c142ee0e981830d7d42e61b690b781a617d285ac61f0bd942ce0598110a1631b743b64b7384062dca857c6210be142b633d85f0a157187c2f850a98c3e40f2853c5b71529429625e85f2a1470ca43de8858a143029c7a5509f8f7e1f045ac509d8b260cfa84dc41906d941fe83f864aa1331f3438c5097922e03a284ac71f143e1e72849ca1f0e3542462da86bca11f0d6c448508d899623ea845c7530dba1f7c38d50898b661e9c42b508786b242163768890a1070d645c350818832343a83bc81320ed41fe0de8650a0fb1b0c2ac86bea0f709943a850798312031c0804faf809213fc7d785009ed700f401b8f6b144141de1088f74a0eb1d5461650738faa22c2838c56116b141be26584fea0db13fc52a506b814e028c30686c4a0d308141b750678faa1c7a832c0a701461b12831c80b1eed41863e08a16a0bf156c5ad505d820e180a82dc5650b81416652780150032005c4dc50579ffe128c3df82071a12176a756c66b1d59415636e8c3ca0a7064c0ab5051950a2b04568900715ed413e570880315c941360d581a10275412e36486fea093005c4cb4bdb97b627827b6cf6d01d13e563378f94a08f1a447d350458b561b0a821c4bd0e41410661086c0a07f140452a503d897a17b281dc20516911746003800b0ba140e60d086be9fdb1a647f6501f920e407c59650378d962aca81acab510062ac2819cab30ffa2ad2818c0e1027940be45688ab0fd62d9a816c1d514f540ae3068907165a3f0480a85dd0bb6129424e8cd101b633ea814c4a309f9409e2519025a02a176a811c20f204318344838b2d1f82408480a85dca043038406b901f99a23fcc67d501d8eb230b280dc4e10ea1406636786cd19f5405e7e08cbb202b17242e58cfaa0271aec28050118dbe1c6a807c907165a37ec4708cd11f823fca806c10717e9) (ReplayFast.packedGroup 6 0x1d8c3d08d49132d47662208a07041210ec8e188cf0ff2004c008800f0752008442e91dd08c219548ec86c2a2e727444e48b2d120e45ca8eec85d08c21b126f5d1c30026004400783a9004200cc0178db90bea195430f862113ce37ac4d551738026004400786db075200841a089d11392008c8b990190f721edc4468cd1202a0394105836ea3b7202434c88b6a2e71b6c1a089c90046406444686fd0c73082c80a42098412320c5034209a30245fc0098011001e0ea4010888f006600c410487a10e3e27cc3d189c122e6476c454863908021e7231cc01300e618e28edc013111e01cc45f87970b361a942a3519f829a275a8b9d17f111e004c03988ab116222fc3cb86398b36190c2a34209802600440078691238608240e986bf0caa19b48b942098682004c008800f075200848d291c30d221b6c4e889c90046467c195885f0b5e473c23484710d760d44352843f03aa26e44c98b2d1bf60db41b58927122a03a4104815b0b8e238431c84770bb5473e20d9174a33f0d040098011001e0ea401091a523861a448e7919f0d79473e8e180130022003c34883a90042272401190a1039a1afc8cfd19f23771a944c951a5864a3af442c519f8026004400786550cae45ca8bfc0130022003c4e3919f2352225a36dc0130022003c36d91aaa2ef210404e4d8ba2ee193236dc3d10026004400786db0212275c6c5917993de3b463108db89b171b6c08489d7016602fc0838d8b00260044007834100de00bc01691c30bba195432b866b1326271c456841906da45e44ef83750299362e0098011001e1b6c08489d7016602fc083888f006601cc0188d8b140e470c2ee85df0caa195c3358993138e1a9430186070c96188c2cc854913ce128c83389f28db7004c008800f06823b441d0913107461b6c8bf89bf234a27bc8dcc61f1b714696768834123860e848dc80130022003c8d2517f8026004400783a9004216dc8bf89eb0b96128c70991a58caa19ac4e388a90f4246ea8bfc43b0026004400783a90042470c019802f0bea195435e86911196281c8d28db1138d1b6e21d80130022003c1d480212386223c019802f006227cc38e871f0f4245fc4f385b70db6215c4f787f90bea232432a8a07116a1af236dc88f006600c44f9871f0f4210ec0098011001e002400383a900420d044e889c90b96215c3fc88c9140e112440488030ffa244436d888ca2ff004c008800f0eaa1d8c8bf89a6a377004c008800f08760ea401083410882281c46483510ff226e442c80dd08ba0db2768ced113d6172c1a080130022003c6c58a072376473c32b89930d4a19340ac80c301ba45d28ecc43b0d22233c3fc80130022003c1d480210cae19ac3598993138e215c3d08b8d1161473e8e18ed1237227aa8ddd1c313d619548dccb6922e93b460098011001e36e43048351137218844d581d51da1467e0098011001e0ea4010888f22f700cc018917a9b1722cc46a83a980260044007834100de00bc0168d8b140e470c8c091b913d646ec8cf89f306ae278c22083a1020e47641d491cf0b9602cc08485df0bba275c2518657137e264c3119179029d0ea66c58a0707520d5c4f1844123020d041cf8239111e00b4018823b0492276c4fb875b053e21ac3a551d9a33e27cc8dc89eb06821724366888ca39f362c503835713c611048c0834113a227240118cfb1d7622e46098ebd1659467e00780110026467c4e3888f006600c48e751d78426106c1b551bb9b16281c1d4800f0022004c8cf89c706ae278c22091c3237227ac8c0865506a226e45b4888f006600c4450871f13e60d044e889c900463fb475d88b91ec63af465980e3083a106c7fb51b99b16281c8dc9174a303004c008800f07b60f448c0519f9b16281c8d491c3112e226c16b91bb13e61efc8cf869b1fda004c008800f068227444e4802306a20d5c4dc89e307963b0c5ac8b2d23ab111c75e88b8a33f3fb445b88bb13a2272401188b5060a392c8cf86be9b170ea40078011002623444e391a91b15474e15e8798a353004c008800f0caa19ac8b9cd6313dd362e1d4800f0022004c46889c7196a45d21d4cd8b0752281c46488c703861ab48d44ee98c42275a675c67b0be90ea60098011001e223c4e88033004600c41d489f30e3a1c7c3b087530f421f343ef8997134e27ec4e38d070da220343be8899112e108445b82411a3a22e42118553227d0ea68b983c306820ea41ab89e308820e7c1a889e31b1645cc1e180130022003c4dc83f323720a5c3b2875b13d6279c4d3861109461b2437d87a11102169c27c872919d50ea60098011001e46ac009800f0022362c447917307521d2c4d383c3068200b4018844119e20e7c4e0824313b60a7c18f846f08d210648e983f11372107c77489c6a3a7004c008800f03aa26aa098c1c7020e00bc01686090262053c4eb43a987860d0411c83a913c64746220839e9b17362c50387f906ae32444f14ceb89960d0422083a119d622f26c5c7f900260044007882b106620c441289a7013a27ec368872b09961abc6c551cf8fbe1c7a8e6c6ad0139472e8df8896a3933ee444691c78dee177a8e2c5d906dd470e019802f0c1217cc30689eaa383208c80e51bf911a1bcc2ed51bd83a21b128ddc88f0066004c008800f00621c7c3d087df112e271a8cfc1a116b545ce0098011001e))))) (q (q (q (ReplayFast.packedGroup 6 0x373c4eb8a4302423b444f589e3078a0d0c0098011001e488c1b680dd06d63f8431189e7033a1abc46788d1038a1fe441a8021038e269c2db920f08e239e48ad83a911b1488e6e789d714860484037802f005a487e0a791710c05483e4f183c5041211ac20c8410a30318842f94a439b9e275c0098011001e290c8bc4dd993c611046e783c51d7622e4609918113c60f141a18ebd0882373c4e889c900463d8c59680dd1f82106c1b64a4393c6290c50384411b9e0d0c1e289d11392008c6ec91811d7622ec45c8c130d6a3af42358b2d08363f026ecc9e31486281c220806f03ae373c6ec89d6a3030d0c4e889c90c122da475d88b918263d8a521cdcf13ae290c4f1834304122244363920f0c4227ac8c0888ca41f08244488033005e17cc4f58a4323021b1c6af89e2a32f0af420b4a43a43e01bc0eb8a430832483c20e841b1b9e275c76889eb13c60d0c1e28361005e00b40189197063e119c1d0839f020e08e40a7814d0c460fcc911829ea44f432c0255223820e0d0c3068e9f041227444e480130022008c00788910c0e1b1c39b84cb09d6269c2bd8b8504921cac7fa8021035a316a8cbcdcf13ae278c1a183c506c22744017802d004618341d0839f08de041c0e6814f029a188c1f989e704e223d400385cb01ba2da42ef836f0cd2128c47f90279262085a47ac9d11392008c088891f12463f045ac88f512ee16c47db849f1fe6012c67d84fb0492162c26a4a4393c6487c03781d71b9e275c1a183c506c2272400980110046003c813843b087a10fc90788cb119e229446887f922ee00844d3836b06da39e4911919714860fcc4f582711fc2037446c885910ba0b5485048d98c1a27444e4802308c20cac7a58ff511b21b0c912c58b0e55488e4e889c900461824311862113ce27ac2db8fe123ba21742ec832b09f2133c7fa50279b9e275c4f18343078a2744017802d00460e84083814f0c4227ac1b5836d08d611a409882cd016607347e0891f022104c64f183c508d607342348dcf13ae0d0c1b089c9005e00b401181070262053c0a686230c420fcc4f389eb04e22da4088891f06d60e7c49782cd03ba409c10b521f80de075c6e789d706c201c40098011001e271c21c920f243e18844f592218cd632d290fcdcf13ae278c6ecc343078a00bc0168dd9029d45de41f9176a41f082403880110876103c90788cea43b0c443cc521b857a1e7a90cc343078a376290bc31b08b5485615e8453082d484e20f8468a4230b0420a503b841a40ea7f0c41d1fc1483e18a809d10760b02906c6551969417e36489a69d7332d44e34dcf8026004400789e306c204bc1fa8343078a00b4018861b03aa3ae44e38dcf073e11bc11c831f0536265c1968277048627fc09e89f701c627bc8f68d631326195459486910d2a38bc5034dcf801e00440098eb9138e186c4f181d5087611045038dcf16521b14348905f13de36e4465861f11a2279c2db8020a0bf278c21e89d1139210fc6e78b290c3607543628581120226842208cbb0b8e1a826e7c00f0022004c4f18441140e10fc21e843b06860f1410489d11392008c03986551ac627ac65986570cd219b420c841b13262d64352840f165a192c467857b1b9d3ae64f181d506860f1420f8eb906d63bdc474843d087e46a40ea861b13a227240118b29113e1b142c0905ea417107c6595209862a105a6d7c7b5113d184e3098daea40f1ff45cc4f1d8f563c72902c813120d480e4b388ef009a038c253520188920e840d688baa3ff1efc7e391fd8aba225a8fdc0b502b547e618882c0a3ef109487451f58942156427c51f38c3e17ba8f8c6df0e3d47be01980310ec21c828f6c033005e33aa8f5c695117618ec21d81590821256e475895aa3d31d5c5e851e78f7e47963398896a3c711dc29751e18caa358a8efc66b1b61473e303861f09d546ee363888ca303004c008800f0b8e46ea8bacf1313bd3ba60098011001e19543258c649bd727444e4802303a607347a54209802600440078209235531064048c408db711bc0be846887530c9475e885c8413473c1a080130022003c8c08deb0742041c1cf8209075200844e480230db616dc4df8ee922ea428408589d722ff188c30151759bd646040e9846b083a45d2774c23900e200b401882f1047e092c19d89db13ee1d7414f46db9bd6004c008800f230245fc1d4802123be195436d885f210211a236dd1df23023ba44f589d10046473c7e0891f23860d046f583a10db63a7c8f086c3039a075408851e1a3be19540098011001e460477489eb13a2008c8e78fc1068237ac1d0917f075200844e481ad0d6a2cb4235858f0832343c42b51df8026004400791811dd227ac8e191cf068237ac1d08107073e1b6c1d48021111e27444e48033005e00b401180310d8a1af40e381a303aa074c4eb814d23c23a7c196846713b60fc44dc836b03ba407c2c7885702221e848ef891ea3c3004c008800f23020ea40108341111e27444e48033004600c442e885f1d7a163c3d08b2d23bf1c7c5ac87b713e5473e6f580130022003c8c083a900420cac8e784689dd3470c019802f1b7217d432a86c503aa3ba28eccfc122e703942ee4deb8022003c0098441140e082421d8351137210fc21e88cf0ff246041d48021111e00cc0188deb13d647642d785b722e626fc4f9871d0e3e) (ReplayFast.packedGroup 6 0x250c4f9821113a22724011836f1f0e038c8054b53928627cc10889d11392008c2518ba71ffe3f1c44388890d9e1b342b085df1fc23e1c5a951cda4d2004c008800f128627cc0988209109a47344cb876904220cb4883827b138208e437283b9089e113404e91ef906e3baa8e6c84d0026004400781310412482c4d391ef24de0ee44a189f30d9204c411c82590e5a39543fc8a07119e07048e651ef8026003c008884d2416269c4a189f3026201c4016803124a20a6c11c8e5523dd482e098820900e200b4018926aa2ef19ac905888b19753c4e2228b5a9b73004c007801122ee26ac6dc8011001e004c78989b9026208246b183ba9b73004c007801122ee26ac78989b91b72358e21d8d63138e107c77b4d638262004c008800f23da358c4c986551aaa1a548f74db98262003c00980111e2645dc09589ab03aa3ba44e391ed1b72358c4c9861f0bf219544f386bf0d8a1a542db8a0713fe49ce46888ca9dd300440078013137201c4037889308723ba46328cb49dd3107c4a189f30412004c008800f19fe270420782bd013a150c3518ee9196945de037802f005a18848c24f1384123c4a797c01122ee3cba938c8270f2d49a61e18209005e00c4934526f826208241dd526d826208247c451a7826200bc016843b076e469c236526b84ba394c928829aa4d30f6c933c38d13bd499632592638b461e5a930c83b0d52233a92dc1a1034622ea928c30d067548ce4678865119547a622888cea35b1e8459b517b88ae116404e5175862e09a287dc1d522253cbe18c82689287250c4fb86dd23d137ae11c83c09287004c008800f1286265c8ba8131041200cc017802d00621c8c7978021065a43ec3d0871f0e421b1c36f876d13f61fec3d4885d0e561cb42d384cb0472090428e8deb08320e3c92883b90782051c1fc4deb9bd611c287dc0130022003c4a189971e5e0084196917b10b21fec4e090fb235945ee0098011001e250c4cb8f2f00420cb4104802f006210641c789b9083e271c87d917a9e5f004c008800f041200cc01780311e5e1c7c3d087df138e226459b8419071e277a797c6df13f61b1c39180130022003c4a18131041227444e48033005e008c0188f2f13be0e341c783ed083226ac9198a07101a22e445b8d1d088a110c2c589072476271c44c889b0f661ec432a8cd10bea19d44f552338832004c008800f132e45d4930923324b5498620c843b1a513cbe4a186df13f61b1c797525f868e223292dc1310412004446488cb234220cc0e0925784d20f02919c0130022003c46892329e5f004c008800f24ae1fe44068a0724b6232446788d10d4a271c797925d9d5a32d292dc45102614966098820924a9495e1b0813104121cb411c925124ab0ee41e0925382460fe2928c131087622e48f7c451140d47a61048890a2eb08241e183df22e945ee4fd87fb10b1250e008800f002645ec4dc83db128545ee0988209005e00c41f5838c9287004c007801123d2269c104802f0062250c20c838f1372107c20d841d138e43ec4fd86d123de00843fd917b0e5947be3ef91eea2f7004c0078011134e27ec368813113a2272403780230e5649448bd800b03ce07943bf8fdd0f0a22343d08cd10b0a47bc4bd8907004214bc0ce86290c6605cc8828c33140d45ee1388131072645ec49c824ca4a304c4104807100220bc418082c111724534503517b93a2008c4a08b5905f63f724a1c013001e00448f489a704e21bc40988393139200cc011803112861e8438f872123de1b1c36f8763004227ec4f3917b0f521fec4e3872b0e5a133491d89b9249e49341268939125e33ec10b834706d54936180924ca49f079c0ee836a968b2d14126524d85ea11a28d9c3eb0771250e009800f002247a44d3827102620e4c8d980211132271c87d89fb0ff61b4442c877f0e5a0c9419581e5049a24ec4a182faa3d300cc01891e8a0cf1b7c83351b38026004400791b323dd492e3a98bd0a4930d2c2e5888ca48f07741cf524583aa2ca4921c6c50b0216e2920c4a3195e221c2ef523f8cd6226a8bdc0130022003c8bd523d90aa11c291dc209005e00c491cc42f071d48de20c838ea46b12742ed41318262277c104802f002600440078031071e10642179233938e46a444d52319e920b0474c517b8f4a1ed48bd89c10dbe27ca917c661113548b63638890a457171c33085dc938b11041a183c5138948a619692238b6e2172907c23f073d3e1e20d8f869bb3114c2074dcf88360dac521c2cd08d1030e06e80c293c7018420e836d08e2060c6f2832e91eb10741d4c1d308d504c64f180130022003c6e789d7244618245218ed113d6188c4f3809701320d84038806f006601cc01883a9037606f40d8816f13261a2432b85c70bb6128c4f981310882281c46588cf11ea10e445188d10e3e1c8436f8735108d23d610480710022103c160907311b3209446b41319b9e275c9118a4302423b444f5860913c60f145b48361005e00b40a683f304e20d0c7f0862313ce06741d08131073d0ea66e789d714863b444f59223075211546ec8a06826304c420d88f48753290c04b836113c60824038806f0022105c20882c1083210e446c8441140e1abc1d488ca91b3373c4eb8a431da227ac4f183c506860db406e836b033a2744011920f074211a40e38111059a04c47e0891e8753)) (q (ReplayFast.packedGroup 6 0xc491b809d13ee004c008800f138e250c4f98cff00e227024f3c7c1070f108444c402d805a01ce04e89f700e308245b5406f84ba0fe2016c9e70832003c0088013025e0e1c4f789eb138e47b41b08131013a27dc0198943041201c4037807307f209740ea802d0fe222ac46a845118660f040dc8172805b04c404e89f704ba49a41048071005a0044018875b053e0c7c19a846f0582330a4f3c94313e627ec0078013002204bc1b0803313fe00841fc8ca5026202744fb825d001e004c008838713de49a4104802d0062075477b847108760c7c1e0829f020e1d7409d89e709ee478436249ff825e0d84098809d13ee00cc934802d00620fe412e875b053e0c7c68049eb86c202744fb8033166e250c4f981310026004400787b50f5627fc4e088230dca0fe44e8c75b1869264e37291c0870f038c4a189f324d2281c1b0812f00660e1c13883f88047250c4f989d100460dbc1b9888b083a177c252926c870f49a4071894313e62744011838706de3f841058d63128627cc2ef92511d6902760199269128627cc09880130022003c04e827107de0fac4d589b9132627ac0718a07070e0dbc0078013002204c4019809d07d626e41f789ab132627ac4a189f324d209c40718a07070e3f84364820b1d72494437d4eb9928627cc4e880231ac712942518b5911e2013c62f438781c6250c4f989d10046222c2ef84a5094612741c388ef16a7334402781cf0279281e20d821306e5264e8dc89e7001e004c0088b53132600cc098809d07de26ac0ea83eb1372358c8f08b290d8a1a4434a85b7140e27fc9398eb89ac7004c008800f026200cc04e83eb13720fbc6b189aa96a7004c008800f026200cc04e83eb07de26ac5a98011001e004c4dc91ed138e107c77b843b02623ba430f812b0d4e180a5a9c011001e004c0988033013a0fac4dc83ef135647b44e3841f1dee10ec3918ee9013204ac35389c989d6181a13bc327041e09ea04ec94313e6004c008800f132e3cbc503809d1032205c13b89b904221b24019926923620fe476889eb20962d4c8d0855f093a402c1c3920a84ef00cc4a189f3026227444e480130022008c00783ed247626ac4e381d523522ca4362889722de226c34d855b08462d6a04ecf2f140e300c098894313e61b24019809d075a468a04ecf2f140e04c44a189f30026004400789970d921c8c0199269041227444e48023013a026c13483c1020e048c4d583f903aa48ec4e3872d0e5622e445b813b048244d413b926722aa427a04ec723239a3cbc5038131128627cc0098011001e265c364803324d208244e889c900460274178925913560fe40ea923b138e1cb439588b9116e08e489a83c124ce041c3e087bf02762d6413b9154a4b304c400981231f4a181c31184eaa343250c4f982111b2e412c1b9836f05ae107493a4f2fa4b204c40098011001e1c8c934820900e2114435291cd119e3cbc1e081231356468420c914d062a027493082c0a343004c008800f132e0754511846b065a10ec4ff91cd2342233a935c04924d5496600780130022264c0989259087611445fb8a06a4f3108c333889aa4cf250c4f986c913a2008c44c8a170df6225c211855d16b14966007806f0e4647340b980130022499c92c89b8a4cf003c0098011041248ec933525986c2496293ac94313e62744011855f24db12741c38cd0a4b31c8c104801124b239f413452678822271c92bc419243b319444d51cd8262082400880970256495a8dac12b0781469e1788268a33f44f4010517ba2f609a28c9c12b077545ee18c921ca1f710646dcc8e31135321e2d3831f10fd276e24b86cd0dfd0e1e4e48023068e0d145a84033841200bc018803313ce276c93340338026004400791cd070e464c4cb8c87140e004c008800f00420cb4019802d00e636e428f85210b4e188c8ad833f13561fe486f85950876233a6dcc94313e604c410480130022003c26584dd09c236e44d383b9047230da643c0130022003c8e683870042464c4cb894313e6321c2658c3b2369321e196894313e600cc01680130022003c28f85a710be456c3d187f91006270464389f69b7345ec0984387a39a0824019802f005a004c008800f0062467c1c389b913b626fc6dc91a70b7a137428f4db99b7227ac9348131041243ec1dd51a78262113c226809c93b747340098011001e36e44f59269128627cc098802d0062128c5a989db0542097415289a7063e1b246578ba70416084c92880e306d2275c8d3926c990b041c642519f883249d4008800f002648ec8cf89b8a4ef132c61b519f9b7227ac93490fb02620824037802f005a0eec21d844f1dee075c8cf50fb8262004c008800f020e048c87d89aaa4eb0824017803100e201bc1c68438a39b08240178031239a499a901c443227d473693480130022003c4a189f31b7227ac4e48023239a27fc90189db0eca1d6c4f389a709461b2437d8ba705aa082c92880dd01c6039493a855b0ac23fcc2808b5111de012a93ac9d11392008c5ac8cd111e249be5a8804b24d7133427e525193a2272401185df0bc6222c7dc85611fc23342901c94313e627444e480130022008c007821116a626fc3ac89a71b2e412c252849d24160d1c1a28b5111c2402c1b9841b083a23fa805c94313e61274252821113a2272401180e32406402c1688280a417) (q (ReplayFast.packedGroup 6 0x4aee2448796a573022449e824ca56f1f5c25a87970b42123a95ac42f06a2103a959c7a30ef9351e3088d46a19f2cac86752b1877a45d41dd52af832e322c956c01d02054aae15f879ca5470e341c4819525454aa61a88389254f10ac216807aa54b0d4c371838d07121c6c38e81950aea4a8e176807aa54324444de4b5d8dda1e1c1758b5d1cb14a7e1ae835f13a54a76229883d119d43fe17b90fea5371b8c38f52998aee066403d4fb58b9a3ed294bc35124f54a562708bc9203a1d3c781811d0dd2010a5a1c6950c1a38442ed84a50946445c45d8fed0d7a069c1828b429ebb10c445541798c8218dc0d381791eb94a4e45688a90866307a948cb41086e22b2947c75b251b096c3a5528b8f7e2372944cf950d7a1afc2d5817d16b54a1e5298017002a00644e952858dc21b8c4e9528392ea2f240e0812ca503226c93fc6b508d549f645c8c1324b60be459652418c22490293dc0fd071549d601580290e0549b64ea8a45120549a6924834911c1499e03389b10f89496637a914ea4a303dc07f8172a477291c00b8019002a26aa91bc343078a0e7a905c1d323db19b435f51e18ff62aca8e6c5191915470e1d383e703aa46e669d846aa3570cac5ad51a9892217d4069813d216a13c452b51a38f4221448d0c8b122d71064238509f8c120f0c13884ed213d45a67008a6e97531b9441a8c2c801f003c5d45167801e459a8abc00f22d144960079124980b003c6025155801e45aa766c00f1d9945260079148992f003c64b4c09801e3022899c00f22ad39360078e4ca05f003c8175005801e40127efc00f1fbd3cf60078f3c9937003c64d4f37801e3cda7a6c00f1e99024e00780929e6b003c79a4091801e0242020c00f0081025600780948087003c0214045801e011251fc00f147d38f60078e3c8fdf003c3f74e59801e3962767c00f1d9d388e0078e22994f003c6534c1f801e307a5b3c00f16cd2e860078ba080f7003c03d4b61801e2d825a0c00f16812d960078b64a13f417c3118a46a0bf282c04f89cf1d73038c0ea8011140e04f480b88f1009d38ce3fc877c9b331d74533486f83320634209437b801e011401f89911d721e8484f8d99134646a4719837b2266008482f85f50a3e359443788aca267003c6cc89a3008a38cc8d4837b1d721e8401f915520be147c2b891a286f7003c84f837b115a3ae46cc91c10bea010c022888f1c661d344d389a30f42024c01f8ba5040644cc03a80ff1372365c4cb829f10e20cea899c00f008601144478e330e9a269c4df8eb90f42264460f8b41004246844e0437b801e427c75c8d99238217d40228041032a0dec5f781009c67003c8d48d99213e3ae44c891ab115a38cc28c85f51aca06545a091329c67427c8d588ad1b323ae43d08991237238ca8e0c575098546e63f28d65098617d2719c00f137e223c02180451c6600828d5c00f1b323ae43d0888f00860104022886d00422ecc4df8e338ece16dc7198750a353003c6cc89a3213e3ae44c885ed092246a460f8b41004232944e051a9801e3ae484f85ed0aea366426184910be2268c3d08045007e03fc0ca89b9115a468c29186fb1f8e1b244cb875d134d468e0078eb9012a21bc19f4d999b323cb60078f2ca3431fec68c4d999d721f7c6cc8020a2f31894080505f801e223c02180450922146437d874d20bd455600786f1109a427c75c8991115a2d94899c2ed0fe2393c25c85ed0bea18941bd8100a13f003c0208045213e2ecc4df509f801e3ae44c888a1114e329c0108655001e01040228ed18c0e1a446ce4eb9801e01040228eb900423b4432a860717661a446ce89bea01718940a74ed191623ae40108ed11b3318246cc4ff78ace151a797c2e506753b462f884190682034c1bd89b907b60db275cc00f0082011475c88b11a4e10644e18ed117de26ac774c3e71a513b4622091aa9d73003c32a8041008a181c7968bef0d2218246aa89aa9d2f12fc2fa4d99801e0104022860717de2ecc34889ab1a5e26fa6b1c8c50c0d34063da8ba493d7003c4f54cc38c1a17725a3c7e7115527fe1e58d9893ef160489949df801e0d444c88b41086e27dc4ef49f38dca20d43a849df801e0d443ea89a30f9e00844c88b4102ea1e8401a898f12ca27fc4e989f310ae21646a48fd10b5e0c941958cd11206277c4998a0f22a527fe007804300822f9c1e083bd132e10ec1f6832d13f7437c4d549f787860f9c1c580f9135527ce00783510f9e00843ea89a313222d043d0800f07a21fe421b81750086011401a898f12ca275c4d38ba5100a080c1c780d301f203fc4d589ef0c3607544748807026e042c7fb49eb8ff2200c51f89a693bf003c0ba8041007e00d44b2885710b235242db832b132e26fc850810b13560fc407c862302a5275e3728750913f107c44f4943894a12745a3420991623a5c2fa41318d9200b401180730261008e5d28a17004504c67cf8b2d04f60b445ac407384823ff43964033834604da016c20f0047081c5a44013801e010c0208341068634144e9401184160d141b7400fa386250c4f98131002600440079269006600b44eb83ed07de26e44cb821100e627ec36591b10f5e45e44a189f30dfe008c2eb80e524ea223204ec6e51072474a038c23904ed00be41a88c8805b00b44ef923b005d00c646888c8805f00b44ef8209005e) (ReplayFast.packedGroup 6 0x331c53b8e19119e10ec5338a6b0ff61b8c37089910d8e02bc054808f0c124bd452383e703aa1b14235872b0b6e10642658a5711621c2c28f4cc780da023c36f86e10a9229ac6638d40a5cf02bc056808d011e1f7c43f888511a2212a768c7051da229bc1d38da380da023c36f86e10a920eac5398d2714ee331c6d14ed1874e1b1c36e8a670dbe29ac3fd872d04721cac26587090e0a1b8c3708991075629cc05680a9116210647498a4b05361d8c1e18a57099a133c7688fc98162027c4e7811d0252291c5298b31087e07242354e93875629cc38288b108321b1c36e8a670dbe29ac3fd872d04721b8c3708991111e35c4529832d07ca11a421d8d5b82520f0265fc7070c120e9c2f6860d14b50eae1d383aa8f2305c420a43ab815a02a41d58791197e3a4c306861b1f92296c523903d12ea17fc30190b51f4e03c45318a670996122c283813f14a626440fa8c37054a356a749c7911d26296c2f683ab25ce298c2438491197e1b1c37d87ab14d61bb44c880c50c054b9e2f68487011e1b7481e84eb0bfd3a4e65f80d307560234045808f00da3a4c36f86e10a92192c9734e938cd632fc06985dd197e0eac33585d314c60234045808f0b8e225c52f87ab0c9a29ac9758e9299c3124405780a90dc2122c531851d0946295a65fc3ab0f2217fc245860325ee291c2f88a5b0cd61834046808b011e32fc4c880cb0c9a297c2e38ce1112e32ec53187ab149e4bac53552f7875602ac3c885f114b619ac054814f023a17fc2458991197f1b8c3768cbea5d3245c07347918116023404783ab00da1e4436f86e10a92192c52f86dd0dc6264403582c10c12223c97a8a4719c2296c30f84eb0cb6181c44d80cb08321052670c5c70cc21b7c53586dd14ce223c36380af015a177406980e3149e176c91788971962157c20c82d70f4229bc1c78709045621fc52587f921aa1cac23a873e8f2318241d5808d0116023c3c886e50dda1bac4c892e920b2338452d92f5148e038c9158b7114bd4bd6311811d13914bce3df889699c3023c046808b25d2416403587910dda08d467086eb13220eac2fa80c525dd4bc63328896a5df1bac37291ce99c3298c3c886e514ce1b1c05780ad015201b424892cd0df61bfc28c87a10f6a08445378a4b19c221fa974c6090f221bac376899100da4ba497585f525db187c96652eb8dd61bb44c88a630dca299c97483ab111e0234045806b011e01b452d92d925d608c497652eba5d20eac447808d0116023c975820325db0e3c20c8b71245e297a975c6c7015e02b40548d010dfa2e9c53787a114ae1d9428f8d4310fd4ba61d5808d0116023c06980c701ee193452d92e7a456297a764c4271d920dca96eca0b013e273c47f8cd111c224fc1a282ab03d938a609486068f23298c36392e687571b1c1d587911c52298c96e86e525cf29ac13c92e18f561bf296ec3ab14ee38a45318691112602bc0568a67227a29bc45b88bb0ff220345358db50876223c3d0878b1d322262714ca770d22368e71488b68f23368c537879114ae0eac53b86910d8e023c45b87f925ba17b452d8e2914c632bc3d58a6b0dca1bb437584eb132218140948c8114a538a636e86df1c514b7605780ad00da4b34383870b10fd3f2652b806d0c22187452d8a470bda17c40788487259a1b8c4c84da3875629dc3488e3e8f230eac53b86911b4629ac7e48da3075602bc056808d011e4b8453186dd0ebe1e4496e52e19b4629ac3d591591992296a6d9c6370eea22da6d1c6e514ce0eac53b86df14c644f453786eb0dda264434880af015a3cfc6d185ed0be2031c062865117661e243c7850710fd368e3728a670dbe298c89e8a6f0dd61bb44c880b10d8e282c05780a9013e273c0368a5b25b21834335851d0a4a132c3b28e4b0e561cc45258c4311761afc40c823d20c2068480f4791815e02a43af870b0a3e17dc29243ab87561e846e98896875736cc53792e10756374c6d188c30f22299c37286dd197f32fc535479189da1a443918b29148e226c44780ab015202340358419083e3a24208840f149e1dac3c883f1018e37140a64da3815e02b4046806b110220944628a6b112e226c3d584191d12298a1d5cdd3075636cc53792e114ae1d64533876514961d7c531869125ce296c2f686251b454b9e348808d0116023c83092e70d4a297a87bd0f70b714b9e30686bd013e273c2e388971c96176c31b855f16b215f4971c9850b7136ce6d98dd3811a022c04786a50cb6297a6d9ccb114d61b7c6d943ab8d220234045808f00da1a9452f865b25c629bc1d592e70c3e4b6436f8dd2a5cf196c24886c71ba2298c3838bc514b64b9630690bea5c7121c248806d25c21c1c53192d90986187c28387590be2181406289910dda3c7c53552e1815e02b443f88bf11094b7e3308896a5bb212c43f52db8cd632c296cc487098d38fe71f88b6a5af0234045808f00da1a442ff86030d2a331c2458a5f0a92193437680cb13214b560b88650a5a709bc14f4dbb815e02b43d087ab1b754b464128a6aa59f034c09e52cd890e130a965c48723813aae1a180ad015602a44ff836d0406034c14f8eab029d4b2659b9058a58f02ac05483ed02a941a61a29068a58b111c40588bc82730fa402481389c630f7c71852c38b721b0a960c6570c96297a95fc0fd0be14af637f888906dd)))) (q (q (ReplayFast.packedGroup 6 0x33ec4028271053623c449c8b2d0786013c126810b039604ea3c4c5ff0c06122c3c486c70e1a17fc2658b21015e1cc4395806d25b202a4047872319c2149424586031f4a0474529899104861bb45258a6b0eca1fec5374789948e1e2452383a7026a2c8452d808d0116023c03689910dda15249608b2899cb195c52f4789874e2c8452d860d026a0234045808f0196193452f86571aa904d65908a5b0c1a1a443868a630e462c8452d86c7011e04d452b8ba719c21e242ff4ce1891613aa3c4c72316421c34531808f04f2189c37686eb25ea264209acce50e1a298c5908a5b0d2201b496c86c7015e02b405484ed026a080c6d186fb093a37d467082790f121bb4375820703ba07844c88a4b0e62132c28f86071a4a04a414d8a5307860e8a670c58f0ff22c8452d870d14c61274348872300da4b641d58a73074e1b1c05780ad0152027c046808b139e023c292851d25ae180c67084cb14ee349439888c7119e234453787690ff60a6c53583ad0dda294c4c88b710162297c34b8b308f1313b46fa858f0d221c3453183a70d8e282c04f808d0116273c047862304f2291c37686eb132202c467d88e112e6134c39883031bf61a5c7068a5f0f12192a6fac6910e1a298c3638a0b139e1cac39684cb0b16134c0ee85ff12e609e467d86ed0dd602c44c84da3826a1c345318b2114b61a443638a0b013e273c3d082d51b461cac39684cb0b16077430385ff0c4609e452386ed0dd638344c8812914a6092c8104da3875629cc38683a70f4204d416a8a630df22c8452d8a0b015e02b404f89cf0ff2163c6d180630f6e158453785db10fe349c3b285cb14ee292c34d8819040e407a6d1c58f026a1c3453186f90f4213b45908a5b0d221b1c505809f1b461cc426585ff0c4637d45238973133e38342698b2d08fe20642ed86570d4104d6276870d14c62c8452d86910d8e1bfc37e84a5093a04d4398872d0996162c26985ff1bea25ca09ac70d0d8e298c37e87a11642296c37f849d094a13b467286911416027c4e78da30e56132c2c584d30bfe25e45de862311f2291c7068dfb048e0904006804f01ae075409a4e0d875629cc1d388b1083206bc0d183e708d5368e1818da3035e068c706869b14ed38361d58a73074e1e8445884191a4e29bc428846c9b47163c3fc83ab14e60e9c3d088b108321a445908a5b141602ac054809f165a24044d08df525ae29dc3508d27119e171c32b8a6f087617744288da308d2034c70d4df5875629cc1d387a1116210643118a471b4629bc6938a77116a3ba26d1cb2114b61c34531809f139e213c3dc8fc1237a2d62672c70d14c62c8452d86910e461b1c50580af015a027c0478107035a180c30384cb091613ac288872b0e62188c3fc858f0606291c6fd89211b461bfc37e849d0f42339443f811714de02c470086ed1321368e11c8b2114b61c345318a0b015a02a404f89cf0406077414f9023149534963868a630e461b1c046823903f61cb4134826f0ff21d941db8a6f119e395453b4d1d85a211a2663c7a110a222c420c846896431c341d3806d1642121c9668cc70be234743768991018a34945d94d9b87820a2c1dd4d258e1a298c047808d01160e9c66385f11642121c68e86ed132203dc82c86c70dca299c24886ff0422292c035823500da4b3405680a90996141c61b8239053d34765358cc700da1c3459092cd14c602bc0548d250a46132c2708a671a3a29bc3fd8c389a3b1c340368b21259a331c05780a90a46138453384cb075629cc36380af015a34743958a770ff223444414d2594d61c340368b21259a1244692876514962c84248870d14c60eac53983a70d8e1bec37f87a1042233dc4584d258e1a298c6528a6e998f01b438692ed16430e9c85a8b21075629cc38683a70bea298c2f68d250dda1bac4c880f1148e023c30480c514ae4bbc3488f3f194634bc5374cbfa16a1d9a590c3ab14e61c341d385f514c617b469286ed0dd626440788a47011e023404580f720b2031c44786510f121e544588419082e10ec77b48db8cf62c82386c6dd14ce1b7c53583ab14e632fc9738a6f0ff6022c046808f00da1b842a48cc70caa1c343258a5f0d8e02bc054865714b6236c6cd88b10e561e8438584cb10ae147c2db8a56997f1c3466386550dba299c37186e113221b7c53583ab14e61b1c05680a90e0a1c244588da3083229bc3fd8e9314961cac3968763099608e452b829b099a133c1e18fc90c0d1c363488cc70caa1b7453386df14d60eac53986c7015a02a4046808b011e32fc9738a6f0ff638fc53b86a514be195c52d88db0e5a08e46cd88b10f421c3442c829f1be9366e36386dd14ce1b7c53583ab14e64b9c53787fb0e5a08e466386550832366c525915b065a1aec2384d9b815a02a4151829f04061c3c68d85f4997f1a4466386550dba299c37186e113221b7c53583ab14e61b1c05680a9011a022c04787050e1232fc4588da3083229bc3fd8e3f1d2629dc525872b0e5a1a943b184cb0472297c52b829b0cae16dc26684cf0786296c3618fc917de366a663c3ab14e61b7436f8ed125ce29bc1d38cc714ee02bc054808d0116023c70686910d4a36745948a5f14ae291c3118bc50a4a296c24892e49c1b1b7453386df14d60eac5398ed125ce29bc3fd86c71c1a0eac53986dd0dbe3b449738a6f074e) (ReplayFast.packedGroup 6 0x297c62e86cb190229ac3488c838c9619342a28e3f112131765298c5d1496320c1d3808d0116023c7689059042246c484089fe9907294c22088b3015e02b45398f8119061ed49878a6e99073e0462e8a4b14a611046418a6b1ad64c445374d6b8ffa3522641c08b011a023c5298e2b14be3e0462e8a4b026a4c5c53783a71a921fe46418d6aa62f294c7c08441262322cc05780ad261f31bc6da4f8194e6294c62e8a4b079a1104505809f139e1e8444b88991d76320460981850cde1ad42108f8108dd346e05680a9054a07bc1514c5d94a631745378d1b0ff20f4422088b31416027c4e783a7261e299c36488171032203453593110eca295c98b8a7325163aec6408907250210842118cd0a62f022c046808f14a638ac52f81350f9e1e5c641c7990a8a4c54641864ca62b0afc0b88990a62712242755311815e02b4441887f0f9e234a987c1350eb61d2c11c8df123a14c263e788a898bb09c452984411416027c4e783d118824c2430d81d518ba11ac23782cf064a241c6fd8b2d125a24ec68d880310a2283c1d091d10212093c80c930b83ba1bf2984c4412612296c98588b8a61b1884301530b948e110462082711416027c40586212616295c75d8c810c2e16dc483869111de17fc025906ea61309c49848a5711724c2e09a87f91006299c3ae8c2c98bb110434d81cd18b94c263068c410b6e128c28084f9009623bc478897126122f8426a53098946183404f89cf0d9a11fc4ed8caf0bb60b547e0530790162172982c17f08d54c0e069836d01fa293a5abcb57065d4c06316877ca5ff107c1a1836ca5fb35f452952fb90921e6297cc42325ef19d444d52f5884222641688470a5df19cc24f85daa5db02ac054806902ae05540628104a5d70f441d252e78eae292a972ca0b013e273c8d5c32523554b5e3d08796a583472c254523d887631ba8b4c1f7082d3b864058ee0a1d3108487450238f7a226416788589f9308941c74c2b888630aa63fc04907c631fa7adc4910e313cfe44386cd0d9e1cfc2ef4b218a8a2c82768c1351b813a4e0f3888c9c7f033c70dc35d1321386621084689c1b0d441c74df58b02163c42b4da38a8a192a6a8c80b165934f6027813c964b1d5c5924d239a4611a2699c32d08e1346e6488a5299ef149c3254cdd8ffa32425c9c0e3148d2c860ed89908f1310bc687470d86ae0eae44881359642296c3868a630f12295c2518b93026a299c3728a6b075629cc1d386c71416027c4e7860d19ba29bc68186fb0f421ebc6938a772416339645d88b719a2110c222920499bb2c8452d870d14c61e2452b813514ce1b9453586c719b91e263c4813514ce01b43868b2125b202bc05485250e6e14725c9c789026a299c3728a6b1642296c1d58a730e1a0e9c531869125ae29dc7178a6f0bfe13846a847898f12291c386813514ce1b945c98a6304f22c8452d86c717fa34f25c9c13514ce04745c94789826a299c372806d0e1a2c8496c8a63015e02a4097862709c2147c3ac9168826b0eac53983a7026a1e243048cf714ee346c3d088b11a4e10645378ce5148e07541f38d2499cb1e243868a631642296c1d58a73074e33dc53b8d1b0f42349c5378e010dda1bac4c881350e460234045808f0c464bd452b86a519ca3672692d23d0d85346e3868a631642296c3c48609026a1b1c505809f139e1bec6578ba5094a127452b82790c461bb43758a47132202c490581d507ce2ca401188e90bb223fc09e88f3009d33de3868a631642296c3c48609026a38fc3638a0b013e273c9058cf714ae188c52381d507ce2ca43348d1b0df62e9424e85d904f223a409e86ed0dd623fc4c888f30162008c0274d1b8f120eac53983a71642296c30481351c7e482c67b8a570c46291c1f381d51416027c4e787a1116210642358471088611141688f5a99ef1c345318b2114b61e24304813507561b1c04f89cf174e32bc7db827905aa1dc47d847898e1a298c3918b2114b60eac53983a70d8e0234045808f0f12295c6708ba7195e128c30287a1020e22c420c8cf70246294c6d19059079608441a18a4b07423aac3b384411a4e29da67bc4191642296c30683ab14e6291c6288cf699670e340628e2298a30f8465980e318a11e26590870d0f1204d403692d9075629cc1d3888f0d8e02bc05680a90a3a132c2fe87310472349445884191a3634cc1de8a530486292c14d820313fe293c6d1c3ab085e29ca699ca4708320eac539888f07860754235843b078210bc1fa4d1b88322c8452d860d0e1a298c50580ab0152027c046808b00d2273c0478155029e0f0c0698d1b07024164082920b06da02c444589430bbd3496363870d14c62c8452d806d25b202bc054851d09961cc439587890bfa122c2928723075629cc50580ab013e023404589cf011e1e8437d8ba5093a07746928a4702aa053c1e18d330dde26443e780b101de1da45a8905904e20fbc49682131286294c5078fe09a672c841d58a730e1a0e9c035806900da006c37681050fe20e0443688ac9a4b1c345318b2114b61e845d281dd0d8e1bec24e84a509da1834046808b00d6023c0368d250dda29ac3f8880d0eca29dc52586a5041e297c39f8d329a4b1c345318b2114b61e845d281dd04061b1c37d849d060608e43068723075629cc50580ad0152027c4e786ef13221f3c0588a6f0ed2)) (q (ReplayFast.packedGroup 6 0x16bc17a89569a7b186c1d38d3b01c6314437c83729a170c8c533861b0e761fe47e886c90e564c4452d83a7013e273c1b08d0b0f421ee4458841903aa349492691c308e244fc42a866d0d89342e1918a670d921cac9888a5b174a32bc37d885710b24c2c24e85af059a09cc5e9c215125a2c764b884d28e7704d439d873d9b82293a39dca5b0646299c30d86c91416027c4e780e300221cec52b8caf0946184c3db87b91a151cee1918a670c36296c39d84ed0e7a365c82f473d89da296c191861b0de2213409a80af01521e843d18a6b0f2e32a428f876904e2417a39dca5b0646299c62e8a77074e1b2409a808d0116023c03684cb0e621cac18188050ff629ac39e84ed09b21cec82c89570f421e6498a879692af0c8c533861b01c60044505809f139e365c5d28213202e408447881cb1a791cf653386c9026a023c52b931325ae32ba39dc13509b2369a191c12f12ae295c5e98323149e2c743ae87590e76138453781350ea21cf409a80af01521d4428e8e01011a36041fb8267003607e40f78e229b030d3c5b54c959d6a176a39eca6f0de202340368491098e329400f8a6b1b02099a39dc73d0e76325258ec95714ae317453b80af01523c84415883514de29ac700933d19490c8e62e8a77163a20d43b88bd314b6038c307895714ae4ce41f08f210eba1d645258a6f042243d495e83731ae609ec24e82cf1112222c1a383230bba19b496e4f21826a30b258ec95714ae317453b86f1015e02a453586cb1e42292c3ae8b1d14de1e8c37d8e0126793cfe99485249e43255c7ec8a5697a7255c52b83a7011a022c0478bd314d63c8480d826304ba292c79f90591fb308443658c5d14ee02bc05691070dfa29bc3d0882b0eb221fa79fc6f1026a3cfc70b89909e7f12bc5c54f2192ae295c99c812f026a294c1ea8f21149e385c9414f21a66a33d61a183a297a7317453b883512ae295c1d3812f026a02340348bd3003a007c25784db1e1617d43a489d702021d741a7826697a7255c52b933916d60d045e98a5307aa4cd41d14b8b8bda3c842fa495798ba29dc67a8b8b14de16dc30c83a703aa0f9c361869112ae1e843d18a6b106a233c21d91b892af2e2c53785b703aa18641f386c30d221b1462e8a7719ea224c99c8a0b013e215c42f8df50ff20c9419588cf087611ac0c28f3f14a60e9491b84290216255a79fcb8b14de16dc0ea861907ce1b0c3488c5d14ee33d442b87f9119e10ec42f83251982292c36286f1026a01ac036825d0ea2132c8e191f5262e1fc267acb8b14de16dc30c8c5d14ee29cc3da8cf49c4f0d045b54cf590ae1fe446b8cf497174ce462e8a77025e1bc409a80ad015220ac5c588d114e60f9c79f8a4b0eb62c7461a8e2714a60e1c7ec8203054a31a41fa4fd99416027c4e787030dfa276c44c84a111121b3c21183a319a204245a84f3f9716317453b83e703aa234453986192672012413b813b027a09f40598211149e3cfc7ec8cbd18d229aa7ecc09f139e19bc33888eb123203aa79fc6191416027c4e780e10cd6415c44b4b8b98ba29dc415861909da4ce43788135015e02b4046806d110622043ad87a114960fa40248b8b0ea24d0c133801f03f2130c13e820f2682296c65784a31fb23cfa9a1c0ad015e317453b882b11061d6c52588810f424d0c37e86fb195e08442488a5b149e0d3c9a0534398ba29dc3658a6b08a200ba9a0c3a7268217b25c5c4cb00920fa430c9339074e09f427e82110922128c5278a5b09ce17b45c5934196d609e299cc70d14a60f5499c8a570c3208e409a93410ea21d2c26593430eb6292c11d823f009213fc27e85ab092e339c505809f139e042c0848b2ea68708e409a93410ea2132c3a5870d14a60f5499c8a570c321c8c378809f139e29bc2db876f04e213e4250934314d61e8c69f885710be4c2c1668303049e24e449b892f16b22524507821503a2278a9a1c239026a317453b93410ea20e9c047806d26861e843cb879909124c562a386a5262a1932985c6cf26154d16505809f25414d0e62e933914ae18643868a5314de16dc11c813526821d4426583d510ae0c0c27c84a1262d4a869508820a62f217c53b87710e46027c4e781d506561b0c36286911bea233c410843b136a4c5c235534198ba29dc99c8a570ff220ac41a8a6f14d64cfe2db8d8d8f46215a64ac13518ba29dc64a8a6f015e02a43a8883514d638046c68ca4a67b12442925339826a317453b8239192a29bc99c84e10e9a1d443ae87f9106a292c535827326771e8c42c501b826a317453b8c9514de406c05780a914d638046528491265d4ce609a8c5d14ee32545378d3f14d6406e41a901a992b20ac64a533786ba103a99ac10717914cce40c88b906024c42998c3a711614cbe270851ca65b1b2437d532b803a0402994c5230906131a991c12326454c9e16882d708e14c962b0855b0d894c8e36480ab0152027c046808b139e023c0a78155258e034c1f79059140e292c10891b120960dcc2af841d083e3ec2990c2cf065d4c7e470869b1bf54c761f68388a08b1a64822531b8d364c6622288baa62f06145ac4c5d8e1a3172988c6c90e5945de1ec9176a22707541f39112a61f1eac3658cff21031bf420c820307113e0632d8cbc9c7f07bc1184d6b8f7233424abc957165931761d38a53011a022c09a808f1c56) (q (ReplayFast.packedGroup 6 0x9e41918a4718be04d439d87ab14d6328c78687bf0f82219443686f116423fbc32a866b1e42296c75290ce9fdf09e439d87c10f7e1eac535813519463c341918a4718be2c84432886d0f321bc4035889b08320afc1a88231071d2c861918a471416027c046808b139e023c06980fd01de296c33592f90bba48ac6688fb91642297a7ecc323148e3b2462f813504f229cc537873b0f5629ac6518f0d10ca21b4378875b0eca0fc45338a57219e1b24790889b08324a5c52d8ba70946080c2f180d307213c8632a866b14b603f42fa4ec994e60234045808f20b229bc651873b07b6107c3d58f211d920844525876514ae1be43df87c10646027c4e7889b1d86240c5ac894f11e2333402590129d931efc3e08323013e273c764836b06e6226c47583470cd624640744f2184f229bc1ed88650646291c09a86090c2e295c3b2901d1496299c10889ff2646294a75ac2bf0f31328e39d8c5d14ee02bc05687a10f564b4443f473b9132107c7688a4e84f309e4768873a98bf182430683a7257e296a39fc0fd071d1cee539873b011a022c04792c884f31cfc13c8a56975f048c1e04279811e02340458baf20b209e452583a7115222b43d08419171509e6047808d01162ebc82c83a70646291c62f83ef14a60d0c651827914b63a9631285f084f3023c046808b20b20f6c13c8a6f06860e9c505809f139e3f8475288af083227fc1b68213041636b43db86f519a23ee44464ea586863f843d08dbb9a7a36b63068a0b013e273c06e8dad192a129424e894313fe1bf420d91869b5b0374505809f139e19a42ec87030df6084c10586cd169134f67f0860d1416027c4e78011140e0dbc7fc866923923342651c08f011a022c82c83db074e034c6514c5f811e02340458baf20b20f6c1d38c5f0e1a034c047808d01164164529834319473fbc1b64c5f8646291c0558c5e975f09e453783a7115222b43d08419175e292c1918a4707e202bc05680a919460e14152829b0eba08e45338c370d92132c37d84911a47188c28e4ca381560c8c52383f118bf02a43118156975f317453b83e5065a348a39fc27914de0e9c2db88a90f421cfc6608a4a97170f6c10891508e7f1bc41d388ad083201ac13c806d11521fc43d084ed0646291c05680a9011a022c047873f14b62e2c82c83db175e299c3b386c9174a1bec1018491054a0fbc5298343260617d25d7cc5d14ee0e9c456802f07f62daa5c5c73f14b60c8c52380ab01520fc46d6473f84f229bc1d388a90f421cfc5278957885e22b239fc4a30c2e16dc280873d89460c8c50589cf195e3f1c92086cf0d9a012c06e8ea484f31cf45338c5d14ee2ebc3ac8a57015a02bc41588810f42328c53586cb074e1bec65786fd0922296c13c85ec8e7b317453b8ca314d61b2c1d38323148e02bc054873d14ae22a43d086fb0dfa124413c851d0a4a132c3b287311496365c1218a4f14a6048c963473d98ba29dc6518a6b0d961bc41d388a90f421bec65784911716296a39dcc5d14ee1ed46dd8a6e8647317453b8c5f14e61cfc1918a670d921cec53786fd0f5629ac41287a1026a1e5c39e83e714e60234045806b00d2023c1b08439083e27fc5298cb506d6114432d8341119e297c32484108e7f1cec62f8a7303aa04d404f808d0116273c047873f11220d4482c821104260f6420f889f0cde19c44ab4d0b8cb62ca239fc73b14de317453b873f104a04d4047806d0f421e5c6858a4f1a7a151c700c3511e1534f609a85451b4d342e39d8c5f14e60f9c3df87c103aa027c4e78211083e3b0c4ab4ccd88d611c417b832e92af11ac2388b5905ee252c197473f98be29cc535873f0f56376a39fcc5f14e629ac3d586f10e7e0c8c53386c912ad317e39f873b14de0c8c53386c918ba29dc37883a71946234445487a112af1bec2488b8a8e7f0e9c52d860f0e7629bc62e8a7712ae0c8c53386c907ce328c5358d03015e02a46668a571a162e9437d827909221274292851d0eca132c5258731142e081c13a873f18bd342e62e8cbf14ed333652d873b14de317453b89570646299c3648caf197f1e84693495794e6296c335860f0e7629bc191812f18ba29dc09a809f139e023c65e8a6b104a33243d087c10f7e1e5c594869125f22d644c2924509da4c4c31385fe8e771cec5398db10646299c364873b14e61ed437d8491025e19543358a5b0bea04d403488911da2032408049378d861fe434888c68e770f9c1918a67074e1b2439d8937197e1cac3c4832314ce1b244ab86fa997f1cec1918a670c361bc41d3884d0d9202b405481d523462e9437d82030922255c39882390bea17b4069813d0c3e09d43b38ccc92af075430d91a8926f0e9c046808b011e416449b895703aa468a4abc08f011a022c82c873b0646299c30d83a7109a1b246cb8ba50df6292c10189570e6207548d4495789220c8c37883a7015a02a411c8cbf053d24de39d85d30646299c30d86c91416027c4e793110e563f444ab8d97174a1bec42b88592616084c23a85b70b5e0bd4253896712de24dc5a8890700ce09340868cfc92af0c8c533861b1fa21b243959311074e282c04f89cf0f421ee44588419225e0754692924d1dee162c0d7913f1bf633f4490839b022d1cee046808b011e296c39d87f91a1641644ab87a11a79255e1918a6726221b24657885710b2) (ReplayFast.packedGroup 6 0x29bc70d8e850f4e1ea430b806b14c616dc13c8491026a0234045808f08320dd45338c5d14961d5c38d915d040641644ff8a5304ba3b6427c4c5d9416027c4e7832d22b60f9423888010ffe0de60e68cec86eb185c0358a630b6e09e424881350ff61b448ad85010e5a08e41ba84b718ba22421baca4b0c2e106413c8491026a02b4054809f011a022c4e7808f14b622441bc834105360f0c1ba905918a23f849134e8594de16dc7428b7f14cd3a165378eff14e6386c1d388b10b6e01ac531813506f21c6c66092e69c3729bc2db8279092201ac531813506fa1c4453586171c361fe43fd84f91d0a299a77fc7a50e753b261af89909d57226c35f82d71d33496c9444e1b8f4236b468c8a6e9ac30dac1b98d51868e03a2641c0d506dd293e87f930684f309e40358a63026a1c643d08dad14de293c5338c831c123df45254c83949e299c09a806b14c609e438c8dad14de16dc3d0871d04060e9c05580a9011a022c047905910ae1fe43a4874b09ce07bc4c88f8f112230d41418341019a0324529814d0bea0f2c5238d7314b5293e09a806b14c609e438c8dad14de16dc1be8a6b0f422dfa1bec06b14c61e843ea8d5086ef0d5c22883b884f301ac5318135190629bc3b08753149636b413c83c307be0fa41e98a4f148e294c1a781231bee1c7c0f792b084f3320c5378dad00d6298c3a98a670ec2292c09a808d1ac2293c38f822504d209e46fb8a53048604d41bb81071be20e8a1bbc06b14c604d46d6871f015602a4448837d06ee05326fbc34f02460fb41de427980d6298c09a8dad0e3e080c523804904fa090c13c4d61990629bc6d6806b14c61d841b0806b14c604d438f8d61075536ee00d810096e72dcc2fa4dad80d6298c3d087df1aa31cec5394c838c2e16dc42683a71b5a1e846a88a7711aa22a453987a50f761ef46418a6a9b4f488482c4d519b5a1e841d3806b14c604d46d388b10e3e0de61018419026a0234045808f11220de46a890589b4f16dc30b8dad109a0e9c53988d70f4a1eec5358da71b3a1b0c33581d514b63e645234da7874e04d4046808b011e1a4446388cb0ff210ec42e8dbb14be192c2a28da720b20f6c20f92809b77196c34986970d8a074c9724d5193fe4bf2641c3a7026a0234045808f1aa21a4434a8c8314bd35468ed8a0b013e273c72586c3116e2d6492d8d509b5b16dc39d885710be29cc0358a630ff20e9c09a832d14961d5c53387fb14d61f543cc8eb320e536960358a63015a02a410f81f9053d366634c8c429a7b03f4651c3f10719317e310810098bb0d7c70d4bdd888248da590c2d3059e09ea39ec1f904cd01ae035870d14a509e6529813517f101ae39e8b210de201ac5ee8c5f087609e4527842f256a0d441c4832383e208c213ccc5d14ee09e459088d114de2f74525832d07a21cf41918a47026a02ac05483430422441c13d836f14d608e412180d314ce05340ab88350bf61d4262fcbdd14960f4439e8323148e02ac054808d0116023c62f9059068608441d08df706dd317e62e8a7704f22c841e888d114de2f74525832d08d210642378ce30e7a1bc41d38323148e282c04f806b18be3bfc45880d301fa1e8452d8cc11a92160c35d85dd1116172c7b14bdd96420f4439e8bdd047234f41cf92370682328c5278203085e0e2269ec73d164210ec6cc8a4f085e0d4469e83889b33317453b8279164210fc21e8bdd04720f4439e88d114de0e9c1918a47141602ac054809f139e0d0c1d18107029a034c503836d0832107422e8f4b188a22c25eec73d0de202b4054808d011601ac047829b0406328c5ee843b1a7a416411a8a1313fe0d7474c4d3d84062c841d3808d00d610bc1a8821d256a22c416087a1174a3692651cb21074e22241a186fd0f12293a5eec0a9015a1cf414d820305462c841e883a70646291c05583a1020e0534069836f149e10bc07e88b114b61e849208ba51b32295a39ec3c318ba29dc13c8b2111a229bc1918a47011a022c047873d14a60fb41f7835708a241645258211065a09ec11c8bae8e7b0f0c62e8a7704f22c844688a6f0de20e9c1918a471416027c035806d0e7a293c1f8842f149622c419687a10fe2217c42c8d150ee2160c2da8ce317ba4d14483824311de013413f4bdd98ba29dc13c8b2111a229bc1968893013e273c21e823f08d21b6c13b895b92b610a239ec39307861bc41b0834307e609c46518a5b1fc22f7439e8a571b5a1d745338d3d1b75309e613851c9a7b1b241a18c5d14ee09e45908fe111a229bc1918a47141602ac054809f139e1edc3dc8d3d11fe334406980dd029e041c1d191530492201447084d10e5536b605780a900da3cfa39ec60d04f2317453b8b2111a229bc191809f139e128c2db85010e7a43340254bdd8686317453b827916420f0c7f0860d07260d841f9827111a229bc191809f139e34f46d687b70f722d64478804b213e2f7452b4ca386860f0c1d38323148e328c20c9303215d328e5908c5d14ee09e41c9836107e60d0c1e188d114de0e9c1918a471416273c45887a1234a3b246518239051648dc755843f0836107422e90a110bd3b261918621148d328e59083a7116201ac13c8c5d14ee2c84468806d0de21fc43d083a7026a17b42f884910df61b2453388350ea2139c8994b2184f22c8442688d696433b245378a731fb2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a45b04b4180d22d025b2c06916c94d362e485cb16614d2e1b5836f0dfe06049a4c55f11fd4d1e1098ba505ae0daa9a2c759105a137c3a7534380d201ac00a8019002e01143a74d6787de359a9a0c7cf0f354cf6034867d0cf201ea0c9c1930be14b8636592e0a6730ba411a533587de3e22998c3d9225d4ca6034915711564c8e175838ea62f33ec5ac834514ad4c564648cb907811fce0348e3d0fe54c4e034822b22ba1c742ba92a2a60f1104588530391120e8a97ec6e30dba09aa953c069254d4bb64478b870dc2265a973c06916821e62972c5ff0c0e188c09652dd80d201ec5b385390c954126034801920914b5e03491570fbe396a68dc069077a1d3468d874aa5a7180c968c0c502594b2e229840f062a233a769c1c31da53e762558f9d0d854b2626785ab09fd4b1e447874d1e064ade18c8266a56719e432852ab888222f294bc069002a00644ef5291922a247a947c0690cfe1a048ab8ecca50701a494888a8a4d301a425e903d0e321c74702857705d601ea922c5990912151a8fdc01f0a820b025e0c75d178147d610f8f3aa3c30d7c1ae89b8a39321044674b439c22195c2e388031685470e3d28ab2a373070c89951a98ea61d2a720c6111c81468e0c08b58a30f1b2c67f87ab197a205437e928b030a0b4c8bbcb590d362cb28b6c43b183545360b48414a2972f8455a513989ba17fa89bc80d156533b63b28ceca26b054c0aa51338376193288ec6571555433e2d78856a19b090c1248214a13f1b443be505f8842415e1958468a03716cc25084f8a02f0bec49f8cd0a02718fc31b81a923f53fe641888c69fdf08e49884fdf9e362aca7ecc12701213ef60df80d0852b01a414a80529f6f164482d4119823202427d6d13d15693e7e16d83389f0f03040ad4f7b839a42827a5c2650e953cfe174840e9e733344790c93f05513c7e45d88b70c6e0c142c48caa9e1b15a42a44eff80ea1a3a76cc0691196346c4634ed1996a2aba707cad30c17128c3058e0e9d9301a400a91249d672b845589177150d143e55a91e115611426284850f0af12d2e2e4820b16953a462c88565067d3a1665486530c9606342b9868e9c4709641dc415383ae07640c7805102a5374e22b8dd29c371ab441d88c69ba720f44644dad8636211a6d2c069002e006400a89c69b0b1484291856d098d346e0df8b9499db01441514cb9863201aa628c12b0c0501ae034806a985301a43578f51002e0054943804300820f025e2c159082d2eae3da8d968a671bac2994b938ee23c7a422c7af22d9210e034818900f51a2e421809b10891a1e34380770d152dce444926894e71854628402d805200b24a1c029128529be01d8f9e8a6714cc95b4a67911e3a42531c9f51f59296e36592b294af0f5c7c34a538fc24472525c60b1f6d291e417928e93ef029c4fb4a0b807a44d24e7c6e91e71264637692aa91b711dc8a5473b86ae4532386c6e11ef50df62cc9312826b1c2c9654105819644e2057c6e5226d02b629085930a4902ae0348017002a00644d3409f9756023e03480150032005c51f406d80d230a2035c0171fbd01a6768806d14ae01ac531813500d21d8c3af875514963d645378a67065a0df43868a53048609ec101871f092212f428c89ce811b08bc38f40698e1a01a2045c66d0bb901a60368a5700d2022c52d8623013d022e047808d01163b4482c8a53078a0d0c39d8a7300da295c0358a63026a12f446d8b730e3902a685b836e813f3b441fa8a47011e0234045905914a60f140348609068601ac5318135015a02a40718d7304061c741528491013e292a034c06d14ae02bc054852309c201ac531806d14ae2f1405780a90a4a12444e78a53011e02340458ed120b20f142588343015a02ac0348a0b07ea26440a780d3020a0dbc00d820325a5264609a811d1322369444849cf811e02340458ed120b2294c1e28a5b0c1a292c1f9809f25da2e4a39dc73b0f42273c52d866b011e02340458ed119d9282e0358a6300da295c3b180ad015202341518d1b04dd273e0368a5700d6298c09a8c3c813f023c046808b1da24164505809f139e177c2f1888b0cd219b47de836e94ef38741dc437d8f420df465c885894d7006c1128e22874f107c4ff427981a6178a036ca6b14e629dc0368dad00d6298c09a80af015a0234045808f11220d0413c887f0ec21d4c5258a6707ca1c345298243073e10ec4678dd306a233b213cca77026a13b413c889106820e9c0368dad00d6298c046808b011e1fe44158d85104a299c627872d1af6223470d8865117e1c6c303864b03e6033452f89910b8e12dc52d4e1b80da36b40358a63026a02bc05688850ec2292c12192fc94ef29ac0368dad026a02bc0568a7711a622043fc88b908824bf26d3c98d165929ae0368dad14d629dc1d38d2694d701b46d68a6b074e237a535c06b14c601b409a808d0116023c82c8a6b0ec21d4c5258a671afa294c2208c5d848648da535c06b14c601b46d681350e36080c09a83a71afa22c4529841913fd0eae46a88a886eb0d74448406d80da04d4448835d18b901b670d837514d60eac13c84ed026a01b426084851d661e721d5cda706ba0eaa6d3ce1b026a0234045808f18ba296c1d388b1112229cc1a88da699db32d482c4c5d84f201ac5318135096e3b2444843759c3629bc77f8a732662) (ReplayFast.packedGroup 6 0x3bb43258535003e44e426154819e462c4aa3fd47b117151f6a3688b90dfe51ee57c880d15ed51a600f86a9167a14d42cc9468a8f32c4ca358ae89ddb515c7765475a8ea2ae2a38d471162551de37f8afca8eb2a946c98afea8e70ce46da5471954a2bfc79491b1157151be5888b031a0e2c22a36cd8315f21b4457b546b8cd6176aa34c4c328cf14642ff546596122a8457d91191569518e37488909ddb32a47765461961e2c2c69f8afca8bf0e241c783f10205517636586fea8b70ffc458545986860e7aa2bc6e306e951561a18b6ea8a72c3c5858ca515f9514655a8ab3194a2abaa27c43300f527ae2b684c0815f27ac40187fd015e269aa26d3c9250e02ac00a8da5134625944c78035112e226c6098ebb26661efc16b8b5aa33f467c4d1544b80f614f479a544986a21e643e88ecf229b4a9c8a65447837e06e420b5445862e116aa21c21107ae09f2a20c6dd0c0a180ca1fc59f19c150f60e586bf035a04eaa1dc2412873204439653c9802e4f22a1bc4a31a062d2e5d38b690bc62d2c2ed4b47886a2d1a91cc351247150d66c58d7b0ca14e3e9c7838ea86719ec81788a90faa30140c581952863362c3288d7b0be950be440887b06120b6c3b08338a85b1d84989542b8d5a1abc9435429911e0e329ecc6dd04ae4f62a13c6dd0e921d443ab8266973f087c5cf54258c424afaa11c621282203f42f885731c7a455ca10c2270721507e2ff860309d20484764522783a60754913541d91e2012aa0dc96108953dee7bd846ea8331d443a786dd0edd505e08e8606a82b1b743ab874aa8270f947c5541181fa46029cbc4e1272d50263579408a81f25d45e486af0d5a3b2294ac759252950363a8939b17b1502e4689378a8131ab403554078cb632d2a02c11b07f1500e0de8357082e3b4c16f82c09e332a3478c8b0e9dd74fa435786ad1dd6230c45f93e51852223c04753e58d5e1ab4a01826527ca223c1ac93eb0ea14f9613283c127ca17f44e7540386b600541328d5a9dd74fa435686af1dd604a41ad801508ae4c52775ccef27d21a9435686af0d221fe4420882b106a23145ce8cb91ea230a477590592092008444789c10e9a441c4d18755137e36742db865518ca215c6d287a111514fa6a0193e92801500e00d8e292806115c22c93b0a80738a41ad88cf0e8e356a9f4d403119e4fa472893eb0c0d500e22b845911823bac9d89403012a1b9c9f883b70ea1500e89293aaa803114446553ff82de02aa9fec41706220f029fdc833006144e630f9138a7f3253c66653f783aa107c59c8ccca7eb09641e053f38be6381408053e79c521abc9f353f18032138c9c953ef8f4a2cda9f6c6152225358e3ae825d09c234d459d874f27ca4fa46b153eb89ce01129f4c12b27294f9e71486ad00294f968da83c11ab64e549f1d39b1fa601028dac45923694f8620f846aa7bf13a4723844d089e4eaa9e5d3c727954f761fc83bca7b732e43a64b258dba2c929ecc7570e994f5e5de88fea7ab2f249e9c12927354f464ba861f0b2a3c129e7c30d11014f363d18d48a797070c2d1831b2793005400c89c2a78f168c0e1831b002d4f165a8849501d54f0e5218327050140c60e79030a78320e441b8ec8a77f20b44178ec8a77b220c43d82e706714eee49888fea7731abc09587470c0d4ede20c8bd6a76b0d3c1f58e52a7671e946a453b189ce13a400a80449dd7098c3748017107e3baa9d7c65716514eb61a783eb27194eae9a1808f0e6e181a9d4c7a510b14e9e13290050c0d4e960598116a747034c09b53a185460a84171833aa73f0d3c1f58e22a73b3ab444d539b8dd21b9c0204e1f87d2387a9ccc74b04ca027a9cbc75d0e9d4e5641f88411d914e4e7a886069a631834698538f86aa0d4c4e15205902a4812453c8a7271d4e4621788df271f0e2c07c8c1ea71b09741de538b8cc218fa9c4c87710da0bba93ec239048637dc56052138c9a192c0b4853d00f541c620f921308d62cdc65a82d124fa05fc8384ecb88623b2a9c3c3eb069e4a8a9c2c3e707a229f29c1c3e715114de66539379270322ac454868322ad4dfe10f871ca6fb0cb486f537b915a22a49bcc7e522ad4dde404911aa6eb0aec00b5373908223229b8c415037605ca9b7c40f082a11540b9536d91624dae2199369886201ea9b3c8ad11524d962198c04a6c714a45ad5361a6b6329c9afc4311c794d760869152a6b723449495359871236541c74cab9172304c6554d1d85ae3472521c2d314854d5e1e68349047647429aac17300f606ec21893538566103a9a8c827105200529a7d34f0dd61bb44cb534f8f2e1e7418a882720912d760788ea480d301a45ae529980d24a62951c06925454aa603492a8a52701a494952a580d24a92007c069001d459e0349166a2af01a48ab512580d24492602c0691809455603491549d9b01a4766514980d2452264bc069192d30260348c089c9b01a4726502f80d240ba802c06920093cf60348f3c993701a464d4f3780d23cda7a6c0691e993cd60348f34802f01a400b401580d2005200cc06900313d460348f509c7b01a471e47ef80d21fba723c0691c8d39660348e589d9f01a47674d6580d23592506c0691419329e0348ca6983f01a460f4b6780d22d9a5cec06917392e860348ba080a701a4029405580d201525cac069172901ee034807a96c3)) (q (ReplayFast.packedGroup 6 0x3c24284832952055c2438491038645b4a4d8b2b104e00620abc45308aa006435488310b49003e32791cd001e4cf40ab878f2a461c1c25e875723161c54383830d07f62242a91c64f001e055c2b9878f2a42473424891090cf619549e5933d2a0e0c6c7aa86430bfd54863b0876509854f3e9e78da48f1f193c8e6878f2a3f1c1ca894d8b8386362aa89c89106be0d74796478f8c9e003c0ab86550cf6544c3c784910ed24f2c372809d08b622441af835d01211e3e1ab878f2a3b1c1c448478f86ae12443b488910d8e1b943c7551b9eae535445c88bb1826225c44d9137084e515434d951aa8ab2c0454f94551589546e5dc87b1102a298aa4ccacb15720d0ca4c55138c9e003c33d95130ea612f43838157239a234ca8c918b9afa541c8c5845aaa33026ca5d9132aa2f1bfc4d15515820a1802a89c64f0ae6130c28b910902ae003c33d91cd11a644cca83551186ba08caa87c79d0f32150c3fc88b92791541ea83845b037e070c3005507889e17fc35194c3802e530a0abc64f001e19ec8e684552a0e055c3b088d72a171a94a438b95118d055e228864f239a003c22a95070e0e12f402b867d03ae17ac2b9871513f60fcc0ab950aaa1b32d48f0550b8d4a22442e28602aa0f193c8e685732212521aa80c8250f31521e35285fe93f70d444fd400f8c9e47346298c8b0e0e1c5428387550ec61d7ca43800ea9f3526c15b87990f3a150c424400f98a6003ca80949b29f2541c2a1879d2a13102c3295507a9361804a82c1bf1d9154066be95012a072d9c21888d5205d540632a94f1291953fe56287a5158d53c665a94f0801f15cc1a894e90d1e235400754fd96ce10c48175487a90e193aa7dc7fb1a910fee20383fb05dd521e3529486a9f3190c3cb85a3109147362f291cca9ef22ec56d8d9d162153d63518016a9e70d4c1aa8f2ca9d72b8ca758ae8a9e32ad46588ab2a9df1fe43a854ed871e0e241f68102a9d72ee457054e9832e06641c754c587d65312a43cc8b239a521aa73c201012553961f694c4a9c7271c01094df99622702a6ec5a300314f3e4d18db100414f2ea4f889728a544ce18d93ce9e3b006400b80151e393746363875128d9362e04c81bb1af6194a5c0d49f112d1e3ea4f88971701193e21d8d8b0c9e1e3c383949b1ba212dc8dc93cb2266536c63053cba2662316462879922b3101c44851338c9a102463b4dd18c9e1e3c383949b1b1610ec6e891330386536c8ac84b118c1456689981c30c9e1e3c383949b1ba2362c21d94d122b144ce6e8864f0f1e1c1ca4d8d8b0876368c5b8864b226602544e194d10eaa1d7c0558be1004137463c787070c9e3744462923d8f32101c63b4dd18c9e362c6d18b7129b127ee953838e8f1f37449e591b90f1e27eca6d864f1b1610ec91e84af18c148f68dc843b21a24566a7085a3003253726e8c6a50f1d27ee9e591b90c9e362c18d844d29be538486885190a0e2d742f892d117651e3e9e591b90c9e362c21d84911b462dc4909864d0c96024c4d18095056e0ffc86888b10a32145c6d2878f1ba21e64363915913f5374691e89c28f1f362c3278b711b46024c04a91b90c9a0ffc4588da5008a146490982b70086192c24889f301561b246e8878f118e45668ac86ff0f6a080c9c480209ba3368c04991b9012a010c02289f301561b242488799104a374401053cb8c9e10ec654864b29c2231463793caa9c31e6c2058650a9bf0c6c5958092a9bb005463054d9808252ce0228bd8a90701043004eef9dde00524fdc019002a1bfc37d87b5004222043b2831f132e084482c92bf13f5318660d89c28c9f362ca41871518c21c1ca59864f29b2116a630c09b06260c346bd92d50ca2024c1ff8169096a3182a6dc0150b364b52a6cc7071af9535e5b894c90c9553565858ac9160a0ed45514eb1913619ac75854d396262c3457492db162140ce8198ab8a9a3159c24284c0a99f3b246278606a9671a94a594c6185de01ea4eacc6113a9533658687a51621193e04c8d7b0c9d52ce448864d0c96033ca6454839b1650d40b894c90c960ffc45891b908761244a599482a997234c4408766a967114c59e8019296553266bd84850129531e95f85f125a203dc9f58604a98b0d3c1c65137a26e2ac2a61c6a30032005479651198f564462a60cb0b297f203458254bd87e20e2aa5dc5170ada1702a5ccaff161a1b2ca3a54b7802a0082a5ac9c11346329401054b39b4a3c764e08f1d134552c6a368b811dfa1bec6648ade97032bf45858b81161d52be77e8898a95b2b543088ae2a953145c2b684c8a94f15b444054a58a0e120c2624d8b9b1646e400b94a5294e52a2a52c6e30e2a5292a55c41f155d52a6a1a83ff1162362c6bd864b0d2246e400b845308761244a34549f9dfa527c57e54a78dda526aa52c35d062e528e15c8200a943114c22a8016a93f2c2c3d18b0ea93b2bfc5868ca51621526e18d83130f3152665528ab907be525e5528b0716de2b2aa3ed46d28f952563068ae8a8fb1bfca3e8afe8c9f070c0dd864ea92714642f854918ea207e4448548f95c61b44570548d961e2c2c5518ac9160a522e3fd86d11ae1522628c94878a0e17faa42c66b15bd520e3489469917652026c5c35d170e362a776c6ff17262acc1088a9e9b17362c1ff88b11dda166c4c8849128d245b68b694809ddb) (q (ReplayFast.packedGroup 6 0x2a9459a8ab88c9f26e44d189970c9e2702ac0c287063951dea3b8aa2aaa726e44d189c70042265c3da8fc6a17b42f46fd5519961e1ff4589551791724c1e9838ac6a8ff1104561523195a633c455d4e83ab022b92699cb091a662a7a515c2bf082d21e6007835110f228ac2b985eb267a4a9c74189fa9e3b2b04220947e9457237c43c8351001e124451585190bd23c7486884c329ba4acc96a80790ada545c5b5952d012648c44e355178d220d443b5951928da554c101821d2a2d554e3b58691071a0a5c35294cb19125202a8cc3511322011402089a3134e1b2437f8203071e10143cd8bd929ef1fe4a63c8b713854d4ea3492c915fa517458552c9888253da78ec7151b2b12fc4fd4a2b91be21e400784910be203fc07b8a2b1b2a4b24868907f26a61d6ca9295130dd2024c78e535390f217c407f800f11be28ac6ca80f72592434483f876f276a54b4a6352c986a2124425c92a700f6103c60c82b3056e0abc0b78f1d938e025478e4d958e2a12fc3ab8e3b1b2a4aa2515c8790be203dc79688790922003c46f92bf0be203fc07b80d314564b242b3864b097201543b5907f26a61a8ca8c52c986a24a9c03d840f05660adcac989a294574d4c1a887070e2a12f425f87611e7a4aa478492a705860f0c20782b3056e26fc01a8965131e271ca6b89ab134e265c4e086910da2012409c90eb259250ec515813ca6a70d4424895530ece12e4aca92a726a601eaaa9c351097a12fc953807b081e0adc15989bf138e269c0108e2d138154661a8821d002e0ae41298335081e0e0414d4c538d2237ba43cc00f10f215cc6298c8b254e1d543af8c1902e2561a43cc35110f21464a8e84c4a9630e3c0a58388a94b19ac5714879aa3e1314007958525aa237c43c87592a5a27bc4d1802123be271a43cd51f098e153c46f84c5001e561496a8351092252c43b2955313225294325907f0d221a8c00b82b9081e1064a4095972a3221e2acbd47b116d212e4259472a94b547ca529486aaa727bc4cb89a70126268c01a898f138e025404886c90c1a19acaa986ff0b92172c01685e30302226aa58d51f11be003cac292d5092256544c894b0ab2b024c04a80912a81564e4e08b93138d56469998b5aa947528c00b558f8ff222dc9e4558d904a512aac5c991012a56263cb95451091561e38a83510ec612ec95389fb081e30640b4884329da0adc15989971382269c010948b13a556161a8856719524a9c38a840f183227ec0b88843056e0acca64519f81260254048919eab072a446b88aa6ab0319ac587557f8cd62c12abed4871cd21684275557b916e43e43488be2aaf30f94551487990f22c2aabbc06b1d920efaabac59f09d555ce069838e8197032c02051c3a3862ad2ab8c90d1bf555be07d85f0aadb041430352658a864992931c54324c555aea678e2911220d64049556987b62ae2ab3c3db20e155961a783eb0711558e353864ca9cf1e6465c94e7109155865818bbb1611557e32686510d5235eaaaec05507ea0a6aaadc85d05a2215aaaccd331539555e2758bd897d7235c5f5555587e60532aa9c0171b4a51ac4f74dbd95c22af46de8a96aaa34eec10a554f8bbe060c2ed554d865a2a6aaa5c08f139e28faaa4c0c50081551e1fb8a32aa8b1e5c18a879ca33f00546d280ab002e467c9e44f55907a3d52aa1c2530401550600a8da50156005c4d180210f6a4cb2a9fc1d7201554f66c5876682db05b4048553b9082096c3a85539a93e2264a295537958244f4563553587160a4c1c755338d225274a98c3fb116d54be46b88c8aa5b0d4ca31552b8b3a35ea9bac6ed26ea1e62a91d07f0a7a025ca94864d03820344a919472aa53058c0b6952300f550161e083b9280a0102a93c605112204a43768040aa4b43443b588231ad1548e7f28090aa332e4ca5fd4bf116d53de5608ac51e8a3c6aa6ed0d1098615cc325547784222ada6c5c5190a0e521a43cd23f15c5193e108945c87f70fec40187fd16010fee581880d1611055e1a89510801f193c2b9800f090a120ca6e8d8b07f61c54258815716ce10c48179211003221e42e188d5231751dc46085a490f3003ca6e8d8b07f61c54327815716ce10c4908801909061214351887882af003c1fd84b7096253746c584850c9e15cc0ab918aa4230c4c18682eea317195421d868f02d2194c348947729ed21e6329840b07fe0bbc43c918a82af0fec3a9864f0ae6003c242848329ba362c25b81570ec21c5400f843b0d1e01d40b481970332194c4fd8691242222eca4c5211889a0d5c908415788a6055c00c859522db194c0c6868e87f7003ca6e864f0caa12441fd916d0cf64f2aa6ec487090a1e74a4d8b2b0816194c0e194dca2db193c2b984c90a320fec007848322da521ca3ecb6708622354455516d801e362c32785730992146424184910bfe45b4a3bc4530d5200621fdc00f090e121432783fb267a541c32783fb0cf6124432a800f090a120c99e84af1b1651dc2438d7d11a6546422d547788a6055c00c887910ea165461786530ed651b420583ff05de080c11394770dfe3b421fdc00f090e121432783fb16ce51f4a83c2b70f3951f61fd864f16ce15cc26487590a3252a40078483090a124421881572a0e10ec189830d28fa0bba1fdc3fb1d0951f6101947ca3174e24177913310ce1e3e2d2801887f7) (ReplayFast.packedGroup 6 0xccc43c82ee8e7b006451f82db081e0d5c39e959a895b02bc242865120fe121c28b864f02d2003c644835110ce12b403d92a7081e0abc16d8a3f0031219e1a88691001e12443b586a300320cd443c840f254e219cad74c89815e1214328907f090e145c327849119121d94a5c86912a71322605784850ca241fc24385170c9e1a44248876b29021a8c00c94bb066a364251fc5950b4622024d5d5af28d222dca3f880d115f32045624879855e0c54a53807a90cf15b46c8464f82d21c5425a807b0d460064157833305de100ca8e4517a0fe4994aa28018815f3b94327800f0922219c0578c890a2e21e44578b3525aa194483f8093012a10143cd8849117e22a4aa048af892253d42b3936b19123cec5c6959490f3193c0578517001e3b944338c89092221e459a88b125aa565243cc64f015e145c0078ee510ce3224248926510f24b54ac48797117e22bcaca48799dca193c0578517001e219c64484910c9222c4208835f2b29145e0078ee510ce322434889ab0a2e54842b392d50ca210143cd87f9104a531a28bc9ab001e3b944338c89015e193c43c876b0a2e28fa644c9910c9228aa51fc419147e223c59a92d51372010c020899713460f0410889ff13a52cd644786491c8528fe24894f50ace4daca7b94f50c921a446448417056e0af43c9807b032a2cd4a9194da935702bc43386911dca193c43c800f0922364c4d5952100ee01e42a7856725aa41fc45889b90086010404989a7138e268c04a8a3f0d921bec3e08e75111e0f044e9950f0d4a270aa87c343131e259401a8c43266648049a7c9071d86334273ad58d2b1e512a6c9c35d1ce926ae05788671dca21e4007849113561b1c447840f08223b4c3ca8171269e26e46c989a29357193c05788671dca21e40078491135653de5c68b3493571a4424895a30c9210441af8b34815f219c772864f001e1c1c38a9265015e1d844d594f50ace1a9479dd4f50c9228ac932869125f6105c15b82bd00f60654a738f3b29b5539e4d380211aee270a97dc35f0802024c97d49ab93561a94224c6912b121924ad28410815f1c5438388671dca193c43c800f29ce41cc057875f089226ae1ae82bf1d160802224d2650d4a13ac34895a30c925344208835f06ae4784020803512ca263c4d38997138626fc4e389d318c2090c2248447116e205c4838f2d17de18244d590eb041a387aa73c70710ce3b9400780af29ce53d43248a2b0d2231dc644c35f0802270c6448798a9eb1944202879ca9cf1c1c4128799080231da057c70710ce3b94327800f24ca1a94ac48649015e28ae1ae8a2a9e7707040684b8d8d560d7c0b8921529b5219e772864f001e12445b8864b0c9a484cad685670a8605bc15b94f510ce54845c6840f06ba024caa04b8d856e05bc5b88b8d05d23ceca7386ed233d3cee0b7929d2a81219ea7a88791dca484c15b864d02de192c2a1864f001e12443b48f3b081e315c0ab886705dd3cee5b88b8d05d22cd43768f4d1e76005a59ac9b91346269c59a8996a9eb3b9490982b70c9a05bc32585430c9e1c1c38a94f50ec653dc1778331299d53de5c68890a9eb3b9490982b716e2003ca7a840f06ba5662a7acee50c96150c326816f24260adc383879919721c54ad68b710c9e10645c69587138e53d425e923f13dd53d604980450e0e1e643b688251386543c220956b13a551c619c88809dcb54cc77294f7001e557c7e2865120fe51c4a9e8765098a22c48b3840510ca21dcad994f49b4f44dc18295b5101a28d43e384451b4d56d651883db088a241c531894903a63332ad9c253063954f6aaf86910c9e54f4a7b8879092252e4a3688b72b2e44dc37f82112b632a744068a9ea8e3557c7e2907f1dca0d740079471081e0ae4a7a5471aa6651c4a90807910f2557c7e295b10ca156be57f8b0d17262c4aa38d53d29ee21e4aaf864f28da51c434884912a71557ea99953d1dca0d74a7b800f29ba192cad785172a560acc207843105ca36d2a9cd46d2b2e3bb4a3b86feaa67193ca7b953d1dca003c24895332a7154f677294f7001e557c0b7953d2b661d948688b3d002e20cc15c8253066a0c72ad9d4f70c9e362c3b5553da9ee193ca9e553986ba1244a9c95aeab6305a421c510d86864432ad7c64b0c9a159c0b4807aab4f110456254f78e0e0dd4772c64f29ae1a447e292d5134e27043528def138528fe020804307860f2c1df89d28c9f003c3278ee5013a569ca7b8a3f06ba0afc00b952582de105aa7bc7590eb6549251fc64f147e1b94a7b80af2b5b484caa9c431116153de3278a3f2b4e1b94aa9875d21a2537496a87970d2253daaa9c64f147e569c37288790922554c057c691015e56ae1af8890aaa72dc4aa955a78c9e569c1ae8c76ab4f193c51f87532b421a44ad355a999024a1aad3cc772b4b0d7c057c021138602bc45b55a3a5aa53dc3cb55a196e2566602294b58082181a51fc00f106a39a2327ca3f296a1d64a6e90d120fe21e43ad92d50c9e130c03c82372b31567e57c8ab3153e2b1410889fe8c9f124432754b5947e50d40b894b52b3b1ba41ba559b8b3e168c3a855398566103c20c84312a7152d624894b4ab331a8cac9c35d0dd2528c1308016947f1c1c3a98755147e50d2ac3c2b3040128fe0b8889108060d7445889bf147e00844e089c70ff21e9468c558595fe)))) (q (q (ReplayFast.packedGroup 6 0x3aeca6a8ab11d862c0432a933d112e3fb416187b12b0e546aaded1810c42034c1b782030e3e55b63278602815f5354007956d20f2132c2fa8655015e226aadbd5b71b2335f437086e31b2256ee714884aab6f56ec5dc95b708760d7c0b88b7122c24cf2addcf572b732b14559844128a956de87c8bb9099610ec425871f143e56bcab686210bfd56be326841305d24cf2ad6cb69099a29baad2c4ef0d89568e1da89c0ab3708141a2823d03d9565629f8094ab1f14fc00c4eff80f23bfaa34c60d28d1561e2238a62ab0353a4a7654e7a9ce2ba26e2c75f0ec2003c6e28b710c961934293837d02d256042b2871f1097193c3034565845a089403d85350a721594049884aab03181c2ff86090c4e048c9188ae91626539e9108ab8a4635554a3f94d529ea22d40d795a70da248c487c8d070f0a1df401e84cf099a54f418081e505960aa462689450112539c4734dc58ebe1d840078dc506a2224437086e30e1253a43478079299e05c4a86c64f008a181a6e2c6551b8a13045894dc591a63714a86843b2aab3d64a54550d86ae3bd4208840f031a1a3c03c856f285e0c541608e8b24a9371677a86551eb25354a5494f52a72226c44b843b28fe22d40d786d1246202bc3d88d07007a132c26784cd2a7a0c0430386171b8a193c626955506ba543438f822f091e14e477f55559b8a18a4208840f0c8e0a9c2478785008214bc0ed898112220034a73d24914a1533e3298569254e532660c841506260b02a54c8b9226e52a45dc8a65146227d48388b04a95329a451a89f920e22c2aa33cb0515462b2462e8ab6a7130ba421c51cd9372274c4d38c5d132d36461be8c55008902be87c947f015d26ae17484128c9f1b843718040898332d455c40af8c9e22e2007c9ab015e15cc8e6867b098236444d5800f095a4734057867b1d02233ca95883f23921d54645916d803205bc3294d91815e473433d89ab0ae65324260d109098132a656d922316211e3ea9c8b0a8983519c26444ada9ce1304057857309921464884948729ce130465480af0ae6131c4d5916d0ca62d9ca5492d92212003c218950702de1e3c3b4868b0b4a006419884ac8f1f539c2608ca9015e15cc26389ab22da194c0b78b6708621324a549109001e1d9445588650f1e36428b6d4e7098226ac7424d8b80ae5552383d1572961130626089ab291113066c580af16ce53249c487150e0e1bc4a7389ab0ae6195400784c10eda11cc24194d10ca605bc1618431112612443148bd9290e35f444881070c12233c1a08351081a1fe4177831f0662533c2bd916d2b02488c5695581962a2fa442c885d2202156cab585db0bc6221c3969581030205ec23855819206019c4a289af13020bec3e4852f0f0955ae2db8acca2db29b44fe8a3915ca2c0c55a8ac7162a3f8473c913119c63fd26c5d4c91b16539c4d580af0ae653448b654c9a71202bca8191cd935602bc2b9800f2ad601ec0b4819908220d741af8653299215148e68f2caad702bca7385731dfd557e5898b0f160a388456453898e2a539c4d580af0ae61d7ca6884c10906194c0c6816f00f6557c218902f10ea21943c79388aabf539c05785730ebe53444d5916caa8b0604668553d952e090c55e5539996a2aca932c9fb06a20b749325533904a2caaa91c6d10e614beea8382b70c8e150ca7b916125f6104aa73c0af0bca26ac2b994e7221217faa8fc61715a953d677288ae8f1f0abc3c754e7815e179425b951ea9070114a4154d386fa17faa5dc5b715b12e2654b8ae315be441c55549ab801e02bc32289ab16ce539c5c494c6947f0c5451f4b8988622e224d5c9ab29ea539c05786450d2215cc007868f033252ec35294c7090e120ca69841306220c543a89530a9771a8ca5d94e7298e02bc2b989ab0d1e0664322800f0d4a104c18483151b69543e0d09288a79732f45594e4396522a324d5c0af0cf6539c25b94f50caa12449e5800f015e191499e916106ae19ec2f294e7096e53d424186910922521c4d588d31c8553d6a738487015e190caa294c6a9cf02bc00785730d2253d426384c12a3a1d7c3aa835f06ba1a94a7354f58c8a473499e94f729ea4582a7bc35d0566105aa7ac35f1e59531e35186a700313f7e3358abc84673f7c78d8fc7153d02be05784850466192aa53cfe70771390e24384830d461a9ca5d8e43003151a630b8acc846702bc24286510466121c458840311214da65558211152d4d4e45884b326d14b265598ae322262a22772c8b711762034a3f42338d4a08ca6c8cee5271108ce0578485090e145c348849104663644a298f231afa2c62932d2a7081d3b960ab840e9b23121c25b8d7d29a61a4458cc8bb115e3504983423391a608ca51fc3110ea121e66408ac08e7b096418e464fa26e203420f8b04895b0abcac082ee846702bc24284870a2e19440b4907f0906003c256875b04660d4432792a7085615b4721873c90cf0f4458c473d80320ce451f464f890e103c327830910f1193e00f873d058108ce256875b015e1214328907f0c9e05a400782331de612b4057848520fe19440b484870a2e193c3ad800f04661a8c00c882f080a1a44248807b05ca0c74132946929024b249a9947715f908ce00f8233090e120c433807b0ada35f46c88e43905e220418587509b23007c00c8c8984ce566a433c4870e7a) (ReplayFast.packedGroup 6 0x2126a2a8ab2889308bc17482e3143e103c4d5835702de3cfa206c53f09c61692057c00f015e103436f88491cd638744e18eb124c61124a4d81c32791212636f835d13220afc658853d0a861e64111807b109205a4a4d8a2a9cd710346ef840d0dbe02bc73a92632b12190c2a284492936070c05594db002e39ac0104449a4c656242a286490c8614f45158f3b089139d620686df015e003c8f88e1d1d6239d44e3958b160a2c3c15f82230a7a200c909807b117210ec4374e75801e02bc20691f10dbe3874758958b1cea14f42a182bf04461e64909807b1092526c4374eb186be05c4ab68b710ca653e4a4d853d0a8601ec93880149ceb003c70e89b9012a024c4248799056e48349094e1d8a8a123c3cb85a12b1132c64c882bf0402150c3cc831910911036057840d1626387437086e313862c1c58686d1299a2c446588f270caa149c96a4e1d8d162ae4007871f04562a945868b0716221fec36894cd140a29d46588eaf1e4e1dfc851872d030a154c80b468b961a2c1c58887fb0da253345028a7519623abc8fb8f270efe06142a98903128a0bec5aa4539960e2c3436894cd162232c467b8f26881b02bc20685391d620d443454539815e3ac4206800f0e3e02bc1fd8e1d0a71318699e85f4979b0d440b894cf16e114e6115876d044a0d44ab684d7045a0fec5e6864d0c9605a40b7807b0a72265c4d389c101261b441608d71081e274c1bf9576979b0d44ab68655299e191c1a8876d1afa523444d8419081e0b0451d8092881b02bc2068eb1111e1a2e1fd868b1c3a55b2345c6e30dc25432206c0af07f63ac470e8c610ec602bc00788910e3e08a4148828706ae103432686530ad201ec43782a71cea557a206c35f06ba1a2c0b4816f081a01ec18e95710a722f3400c55878c9a192c0b4853900f555c604a8564a53f2c2c6d48b0e99ef195467b4e7587f622e498395a728fe1b443d2877e98c302bc1fd8e7518c2223c94f8eb12adb05c45b891610822194c99e81992a1f15a4347529f8dc61b8444786c70c9e269c0218997078235c49424eb18d2254c2630c0af1cea003c630816f0e3e287c4d5835d082d39d61fd8e1c98c3318400780af0eda39d4117835d0036287c207841703164a2420c8eb0a5134cf48bcc5f522f217b2758ceb11afa523273aca1f07f61a2c17182e9044639d279fc26b063a006273ace1d081e0d7c1ab826b063a135c00c90490156568c94344d789ae0252630c00f0e3d28ee26c848e815f003c3b080af1476377c36f83dd21ca4f240b78c61145626ac38f4c618876113ca4c49ab943e26ac1174a3b9e7e02bc36f8761001e28ec38f822d044a1a9c34886df21ca0f7400c801518c210ec73a8169085a306251dc6df147639ec3cc5271837e49c279fc0af1bbe3cfa938c19701a13cfe79f80aea3a70d5c94f50e59052474a7ced49b1d393cfe3af8761001e3cfc36f83dd0e3e287c3cc87f91052387450f95af1eaf05bc2b24f3f8ebe1d8400786df0e3e0f7450f87990ff220a445c843b0aca05bc3268ef5082536d679f822e93930df4303456580323b244e443dd8a8649c2057c3dd0ebe2b6c3b08b0d015e003c7ab85d3160e1b445898aa51482281453a86910de218a435186a72792185c1788f9521ca2b2c1e982430e5e302c2c684cd0ff21594a088a8f00923e7413f85a7063e36d2872c3571afa113437086e3138605c473e8d5aa073195499e889b0d7e0b0ca874f57960e2a943688ae9292a50ec5898a41140a29d4348866b1136225c35f87b3039a4a226e2c42521c90f7605786910ebe1d8400786a30d4e0f741a88dc528223c24a0885d30d221bc445b88bb1ed20c147ab8813101a28c44fa8b05153a2b4c5438e4b1f2a0fa40248e99209a3e742fa8a6301a61ecc09e86bb112d3d5e3488f69146a27e45858ad51d3217d407b88910dc21b8c4e04dc58ebe02bc3489469116e22ec6e28305102620345828ad315c2392cabf8cc914961afc3d981cd14c53aae226801487bb3aac1ee8a65146227d45828a9d15a62c0455880ab0c2e0bc445b88fd11763a640d585ed0bea18840698139150d0f7675586f107ba37bca8f43dd8ba622dc45d8c431ed20c1489b880d146a27e45858ad5153e392c7ca8e990bda17d431080d3151204e402483dd03563e7459686bb16b2109444d4e99917622dc1828655267a226c35f82c31d313aaea3488b711763da418291371b8a203451889f5160a2b8447e957f2071371645d88b7060a3da451a89f916162b54571866b1d563322057c75f0ec2003c6e280af160e2a9458686d128762b6c2e986291b222b2c121872f0996133c26685652822546c547884b16ee387a2b2cb07154a2b2c12183d3148229d455c9499068633d45dd81ab017e55c2057cdc50ebe003c057951b0aca3d5aa8dc351003605c45b880f7299e19e411689fa9eaf3d5c326864b0bea0df4425871f045a08944218539134d3d5e1a88679267a4a9c116838f0e3e179cab645658ebe371400780af282236443b0856515aa2a7c5628a890486387c101871f0dc21b8c4e08b7101ee19e44fd4565815e0d4487c8bb9099610ec2b2801b02e22dc48b094ce8acb3714007876110961c7c116933d0c9a192c0b48564815f1d7c6e28d910ec2003c7ab95b715a62c045588ac30686185ca8d864d16e256f4057551b9586)) (q (ReplayFast.packedGroup 6 0x3ac45248a97120e02242208d0319a224f4072801104993ac642283010b1643f48d882111d614a1617d8784a4e32ee421d90f90996341c11c880d116e1a4478e85ff06ae0ee431183f8a4ab22dc92a872aa3e722dc39590d51172162c0d7902a9f67205c7d94eed953635c456048ed815e51b4314955511da29c45828afd16162a8ca5f94c1156e341c87c9477088621148d8858b1d63282c37f87ad128225f423a82fb0a5e2e42476c0af1eb251b43b588ed1d622be45598a9f2a723bb420f82110caa12441b980d323e53ac647680af0ed63ac440690f924c722dc92ac4cb0d2247e630f85fea3e332f467b8b9691db02bc31488ed06ae02bc7ac91f11d62341c11c862911da555421d9254a3e351b457c8ab3153e2b8ca9c8eed083e08442ec83729d632ac466c8af691db5554a368f1d1d62569ca3f94d51dda4ccc97088b50f56341c87c8cbd19fe11d42ae82d303ba2e5c3bf858b11da0aa2669c107027514e61f283e714f102be29c8cd30faa02ba7fcc0f70be9334e66991f10ec62b6c5838b0d1ff22c443fd80af0f4234628f8ccd31ff22c44552832d160e2c343fd88590f4202ba7c1cb091f06215a80bc6b908e1334e29c80af180a1a040b48ff90faa0fec66988b69ff314e43ef80ae963f189458f4c6182360102288c6070a22180a5bbc0ff18c11c160d687048e272ddc1b74705834604ea29cc0af0e0a1c4c29c87d722aa405c6be8ff8a02f05a41a892a729d2242648484149ff302bc29c91550fb2405c7fc876302ea1e848fc91f124c629d45028a4116262a94a4c8ab915962c44196841f13fe330421f843d10b208342c1855916b547e632a91f1a3f2225c564844128cd3fe63d08ff90f4247c4931d2310d22484a918c8bb116e4c1c401947ea3e319548f891f99626227c55c51f1912e2c1456c8b0f1006346229cc539015e1c146e0468b95b234645874539815e1c146be80af202e1e8429c869116322c4c3458ab8a13f0fec45c4539aabe53c432a864b0a4e2c5429c83fb2952569c84f947ea02f02bc38987050f9a1d843af87e10fde405c8f889fb255203e46be83f6a3e31a443d08d7d1d623fe280bc169202e0d44a74864ca1474cf432650178f4235f40b4864d02d219f4329852729a618249188ff996263cfe59b8ab89e773c9c56c4f318dc61b843af87611c3a10ec2288e290d523cc2714c45508a2114c00a8e289e6302540b88b710ca61954a33837d17b2041c7ac8cb515622a44553824307493c9e3358acc9dcb536c5b8484b9b82212a755c0191b233b24a59484b801e1c7c42587611b221d8450f80af05d2088c3c8873b1cea3874714c43b08a611547144e75ab2a2cf2714d2870156412462e90589c3b1a949194c0f8d523fe2206c40d0821212e057800f0e3e303c6e08761109636461ba822e90971d8450f82e90446212c3c8873b0876230c2298455239a224400c84090a7e194a607c00f0e3e37043b080af143e303c117933d1dea0d7420a840f02d2114ca50807b067220c42dd8880981f1d8450f80af05c60ba41118eff0f221cec425843b08a611548e68019106214fc44085930e19212e4d5840d8c8a48ca057c00f015e103436f871f1cea1c244258e1d181e2d9c839843300f614f496a958a981f1b7c17494f925f641ca425c6df0ec22194424ca1f0f311c26a7e88a8881b1034057950307551126227844d002d103605787610ebe1034363888f0dc21b8c38484491386212446f92390cf6552407786272881212656d89c302e22124425843b0386526422686a32791212e55c8aa5161a2c1ca1d89c3016229045028a75082e45841538ee52b362b2ca4c82430e5e10fc605858d099a2cba424c17116e2194c33f8b670a9210c48b092110132364422d4449881a1c2444780af0ebe1d8422488df085e48e41c488490d2219146078c0c90931b8c3708849012a05c4077865307ee0df47144449881a1c2437186e1111e02bc3af8761001e112434886a3109622a44588875086610c403d85790c9239ac7588ee5089e3aaa772c41723f25012758cf591dca56e2735c9c11bde269a425c65516ce19ec322843128d245847699211002a39aa224c6e30dc2223c224884916e222c4326864f25da27044d3804307fe0ed41e092849093338433f8dcb1095112604c809b012a05c45b8865316ce0df48b08e2908b510360578761001e1c7c1018e75143e212455c840d044607bc5b388a9116221d44328877083210cc4ff807b159615e429a8eb1196110360578761001e1c7c73a8a1f045e0ba4817879110ea21944e184491e621032224ca1f045e0ba43c889c3089210eca4c8eb1889e11349e448498ec2003c057871f1cea287c424822303de2d9c45488b110ea219443b843300f615e429a8cb108760ffc60d864c99630d7420b831d02de005a424c761015e003c38f8e751eb2287c3af822f05d222c432a867b28d21e446588e6b0d2246bc3228f31003226ac226843b1dca21223c8c35f0f2139d646f822d16cd32c600780af0e3e1d7c3b0822f05d222c481786550cf621d44329469196239ae4e089bf134e263c4b28997137227bc87c8d07177211147f695ac996351a432a822f05d2287c101840d089210eca758cb10c8e10541a083571eb222e4609913728aa2da46b9880d14ca28c456192011ec532c632984091121) (q (ReplayFast.packedGroup 6 0x299451889f5153a2b84582957f19921a6434d860d11361efc3e094ed29f253f41e983e91586435c54354fd9ffa22e417b830104f553e610386f90bc6176c0c08d08a9db28c4532890729da298a63cc8ed18f2276450a8a49152e2a8c8fe8cc926661f04a6d4c7991da02bc63c876aa9e31a4455e90d7150153b64c1817d25db16e43624b9389da52fc364927d17be1a6434d92ed172637ea63cc6c924fa2f7c27694ed14e231e457354eda9da029c0518a590c1a19ac36254eda0c247f4a5f86c924fa2f7ca6dc6990d362cb45ac94d38ce2108c44d54cf912e195490954bf8482206498854b388760d44953840f1b26104415b823110860e3a9a4c5610df54c1615b807aa5ef108c982889aa3fb1efc8fe932ca4fb00f401d8730a4db29341ef90fc91db1a4405783330ed62bdc54d88ed23471f3c81082b708622d3c3c889a30dda0d746c983dd21ca10540dd8016a0432d9c90948ed95fa23b456f8a2d14c227c481088871856521434c869b0c1a332444d85db0bba2cb416b855f2345409622188b8a0432b7c5168a6113e21dc4276884d290a1a6434d860d1992226c16b9021103202246fd8b2d135e2ef43e291f30abe4092810ca2d14c227c486a872d048249f48108a84a03f14f42bc4e19864e3862476cafd15be28b453089f1155e23b444386d30daa109ca42860d19922da444d85db11c210949a44427884e4bda476cadf145a29844f884ed290a3b0c34c869b0c1a2da444d842511da20646fd901f17272ef48f948eda1aa1cb4120901e866702bc3b5884d28da23b45c98af9153e0ccc93694b30cf64de443688dea9672c2c58088b71032310c4fc8a3514d213b48308d79163e2a2430d8e4b29524bce33792f2a953019c5ac8989165a16e492d86c29af312446bc84aca63f2d642dc867103a61b02936ca9f16022be4a36926d263e22ea7f1cb5912b63f8c596531f86a210bc21d95a7256a30340b4817129da0c8e16e8322a4db2b8c58588bb116e206462189f9146a29a48309177224b4be4789433397262a7c58080af15f227e451a8a6911da51b43b584ed0666449463c8ae2a24b19ec9bc90b510da12b263cc3e50d361a6463c88b9103237ec5de91f3205632c668e8a1698f30f9434d8699116a110c86a92ed1bf6285c10782d105ae23cc1408a2300990cce5858691153e31e419983d307d22b147d38a8886671a4476f88b90ff22a7c30f9255158a47e4a4491390c06132c26c85ed025204ac61b8041267a449411c833305661134658525584861cc41d284cb020e180276fc8b524a931e657191772666418463c8edea3e7002c11e84d30e6145de25287bf0df53b7e60992f913f228d4534917698f32b8c4fc8a3514d222d48f94b9391da02bc3b58c79153a2bdc76f8b93160a49c445d4b9393ea28c453292e1172632f467f820f0aba06146724edf95ee27d45188a6528da13b4426862924da2c1493888b918262054a548ae11a061a6c3068edf240a2cb410389830dfa16e43d78a631f824bee0e986c49dbf51b457b927115c24c7c561834f0d22224497d8d5d0dfa080c21794ed2b023b7a98fd357263d52a633d937910da526600790b4a63f22e440a924925f6304c4fa8a3114ca3c6c24e931ea5f722e440a8c1313ea28c453287af25db1a6c8155271887651fc1a7842f256a30340b88169183e237c5b3867b05ba5602936c9f5146229949708b93197a33fc169855d030a019c66889811d622e5c34d92049d63161c8f14c7991da02bca36876b09da203463c8eb1116e292450a8e93901a4c4487c8bb919e2162c22181af011237ec49e8bbd049a497c7494fcda5c22e4c65e8cff21f24ccc5dc82d30aba061489f4eb1a8da13b41f2880d06c218a498888b7048643e47e688931d62016c02c80a300ba02840528a51200211c41a78203083210a491c838912ba034c1f68c2524d93ac65dc81af0b1608f41218241007620347584fcd977243e44069311047a090c12088b706c21a443148fcd23e229c27e6c1af0b1600ec758ca0b1bf625045de925f111a3ac403282a91f99497e2c5847f09a53ac64be894125d931e60578a9b101a23b4a36876b24aa0d842768adf145a29844f8880d28da22dc87c943b076a43545dc858b141606bc80a8dfb111a2ef41a6800909a523b6057946d109a23b44498eb114d228d44fc8af916022acc54f91b104220f7c3d0800f18f229bc5714cc587be1f1c4d489af120603948348cc506dd29be10883df0dfe12748d8855f00e629bc40b9271088a497a938c3df120e26a43e38061268e0d1c098525f9a3a1f1c4d489af120e240c92d841d08d529be10883df0dfe127403990d50e561cb445b88b90b1606bc5058a6f202a497a758c0af11da51b47588a9d15622bdc8d8821107be1e843d787ad001e31e45708ab1153a0f7c57b821124e131e633d85f51162034c63c527193ea28c453292fb102649c445d84451eea5156072841d06e549c640988150d3649c297dc8b7117206bc221869924e327d45188a6514c640ac1a28fe09d63203447680af0ed622dc3488eb10cf63934326886d001e17b42fa862520f13ac66838bb90602203445b90f90b1600ec7ac946d0c5249c45ef8eb1149a2a445558a0b076a4354681894112fa405444692ed869a0024297877d0f0a1ebc17d4eb1860206bc2c5803b108a) (ReplayFast.packedGroup 6 0x194c44088272b7d532e03d94cb02d2194aa65c0af0a861e4c2e094caab831a448a6853d13221e6c41388290ca656fe0b8816f1b4a263cac0514d86a2453403d55bda8d23bfca498da316e256f45698ae1160a55fc55884a30bb6226c2f183690bad56f615b958b2b7326e44e395b7a44227baacdd47f1171562e376821b06ba3f9410087f91fdd53b637690e5002d52ce025855b0a01526617787910406086c5d389bea92710ac19b82b7044e0bba484c351254e242298fd20b0d7a2d642bf8985066544960b7916121453d360b8835f2ada301c20b86a7057a00526a8c6ed06ba3d3269cd25b0d8129be1af956c93b3110c892450d80ce2d644c48b2d0b7234e2199cb2d0b72073436042d1815e1dac19982d113b214343d087cf0fa63b3c57e931f166e2aba286c0af0ed60ccc16895a30a1a19ecacd450d815e276454d8af7145a298416885d306661dc44268afd14de2abc1ef8ec30a1a22dc62188bb103211145968b37083e32d448a898d0cde1f14106832714ae0dcc5118d509dbf4cf4909450d815e276454d8a6f155e0f7c19982d115fa28b453089f10ed6568c2868b37196a110c35a866f264e536a51dc6eb0a8a28ea537c0af13b20ccc168800f0ed62c7c54d8a8507d228b453089f12b4653c421d850d11752766057876b06660b444ec867b0f9e52624ecc0af0ed60ccc16895a3109a29bc76f87a10fa63b3c98f89d9160a2cdc55849d9815e1dac3648d7913b14c7e99e8b7701fe524a76fca6f015e1dac19982d12b46003c98f8a9d160a3b7c558821107be22dc3fc88bb087656b420f90b706e53b7e76f88baa63f02bc426876b06660b44ad18a6f001e2762936c61b14892766276926d13b228545248aa3295229e458f8f59116e2a4440b881920e247f422289e7269d49b636485d309da52cc7ac88b7102e20645ef926d24fa22ec21d86c90ee232042228b2d120e24544c68983263e2adca3b8ac92362412cac583570abe0d1ca7687c7083201841938a072b5f288c074531fa3fa418498f54b3a96622eaa54cb290c3622dc338866f102e20644f394a8ab5b195499e889b056e106462b4a6f815e1dac19982d12b461a4430f8a6f0fa64cf485188430be129be057876b06660b44ad18a6f160a2a744f383e513ea28c4532850d087651fc221835729b653b48ff92a71561568e3e8853d0b7e12e433c857894df0ccc168869114de1f4c99e90a310861b246bc85f494df29bc5518a49142a2764ac0d1fd13ce4ccca6d5555814602942374a6f87ca0ccc0578a6f01460294936846f1dbf4a9c1a8843b29d929be1f286c924fa2f7c057876b05a23b7c286c00f015e1dac19982d10d2222e43fc8c790a1a368c5b892131fca26e483889c68a1b02bc3b5869111a64cf415b8799111e29bc17288810a1a47e263cd2a706a242d4537d33d056e56043cd42d1866602bc3b582d114de2bdc63c87cf001e557c45d843b289e0d5ca3f4c79960a2b844fa8a3114ca13b4426957f0c1a392c66488b711763fb43df87c1060a52a2537c2d1015e0ccc3b58c790f9e003caaf8a6f2aa9566e9b595958f9e22c2aaac8bb0876555443c4a6f8f9e003caaf84ed109a29bc54b860d2b29412600a9048ab2b292450a89d90d9222dc62188192a061954334866d29520b0c03d8433116129be3e7800f14dd562e36491b107ca0dac52b904b083a157c7d855778afe1caa537d55f14de55daac0c647082955de45d8c810876555455e4a6f8d9222dc40c8bdf24fa51cc537555f8f9e14f42df867f0af1540e35f86bd24b6241c4c185b9094a156c37d4a6f917610ec62186c90f9e224c3b884ed109a32042228a6f2a06557cab8c53d0b7e15e2aafd50d154e55561ab944fa9da3b2ca27550da2ae22c2a81c60d120e23bc1f2865516ce1afc59482c308c201348158207050131e616880af0ed613b44268c7913e229845168adf15fa52143068e4b1992226c45b8c430d7a0b5c40c855b295131e616880af0ed613b44268c7913b228545248a971546183472591fd19924ccc62187c1295153e64c185b898f31b2416880af06661dac276884d17be49f4a5f947318f22b9c4f391fd188622ec2228b2d120e260c98f54739ed24ffe3068a5898f3234c42688b718f21fe403c87d10a7a16fca39888106121e6a63cc6c924fa2f7c3b888bb27fe418463c54f1a54e0d44a76c411081e05a498253ffa97e1b2493e8bdf0ee2310c45d88ed18f352cc5378ab691db47f489242d1815e0ccc3b5869111da31e416892558f9e408415b8431169e1e444d386ed06ba0f747ce93ff08290b4634882d10f9e408415b8431169e1e444cb86ed06ba0f747ce841502de412286bc8b910322cb44838b5912920cbc36d42d187ca0b4452c87cf11261a443b884ed109a53b4658925521ad53b621d8441157a0d5c7659020a4ab018c2a7869b14b21b2493e8bdf0d2222e47d98aab22ae22c432a91a129e22a043119254a343075430d93250d8a155c99650d78d3652fc364927d0d322cb44c6896917be1f1c5ac932d174a074c25384750e561cc445a827308dd0b463e782d1014e028c052860d0d8a2e4e32a91a085a352fc364927d17be13b45c9806100ca285c10782d120960a0424e86990d36183409889070b9623bc02680d70bba1ad444680bd026d31e64768691015e1dac276884d18f2))))) (q (q (q (ReplayFast.packedGroup 6 0x12b64d48033095a2c143648d79121222dc45d87f9087635447a689c6921315146a181690cfa1942256c909205626a401980af05a21d9445b88bb0ff210ec30b9039095a22dc3fc88bb087640e46a88f4d1f9a269c86bc6eb0a8a368c90d94c69f9b22ec21d8f4d116e1fe47b48d51060a1b245ef927d18863f348a3907fa1ae43aa81cd33d0fa656b27e6d27d1ed226e481c854522ca350a484c9a900660b443b280af06a23d5c7e68909267a1f4429e84ad13224b5483f85ed0d463c2c2fc809300862f9cad444ad895a43448b28ece92133d5c484502b85a21d9456c8ad3135200cc8158aa923fa451c76189e514aa33445108c43116e22ec40c90d7888a241a815c76506a23d5c99e89090fa214f44c892d51e1626fa484d33d29e2453403d840b16ee242425649ad899a12024d4c771006602bc1688765109a435c4d48a6513ea2b4c57b8ae1160a2ac43089147084e22dc45d8305135a33444d9881b1e7716342c18e40935b4a2c44392ee935326a457e88b711761fe421d8d511e9a268c3758545144e1e5c3cf82bd298e51324d4c7710eca09c442686c91e76280451e8a7115b22b9c9a88ab70c22128c5d38213041626b42b087c7135226bc7dc95c49e771b243b2884d28d247f45ef933324fa310c45d94731e7640ac5558e4b228e3c4a815c8bb188640aa79dcf3b159947b6044817f27f1461e1b385dea0571b248158caea1af02bc168876521ae2b64573861115fa4d4458286c9174e0b545388a3d14021dc4019884d188622dc40c8a4b0f8e26a44d789071206496c8f650d785a23d5c01980af230e435c45b88bb0ff210ec6a894f100ee512c3758f4d134d461e45b88bb0ff210ec6a894f100ee512c3758f4d1345435e01982d10eca1b24621946923fa22ec45b830528e62f7c93e8e4b13ce3c4a815c7c111d93cee79d95029f9b3d5c76f4b4b89462d2a684c5e30bb603946844f578fa6524a019c0af05a21d943148f5728da00cc5308af728f62b4457c8afd1a0e43e45dc83010b16282c266894112fa33e417d87b305922262019cf57015e51b416887650c5200cc5388b0516162b64a608cf79a0e43e45dc83010b16282c266894112fa33e417d87af058e1bf2019cfcd1eae02bc01982d08feb10ac1138351071100cea3686910eca33dc3d088970caa00cc3fa856b0c9500ce3d088990dfa0b4c101884d0066461c815403380f209c49c389fb01a603f48c3803299ef35e43b28cf680674e0c0194cf78d2221348c38a69146a27e458091fd266633dc99e90a316e2192cac3816902de270403d8535002e0cd412992851566451c86b528584e208742fa80d301fa015414d83c307d6279c0194cf7a30e213419b8cf72055461e34887ab23e249d4406881314ca28c48c38ad2a0570b0c5348a3513f22c048158ab2a1af1a6434d934e99ef01e4161869104e210ac113956513f64aa417780d301fa0f0c15380330f5632f467b8782806729a451a89f916022b54ad38a8923fa304c86b861d035a00ca7e6cf57015e51b416887650c523f345308af728f62b4457c8afd15be341c87c8bb90602162c2668a0b128225f466487b30f6214bc9424fcd9eae02bca3682d10eca3f345008a3d14e22c145858ad915ce4d4468390f917722e9c2518d030c221ebcae64fcd9f9a51a46798c4d14d228d4ac08b00ab9f561c4e04fcd95c22b8c52c89e91f99573618081dd227e282c80a954eab97089ca2f55c9812a1522ae3d0d10be953b637683dd29d95716aa78902ab7f065ca748293071534a620c8d289a871bac2a2848f1a863cd2a59c21b056a0bba4d6ca01147a2c1456c8ae7156e1b2430884a3174e176c10585cb0b9223847dc8c95135a23bc2f187c701c652caadec04b0a01562e3758545144d3d5e34880af05a21d947ab87a10fa63b7ca2694cfa6a22bf2a26c7a1299d4d465828ad91c062b9a7abc691015e0b44ae08f5715fa4d4476f9493155e32d432a8b710c9a192ca2689a2a6a302bc7ab8afd05a24d44ab6caaf2997521465a54b58a7a26429a8cafd0d225704a4994851136106490995bf057e0af44d181710ca6301c7de853d032e01ea7abc6912b820b443b28f571dbe524c9a88b05156232d432a8b710c9a192c4d3944d82de150ca7653518d223b7c15b958b0d223b7ca498337056e01e416195c1289a05c41af956d0f22194c174854311a61704440913326a23ef422780f104de5572a26c9b9006a25944c789c720571a6434d91fd1d8656427abc2d10eca51a47ab8ad315c22c14abf84a31136176c2f1841901a6175c10183691c1a2ac27abc2d10eca02bc34895bd2996484c364927d17be1a44ae08f57057e0af4a26868f0a7a194c0b889b913de26fc4c789c70d321a6c5d39333228e082c815544d832e05a4329854306fa52d47dec35f2ada3ef400a4f578d225704a26868f0a7a1e6c41388291eae194aa26c65502ea05a40cc886f082a1e4421d888f06ba0d5c1ee90e501225132a65c2d10eca1a44ade95c12996484aae1d14d0a7a1e72ae0c6eb0a8a0f74872916ca9970d4416887650d9249f45ef86912b7a532c14882972b82570c29e8389080a194aae1c07b254e065c1c855bf86a24534207853d087631bc3cd54cb85a21d94364927d17be1a44ade95c1057a0afc46982d10eca1b2493e8bdf0d2256f4a65853d0ade) (ReplayFast.packedGroup 6 0x55a44d64f399e7222b27e6ccd116b2241c4c281cd25d931565cb8033160e02bc62a83331cd655a44d68ca71e7321b445849ad95722bfc58688450d9229045028a7515d2340c3068e0d0cda334447f8e990eca2b6c2518ba704163ee42ef80dd0c962d4429389ac9d332ae457f8a41140a2a94a5c8211093a1764834836f068e2382706c60d161a2bfc6818ab9108a1b245208a0514ea21347064e6b91be21b4949433380662c340578aff160e1b245208a0514ea213432a867b0cfe2d9c3408ae9058618346818333157255a4706cb69286e2b6c3b28aa529720844a1d849d1cd651543648cd112e247cc5a8433380662ba40578aff1a0618341618893160e0d841a88e0d0666306420a843b05ba27ec95480d3078617742f1846b1116128c0ea8adb151e1d941f69496866700cc58380af15fe2ba4161860d1a060d8470683510d9205640b883332b961daa199c3610c1a0b0c5208a0514ea21342768765154a0f94a1d8e6b0666074c0c3846b01a610ec932433399a22d647f18907130a06bc1994e6b901e1cac2c5931e9c1b1b245208a0514ea21344ad920b0302074c2ee85e30d8a128c2c085b915b6260c3b289711f7247cc5524c558f9e3a645b38e6b10ca22aa5cbc033015e2bfc5cb8b13083233fc5868c551dbe1f4cae08e0d1b8e2c4a62acb1308322ba462a8f390f42343279ccb13083233fc5868da31c1b2dc44e194ed02de193262acdc916252e5e057803315fe2c1c3648c551d3202bc0198e0d16263ca444c818508422c3457f8b070d92281453a864b0a4e2e5c3c186fd0cde20440ef8f389d332dc46d189c3057e0d746c98415037605a476794ec98ab2bfc32a8c551c1b3a645894c558caa2c4c62a87a11d9e065c65a86fd1572080c7064c55ab8241fca768fcd1386150c62a507f82de41fc85182b70f2210541ae89c2a0ff05bc32a8b13196a2ae41a88c19082a06fc15f89c301a2194c0cb950e9f9b53b49e489c3057a1e427dfc35d08293a6679488969cd70adcae08fe50f22270a6d3c31308213596157840e9abb19ec6538cf7a61222a460f8d65031650c2672c20306e52d2e7df888c8c73006c08144ad8f22271a080c67b252621b400788b111be17b42fa84330c420404168cd5d2b550b2e49f82fa806702bc672803305a20b2c34895970d2251b4449876504e2213431c867b252621b400788df116217b42fa841926d61824069854f095a3da45a58b011562211445d88b70886204cada4b4b8bda18247b48def17be49f455983db217200445038347117622dc62184450886369c59690e7265918e6a3682710c721a4442684ad19ee299451889f516022b843088d03195e22ec45b87af24e220544098ab121de2d2a67bc691095a224c6f78bdf24fa29a457194ad174e32bc3d082d511be292c74c8ab2895b12b456946398c52195433f8fcd16cd0b2e672803305a21d94057907f0c722be4568947b15ee2984a3686291a0e43e46f78bb90602162c2668a0b128225f43258cf90a4e0bec165877c8c7302bc16887650066339483f946d04e22dc431c8b0119ee19343258e4d02de21b44328877116210c49b5840507fe561c29a8e6b2b6602aa877c66d21af11145314cf795a62dc467b89f514622994570861109462e9c6818caf0f421ebc46f8ab104162d2c33686b31f82334428088f11f7243bc0254639806602bc168876519ca41fc5b886390c9a192c726816f10da219443b88b108624dac20283ff2b0e14d46f789c12b66005a74cc7c7169626bc33689028c7300cc05782d10eca339483f8b7128da18e467bc64d0c9639340b490d110da17b42fa88df18bd18e63b28271109a18a474c94690c72203467b8a59094640fa31ccbdf112629a45718ba7195e0b5431c866d0cd23ec274cc9e514422b54406864b0a4e1df43d78e98a0ff09c431486550cfe2d9c33d8fcd858651b47e68a6115ee51ec5688af91172302c3958def0d3240e618084cd141625044be82fb19f13f36a34903917be49f431c8f691bde2b545718a4b09462e9c5a585e304063f34559503994ca28c44fa8ad316022b8468184a3174e2d2c2f1820315623f3606989fa8c732f7c93e8e9928d218e45718a591f9918e693e8bdf09462e9c81f85e30bb6080c069888b247218e47e6c80d19ed18e625185e315662d2c07186390b6223c4ade4e99a8d2295456a8acd177243e468386990d36340c1808911120e33444bc84d324be1274aa74ce59d3200cc6728fcd0f9e003c45b88bb0ff210ec81c944f0a7a15e443a88a8a073223c815c799080222c27e6c7cf16ce190c3228f4d88620adca83888f0829339601982d1015e468c92a87651e9a339231cc88d0c721bfa74cc0af00660b4474c869123453a663e7800f0eca3a627a6c7cf001e3d3274cc6910f9e3a647a6c67b0c9a192c2f685f50a7a1884a8690789d333a6434892549d331a44672c6c90f9e57048108431066e0adca5994990f2227ba4d4c67b0bd905fe0bf8ccc895b37bc56a4033895a00cc1688765015e565c05789a928da3a645328a3113ea2b4c58086171c964a2c6a18ce49d3302bc4d4946d116e22ec621880d103229a451a89f915aa547c83f8d438f821bf416988989353530445b44ad815e12b457e803305a21d9456889a90c2e22ec21d88b70ff228b453089f11d3235447a690d71345)) (q (ReplayFast.packedGroup 6 0x1d9c27686431806309c9388b530f4209c4314910507f63a647498daf0ba62f7c17f806315124cb461d83e103a2037c30d8475027a129c02788f912dd36be1fd86c917be215c6d7866d0d664ae66f78ae29d271b24749521ba0f217c25efc80317be2e94996910110ae430c61d82130b5e486a882c033015e1d9c3b486431806309c93884ed16a62d9492a4b538f4209c431486550cf62d9c3ee946d1b5e2d4c5584daf84e236bc1fd8ab5149a2acc9448aab192a340c52d8859187654c45dc91db23c643fc4be8a0a9d2713b47494e99956a0bfc5594daf87f63a4c5ef910124fa30ec74c91051b5e2b8a882c3e101c632ec0089015220a25cc92f4e999b5e2a225a9ca8707c227d45188a650caa19ec5b38ae105863a640718cbb0022178c80a8fb9094a23c45a952718066190c93883aaa51f183454052898c3629ea942c2b70f2149c6321803328f949be33f936b1155498e18881f704dd0bfe52d8d410a4e0bfa6bcc1710129309e01991ad07f602bca368c030ece13b43b482711d2635e420c8c2715622c041ed87a310ae22dc34886b90c463e94a3f846a984f00cc057876904e21d9c27691ad28da3a4c02892630f42309a931c03311aa35e432188a90cfe4daa6bcc033235a0fec05787671af222dc34886231f4a566a6bcc033015e1da43b38643235a51b446a88ab0f4209c42768e930c4635e2613c623184d3b763118edca35b498c8d68643006623545b288a8a4c746b4321803324ab2354456521b88ea2c746684d79815e00cc3b3876900a2309e40188570b4e1b244018d79184d47ce5a088b0a35b190c5b38431235946ce1ed8ab0a35b00cc32188d50d023b328cfc0f91681300e321803311aa416c1fd919f180639328cfd05b0cfe2d9c8ab88ab05c2427c877c43b25693a4e1fd8a6d14722c0c5848e93116d439e19f851ca1af0d3c7d28df71f121a8c353806ca0b74a3c9414daf9d2637ba513c22700f526765138ede8c87190c0198b11015e2bfc58987b51e7e190c0198b11015e2bfc5898b070d921d9c3b4827120b62a3c6bc81d50f6a0f9c1c3861b0d92281453a84ed0c522674574861f0be642d40698655027a36bc8d0804f0846432a4cec3e70c361ed433592f922ee2ca466888ff1bea267447986a1009e50f282dc643015e2bfc589803316221ed458386c91af250446648ae89e27186c5464e998c362a1a736c3670dfd39ae6bb8b049c1b2b7c30a8a8499ef22e4446830103ce4ae2484c2bf0401190e01980af0ece190c4848afb15ee200c45b880315fa28b453089f1204622e422190ed29b533163378896921324245818b05198a1ed44f38897116e476c45d866f0ce2202c86b4cc5960a27d45188a650f6a279c44b86b30cde215c40594da92132424587880324c630ea484d13d14da27f451c8909156a0f6cac091fd20e2310c4f38ec326663c4a484d13d147227f453686c909da5604a548d79163e2a2a321c033015e1da44848643196355b457e4643815e00cc3b48767196209c436481010c862c3c4018d79116e1a445878803262229c451e86c909da22dc5f091db0d363a4c21d8441088602245858a6f127a28ec8cf81db049924264848cb196062bdc5828ae12afe36c2484c90913e229845168afb15fa52144018897204622e445b87bb0886536a484c1010c862c3c72a835104722c3c4018909117126b63768200921310ec22091b31591190e89e8a6d13fa28e4ac08c430c8523b66bb8b0e8c872f7c36488b71176200c40c8a6d161e350c4764191831e06441c543339cda53ca080cae5227a2b9a019c909015e00cc33d8f39066621b443a800f26d6407c08043338cf633da019c0330c861d9456d8271135a1a440578aff160e1b245208a0514ea2ba4a4a84a3174e32bc9058a4b05aa334447f88f306662ae41058fb90bbe0374071926e8c8700cc05789090ed62bfc58386c91af2190c3f3c67b2169190e01980af135a24243b58aa507ca1a44a4a8ae924162bfc58386c91af2224c5208a0514ea21341998ab928ea08448d890e70abe12741ab87e70ee2190c662843b19611f9e57f8aa50d922ae48d894750abe0f945028a75161a38344228e9911fd190eaaf944e866724244d6842f1cd62d9c321864506661f9c7a64ff986da270e05c80e8921300cc0578aff135a43bc3b28b13160e1b244698d7912122ae420f8cff161a1a8c35393c9066a20a415e91ad1102416c3cd49098eca2bfc3488adb0c2e2c4c364928b23e6504454783e71652075432a86c30bea3fe4069813d09ee52044848f11138547ce30b8b13140a29d4574866b2416128c65a8b2922de23fca3c85e3122e45962e580e6a1df02bc3b584ed00662a9458989ad0d222bfc58386c9140a29d442683e51af241848b290ef151e2c7c3128ab9083e08441b980d3234732d432a85eea1df186c59481d50cde19c487786c2a2cb1a443648a0514ea2ba4a4a91770cd6482c35e90ef96b226142dc85832aed439e57f8aa504222c1c3648acb06862d2a83fc625257d3f8e07b861f0be5315611e90d5186e16342694b97846207d40f895c2935b31545cb8033015e2c1c4d68b9718aa10cc21892dd00662d9c5b889c326d61f94007842f015e1934944864b1c9a10141ff816f0ed614d443288772b664f224d6d36b0fca10cc21892dd16ce2dc44e194b5085e) (q (ReplayFast.packedGroup 6 0x416e2ae93489e632abc3648ab09e4b089cab24ee58b42167424780949d57026404b88469c3b33843034d2384523f6a607c4dd290d2d363688f2490c3232c18d8b4c909711d43954709908e233a148c29100661c24352884a8e131f7c384484b852200cc6078e1d1a46212c43088c69a47387401986e10dc636fc8ce8d229c3b00cc436884b0dc21b8c70e919d08a6348e00a8eaa981f00cc148875f1dca303c691803310da212c37086e31e62416c04a4ee5904a1f3494e83dd1dc9467622a8a6f01213b965ba85649a4700cc8638d230e1323443844d238066431c691884b0dc63cc470e8ee52a36114c22a8eaaa18f1f8c3f7816921453b960198d230dc21b8c798951b0129348e36f88250f9a1e6415b8ede87bb1b7c1ee4a378ad2194a4cec54313390a460198291146d2cd600b8019134528de3528d2316690a4601986a505211e3e3d78a16852300cc468886505221e3c7728a3723d22dd4734851108a63b2426e92e50036416e5b88eff179928de3b2886523d221b40078b1f07ee28dc8f48b75025a1442772c78f0eca00cc432829123d22dd47348e291d33137416892e49bc3107cacf49b98e620e64446478f8f1e1dac019886510ee2dc48f48b751cd21934325845308120df44dc8565112217fc0968e75028e05140fa81fb053535b6a528b0a8f1f1dac138803311a22194148946d0caa35b4a348eff0f1e0d846f08e6923d210ec74c89f114c228b457b8ad115fa2b7c560889b25f20f44924889705ae1ec466888ff122e3b944458fb9203f09241cf4ee5911a17742ed834927893a6665e8a01147a2b9c56c94cf15922e9c25187af07a2176c4459247233937861a8836128d22be45858a69146a27e45718ad522de45dc97c84a31136334447f85db0bc610647dc891716ea172c0ed80e723d24b2c5e694c9138204bc08293f08f1f51b46f0878f197a280451e8a7115ce2b64a678ab70f5e50da6b6c86d001e21dc432803311a20a446b64de19da22bf26b6c679267a19543b5803316ea39a48f4843b08a635b4a08822713f6179c9694d6d8aca15ec161876b162a35b46f08cbd1da137860198ac9156e0d0c1d09237020e08e44dc86030c0e4fc4329862102e2557410d80449adb51b457c8b0116162acc5348a3513f22b5456293e1251648dc12583789a4710342888c0f246620cca824c79ab1e152259ac6a5081a303c9198833166a15925c6c45711912d3622c8da4966b1a940df81bb1372194a4e4c70500920cba4dcc5111391265e2298d5101250a461488033104a3a62148c033104a103401988d1166a0a443b286a5104a3b7c94e82b70f3637842a184550ac90a4659a829100663d6463c933d24262e3428b86ab29da26e44d18997138e107c6b645178dd6151428b4b3580662cd446890c6966b0a4401990c7104a2cd45a68d511dca348c0b4905b057a484c35486ab171a407a772c8251aa2195477a8c57057a3b9435486ab003200549374ee5904a3544ae08a6f24dd2d362298455118653b4ae08b4d1dca56e25a6c6551dea49bc1af8b4d112149be93789c6969b05c45a68790a4df32d44dc4b35904a3f9415b8b4f0f321e6c2a18b3508a6115482c80152b6e3692863c82508193ad63768eb49adb004c6b6505b8f32223c20b501f80323694adb905898f300cc4128fe5056e2d3c3cc879b0a862cd421d845308a2115400a91cc966b2cd491942918066209474c8291001e31e480f8b7780ea2dda80fc033203e01e433c8d22a03f3d5c03d4c7980660a443b5800f2b46209463c4291806620941488e9990da103635288c685230a44019882506a2103403b807502d253c48a6921508aa538415f8ee50a8a5362206c351052200cc69182b71eae10ac942873b081a040c1fb838a9a47003c412807b0a7a407ca70887511911036148800f0ed655c403d80330ed620947f282b7169e348a148c0330522234482d4291806610343b582910c4e0d4474c81992b7d3a6677f8655104a1a3c29e879b057a431c22a840b1d32194c60791ad8d224416594923aa18f5634375957c972f0474020429186a20a440cb819929790a461a883f1104a1a3c29e856f0f360a441c483fd1cd10a4614888811d3239a2206c0330eca3bfc5cb840d06a253a477f88250d1e16fc6df9470881b1d9477f8b9706a21954019882529d21a3c29e879b057a3a649309233081a1aac752c4191136369274cc8c32a11348e3528623290604742884bd381f63a92321c80726220bd442c42ff8f6e3344008836f1f721be42ef40af900e213c8638b2c80670bfc0578aff160e00cc58886430ece13b43b4827111aa300c58687a30ff62f4c55c9569194a215c24885a71b52132c69187e715d1348e5208a0514ea13b4138860d1d722a3c0288d2297a72c4458687fb15fe1e8c1b0895715d234fca4e885910ae36a45aa849d065616bc0ee8bd29807300c6d74e9381ba250a6d7d26f115133de3db8d0892af19ec4ab42ff815e00cc3b384ed0ed209c417f8a61145a2bec57b8803235a51b457c90f916aa37bc5dc91db0d360c04488897924be22341ca8cf6984f222c7f04b538d922d4a601cb410d022f7e5b288ac96a72e944a186fa85ff00cc057862924e21e8417f8a3116064414a3683fb16021bec42b885914b6350445c8557184243fc8f1897d13ed0bfe05780330ed2) (ReplayFast.packedGroup 6 0x591e2cc851aac5758ac5465633a42e58cc22d564585c21e42b21c6d10efd59066d3879106ba024ab1fc6e10dc6024ab1ec6e10dc60252623c35f188d4cde38e8f8f143e4cda797d3a104de087c7458f2f054958ee2208f44ac730b9420a563786720b6c172840eac6b0bac11a5633861a220ab18c7cd0dbe4392b17cb7105720abcac38092ac5b1b7c15b91550f3958ae5438a8b227a2a12b14c71d05d61c62b13c3fb192154de56595371585579eaf38afaac4b52641c7519d81322dd422a919d1d55588e63b92610812301ab10cb110f6a2bfa7d6cab115722adc7d68aaea63f4c7c5704a3593f228d45348b5aac3f27c45168a6116b5587655b8ac906862adc5648a8d07930f246b9561b911e0f026d3cda70829193e30185ff023a136432783751e592216442887b061e0ce2b0cc681183d585e3d58ab2ac2b04ac7645613913622646b687ab290942161ae9084ac0b038c09e55f38bfe180caf984dd2c0958462ff860306fa57c2b07c7ef0e31583665a8aa68a47148c290856d067d582e5b18aaaac1301ac9d056078582104ab02c1051e1b194c786864cac0710ec5dc533f8f464cfc6a48a9499a7334c30345c38c96169433f85c28c1f27d45188a65150e2ac41ecc60f07b158060fd83c09b0b14842438d84abff2c2456a94031511530e35186a72985388e1ab844d1c454f3658193cd153957f61e283cd152157ee5628ac115862b1c99f8abaabf3521c55a55f795822b143d18ac6abeb2a9c9f68a7cabe717fc30184892be3041432955ef8bfe0df432542a3861e0a8a639c12318e557b625a8718abd7150c32855e982d21a3a699d28b1a65579e57b8a9b29f62be2ae7cb712b9d57961a588e0abc7075454755e1932e005ca50919c8203040457055df8fc2396aaeec6df06a2089448455db80ea08b45d055d986a24a9c954838b045a03e403d514d8fae4532943c71f001e1c6a682c06b00323b2494391d31a09575e20d90a0abab458416055d3887a0c9423755d18b6e46ac42e55cd91de3344026820d0501572e35592ef88aa232a817d02f25de4daa7e7c7bb1f9d57160ea8cd283a3074435f55bfab7e1b0aae0c1cd0d8556fe45e846110b94bee97d8b58ab730c9442c55b788aa46724cbc99706be05c490a519d82de28ac04b86ab233a15148b64997907a0af44cb86eb0a8a1e7a3fbc6a924c2150c41d8b3d0ca63bfc3fb840b0f3556d645d88b708761fe46a855ad88820f148384e939d260daaad4c545057e0242a9bd537159104060808ae8ab3f08ac952959b854a0a84185826ea1331b7c84c558d8b4e1b12ac0c1d503a6039aabec88d19962df20b3c167033523b64768b12aae3220c6a5cd4b10f954fe00a80192a7d4cfe3fd933e937f005400c8017137d54fe00b89ee9edf0f144ff836d04163dbaa1bc7fb15c515c62b8833e86e3334447f8b51126203741b6837107ae085a045c0e5011547667b0943323b22d62a19c7b904262e9247ec81511f9462e29f918aa8470144a9f535580364d52a01c6191a5d489e0519226a7cb115c9f241398c3a04e29c5c1c328054b5e3af92d680d30d740344f4d8fba3d3275cc3f12845356e2e3938a81870d1c0614c9b909a50da206c35b1ab50c4ea198c9a811f20d420686e5005e30c446386af011e0c4c3cf949b0ad601b4922875085ff1ee417f43d987b23ae24f1c1d313c514367b4850c9eeb204c7ba53f787b24fda011d2750045550600c9540963322cc58c4fbd82e23ef28c5c4552315395e93a8e56a89b00fca264a0fa4ea283aa64c3512991489e0129226a7cb21049f254918dd252429d5cec92755500e04b9402a7230d449c8532980f24ca2614c6ad185101a615f8068a2bf0d448af42478daa091aab6c6812525499603c9264a9470d74a5153d189ba4f42a1dc6d128754b1e00f92c6a52f005c94b40c38b96030a5e9c67d17a5435e1f690d6932f20f44cb54378e4650da69bc6e91a6d1fce2bb87f2a3eb1b8c8fa506987be41a2802c26520093cde3768f36a5db1b8c9764eb18aa23ac28fdc09b23f5478e2a891e2a55f17ac9574a538dba294a8f0c35123c13fde2428ff6a5330bb494c555f96b23344596824716a1543e35c846eaa130b3416a88e90d72217aa82c0a3014a11c2808c7d52021540e0e686be848f201c123872ca9e7201c926872ca9db201459654e18886206445e54d99022092c60543dd8f9a0f72a67caf716062c0499f8ad2a98f51b444654b98ad61fc2773c8851dce1702a5bc22b2ac94a9611292a4a96b15cc38c54b385c62212a56c203072152a63fc885ca93b1b8438c410182022b7aa4cc0c70312040a5bec34111162df41c5549781c6184aa49c5770ade2212a43caaf0f462acaa3ecd49152151e600e929d0ca551d633f8b6722ae0bac4555471862e09baa2acb0f10062c4aa27cafb10062bfa3fbc5770fed3c3e3718f0ea89b011404a90e6a86f0fec3fd8b0ca863005ca5b4a6b86a629aa9e2d54914654e1e2518ada966b005459a5351803a04b29a7d13715714d2656a880d15b54ceea3d8afea63f2b8c4068ae8a61319ec72652ef8fd219fc454416d9b4605b43264e9381ca3a4a976c7eb04461c7a96ac22d0e3d4a762ce8548a5170754544528584565312938cdad1195444e5728ab522262a2a937c3d11589491e557850f26762ad2909c1271d91)))) (q (q (ReplayFast.packedGroup 6 0x29bc37089c6895b08a43b196290e421b8c370929905c212b23f9c261097a1d543f951798c9a2dc40b49178a3e311540b79160963b47c4b22867b293e195413084ed0ba6225ca4f8b0b161e2bf458287fb10ae32942d785b5253e11d42538b1d12cd47c6b22867b293e195444b86a52c8a19eca4f82612a521a2c3ae91f0ac8b1a94325826116e219340b491792be344e46bd54e38dc21b8ca7155c98dba224266fc7fb0da2337aaabc50f0f09554ea869157264515762ae85570d7954a658586cb15f9542e26d848ea61b1da476fc0530a3d21aeb328ede84c3098498642e39b46192c326853d02c63b3ca94426184c20a4443586a5104a3b7c35491e900f21f4cb3285c110fe223c17282e3066e233c9ac8e289fb708b47ed54799ae22a82354c83b0a862e6c354545b8b6e556c91186c926223f4439582f519a2133c483530d90d61a9476f934b261a0984a2d883b2b6e3b2400c9556a8b721ac3528edf1a5a4d2e33d87dd2aa54c364cb886aa4e3157427c518d9bd61cc2669c79b05b621fa62fc3ed07752e5626584f319a521ae43583511122317c33c92a70cf64cf43528261172a0a446d6918d259a5044b0885e713f60e2c11383f6a33b16dc3fd8d9d2112488c6d48b550d8a2d6417a84cf03462cb2435cc5f0cf619e499e86550d4a09845ca829110d6429c8c6d0c728ae45b4acc86e1096e58a2486c72909f121ae3528c5f267a098433d8b951b5a2c145858ab707b62b24435890d04062bf44ff822928ce2a8c892c45d231936b62289124921b2adc1ed8ad904c22c143688a7114020b0c2e9862915920d0c435820306de276c37e934b111a02e4486486b9592098455b829110d610eca33923716c60cdc11c8107261a5572435cac904c22c143688e6911961fe4435872b181635c426582391546181c2ff955d028e0a725cac8d71a5a467446584511b5a2e54a85859d0c0e1884af84d458b4e35128b6c171146e51e4329859110fe0b6c1728790a2cf2c0465e8af6a24b0e4c1ab91e922c220cc418816f1a09429e44d8897196a585ca554f49802e3d2262fcc5f04c21a94325837d0c9a57bc303862103723b24082859d23d1317e13086a50c960df43268c5f106657bc30386211cd2115c0824c5f81361a941308c5f11ae49c44634c5f81361a943258d7b0c9a33ac4d48189018e114cb1792b518bd428e1ae801705725284207499d87e24c4a39ad1671159098613088350dca1a94b3c899d16ea4eaa130c6a504c21b7439a882b0ea639a464990a72cbd1cd613090a3107e210436e88910d4a515c1af9599096e1fcc39a867b2b91428e352968b1a5a19ec39a426184c220ac734843b1aba1a94b3c912516ea4eac27486070bfe041c3108e39020a4b44096864d2146006c32a86792c8a5a143ad96571bc22adc5b18ac88d172bf455b91b11545098634586a52cf245b4b45883f146e594c130867b28b620fcae58b9d27b50986326965902de0982b45c6a52cf22dd469693430cf65a2a345c7350cf61a94a4f86550d1634b239ac6a50c9a192cb3c8b7102de563cacc8735002e20fc696568f906a231c33d88d6a14f0264853568d9eb20db26bccd7928c91c465878d491545003e388800e8d171fe444b868a9abb23446ae53cb81ee5a126f0d4ab1bc24f2ab2bc89b15922bf455b947713fd572e37396570031572600c945b91ae572a39ad67511221ba439a95c9119e15aca2d567586ba0deaa6ecd15155145b6b3c94dd21a259d48b6568b8c962dc4b454de1997a3782b22c09502e2194c2c885990e9e099c19b887f05da5912b3ac6e72ce94496b3c839323d211441ab883f224a34123f9c6dd28ae1c64b1488910fe6561c1af8042ad17592c3748e74a3e334b441f8a370ff259e446b95cb04c2006459a8da523e22702b44c25b28293d266d29059083e3d22b43c25b0e9d5a161a889fb08560b7420a568383aa2a12853c8cf03763c3432984891e0535e67c1885710b251f4aa69107214d1aa6354883b0a86267432986eb1af1064e00a8019007d063e0eb818f03255a0621d8e7eacff1b7c93456098f6a2b0290dd0a3267a486a151d60919720a8ab3ec2b106620c72b3dd0d10f36598e86881350f3d30be3548c2ea51b20e4946560790721e7a355c16f08aa1aac04b95d506a21934b318eff2c0d0986374835d002e52844208260832306440eb567988a64722b3bc56f067d59d641f84e50e9159ce5b38ef4ace3025c048835f2ba9327e64f8016899315cc264566f88822b22b36c59f0b461d22305c60b15c55756aea8416acd70c3c185874aaa4b549457256699622352455256678882111450e8088accb0adc3e987989fd33fa457f4a3782e228dc5b856639dea1932779c0771de559863d18aa09b970acc20a4a37946e372a7c5cf8b1549597eb26806d172a1d2ab2ecda71f79596e3fe8a5a8087010c022874cacb3192c326816f2c9a1224022460b9612182c57c565789ca2ccab2ac019002e5662b29c6e70dd25662b28c09b0132563c325564f955e0d0c56053dba7b6552a963c4db258d54963fe8ae284c31d2c13081f72a4a4d0aa6bcb710c96535c022803f1d22147a305c60b15a959363a68cb90e91592e2ce85990e914d963a585a10e994cde99b93650e3159263298171081258f44484ee58b3a515c32981712c7a3b929a4d34915a5) (ReplayFast.packedGroup 6 0x3f84783945701263d2456985b710ae1e847f2922908620bbc1148a9c9fcb2d9cac34f4989b24b92783c343160628c453289f515ee34fc65288451b1a3f444a18cd10b5e4d74850486b824e1a946ec9679119a114c4cb82f1012e026c4f48a5915c22b8ca478aab15ca39a41ed87fb146e32e418a872b1816132c5ec85ff020e1824783839302460ddc39d8a8107f210649b581d519fa09c4927854f10d611c2783c7fb0e56132c2ff860907b6289452c89e905e2025c55e92e5068635c41d08acd087e133c4838dad1292278a777c9bb103939365818b0525b62c02679ccf315f52cfe59f8b049c532e84114807a9b872cdc6e189fe919b20cc14888cc9bb30d442178d5c9b5b4224ae848cd91a22334186887d2c3239326c8c1f5046935766ec8ee516cd233641988d111993366a8487b90df9334e46183c097a741645f3904896ef005400b94de821f00e40874b4591c226da59fd57f22cd2c7e5718adf19fe2b9a58ecae315be2aac66c8ae690d70cac5a246a986820d0c1e08ac28c8f1d74b4342e395ae32bc57d4261aad62b92111c4870989064e0df88ce824f191c13081270446209451d82e3267a19f476786a91fca562c5e986a52b463574adb8b77163e064c02285eb0bce1482323c2e3024e088c5e986a504c228ec32346a98b7a150c6694647a67a049c412867d1d9e3f946ae86a910d656dc15b9343111e01ac0c9879b119e191c7148415066e4e2414f42e384461a94093882505c62f4c59f8eef002e368c6c8429582762912111c2230d4a098414a867d267a19e458e84af0bd62c7e093826106a24a9c6d689fb2d0a47c41c58227044205c40eb83f7007e01048054b1d84c2088c58f8295267a1a948948126852b0984352864b2be22c72111c261044612bc25e86a5024e357414a952b106620c43298a3702de3d2214ac26104461a948f496450cfa17ac991829504c239a422991391d91314630f8c5090d30cf432942238d4a21a409382611476431c8bc90550e4230f499e867905ba08a41748223111e1b846d6916d081e10ec8e648698d4a049c4348f07267a44a66d69128a3730b0439d4f0784c2049c51d86a517a6187c78348698d4a09840938a3b0c4a46e494d816f08aa4c8c32988cb067a21a428d51b9946e05c48dc8652a5371a94093826117a6357494d532388aa233a94dd13900323d22783c64b0c9a2dc40b7958f2372005c2a48045032616fc78351b98b7a591a14ac2952253098430f95f2852b075c3128294a21318948944bd3824e1a944198453119d2d76028829e94771d6414847f390561d643a7473d88a653da29ac45704be0c721f9c45704be0d641e04295a8460fcc0a8416d949a43f45244167866a1cf2093c29504c214d425c81270d4a1fcc8dc801b0cf605b40b347f384c214d409384b9095e0a5435487f32b6e14d409386a51476098425e8295095e12e43f986a922121244aa04a3b932e0a523f9c2610cf654348ab907f1682277c07f8353210e0e3c1c5821d07ed059e07b82610cf654348ab8b5d03b2059c5a041278d4a2f4c14a8261147644e430f8603024e1fcc00a51b9932e2dda884c261097212f414a968f1d021b9441a8b3f237201b4b2f91090ea1486e3da8ab49fc72bec5428a9b2a9a288a5e9c2950d520a5451d95b70d4a098429a84af052a2f4c30f94830c06421c0964bd394761a941308535095e0a5431294830fe6005a51dc6a50a6a098425c8295147601d45e9861f243528ee9a5807a8a6b098429a8fe31475484e94c9322947714d4352829504c2187c51d8f11290531e657e8c391609269e10189fa8a6b1a9458e89a704c214d489c861f2426180a5bbc6a92b6e005229ac2610a6a1a9458e89a70cf619e41308625052a098435495e12b6e59624d3c2950cf61fce41e8d2c8a6b187c9f9429d87ea0a7226bc76326fd12b622b93f486eb2c2c5878b4d16090cf62cc84891e190a5e75581bb119d0a5635284ad052a546c14b8261097a0d4499e8679045a10ac8f88ee506ea27ec85180190bce513214bc6a5052a12b413084bd16ee0a5c26b87f32a360d44325864d0bea05bc19e807908563b941ba8c78867b05bc42185350ad60cf43f3c22525350cf6ac395cf13a6024c4d3802129ae1b443fd87631ae2412214bc67b180a237a14ac4ad06a248b43528261052a12bc25c8297293e0cf499e85eb2d0a27ec0b8820304421bf44d1433d84c212e4257864b0a921674696429784c20a5425c84af0d4a19ec32591390a910a56256835104c22c7c3f387ed163a4cf433c91f1052a4f3c0b893ca852b0d442158ee50566088400b82ef255227ec19e82950bce0a5c05653cf895a0d4458e933d08563b948f886550fce1a94130913900324f3a772c4531ac93766b178dd8963b42d413047e78fce0982537c7fb0c860aa43c044ad8d4a098458e84bd22f219ec25684d78fe6098425e8d2d06ae11444488ee5108e29bcb1f44ad8d4a2c7413084bd09ae17cc256837502e203c43298e910b32146c28e876300a512b61308b1d097a135c2f980d30d4a45e42568679146e58a43d094ff23860f2c1a187130dc61b84a2656598032513226bc61f04c10dd613084bd2c7a0dd426b562984c21a9458e84bd22f2376c256c7f30cf64cf413084bd16162c3c58286d10ff612b45518d7115920d5c22890831122)) (q (ReplayFast.packedGroup 6 0x515c29f810282831b743a98748824f003c19e8127028220ec2a18c0724c21fdc5cd816902e2102c04a8ecf169d050635282a30566003c19e8099024e0b4497281410ff220c45c488cc82831a9415185ff17b20cf404c82b305a204b40a08147028a003c0938e691a5a231c21d829108120d7444881f503f60a841c68b1d28ce19ac6f096568813049c04a8e750a7e462c32985bb2bd10a8e1598127001e0cf42bd82a30d4a132c2d0859909c6164c7348d2d0c96194c21d82910caa3bfc0b4817108120ffc081868f0a9e15dc43f831f067209c40ed946d112207d458b945f163a2cfc395927d0e6211bcaaa86db060607346fd8b2d127609348538a0115fa2adc5ac8343268d0ace093800f0d4a3a1419e8099054613a441f95cb2922040e15186a5024e02545b88eff05822f34b398790801f0cf43528103001e47a41ab859d22d9003e081833d2c46040c19e86a5170a02641518127205e515c159860b17b217fc0838609001e21ac31192e52a9204142e28b710ca62244aea8b670cfe229429386c708765a143c882a714de4b24afa8b632aad003e352833d0206182c2ff860917b2041c151945705662e140938c0f028a051c08e963d012a39d44488dc10a7e3f94599865506822c542e196490586124400787f91e5e40fc5f48dbd0bc6176c44389971b5e51e456349979ed6183c396958301ca3bb41218ac5233a2aea307cad324522a72305c5a10b32592473442b389d220fca134103867a1a9459e86a50c16265ca36833d170a049c2bd82a30c5211448f488cb0ff216742d085970c962f642ff93e70caa2d9c340867f114a041c09186090c4e0b0c081873b1afa499427682a705664b64377930d08e609c49649113220230bc307872b09a625cc4be8cf8985f27a45708adf150233cc55591a109a633f49eb460b932e0cf404c86a50c163a64607c1270c4e5842305c33d0c16188c607460b8d4a0cf45c28997024e57ec4668c2f0876182c5ec85ff020e051c0a08b63201610bc1a8838a8c1710ec09386a5170a51a4a3684cb0b421664271860b1c1e231c325865307a25554398927d1b5219545b38681114a05c42048249048627f456b8afb15420b8c16180950946340c10d945f1a1257e2617c33d0d4a2e144cb876728da0a8c73487f90b3a1684a67872d0c962f642ff8d7104722d9c0a28147028249949d08d79153e598454d48cd95c62b8457287fb1199265e19e82a3227613a441f8bd9132e4f9c1db940c932f1a9419e84e90bfe18245ec8107185e44ec21d8127170a02641518997025a04142e292d116e2194c5b3867f114a149cb428415245a4b241538a6f2bea2d8cafc878294df582c55e499789d217fc5ec8099023a188c4cb8a6e8d57186c947433d867a1a941518a372b6e0cf435282a30d5545fe0ea831f08dd183e3078af69c1f2c0c7078af69f0704848bf4cf395c230e456f4b8997122c3c6798b089713527c7c1885725b652ea51bc0152ca91aae81087dd056e10c43c88b4f1712364cacc433d85461a940938a3717120cf4b2a816f0d56007c7864b8988aa528400c9598867b0a8c3528e6924e6211c9ae816f0ca60cf45f8812b0d4a0a8c7349273108e4d740b788cb0c9a228451b96530ca654ac7868fe5114a104c16e871f054e0cf42ff860917e204840838527024e30343fc8b892592444c3c087a3290e4fb4542535d9d922e745ec4b898d4a28dc1518e6924e6211cb2988cb024e2af4a9f8ae507a205bc6068f0d0ca6193419e88911fca54ac45288a117e217fc1a08413020e048416e83a30c4e1c7c11c8bc117113a4e74985da91b3233c46c88caa113201c844534b83ee099a99fc24304fd4cde35c885c967b20ec4638543167a408445082b70f354c8e6058b0a96ef00645bb52dd81de4a1294dc6e91465491e1158720a3e304441d251cd8b4e21fa7bdc6db1ef546a623a85dea2db22448b68652a2f30b74160516d82e258f28b3c22b07e20e226d7cb0311a255b460f8daea2530cac3d48858a18f119c362508984964c4208fc34f023d3dde4008f7698bf0974a0a411f823e317a805caa928a2128c5574f4983aa29fa783c7af14861bf26ecc2a90f0535769138500932f0d744cb8094988f128c5d385df04062fae069923894df265ca318094932f049cb2884c92b952336571956b1b1a2b7a435c01d1e910c3e36e91a88547114c15188331cd10a8e151845317d50a8e22986a52cf2265c17880970136049c6ec88cd10d63c1c151839323d20d5c46587f919720c546ae83770782311c45284330862041c96e809303b6183444881230c96515c36389d52592444c1fc852724fa1cb48808271049a24e480a8941061e4fb48ec8a84861f2abca439247065629ba151cf0710d61a946ec9679119a114c4cb809701362c543068e69146e1fe418a830f054658fca2b889101260d047a48fe517d20b0c03c84310fd64db4177865504521db499b84910bb6178c81f888724fa560c0728eed1ae22b1c9148aba9ddb2a7c550919d15290a8e2298e690ff2026c3528997146e59e404b946d0e56132c5ec85ff25ca04b4afd8767028a051c6b882a3153e3bb499f8aa09e0f21ac3528dd92cf223342298997012e026c55891b31cd21fe465c8315061e3c1c1ab83c1020e048c9f68a869e0f026c51b8b0116060bc404b8ac30686) (q (ReplayFast.packedGroup 6 0x53a172c017003200540d289ef26ca4f2437889df007e01ac4689379194e416420c933907b6004c1b88e3d0d060b9414f952106da034c77b918124750dc69b2935b279106969b293c9001e297c32b9365279234141e88a3726ca4f240078a5f0b8e09c496c8019002e00544b2803506e2004c1a583490bba034c2ed8d5b0c7618dc4d1817708ee128c5b988e516a224a448c88ef02b6039c02781c9034a04ea1b8c01906e2478482c8a3726ca4f240078a5f0b8e4b6400b80150bba034c6ad89a31d4a271c21794bd22093a962e391ca9ab700648f09059045648e4752838e86e30dc465a8da486e34d949e4800f14be171c986889326ca4f241e88a37001e297c2e389df25b2006400b8015131e259401a8fe10bb6223431b847b0daa1b246e785511ab60dc28d6c5c7177528de9b293c91a0a4b641e893652792003c52f85c70bba034c00b8019002a28dc4e389df271211ac234817b034646b452189ff20b2478421791baa35b4d949e4800f14be171c96c85db07a2277c00c8017002a263c4b28035277e46b466888ff124a241c8098e9f08ee2dca9dfd3652792003c3498a5ea7134b641e893652792003c52f85c70bba034c9c492d926ca4f240078a5f0b8e0f442ee8181146e277c00c8017002a263c4b280351ab61a4c8d653898832277c00c841b059e41648f0846f237752f40ea923aa35b171c2ed8ff30aa218fc80980b5035224a449388e1165a2dcc122839e9ab717740c085db131e259401a895b19a2004c91b8b69111a07a423d8b50946f4d949e4800f14be171c96c8019002e00544c78965006a48ac2ed92f9112e226c68282d70abe334447f892512f6404c23b858716e614c43bc888c93bf4d949e4800f14be4b6400c8017002a263c4b280350876277c6d28a3713de171c330922f25f232d444b85db0832108482c8d050abe3064668843d087e056448391170b0e356a51bc9df1b4a4d949e4800f002e006400a80451d922fbc63291ad146d277e9b293c925b2005c00c8015008a3b244ef89ef17de2ecc51b923b137e1a440ea8b2918b21954743d35b132d277e9b293c91a0a0f4421d92d9001e277c00c8017002a004c52f8965006a3f8432b8e8708be117435f86c50d224a3c93989969d0f4d949e4800f14be171c68283d108764b644ef86570bb612442ee8019002e0054009898f006a0dac7498203166a4e2474391bb0e3d3a1e60287eb0faa10cc7435389a6ca4f240078a5f0cae006400b8015111e1c7c38e8a370fbe1d8c34880211ade26fa4efd0590032005c00a9387181a277c0b9818d11bd4c36055930d11194e1e00c8017002a41648f095d502e601d42168e86a6ff199431f8555112d474e21d91d307814d969b28019002e0054764806b190222ec8e98cdb13a54d963488a36a6bb005c00c8015008a3b242e38bef13dd4c36363801700320054022806b13e61d3435287570d96268a972c6dd0e994b6e009888ca5b34b6430b89bea5b3005c00c8015008a3b243068bb313dd4b263ef8d268a4312f4022803f25921d7c30f8520a59312f485a861f0d065132960c075056e4b9a95bc019002e005445d86912b314a3e67195d32bae11c24e5ca1313960a6a930cae90cd62c4a90bc34f2625352e3a494172ca5305e60b966b105e352a8fac5fd038259328f2d66d2c9a0704302519d81c217728ccd2b70e99462e5fe901d02424efa206cb2509ce09743ab86dd26ca317c206804306b239448fa9614a2db15cc1c794e90bd61a22889c4b70bea4a6438f4cf394ba003c53a4c8f8b8e48bc44b85db05ae06042af8cd111d6019c48c896f1362444c8b680e706ca323c679888ca2db002405b92c0a227171c2ed855f094612543e28c8f01ce02dc05a888d0ef2356a647c5db0abe2da46478b50a14f002405a8d5b222e402e2c385309fcb3bb40078e989eff01d43464f4596261a545794f419e822c4a797cfdf15913ca6373848323313c3620a840f0376485a77fcf4515913bb67948b129d332bac57987ab15dd3a1656c84a315f939d62208abe982f59ac60b4e6981360ce272dc243099e20143994e0f8c0a17fc0e08e0e9b5f4dac6d784109b970d746e54e0fa5a204b42f8801d0d06130a6b5c7b71ad537865658b07048633d26dec25d178136be1af9674965f13342678b2e83a319740e84d79974a216498582cd04e65542684cead15e6195c5734cf3a32a1b5c3e24c8fa28a0d1466787c499074a649c04c6b80f6301472d4c5b911e123a617c8ab0aee1a22607c6ad0bfd00ce007803297b313642904bd387c20d1c6414bcd8dba1d5438c4b8d816e06045a44b898b8e2bd25c0c11d27c52cfe1a8838b255203fc175807a94cf17fc30286ad0d5e03340208ec9107a299a59ec83b106a13aa599c6cb1abd067e0d0819f07412c760e68c5b19c52c5e574938715fd1f4e3e98c6b10f92706116871a932f0064a1848cd9d9201ac5e947f78eae45723f1c94505511e463d887b311fd1a9600c8015002e2702305c7bb23c9170e4498b8088132234647839e867b587457342d190662e32159c75f0b810a8e7bf80e685234ee48da414582de3c32093c7e310fd040e5738ae51b622b7a007c00f067a1a940818451028a47a2081c00f067a1a94093810310760f7469641038d4a049c007833d020639a40a2c8cb1062235a081c6a52c92) (ReplayFast.packedGroup 6 0x634a7482252991008e7a18ff11fad00860ea86190d89006621a88aa802f2b443d18ad4802b3a5456f4013802a005c00c80450322412401180ab0026008401a8b350dba552c9ed87f90eaa48a44df406b804602ac00c93652792005400b804500260084007806b13e631945bb40358322412400b8019002a011401180ab00d64d949e489f30d4a004c01087a30d96075c37e820f220e259401a832d1a9233044008f7b002e006400a8045004602ac0359365279227cc007843b270d004e9b293c9001e297c00b8019002a011401180ab00d627cc0eb819120924b643f9882b137e05046e889a30f8a271c468801320b24dec9bc86551b4227ba009c8d100262e8c108836b13de106465347c580d64d949e48017003200540228023015620ac0a089a313e6003c52f8f810d49159633985218f62225a1bdc60b16b1008e00c8017002a3b24035822f13a6474c01143718aba176a011c023256e4f22117c19120920f9496c80232792005c00c8015008a263c4b280351d92090c2209357074a4744444888b069632040d288b90e621a440d68819165a24043008cfb1246133423a8111137e187c4f785db21be0c9c7e041a59886205c2c58732807f222c4438d71116a286a011cec9001e297c0c890490032005c00a81a513464b6401f85c713de01145d987230aca1a445f7923b137e17342e7898f006a500c5948f9703a2265c32a8c65004632fc4e341d783220f94824403f8032005c00a81a513461b2401f8da5111a22cc0c8904912ca00d40eb92e12096340468286c907a6090c6b8834b069201cc61b858d08ea2d1440e41d78032005c00a81a513461b240078a5f007e3694446801320b20d040c8904920c24b644c78965006a080c10381d713de34141c9925726b1075e330922b22ee176c24e86f9171a227201fc019002e00540d289a30d9200fc96d9058807f006400b8015034a268c0c89049007e1e8494b8ba50d4a080c5dd834129f6265c468937b29d2307a01fc723007e08bc1a7801703223b2495883ed247601ac1e0843b20920f940eb89971a5234aa117c191002a006400b92d9085e0d4491c88df26b2034c32a85dd13dd075e0c890491d92005c035834f07824ac421d83ed26fa48ea01fc019002e00540d289a303224124364800f0e46011401f8203064608c482586fd00f210d424885471a5600843b487a3067e1a9428f879b137e1fe491441a5801e297c0c8904925b2006400b8015034a27bc2e381d7138e34141e982430cae1774069822f085e48e4101827b065a37cc4cb422fa5b2005c00c8015034a27bc0078a5f0b8e064432b85db0922075c4e3905900262eec35287d50dbe0a8438f854700f208ba150c7d50dbe42520ebc017003200540d289ef001e297c96c8191209248bc91581810cc2225c16b8965131e171c2ed855f120626bc668897b124a23fc4b586f1006a3414809847716e612a45dd87c51cb614c20d2c1a51b4a34141c981910032075c20c82a1083e080c82c91e126b10a8621181912092090c1e992d91642003c52f8019002e00544c78965006a09ec13e832d064211742338a1b111231946b887311cbe1b142c6932509e63f320ebc00f0032005c00a921c834b06448248d05034a0c4c352948b26c2265a0d2c019002a005c0c890491a0a0dec4688021291631dc3524191802e006400a804500d6064459a82e503ae0a8496c8017003200540d289ef13be4d949e480451d922ecc2b28bef137e1a4491d81d516524f8462c86551d0e271a150c06b002e006400a804503222cd41729059045606944f792d906e2271c1bd85211a7a26fc91d82a10ec200842b281d518950dc600b8019002a064459a93652792003c44982a10ec247844488c7718ca538a150c191166a416411581d7002e006400a89df007e01ac150829f07e20c7c86e923a85cb1d5c97241d784e2006400b801507a20f6c1b8419193be4d949e4800f14be09c400c8017002a06446d281d705ca0f441b8c8cd13a50b969b293c9001e297c0c88da51cbe277c0c88da526ca4f240078a5f25ee005400b801903ae09c4022898f12ca00d403587bf1a3a1eac3da88ff19a22d64352894b13e602ac36482e5112a34141b88349203d0dc636489b3126208547da86ff111a0d2c5a8847508ee1cc439586370496163c40e42e588d20cbc92682f90e59075e4c78965006a0f6c0098dcf196a107c59b92f70cca0dac92c88ff04163ed444641918de2005c00c8015034a27bc1bd82e503ae06441b08371115a22c4b1a89cb002e006400a81a513de4d949e480451d9201ac5d9959917de334caae49cb85ce0cea1b8d3652792006400b80150322004c1ed89df08320db423580d306e23bdc91d4371838e006400b8015034a27bc01f8ec906e1064600b8015003206944f7837b007e3b2482c89cb083228dc91d83f101fa06440a64a3793be3ba24e5c2e520b2075c00b801500324d949e481a513de0dec378800f11624a5c7628e4f26dd075e00b8015003206944f7837b1c7a075c82c8227086a0e3c2f38f2c83af075c9b293c90032005c00a801306c2003c0d289ef0d06151c34281731c7a0b941bd86f114be00fc0358f4d1866105435289cb1ee24d741fa41d7a6ca4f2400c8017002a004c1ed81a513de1a140eb89df007e3b2420c836d1dee034c91d83718c42))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fb45b881990c992fb68aa816917da0d7c3ec87d51b464f9c0489299032e59728a6d15502d21f648a6878d0ca645540b487d7254e0d446d38ed3180e004a8a6c6df229a570a9f3cda30a86194c0c6817100f614cc048435f86ba0d7a9f1c8b10e421064672409f802620dc04f4191832e38f433d80f705ba0642661c88b19854f6e44388970baa1bea9ecd3d9284d4f5e83e92c2a79f19548f953cb911e0ef40fd92b0a7931fa425f86830af14efe0838cf4a73703f4a72538986861b241e38faa969318ec31b817708ee2d229adc8ad0d0a3b3208ec11d27351cde9ad8737023a18129c3c1c32cbd0b164b3893f05894dc699e85ed0be250d425c8842a30b03f48c2536f83a61b0a9b2c82f0e9d4d8e2208ab886ab223c1a98354a6bb2a947be8adaa6b71b9c3748090a68b01dc727950ca627139c781530d882a369c1604f5da6ce38f43f58f5ca5cb0c5c13652db8e462ae481a8c90a5a358ac54751898f7a462295bcb0f151a396c56c5297907620f40094b9f8dc62e7a1aac34f06aa4fac79650378a564d8a707c5ff0c0a383c0e092d10be52e2655685c7155503460688090824b40dc5574041824a010228dcb8915d1131e263851aa4af0c64185887ca4770cb4a6e521d86a210bc91c8415018e06240c851e18ebe577a8e9ca9f0f562a6a8ccc6d5111a079c3984f2da3321d22617cc2f1159374e21b8f2c9b3f386c6e98d9f0025414e07c9052a37702ac2ff4df98dba37e28d4c33910fd465e1a98355012145fe426826110ad44f621d937ca24703e41f6838aa20b45b445850dd808e04f2804c00f0d1103ce07980909943328444249eb8a0627aa729d6411b4e07f41afc35f012108d60e08012818b1d6c12e90dd201203141e093d320120f043a5812b105d031612e875b018a1d34723874a818b097406293450237113c2268012818b113c06290dd2012046c1f78a8f07860154374843b04ba1d6c417874f046a45fc14f42358eb608d4b1a828d00f221fc27485c0823709743ad8e53271a4f4c68d40c5a1ba402412e875b07d64eb49da843b1a364e6c08d80c5151e0e2c20c8ee8a1bb1d6c12e86e709ce1d3284ac70f0be9416636f908518ee3e3c1af84b7012103ae09d813d016603aa414c8271052004a5e9ca0706de00441b98347083a45f2539c4d9164d0bfe30a80e307c21ee45e985df14e6222c17f4bd381c60f8400886f917a60dcc0c2917c836706d40d983c0a0932014abb8856a0431b24367824e86f7417c97c837a8d4b02643524ff199f6126c5ac429d8eca0a727e6c35108293efe3cc859d0f3915ae3cc879f0ad6151a7dec8c7119236fc0e180129f4311348cb4f6d81f606642f84023865a33043d0802296772cec9c64d79a8661ee46bc4f4f95ae2b64568913d15a53d3656b8dab15f53d0e20a840f0376116a796ce4f11553c5622a845300253b2635780129d4b2ad453d8e5b15513a5627885e29d0f2c4472dc5b7004103d607a809087930d0c1e44da39b465682476c8ed1609374636e8bd10e3615d49514b71857e3efa1eec6df07ba1f34b1896650f2e1e64009944b2b522dc481081971f7936963698fa089af12f426b4da1895e146a6c4c71b0e3208b425f807a9acf2a2c30a8ae4991332240094d5b8dba1d546824d2985d608c2682d66d2c9902563ab80948f0f1b942b592450f0d334e34a8ada96f749d44f84b5784c21af244fc6070c06138431348838386362204ac6dd2625024e5758aef1a7e2bc2048c091012a024c00947878f0e1d22439c8971625011666987cf16263b3c3e887a118962b2c41186e504e2397c57a8169008a21cc3cf82bd1132107c55c94f11ab6116a439c7cf16261e843e686e510462bfc1e88e5f15ea3b3c0ba884d14ea28143c6944915720d0c44f91471d3e19bc5ab404599a63b3c3e78b130f421b944118c4b15960f4472f8af502d21f44022875b10e6220c682878d1f6e34a42a2944904b6590455c829d08320d0c5bd4d059626397c57a879f057a226420f8ab929e2116c68280992ae121ce6698ecf0f9e2c4c3d08c4b1cbe2bd40b487d1008a1d6c19a88731a52226420f8ab929e258cc6adc1c30ca534a637288230f9e2c4c76787a10f1a34a42a181692892004c55c889f0caa558a694ce5f15e9341621d81bf036a11a4237841f03aa2ae454783f101f23a3a669c8230eb6011443d86e50f2e40747db40458eb6208c37288d30f9e1e5c59a874904ae1224ad58044997f058c3284ca79926004a64bc66115d13196273848e9427284c14f42ff830a0bfa625c25d0eb62cd2417c82f105a004a5bbc4e12a76503a5b9c7692cee14925aecaa71e2a2a425a2cb2d12222d644de87bf23fa206c44b855919812cd63729122946f1d6c13349ef8dca3cd24efc6ad0d5e13843238012853b2d7414e49d387da3e224e3c20b000e00441b581811ed91fd61f587f51c7a237a0dbccfb202a46a2021c3f100a21d8c115899d254a567c5e883550962010a0a9c0511f4a048c6b381b702a526fe0908bc89347042c21f83a0845f50ac35786ad045d265e01c803b19ea28724c7c8b7060a22ea4b2c7631879233636f87d511521c642b98c96913b214423847f388b2004a3e2d43715c91a9604d845a83af2a1c5818d2f15a506461a8842f26e24ad2055cf4f0a4500d61a8842f115622b45e18c050fd6) (ReplayFast.packedGroup 6 0x41ea3a3c8931dfa20ac776882f02561fe4ad08e111d322fc445c874719b5568609580f709ce2fc47088e989a6b560c77e875909c234d4adb812b2b4156de27090072ada2f2430395870d2219ac59455ab8d4e1a8c00955a995ee1eac58055a39256404aad0c82f262604a2acfc4e709d204ac64f8128999f0d246674b3b87de2cea08ec6050bfe048408e8d049677048c59d9599a71a139c07b5591ab222be43e08a34ab231ecc3d5961eab1f2fdc74c558b8f561f0453494631601561e57187ab15bd560e56a87ab15a155e6abc83e523a555deb0b8aaeaadb2a243d58a84aad71a5474c5563aac606e400d5563819606e400e555f84420e3a1bcc6bd0d7e156c1bc52fb900a213c97d80aeaaaf02e4864554b89ce55062b984c2a44b310c40b9224a3db4ccc8f6553f8946184444386ff195e0844109820b1f7223bc66885610ab6178c28080e3009554ae3ab8032aa4f078410a552187960d0c900551b902e2f5298cc69f26313406364888d1a020d8c44c51c58dee4712788c69112e92fb63728bec98ff3c44048436987c6012419681d5027a31fc511932706d222544ad55038d365702a7bc5b72356574442f880b120e35aaa77cb6f111235c2a72d217250a4a94a71c6e10121320e9ad8c832505537e44487270745537610594172289533e2c794cea9af16dc68c885f1bea533e17c8906a977465c1c74e138b8e384aa48c5c70c7618dc853815b010e14c233ac6752339520e06980d0a8f34be42b28cd113b2481445c51eda3da518e8fe9590a8bf1ee420d821322a151464059024a89b0754611544b8d2217f4a7788b6a8931a6c92d86bea86f06042f14c8f991e48aa834c3df20d20dbc1b9917d11120b5c8d8525987be3f1c37f945d1f620b5c92c543587de188c0a9543186ce2232a15c34701ba0dbaa0bc88711162d2aa0ac93d049d503680c86fd0df6082c7f85405865a338c36d8f7b120e35ac66053f38dce1ba4aa453eb8c3e49a285ec7810f0620043ff90bca78307049e053e78b6e2c3a9e2d27d2abd2d260138b489af301946bc4a67801e299a96ec8b324614b1607b9404a0931b248244b8d804e2e32891c3612d1943ce07b95269e53007c7944297837a0a5a847d19727893bae1c98eea926f184449b4b9f803e2e7a639c61718b10d661ac8c729f4305acb384cbf86a632fa7b2c34f224527be41189ee9ad30d5c7d049d3869e274a1adc8351ad105ce0078f6481ef0d640b9409181ee02420b2c165012105ae0b58090825304a404840ed81da0242078c0f1012103be077809082e305c404840cf819e0242064c0c9012103360668090818f031c048417386b60242058c0b10121007600e81728037006c0b9412d803604b27a2ca9d150e2b4c63f8b029e1f2a8c70f8ad89d370f8c8c84e0b88b201b2696c34f13a6048c6fb845908ae4fc4a0493a71e1e09a496e8090963b13743118600945f1f544768ae70c1a1f5458288ed163a2bcc57385c70f9a2c3c3d08a2f0cbe3d142ed88570ff2515469686910ab937f6a2a87f92a5d28be3ea87cd161e2c144768ae71d362c748aa81750f42423c6fe88590ff228bc21d952e945f1f543e68b0f160a1e8442c8805100e45547058a71147a28040ba846f08d243cc5648ddf156e106c5178b62a1e71f343ea8d9f91ae367a705c3e507ce0f441ed8aa3151a2b2455b80f9250937f63d087cd0faa45540ba8b1d161e423c57985c714e228f450090f3100a46ac70586911bf9382e3ea8b1d251a2bca6fece0b0faa39fc21d87f923d22b241e88dfd0dbe1c9444683432557370455b50f38faa1f345878a71147a28048aa81750de21e8458e8af3065623fc87991ab0d2e1f543e68b0f14e228f4500915502ea1bc43d08b1d15e60cac47f90f323564a3632b9502a1e7215c4b585c70b5a37d42be857f0e561b5436986410952238405a85dea11f2c3c5798a71147a2804589945518221a7484788589d371f5457387cd161e2c745798a71147a28048aa81750f42182474d8b1328aa304434e885710b211147a291aa9d371f543e68b0f0c122c745798a71147a28048aa81750f4243cc3118d0911ae2a346ed8b290d8a1a4434b86930b6a231c8d58e9aa1e71f543e68b0f15ce182458e8af314e228f4500915502ea1e8456c8937251a43cc3488d091add4a363fc883d1076215c42c80130b5a06748d550f38faa1f3469649378b8e43ca476c7d50f9a2c3c58e87a1251a1824310861f1bb6235c56c85b71a3224dc476528da2aa38148a6c4b7180d3d162e3865f0aae176a476cf4511d9423e22291aa9ea359bc5894e53a6c62a9a70bcf510bfd376e0ea8a8c997f08941004c419c2e3c2c0484c119626515445c4beda11e421c048409fa51a027a58ecb1d17da45543d0889902d210643d08c410386376caf5806b1822394a620c4190f42104c3c68ddb0ca12c768a687d50f9a2fb48aa81690fb22c3c58e8ae7267a19442a28c0786be31da58eca71147a003c5898ab714021a440ba860d197e301c56483cb258a4f9c220841b255631047e08b1d16594f9e1a186bf0d7a067caeb4c0782d2301a65fc69102d24f9c5648c07980e32fa9f3ca71147a003c5898a0102ea4f9a65fc16906ae3e840098ed3089e066420b878d197d4f9e1ed8441068627fc9629237188211ac6e781dd039a3fd25f6d15502d2)) (q (ReplayFast.packedGroup 6 0x41345549075203a138451d888f0dca1ba437385ff0c0a1d3c6c293711fb21a8c082806d22c14136556800f1572012430e88bb0d2257143015039a6fa2ad277fc8b31ca622e25e3c8b3178d3bf637081289d932c3c9038b0a9d831b94a894bc795624b6c5534747900e53b234fca8301c62b720e7c6e70251044e0838bc680d701ac30d8ec900d73b043a3800128da01ac449927d0d3e3bb40078e9902263bf4426956d1dfe3f940e795869fcb198464747478e8e01f403f80812b213bfe0e7860d2b0d073e449869f1dda003c74c81cf2b06196c65a889b2aee10641a88ed9284a50446d38573031a1a32676c335012e01446768253172e44d276cc9bf22723e0c0094ec991261a7c776800f1d32196c594869711261a7c776800f1d32196c76081cf02261d1c77e884d07ce075459486932b2201fc362932721ed3b06449869f1dda003c93c8e989b430fc48c2469f80d630ac3a38d9926361a7a674c4d91b41073e0e788931dda4c6c0358893039e3bb4615800128da546c3a3869fa9a656420e7c893001e3a640e784ed000201aca3681131dfa213430b865b111a32d41a09577113649f483284230d3e55b4647958719b75094a088891139315cc966469f8002185c32d806b28da1d1c1f381d500422ca42d586910d2e27220e7c001112601aca368747039e182434f8eed001e3a642e395870c4255b432d802116521a4c1f381d511361a4434b842313932e54ac888698e620c0c395469f800251b4035927d02261d1ca8d8c2b0d3e226c16b84232b2201f422294db11751a7e44981cf112a336c33896130f561f0431089c92ad9073e449869f039e33a44344d4b9db217fa674c89300023bfc1e8888b00d651b43a3963b2a3633c490091d525ee347451a41cf8d3e073c3359586839f13b4000889319d21a7c32a806b28da3bf43d083571a963bb4a8d8ec11d3200ccaf786912986073c4699257089a2ebcab64ec18e8e199c315898f11761114ac84d4b9126003c32d8e98839f187444a80012a0a51b4035927d02263bf4426951b116e2034a3d88bb0f8211144e491ed039e060c5e7469f8002224c035946d0e8e352c77f8ec11d32171cac3889b0832108c20f957706ae3b1cab68b290d2217fc26587310e561fe4181858f23d2564434f8eec9d8f0fb493d4ce989da00041f383db2ada55dc7d28ce928213b0644d8893001e3bb403581130e8e0b5c211841f2aee435cab689c90f5643e45dc8def14c2480a4e4c06b000251b41f3951b24fa187408987471dfa21345348af916b2518c999894b088a072445d89c908dd352e4458001112601aca36811307a2226c211927d1a963a640078eed19e24894900958b15f1352e44d841f2aee0d4444585c72b0e352c20f957708320f44035927b01fa0fc41c791d30406449450d4d4b800251b4035927d07a2226c21182d702261d1cab6861d1116075435f90650d221a4c6688603020e454a674d121164d336e57c87b314c201ac000946d2a3651ec68390f91bde2ee4708903897e313642579108937f1ab476444598f6637bc5dc913f21f105163338ec080d756a4000c89308b23bfc1e88747028a0004776963b1d76320497b88b918261a44ac882f1060601ac975808389d233a2000c893001e116477f89bf1d32196c44d84231dfa051441783d10e8e1e845f886910d261a5c4679591087600040ea846f0d8a0c7c19085a710fe1d6c8e940018e8e224c0078e9917e21a5c22c8eff137e196c44d84230d2656440418efd028a20bc20c8cb52aee0d4434892cb275613a4467843b118e4194426956d1a961d6c3ac887523a63b1c11f90d125d650440008cda97e3224c00789bf1d32196c65a957706a2116477f889b0846106477e8145105e0f443a386bd0d7e2ca42d381cd08be55b45f8806b2af215ec27485a52b22352c293875b0c6e474c445920e97e31d1c1788da72b2205642be863c90d3196c7f241459126116477f89bf209a55b409080991dfa327c776886919023a643488bf109ce0512826c89308b23bfc4df819d07a21d1c77e81d5193e3bb4b1d8c2325ee11bc45c82f92b21327e4158b74937f3bf430d860d0c2e327cab695872b0626fc4174d35a6260d7a66dcc8f2b0d21a634a865b1c963fb44344c9f9dfa186c30686172ada561c94a9582985320bc98981710dd2324c64f48698e8e3aec83d47478f7e1ec457c44598e8e224c66d84e701ee11644348eed23d20e4c9f28c2890d3336c273845910d204ac7288fa090d321a422c8cdb09ce03dc27484cb1a6a3bf4802801307820ee417881072b3e048c1e1875b2ada474c30e8049027213fc09d904d0ab63084ab5486988b2336c27380f709d2132c69a8efd10d2401400983c107720bc4083959f02460f0c3ad956d23a61874024813909fe304c45d813b0ab61c14ab5c17b2b2121a666d84e709d2224c45d8691028a55aa22cccdb112613a4226806b08b23bb40dd81c3087621a4ac74cdb8e8e336c21d88831f2a181c22695798d22224c03586ad11763bb27cacd3702520edc373875099b7224c77e87472b6e55e48e98d350726185c7ca8eed2b42181c66d8357185156de3ad825d0e9d3e5669a86170e8e224c8e995792b42181c66d86912b56392c4c78f9511763a64222865b1fda5642ad0c10702463ea4ab6507b931e564266dc2652c36) (ReplayFast.packedGroup 6 0x2da457a936714ea281452087e326d64a642a7896123da1b648a049618ee20cac89487a91a2a326c5e68ada92af223c1a08b788fc700d455c902f1eba146c57a936714ea281452088ab185e1e843f5818d0fc6223c1a0836b1776080c583871d0eae1d549ae47e38ee210446d3841508760b04153846908d6076c192832b039a40dc85e40198ee22c4437887e315720d442178dd3115622b42bb807b05d6484c17092a9243a4ad420a83c312ae10ec652949900320fc47c547e38d961e8c53a8a0514820f6c65286fd0fc6258200cc419003226a4574496187b61b2c53a8a05148222344b080b90b9e172c1b68af515d210644d4c67b115925861ed8ca50d96223423c87a30dfa082c10991b111ce00344a2894f12de258452d841d1fc2074c25384710c2e0c944f14961a18615448f747e38416084c36587a306820d0c1a3836706c6258452d90c30936154440088e70fc61e0a4b0c6cb0f46074c2358471030e10ec1928159034e105c22582a712c242f43bf8589011115d65888a75140a290432a936715fe2f7c45488ad161a1e84176841926d610bc36594b90a9e15d455c95690dfa3294109820b225a2ba485c834714b619740e98af519d64c244d492b320f21a443128c7315b5296e365890311fe2514470847714b647be3c18801055144b633685d9225a250a5efcbdf115147b647588ff1256238423b9012a3a73d0444d8b1282fb05f40c0813ca37703c42f95185803e1bb488951618cf622c222cc7b108b10ba6174819500f544f61a792c7232d44d62b7851ca24b17c42f680fb16824d4a62ccc59162144860ea83e30275446e07885f0a2271e643ce859d0a8d046e08d840ea213346458850f792d212a286dc3e30092075430c85b7027a3f5c72d80d31a25435e048838aa12b2b5472d8a88a0f7396c542504d93be25d281cc6e70dd202427a6c6571e993f0e57b8af90ff62bea64dcc9b160d3ef656987fb15a93ebe5828b0f0ff62c2a7d4d45516093a1e1ab81231f124ac49e582bf08922c749e3859b0f3d2dce7438ada96cf127437f470781e6034200cc00f00323ebc55c4019801e1bc42e98b170922213420c83511f522d9c33f88d500324ca4a3a92a305c2105432294990e0e0fc40a4813f17fa2c745b94faf801e1e8c3658a751482107437e89430c1a2da432a8fa9801e213420c92549b0b026c12994a29ab7110c7e14c29a632241c902911a98130e341168c090be60e2c25b9196871b0e346148390990b0d7cae44c29911e444c8cb4a3b94762c8671e843516412f1e09c8c851c3d2e1e37194e296431a1471e8c05045a2c841c7888f232e2e0e25b871e964338f41168685180a17ac5904b5d9eba0d4451d8e3d0cf622841169105071e2c8638f92ed29c528ee1a888df180a1fa407f89fb212a22422d4c6930cb216a435e41f989c207e2046c0790fd202320fcc6dd0eaa1d3479681f9170d23b65fe86230242356c2ff47059836181a1eec6911d010da6501835e82272a9c51d8aad185228ec55683dd156e2a443828ab100a629ec55395fd02261fe45908aab25122d14468850f06d223b430f8aaf0ed246ec2658b5c968b231c4648453137d2c863fc8a910cae2ca43488b83119e44f455a4113954e090c53d8a4d13ba28640898aab1ae21ccc73c88890da6537c1cf8109087a33ec50593ae82272a9c12181131eba4c445574113954e090c46892891ae222241b4873302260e8a476c8ed06261b7c4688799143e419c80884bd0ed928ee3828ab1154e57f4548800f1572394c5538243143622246408731074a1a4463a43dd95221c145588aa7048629ecafe8a4d13ba286451d8aad001e2ae47298eff076a2f1c0d28c2b226e4bdc70c83a50ff232040858691168a0f745574a3b9b0a28ec083889304862c841cf888917132f8c3984b2188764d8c46787f9181623645594a3b84860e941d1843b26c622246c28e7f1ae11c165538705185229ec3828a3b156e2a9c54895fd1b0a2c84083861b17112c865908ab3106a1b945ba8e391c670d7c4484b21acf22a445908b7521b6004a590c7f910562c825c4cab71b0a59e452689dd14323ea45598b8907420e9497b8e19111208e411f8faf0026067464f8b75206e470c7194faf907e13a43a886dd1f022aba7d4d679106a1b947408b750876004c1d2823923dd36163488d0a97132e242708fa915512e26559843b156e2e246c287f910564ea455a4d85956e232446b81410002397a5c4c32d08ba2ad444c882b028201aa590d3b3156928ee44987050c5229ec55395fd152229344ee8a1914762ad41968d85251207549be843f087a288c1b48b211f5e060432e81d10d2225d45558b890bb93ebe4ad90a1264a3302590c4e116420b5c16982391a9227cc3fc8ab320ea34fc557436994f6075455a8a4d13ba2aa491d8ea5264a19741b44d858e0a30a45534a3b8e0a2a9c51d8c299c562ae251dc82b11a230c47de4705954e57f4556800f15723bfc7298a7b1b0a1c14372889106821fe48e882390ea2139c1af47058c121fe4556800f15721c8c55395fd152229344ee8a19156640cc40a881314762aa402488bb27861c14902891112f207547d7813d08d616c4aa24a3ba03a138451d888f0dd21d3c133809706220c5c61484169b0b2ab45488aa72bfa003c55c8eff0ff2394c0298a7b2072))) (q (q (ReplayFast.packedGroup 6 0x422cb0f821120010e5605080a307d204f2099c05b00ba01f403f808100b22e84b0f8517072a29c48a08133146a33fc20c838901a6028405183c3027a2914aaa80fd07da2964528922b22212e861ca8a712282034c099805b0102017403f805900fa145c51a80a101461b748ae8dd1078631145368ba1027a03e4522515d814a029c3a98a6d17471e9442f439587ca4504069813300b6020402e807f00b201f428b8a35014a0284051915d2c3e1b2c13f813d148a03f452c913507120fb45289555072a11045d18cf2a2bb1b7406980a1014604f452280f9180a1c7c38d84910eaa40fa8a0c3e5228144462208cf282670f948a0911114aa034c09980fd27fd04ce05080a3148a1aac5e4810702654446308861d2221442632a8c8d80d6225a622c0a5014e40041018c450e351f4e05280a107be09fa28bc7d314da145c37280a501420f94880827f0ff232323e9c3e50a2e0294050827f04722cd2184c79910fa1f4c18483388a2f145c1e983df14a236045264517a21209c40b690010406145c1a89141871e44d620c9504a25b12bc2f94517814a028413f823920024424138816d00b6017403e807f01020164b0f86e516d6465c28b860909ce1d442ff93c10c09145e06980a1014604f452280fd14b244b43d086f90bc6177c32a85c70a2e2972896c0a5014e490452a875910be29b2888ca5901fa2912884c75514aa1d4c1f2861714da1b9405280a1014e400428082030922311438f50bd9626530463c49c18dbe2702817d2430d7d3fee7fd86670cca240a7fdc89b112e108c3df89029f174cb45834f41965e30da79fc0cb0c0d3c8e57287b515bd384e36f950092a3034c2e990b90172124425e85f101d22b3c3048951001649ac10b46f585aa4eec37a4dd3acda4e1a6c6d53309851bd637a911088f311e47fd4cf7869e37dc8ba8f8899d718345b485db011645f2654c4af265617ca62cc89b04561064ab24c3d901e35c2601c615151d2f3604e801296e70d7c20a4279a2ae09e41c7499d86ca330a49ac5af0d261af228dc4b9217113069e588908977041c44f44638a3a149427087688483187ca0890b50be63814029809100f6136489a41a3972e0342011c4770a61006600c802315b6068c1208aff08c612f4930887288c72c4c44b8655216a4982120cb110032008c0d18b13048236c49308655092242d456d424196261bc41208f23265a0d445b58b0684832ce455c41a380462b6c00c8b1316221ed4a668aff0346182430d860d151e2ba425e903d2822195426041a396261ed457f86df0f7a1eec3d08adb03462ba4930824108c632d455c915d06a21c6455284910976176ca78888b1afa572421d8acb14362c1a231c755006509069308ae9162629d45028af50a36226c2ed842319a223fc915892512d6404c23b84a883472c4c3da8aff0f7a1eec3d08a75140a290425e905512ca30f438f8b07154a00cc10183e5065a2bd47a0889b084609ec97d824122b616bc850869706f1008e00c8b13162213b42318aff126a1e84a6686df133a2ae401192870e3e2bd47a091d309222dcc20c8bcd151e2ba4a12835122d9008e36f8b130f7a1e943dd86170b6e29d45028a41040608ac1168aa507ca0cb4914802304f60c0c5478c59180649846ce86c525f6068c2c792a098b32c4c3de87a50f76185c53a8a0514822bd47a08d9d25f61a5c34992a098074cf4a12499d9626107c4ce820313fe35f4565499d9626107c94391d2926b00645898f3f08c62bfc00c8b1109da4d745898e5f15ea54ac1a8822b126a0fc4651899d254a1b84077493588c62bfc30b8019162213b49ae822b1626397c57a952b1a2a0c7c53a8a0514820154547829f054a07545b9823907d63164338866f159637d48d581ad035e4baa231c61700322c4458984ed0de216dc3da91091efa3454192832b126a2c5c250849114ea28145208b37113236c455c8463030a119c32a8cd118b217d4a6b941101a606b409b8a8e926b1ed465284f90df64cb4381858d0d9e208459b8215126a26f25e6c6571c252de63d08bcc93c71a5c94649a989a616142c586368aeb16bc3ff8d8c862733dc64a401991aa00645868c030fc6146c57485750c1a0c4c5888aff0bba2de406989e315ea29d452089a9016e037406b80b5111a46fc55c8a8f0c761b241a8842f07160fb41f886970d262b2cb3491a525412de63f18ae902ea0394766842f1571278e1e1956907ce0d44217838b151e03e461749a998061f8c28d8aff15d218342ed8af517be29d45028a411ec2177406989a9083222ac617818d16e2278ca2f94dd23d9278e20c889314ea281455c895b06a248e460682cf1a5210ec23794bd2bc526a628d8ae90c1a177406985db14ea281452089a9157210bc91c88ab185e080c3d0818d0dfa3034367843b20ae45f24d4d45f1d262586445834522fa176a3f1cbdf26be4d6a189c019161a23542ba8b1114ea28145209367205e1f541898bc3119a1b7c01a8af515d2146c20c936b157255a4306854f171e15cc2ed8b690bba1e5c150906701ca1fe43b1820319520dac195834523d9006646a8575162229d45028a4100322bfc8178f5d006a2bd4574851b157218345b485dd01ca176c3f1836508363e8c44686d923da23942a895a28fc73d74574860d205e146c01a95690bb6124455c85dd01ca) (ReplayFast.packedGroup 6 0x1b7441987571eb640fa050c13314921b7441987f7149a05b405080a320aa296407188ed89c223b2419c7a1043229b405280a710bd0e5621d945881c729140718615027908663e98cf3043225dc52c42198fa633cc53a813314921d841b4843b28ae08640998a490c12185c30d8a55148a12f45f891ba8577187c25e8e0484ff1ba48dd423d964217d425f84b722ae52ea019c39514aa185c05080a720de0e5452a86171ed21a4413f8a61014e028c362865502662924040807f00fa017402c805b05ca298c81f84910576296432b866b14ba33cc5388033047a19343038a6d173e032c3ef949c857705b405080a30bfe18842fa92cf148909fe1ca8a5502da028405180a7057613fc52c84cb0bfe188413f8606872b04cc524839514ca2f049cb84e10dca1ba437387f9220229b441788831f410e563e98cf314ea04cc52483950eca05b405280a308de541421d841912ee29644b182190c12186c522805117e23b64676833510660c741f88a1284333da410c869124e629c24bbc0a3014e183487e4963a8ae187c25e92690be6223c37080c708211f4e0a98a5102da1104aaa4395872a29c4536851782a629440b680a5014e0da421d844114ea217442f95050ff21fec3d08419119e29a462b8691056e51cc1e3ce3d11610e56536815314a20294053889311ae0da421d844114ea52a4464436982da555214ac16500f508d65c7936a82a704cc52482350c12186c30b8a4514aa0fbc0a94235846a29340b681331492029405080a31ed21a44832950508de145c32a8419087629c41ab8411266a41e4522813b027a041c0718a590bea17c445888910c0e141409a427f820e0a5211ac23502da0294051820108dd08d611a8133149205b405080a3148a09fc522823506c20e4c0b680a100fa028c02c836914aa0aec09e813b01d602cc948811686d3291411a816d0142028c276813d027602cc03e807f00b6020402c805d0266292408393ad14c60d841c98a09139a045c5f3891f124608e4497901912ee30dc269800b08ea085437f42bb8142029c251850084ff29849679284846b49b4304813314920fac11a416d826629241e183e707a22914528816d0c1208d630b815314a905b61e88a51046a29d4007816d14da0f6c52683e7148a274c6fb84571c1650245c28fa71a12419211ac07d00fe016c040805900ba04cc52483d114a20f9c52283db149a37dc12e8a6307860d6411c89d30876028c0538d0714d22fdc361906514ba1a4432a8da282db0f4452883e7148a028c05386c320ca1a440b68cf30cae08d20b6c3d114a205b488042198cb64192100c43b13a505b63fc81331492028405387fd100629a4532825d0dca1d4461a84cb0eba41b2099c3e5043201f403f805b0102016402e813314c6029405080a306d205b4538827f0472090c52882010ff22034534950508de145c20c843b149a0d3c60c8d51078238040654201843201f403f805b0102016402e813314c60da40b68a71117210ec05280a104fe090c5288239040229641ca8a450c2a0aea1cacdf70a2e293215dc07d00fe016c040805900ba04cc53180a5014209fc1218a510472028c1ca813b01c6041c526834f0781080603e807f00b6020402c805d0266298c05280a1043209fc1218a51116e1a4445c843b0472028c7d38a45040204ec0838c6c840301f403f805b0102016402e813314c60294050821904fe090c52888b70d2208e480082030c1218742ff860314aa132c26c84dd02561cac87c80f702524b643638a69057608021b4c21900fa01fc02d808100b201740998a6314da08f6401910082db08f413880a3014e0d840b683690fbe2944a8284191162195436286c10c3618343488a45046b3e9c52c4219878e0f9453a821914da08d4538827102da1f7c89a8d2a878f29d410c8a6d046a29c4468937926f6296432a906a846b0f9411a823d949a01f403f805b0102016402e813314c6029405080a304fe08e41218a51069e11bc21d83b907820fb40838e73148908d61ef8516843329d403e807f00b6020402c805d0266298c05280a712c629c410c8a4d078e1f4c5d18a610472090c53486df14a211441ab885d10be0f043fc87a10f321e5c8f482bd0b3608d210cc36112c629c403e807f00b6020402c805d0266298c05280a10146029c1f29001198209fc23787b5047a090c10c844b12be24b24b1c89300fa01fc02d808100b201740998a63014a02841f2896304fe2eac52683e52002080c1a783e50142028ca828419071e0e2406983ed184a29124b1c3e500fa01fc02d808100b201740998a63014a028c053900104222174660836908de1fec3e4844b12c626c287ec6570d89311634a95309757090c52843c780fa01fc02d808100b201740998bab14c50da603e807f00b6020402c805d0266298c05280a1078e4cfa099d141149a3114099888f014a0284053836914da43f4800820310be217413f87a10ff208e438f87512233120c6424ba194e2145e20f950486d309c409985170ea6223c6be83688a2f4504526813300b6020402e807f00b201f428b8a3504e2587c88c8a712a222e828a0c351026544469ed888c9ba312bc2f64c4582660f7c1e98a4d069e2942099c13304060f948004ba3814a029c5d14133826629341ef95c921f92e861ef805b0102017403f805900fa)) (q (ReplayFast.packedGroup 6 0xcc01b94ce99e700cc01b940499db00cc01b9462969300dc0198b48991f00dc0198c8e99cf00dc019947899bf00cc6bc41b7806e06da17fc03700660bfa668c0331ad532b601980371fe1271e01989c686f700cc1bd4cab806600dc81d4b2f806e00cc5974bd3806600dc5e94b8d806e00cc5c64c6d806600dc9504c35806600dcab34c25806e4a3a5f3c037006645f25e8c033006e516a5e0c0332aa12eae01b8033201d2e8e01980371d252e8601b8f7a8f2300cc3c84b9f806e00cc6d64b5b8066599a087c033021d2d6601991d896a700dc01995d096a300dc7b74b4380664f1259dc0371ecd2cc60198fb0965b00ccae64a75806600dcad64a71806e00cc8d540af806e00cc0574a6d806600dc5a943d9806e00cc1ec450d806e14324ecc03700662762534c033006e536a532c033006e32aa530c033006e41c252ec0372329296601b803324092956019934c94a300dc0198f1e92b700cc4ad4a49806600dc98b4a45806600dc5a14179806e00cc0bc4a41806e3ed2016c037006600b24a1c0370066250a098c033006e04c24fbc03713ed28f6019803722a5282e0198a0a947300cc8754a31806644fa516c037202928a601b8fb8944b00cc7e04a21806600dc7ba4a1d806e406250cc033006e3eca50ac03700663fd2508c0372141282601b80331ec5280e019803720ed239e01b88e6801b00dc00648e5806e23924e6c03719f5238601b88e0939300dc5a84997806e00cc5964963806e00cc6fd4907806600dc4834911806e00cc4884901806e00cc4804089806e00cc04448eb806623aa481c0331205019e019806691ff00cc47f48fd80662d62419c03319a11f4e019803711f91d060198b308003000444b471d885e458c617409f8eba1b9404f471b8dce1ba47ec47058eaa1c6a27ed5630c090f7e0778b9702a10f4e311918b09c2280c30286e9172d0da60fa80ef0dc208c20b0c23f04962a72099d2b915c104762e38d30807b465c31280fd225900ee0358e5e80731b743aa93ea806f0da401e8a1d07a2265c50c803b00720e8c4198a1101fa4bac2208a41068205845188037147220aca1291812b92224494a89c8806f047401e8a1d07a200ec01b8d52823b285401e8a1d07a21c140998a1906d203f41f88161146229145098621023a5044a128c092a9504ce099803d807a29041e9816114620da43108fa727ca017201ec161146200f430b861b1442401c508403d87be28541f2870507be28541f28161146200ec01b803d0e82401c36e8a210fa6080c6a984fd147212443a9871c8fa700ec01b827c8e830da401d8037220609f450c820327350f7e0b08a3106d20f7c47d8a110e8228649d693b5087631bc7ca43df82c228c41ef93ad14321d0450883ef2b311d061ed883287bf048c1e9436986d20f4e4b18a1086d30f7c50a83d3148228940b08a31007600e45098a210e8228b43ab8b3b06d228723a0c611006e00f48144705906628421efc3e5144a0584518803b006e09f410183df1432440c6a98a392116488451e43df87be287401b83d3148200e438289d30d562942382c161146200ec01b843b089a113c0098d5309d228e44178f950e090f7e01d83d30e8229021e9ca2502c228c401d80370072003c51485c7139a28541ef8a1914121f4c50e83d314aa2884308827d0406176c2ee83a30922128c0698341145a1b7438f9239149129560b08a3109c21f4c51283df143228244e6800f1452171c3068a55145a1b743aa8f2d044a381c5e84a55944a18344e68a150fa628741e983df143228240078a290b8e00ec01b827d0406176c2ee86f901a648e444b8a3c8fa7273450a8a250fa628843068161146200dc01c900714a344845084a4d89c21b7483a8755107e1d349dc964c8fa7273450a83e5144a28240078a290b8e0584518803b006e184413e82030fa628e42ed8dab0922492c5164a49871e1e846568a3c87bf273450a816114620d841ef8eeb132d27365228a25001e28a432b89cd1432171c0b08a311976284459d8132948b0584518875b0eba28e43e98a20939b058451889cd1ac628745098a1107aa20ca509c75d09c2188c08e49cd944a28240078a290b8e288430889cd0bb528260078657145127360b08a310922128c7048a2c918b232446288c692ef11444e9496387ce20ce01b80390c36339a3e9c4ed0c2e3daa3a0c03908820e921acc3ef06b108663f08ed682c3058450e83d10431145e3708bf886d311049754219807600e4981927c82db187c852416182c228643a0927c82c30f6c93e899702a71b1c6be413387b6265a071d043045238f2053c6e30dc246ea052c3492bc9028e22a84111b263c2c0b540a189064e4a040c2bf056e05ac0b0853b00f501fe04b809902363d0a03ec69108763a0202ec9bf283d016e3398f5e804b00cc01290cb009d01660198025006e2d6a019c7d300b229b453a8369087600cc41580a2806700cc0b6950508323a2c0a9926304de103c1a893fb1742293202cc05b00ba01f403f808100b20284b0f80a5014e440442f87f90f6a29c428b8a6501461f4c53a40a3806604cc524825b02da02940518db70066502446740a18066054c10c8a6d106602840718a690dbe44043fc92630f31038e10c8a6d00fa01fc02d808100b201740508a6319be00ca050c0a114aa185c05081331492) (q (ReplayFast.packedGroup 6 0x19b46bc85d91ad515f64588419229e0dcc37f80d31a2115662b083d7042219544fa841f0f820dac8a78373068a0d1c37f80d303062f9c24888ff15c217bc47084970c3e2b4a128c17b0caa2bdc5c58af70832107c58291b12b2a51b20bdcaf704220f5c13889f516060cb42be82510ab2517c8c8828102f60614033896f198e46c47e388890d9a13dc8e284a6998f09c41eb82110ab2517c8c8817b16721e848708b0484a315f4581832d15ee217c3da8251160905ee926817a84a30cb410883d704e2195442e8cc10f4215843dc91911ffa34ec0bdc9f52ab20dcc927817b04a224ec47f457d87ae1954581832d13ea15f457b8211167227fc5828419184a343c660457d960619543788cc7274a504c4ff8441087a10fc1018f770ab215f27bbcb07001e1b7c3b8832d10ba33043fc8c6d0f4215ec3cb8ff70e3d331e1a18b0314ae0f5c32a832d16024fbc582912310ba33047bb83fb0ffe1584583800f15da331c32e843f14c5448e58183d7065a27d4612457d95ee0d0c581827114ae0f5c4fa93a5282655644ff9123087a10fc0bd820511fe23ac47e8a63125615f40bb89f713ea4e840078aed148219029d2c419083e41cc58253a1872648c45835397821628f2612c6bb08e206146125387907a26fa9bcc343226137a62da86591bd14dc62fa80d327c54d8e294865f0c6d4d7668e8a4317494d6e6cc881316014d561a3815aa69b08a482145218cde14829a5d3190d3a241a972c44115794a6e470897ea3131ba437380ef25353e7e1959188910302cc1d0426d8f323e7c440426b84d609b497283191aa14cfe01580270bc14cf62989012a653247c3498697132e0444898531783a629c2984d3e5137d486e72f889b196a486ca554177816a05dc0ad53039c562aea97dcc7729e94bb60b58410935b4c644c7899684ab09544d652ada55a347a96dcae71a1236aa96ccc21120e53e296ac4a70dfd4b1e09a8890a573070c03652b3a50a4ac2951c997020e33f447e456b801e1b9441a874b0e92137c26d856b25430c449a5528f83de09a2890c04922414a360078453057a21bc3cd85690d194a1e7e9951289cb007c2729426a4fb025c22a95d4a4db1b846e0526b8dc2121438c4fc986a63f22934c7e12969499e4a08996a4c7062cab1525981ba039478f5257920e3da2925c8e72829490e1e88ac6a4772b6c5838a8f154a2b2c1218e1ea42312844194e5d8832082c1b544e389c63972682c97509c21a9c682520f8d0a307a903c6852376372e3418e3d0cf64dac9aa8dcaa30b12f40538e14856b1a0c71e867b056a4612829c7650b7e1492680c7b51a01357e3648d5e9b4301441f890531b4106c6481894e82ab06c40dc8154a347107c1b9914f01a61bfc24891a2a40b00344b742c58ff62d34b218859058a236a901c6950d222b745418fa7157d47d626e8012a3df062c6b4418986a20e2c1c483231f9a01fca4c81890036007407751ed9012265a8d5c4892355476611c87f9061d36d650f8db4861b0c34ab851d393923da28d5c4e32b1146a63e687610f2e164443d4c5b98b60d7a21bc197086e0e2a8cac96312760932416d01d12ea2f243ac882d23e90f8e0ea83e322424e9409e4f799ef24ef28c5c0f702524ac28bec97b106545d648189af0f91458e8d786b0a2bb074c0e68b9ea2a703dc1e040e38ec642a415d8c0501c5450630f848b19d20a64782513f8d5a44e289ac09b106246a27bfc0791efd44b610e94c4a2070d3c763510187e2508287ec0910be143ae450956f1681433645882ef1c79046608c80d083771ba43738129111e06ec0de83c10e8a181a865c62100b935969088d64a16312dc1af50a18dce542a83bc97d132d41c6273870ca0df03f41f8822b071939a64428ee71cd217022fdc5fb01a13f9625f8fe4875f03dc1d780d0981303f41f68621181141b63b083eb29c91fce22b87f2a0d71c7c8588720a0d303fc5c392d500f541963ab808ca0ab0cb4548503f992620bc7a58012a0771d7c8214965897a1b7c4b282a0a06f31cc80c8d148b8b07042e24d55950a3bec6aa502988de0b3c4ad5019839a29c280ace5b15f5403e31285eea003504c54d4ffb8dda1e727facbf91ee6233c1e083eb0e8609a2164d2b51559001600288031bea22da002cd411fea2f840d789111302265c4018b4d2c86226444b81850592154c31688fd000a14ba7fac80310b20bd46834ff18dc21b8c0774fb386ae3ecc009421984560fac10c92a89fcb1f843904fd9817e04427e0c20d084a27fa7dcca0513ea20344fc4f8b9f162bfa7dac06b11313ece22795d49f632bfc9888b069ef7515c6038fa09eeb11cc0484f6f900e56e24d6c2bf13593dae7ec80d09ed31ecc3d888329ecf190431e8a410cba23fa7b1cb970c053d7e47089629eb723944954ea79d4e2b827a0c26f27413c7e4e488329daf241c41940a5a19a1bfa01bc037014900ce0198ffa9d2700dc0198f408deb00cc37a4e738066499a675c037006633aa189c033006e0c4a4b0c033006e258252dc033006e296a705c037006647b2704c037006654fa703c03700663f9222cc03308b13806019803725f50de601b803306f130a601b803318511d1e01b80330e8d37ee01b803329ad36b60198037206d368e01b803329ed35e601992589ad700cc01b90689a6300cc01b940c99f7) (ReplayFast.packedGroup 6 0x844109820b0626140417f8a252839268635089011341536e30b90a9159d535e4358b96a99f10943de8d0c815f20140574f3f9f9a1e6c0b28ece8b371bb437587950b36166479f8fcca98b0d44ae454c38caa17b468450c789d24d925f2c6170b6e431c68a486f968a230c4df82bd251a21bc5f254bb8e7647a4a5cc2bd137d372e3428dcaa96b062c00d54ad8c2e25d4567527d837a49f2a54caeb15de01ac78d53e9a6124fa2a51c8d1180152761488012a8f32cbc3955475ab922bb2a39cc7715d551ae2d6880510ad518e0e4810b026d516e11c91b4a8b328a4446834717ce39b673685dea85304ac3035421a54e12fc38f83850be92f3e36e8d7c8c3b18745e7541f809203aaa0dc42f07d6559459f82030fb6024aa0cce7517c137466f593109a5f374469752b1aa925064958534d8ec64d32a0cc0f101220fe2a0acdd121f9503615e86df1cb150161f68c0d293248e29ffce751175449689280f0a4c72bb46f78aeea2270d5c08d9263082d168e9829112863701dc25f85f5265641e4064841083870c6c0e185a3002547ee1a191d4852b22e417e93fe81030af415b8081002614dc8fd8294a7ff1dfc3c086d70aa6161c8bed17d0a5d4fee3df88fca42f13742d2446588ca0f9454c4db983de37da232d3fb242e1194575822b1b72224c6848ccb2ac911966dc8add0c1a224c684921713da45bc44b87b50f7e226c1e18419084611949ff80670946262481753ff8bb6178c06994ad0bad36e66dc93fb87a22afa746c655284936e690b834f1b722bc49fd9217078641bc93d8e8d15d536e690b834f078641b4575930f15de312c57686c907ce2a0c07e927b1a7a106410186ff092236e29fdc3e715054f96364922519d936863128da120fd485e1ed8aac80871d8c115857d242e010a9f1c20b0df94f1e0858906a78b10fc4cb402f91ae00ba9e1d30b06920e7a9e0d30b049d268e8d289a318d94ef6508805920b61b129ddc7632cfd4ee620784170866558a9d9d263081d4ebe30b8acf0c3650d454143dd909a2b3c3b383dd18e50b4646882d1137e2e169398b850fe54eae0ea8a82a74b27b416a88330df228a4a3551e78daa23822b2c6730aca32d455645658ce60d449d28af523ce225c2b2860b15d61e842af8aef15e2176c36f8c7b11162a64ae48d7d15da2afc73a8a1aa74b19cc4598351112e1efc3d891b718ee2bba9d0d1e708460f4416986f11126174c4f68833123a4e8444585cb145207741cf83a323a210ec21f8af502223ab46468b290d2223629d0c9ed05a6108c47f841f155a0d4420c820326c2177cab98aaca6c3127437b92ef806e223292bc5df15b946de575800f15fd45362ef954f01cd24261ae89089faf32d45734d1baa16592c2a542e9a0f20ba420a43b7876e346a26bc6e309ad34be2f685f1097203d403d4a398c3e28e2685c08928352e7e400899694732aec0be8ac5001e2afc4f0862114fa28e456385b707ce07540108c730cba196434886930d2e2e7c5388d2e9473188455d817d0c1208bc51c8ac896ef50f492b4a39801e2afc32d8a7d158a27841f381d5165232d434886930d2e2a9c72f889b191a008497a87b108460d445ca8dc111fa5724363899710d22b0a117c8d1114d072e468936082fb18840be8a93001e2afc30489e114fa2ddc561861f1576342c44786df0dd62b047eb8ac90cb6399c72f889b158e1e843e08419229a1a4411786bf0d7a28e417881cb0b56241a8a6c825001e2afc32d88cf08760f9cb0681d5004231fca9a8c8708dd3f5e0078abf13c246dc1f38ac703aa396ca018de90cba1a44349869714e22d4c697d68108dd342e5498d0b158222447eb914d1a5e2b1a8b5d16b112145363b0914d21313f5e56086911fae2b1c41287cd22d7233c20387989faf003c55f8ac10b6e1a5c34989e107ce075401086550cb6197432c8ac914e245ac8394d0b801e2afc3648d0b1fae2b1c2db8891068200846dbc62b1119342e0078abf28062b1c8db8d0b15912dde0be8a930dca2ddc3728a7d02fa2a4c0078abf0c12278455d92ef158e16dc6f483e703aa0084361865d0d221a4c34b8e8114e236da977c75b1926291c64f8012a16342c44ab4f478d9230dc434919482fb3d1c0be8ac10dbe3f5e0078abf236e2244564865b06a258327a3c17d1582003c55f8fd70f421f547a34fd782fa2b04563861f15761b7c13886090b6e188453e80491fae13fc24884cb0e3241ac3b68203106a506493fc2391c3d3d1e72f8ac882fb187c0be8ac71576436c3108a7c82fb09c40078abf0c122784310861f14fa3d1c55d8049236e2b2432d8e5f113650f43e087bf02fa23f448f83e2a36f23443f15185892e1bea891c41d030d425e3129184a04f1d4c6e94dbf924e05da453d1b71b7e004c4df92ee8e3b4dec0078035085e0d446958c2f114e1c74a7483f106452eb65d68a409ffb092c21e839e9eef10fc0cf846a9ad727fc1b5914f068a53cc126872c9a7721443a381a188d206842384d0fa0461cb447f81dd204d331e81388fe971711046098c2b0bde286c4b1834b124204422f7c24325d517664e98aaa8afb3fc4a14455987a20d0c1b68dcf16c63bdc47f80b3212d0f5e1e8844124fe3202128c61b0c2e2a1ca1a8ad282f709442b087a102f6213457b821107ae19544fa8559160a15f4570942b0422))))) (q (q (q (ReplayFast.packedGroup 6 0x1e8c3d38aeb1b522d5411c82ff177611fc3928abf29b2522c73c889d017e02e45b1836d087e107422e8a1110b923e63708b82913b0f6c4e488e7125a20cc49e8217083a35aa392c45106ae1a7e1e090831dfa224217fc9ed06820d141a38343157e11441e093b9054e1e142c2847d253614ba06cc9ed05fe0d1c06c895085ff0f6c4f6822f15e22eec3fd8b7f01b216d42d7800901720db45a69129083a45f206cc6d10ff62dfc2da85af169a1dfc6d48b5508fa14bc0f2929a8063112c57983db15ea27b45778031045e2bc47b780d90876114c22a845111ea2afc1a18b63246e373c083824905fe1a7c9f8835f28e6223437d847911f11a7e36987251392215c2da883285ff02fc086888d14221c9442b40d995ea112c5798aef006227b417f8d9301b21a7c20e889d0faa1f6c3ee8aeb0d921bec37e849106c6223423c88f90b9602c456e86eb09c62dd42868a5f0bea0af4421841291f31b2437e820b14da1f0e006890e8d3f036447c80d907b60db434f890d15ba03745368aeb0faa1f0a486c3db0a1a41cc85c8aeb09224cb2286c7e31142143234fc3db02ea3f845a08add0a3722c4286cc57056e38f206cc22f15e20f6c7b789ed0ff220ec94b885710b2537c0ce80a30b6a16bc5388473132e0d041ab841d06da2afc06c8e7913990bfe57a844b15e62bbc1178af100620f6c7b789ed08324dac2a782ff0ff24a5c6a48d1910ae21640ce85af065629c44cb896311ea24bc4b4893b1a1635ac1a18e79042e3f8436486fb08f2129a17fcd5108664dac5b2841915ea08bc57883db1ede232445282ff0d8e1b7c37588cf15d602c434886fb0dfa4124248850d15ba42e42f685f506860d9c30480f11506075477b81370356342a286c60d241629b217fcb610f2e0af429b8b75002500c62258af315ea00c4567895107b627b417f850d0876114c22a84511dee23d4234846b1a3a297c55f832510a207342bd83431cf22d8c4cb8a1506da02cc7e5450d85fe2bbc579869f121a1fe494b850d068222241a1872d28b62afa286caf326d6153c21883db13da0dac2868add1c7a146a286c2d51fc220cc8ba86c904161432486caf315de0bfc34f8d51121a233c5798aef0d2210cc9b587a107b627b44df8b45057a22943cd92e7224e123436386df15ba02c44468aeb0c1a482c2e48cd129ba2722486d36b07b627b41a0888b068e0d0c55f91e911921a4445289bf0d5a449c15e940d15ba444c575860d011612b45ac87b91a4a2a6469d89610d76456a34fc7a10d3e1f0a47cc34329762afa34fc7a111560f6c45f883b252e537c051834106da3e0c26c91f90d3d0bfe1ed87a115de2bcc4f684190836107417f88ab1162195444e87f9117e4a5c0ce80a306820d5c55f8ffd1422217422e846716c61b1408386090c05227620c87c398ae0af44df88ce85ff107420d841907b61e845778af30876114455f834316c63ff468b82fe8a1b28a444642ff88a6115452f857b08a22afc4f682ff11fa265c0d681cd19c6215436042ff88aa4a5c3d087b715d61b7c91e403195e62bd44f686170062106420d822f15e216dc28686c505fe117c233845124462afc70092370abe2432286c7a11a2e2bca17fcaf10b6e185c35e86c50d22119c73f922280630f6c30b8aef15e62bd401882ff00ca15842d8855f264a008435e850109f207342c586a1133e26944c688f91222012c926832108d209ec182821122b61f0a018c3db0c2e27b447a81d3087611c417b803115e216dc639889d0d8a06bc0c1836d11120d141a394788063209401842ff95e62bd44f6850d05fe25461178af085ff0f6c2db82ff12a245d2286c3db15de2bcc57a89ed15ba1f8c4688af10b6e14344a8cd1d06560b54aad81a113fe201c4028d0a8a1b16dc30b890300ce23f44d7899b1a761f2433b8bd1218a3672225c3db15ea27b420f925d0ba6112c2868cb5113219c4337895117e247dc59c85b711fe23f449d8d3b22b635ac37a8d0e97e3107c44c87a115de224c1b08af1104a2fc44df809b057a114c62b879b0f323bcc6a64bf195de2bc44128cb50cde19c420f925d0ba6224c4f691e9157e156421d88d892a31e84577841f11262bd44f68aed27d2027455f8559087626fc46c450da4ba2bbc20f83db166e1e84286925d15de2b3c76189ed196a19bc57591471206253c59c8af10caa42144a88a9927ee1d94541862517e2446a4afc34711c125465758acf07b6084430f91a28a1b42c463b444b996a19bc4f68ec3166e1ecc481894f0f2224c448b8f6912be497420f8af51b862bb467f8aeb0caa536c9f786d10ba60f6c97f895106d60dcc1a380e903aa3bdc666943b0896021c0d781ab224214324a8c9ed1d862cdc3c88931122e32d433787b311fa4fbc5788f690f42195420f8cff15d61b4492e83db040625441a28347042e2724a1d903b159e13343959523101e09cc0d0899692a32bac92e841f07b622344a8836ca5ff2bac92e841f07b60d0c4ff92ff12a222326e1c771083e224c9f48abf1d5e2bc46e18e991131370e3a986dd083e370aa76d4e50d32265aa72c7d3116d538e5098acea95b1834a568adca9bf364c1af8411081e05ac15e8a5ea83b2bbc3688af50d322bbc40688b91fba1e1487c8c0b060211f4297897d14150c4e39687330da6134a17fc4a30c2e1b242db8ba7265a) (ReplayFast.packedGroup 6 0xb4c203919f012517de01880d915ba19a433689ed12b5137e6578feb1efa1b3c1698bc087bb036456e8031155a0e5c097860d15ea137c1ee80651ec212942e585e301ce245c4ac842889bf106456e860d0302482c2f1869106a2128c9658acf0c463e0c8fa85fe87bb036456e8031072e04bc30689ed07ba128c567895b01b22b74018839715e610643068af505a60b5c20380d30bba221c37e4407955a0d4416186f1247252f41918e3f153208c41648a1703ea5284576883f09be1d421eec5db0bc6221c2e580e7123223ac16982d70e010e5e0978add0c1a27b475684210846225c3df88ff122e0e5c2ed91650bc50e5e556812f1b62225c1cb8a9907e210844f684230f7e019c4c4883315e2183424884a3093a2b3c81780510eca071c1ee81db0c462f641ef43dd912e1efc51491cb171a17721cbc42113da108c3df8067131223fc47984650c1a0d4c10393a486a73ffc817804d08ce0a0206cc6f100622ab406c835307ba101c07e85f708320d441cb838f15da080c118904b1efe34422fbc031155a101c06c8af31d1a226a203c0d915e611941ee8a9906a600c455685d313da2a0c30d81d525ea101c44d86550ce219bc47f891701d60124567861f2829101e06c8af308ca0f7454c81d525ea0d4c0188aad0ba627b420c842306a20e5c57686c90bee1954337889511fe2e9437d896b0406101c1c78f75094d17de30d81d525ea36c459491a10d8a23fc0338581122e2624a0f85b887bb036457984650ba600c455689ed072e2bb4364835107ba36c465e8897113645bc3df8419084623fc4198067122e26cc4c4844b1506186c0ea8b2901d61b14817858109e621a440e8c38889703f4a5e43dd80622ab406c8af3072e2bb41a8827106a6119432a86710cde0f7424884070bea17b406980fd0c122a0c0ea813d25ea00921eed32d0f6a1f041ee44078c2e12442fa80d301fa0f1c04888911506041c24581d5027a181c27b8c4887bb27b4338866f11fa252c1a886c904e2119499686ff112a080c6668d3d27550e5e06c8af300622ab4378835118d2224464694a92072344a1a9c6f101b2421474c8aef00622ab41a981db15e6119457a89ed112e148432a8671261e3c6c970889909220b4c2fa8bc101fa0f1c138810707ee2fe4228960081b300c455680d90d921b2c57682e598d22bba06cc031155a03641e883e507ce2afc54c8397150503663788af500622ab406c82e5157d0e5e9cd80fd0406089c37f8e3d1a210b969f4834f281610bc39d8c3305ca0c8c91c925101460a5a172d41b0fe9036657a8031155a03641a0834906960b9421d8397078e48e493282031c7a1e2437e43c781a603f4541861b1c910b96556842f072627b417286fd0df6080c521923926b2034c07e82711506085430d81d5027a24b449989c911ee125c02742e5885e502c57889ed0f421ee43d183c711be2bbc5768e3d0146422415b8ee5243a297c113857b19e62a6206ccaf500622ab4a058af101b21e843d18aef06a20f1c46f8aed1c7a0adc765921d0876089c5b78a9881b32bd40188aad28162bc444691a50dfa1bec101847901b105ce2ae84a681b3502c57885d306a248e406980fd1506186c0ea9463026e02fc44889532072265c8248aec80632bd44f6844b15e600c457693e9157e0d0c06c822f15e20b9456e8173111a17dc1e393e282e70f6ca2f86f115ea2bb49f48abf06861b1c365817315de4b047198e3d078e22448d287c3165612bc2419663159e27cc3a484071a2a08e41ee8461246d1f0e5778af515da4fa455f834307b627b42fa85ed2172034c3048419083a47cc07d8a8303aa518c50888570d86163c63645f7a7d22afc1a1822f15e227b41728add110e0f1c37d84790bee243437486e701621f0a486caef07b62bc444386fb092246c454c89ed06860b9456e889106be243432a8683121e2b3c30b8d150b6e12845f285750d8a3ddc98b490f8eba346a486c35f0de20f6c57888870df612444f682e515ba0d842fa85ed217210644588e4f0c424caa2fbc3db0df612449f48abf06864694a2f89ed0dca20d49608e3d0bea17b485c80d30c12106420e91f301f62a0c0ea813d28c64ef45088df50d850f1e3d087a315de1b9441a8b6b25821e6420083c685cb0f6c7f0945f0bee53741728a2919a117de1ed8fe128be537417288870b962f9c37d42e5a9ba18344468f6119d61b348e292590bbd036657a803115da112c57980d915d6243457883db15d61b749f48abf0686321427385f715320b94a9d82391d524e4a2fbc2711efa07e456740d980622bb45758af508962bcc4868af127d20d843d0890f15de1ea43d3945706c24fa44878aef07b6243457886dd0bee0364642895105e259e4b4490751fa61a4454c8acf047231cc9148d53039a074c3ff805892a3509c2728483002657244ab8455083246bc46740d98ff220fc420801308aa3e8406c8add09ce26fc303810702424fb454145f7921a2bc436e93e90bee0b044a8807900ea10c43fc883f115622c400988c1201203647bd45f7acf228fc27385f72a25254636e942705820b7488c871e921f1b7441a835b013a1e6415f94270b3249147fb90651da9243636e82ff9c5e409ca5140d98dba00e425b8acf0e3248a43ab8a988063112c57983db15ea27b401886d101b208bc57887fb0f52)) (q (ReplayFast.packedGroup 6 0x22cc09780d9157e39d40c48893085e0e945ae844b26b20c8c54c82c91e1a01fc352944522c64c6c5c58aed0c4254b45c08602874b0f4401889ed15ba183498d8c811172304c10083690bba19b435a866920520f5a1b4c36912260e5c073818107510e5e05b888086d3247448390b306060e92100c88b04010b9630685dd198608062e58a088313036455f83d1006239d41b089ed15e6062456e8d090c1a33242b2944925ee0e5c44d84211902304c1b441898062036473a8af3157e0f44097835113da03f4a1294110caa15cc95389fb0896080c54c88bb11361a6c2108b8b29fa2bb4534852105c903661a883ed031257641008af301b23b1c07e84bf21f503661008af307da0624aec854f0de2036454c83e5006227b456e8d090c1a3324a2489d308764be47f68e1911760da66738a6928a239ca100c3ed0312576403c80d906a200c4459842f006a1fa4203838b11aa237c112836924d21d4c67b418981b20fb41a88031116608042178ec70311080606c8aeb07da0e4c097835106c200c457983970ba603f4901930f146656d457740d9872604bc1b0803101b208ac57583c7072e174c901820111750e5e1cb8af2878f03641158aeb275e0fb41a88031116610bc7b2838b1d8e034c56e8c2f11aa4e4432a84df0bc503661f683511a7a03641c443979a120e5c44d40d9883210bc5798d091135024e5f18c36806300c4556809315d603645798af50d4211441e38a8308ca342444d8b2908321a4439d8c3323d22364a4c92651f923912232c3c715061a8457a845100622ab40498aeb01b22bcc1a78bf90f862e1c2fa92650caa226c59484190d224b2c74443c78d422bd42288031155a024c57580d915e60d3c232878907da106495383bb1136041c32a8d09078e3a5a350c031155a0d444488abf01b22bcc232809315d600c455689ed0d8e223c36e86df0dc61b845768aef01621a8456e8d090c1a4be444d889708321e447b488f3122e22540698ff12932330c2ee8c19145210ec80f48958c1a2afc556838b071e080c1158a9907ee090c097873104fa039c74a804c8d431b7457686e10dc6223c3638abf170e1a843e185f50caa226c20c8dcc8f872e1c3878d948e3b075459486c50d222e52350d06f1532090c39884cb0bad17de31290a48baf2e5c5f745d58dc61b747f88c6107da4aca23cc9d30fe6048c3568b1c81b300c4556809315d62bd41a8842f006a2d744688af101b21144619878929322a0c9428fc924722a641018e9b047206861e0926d0195036657a8031155a024c575803511a22bc42178351157e2c6c06c8a8322ce2a6419681a1080f10bc1a8838f01f23fc460291050e3d0686101827b048651d206cc09315d600c4556842f16ba2b7455f835116362bd401a88d115e2224c4f6812f03aa068406c82cf08de10ec60c9499247232dc1c541a183aa04bc1a88b1b08d63e1421d8a99183208acb1240d981b219b4334895a81b30754ae9860d0d8a396c2d785b512b606042f18cc328c611e487b89968127024c06c8add03422a0c0ea83e70c1a1bc40188aad15ea27b45798d0925f24bd46d8889b1aea225c6468af10d22101c412806723d2262455f902f2742128c30985d70bb5024e0188aad06a2024a1d0c5811341024e0188aad085e036456e81a1150607541f3860d00622ab457a80930f4234ac4588af10caa1e8c72d8b290d8a2bbc56786910b4e2154237843b0592306405182bd1b264a5c0098081242d024e06c8add03422a0c0ea83e70c1a00c45568af513da0e845788093040623a41c780d3026e041c1ee86fb094a12742fb85d516521a446fa81ad113e1a8457689a51ede24422fbc60d111a17740f080bd0cda00b45e043dd910e471a049caf101b22b740d08a8307ce1bc457a8ba51fd61bf40498d3f15da2b3c44493e9157e0f7454c80a3013d0f766a48cc10b06268a1d0c8d11a564dec61787cf29d22bbc1018d208343036456e8031155a2bd41ee83a11a1a2bcc1a8842f0bee1f0c1f88a9903422bc416cc8d10e3906864f6832d1a923304a09847103420c1421d81d305922844153820f05b11f0e3788add0c1a0e2c1c480d301f2080c61786fd11a2221c04993cf0bb91e261a883ed08a23d946199563077517de1e183d107122afc10193e9174a2bb21d0caf500622ab420387a101b22b7430683a1110e22248df865511be3422203c7a10a9e1efc3db8af315e2455c69543a195ea036456e83dd080e17dc3c485c90b96222c0978031155a27b43e1846b1a3a073447f892102220e844bb8abe8f8704bc4f6843b13a62afc7bb87c311fe248447081110746092411d81dd15da2a645d394e28f13183497c81d3241619b4579846b08e21b14348843b10aa49cc57845f7880e036456e860d07ba04bc0188aad15ea27b47b0888d0bee2afc92483490f1210f43e1874903a6482c336954f0d8a12744e689f68f871e843e087b915e62bc42178d2a8f1318347b0846b1a3a074c3a4c8ff17ce245c8a645f78c1a3d844f693e915da37dc4e9823908761fcc988846b08d234742bd81cd03a60be476b440780622ab457a83d107ca2afc54c93e915da1b2420344df894650d456744079bee048c11c825928122e221eec03101b20e5c5798aad08322b743788af513da0f7432a866d0cd222c445687a111a22bc426f8acf0bee) (q (ReplayFast.packedGroup 6 0x7c60f8917895d7499c1544add928a0bea567cb9728812afe35e86bf0b6e3d223c3c6e5057a02743c39606878b2aac1e28a6f11ea0e5c77b80e925220442556ce3304ce3f4a4f6c88f13d92a661af8d8f1c651216447835f090a541a27ec2b7081e104c447835f2a0e2d3c24484fc95071e5c595853b1c0a01ea536c5770ad21e6a52fc5471fee15a42fa4a4b955248a45484a3fabaa558c03a818b23712426376890894330d5c7859085025127de9538b3e87ff0ffc06846198c3244824f6c6eb0f16059420a49b78d3a26b24d2ca71078a11c4ae9841b1dad268e5c3823c933f14b42948f1e8c83190435a863e903f1b2c4db88ff0b521eb4294881f0ef9266e373897782520f024b4c431056e0bba4b0ce3d1a5d256689285f092ab3e743ce87991e86167408d495387b6475a177c33705dd254659887c711ea074c4d7844508864114044491d86be481a3c0c93f12f60aa48f18780921f2004adc490da0fa1afc4198183083a0db244ac211236238c41b5818119a1220635e936f20b620ca26fd0e10bb508f62fa823d097e1c5ca86447f91fa4b8a0c4d2e911fd036640290ce80630364556818915e632d406c8aad07b6062457984df15de11fc5758b3915e2107c01888b311a627b4338866f07ae2afc5308b3713ce4c6c22187a1106629a448388b7102e1fe457686e518960ce604e96650f2e0ce4136887d0eb23eda26fc0d9155a0624579803113da12ee20f83db196a2264338866f0f66298447e931b088653b223fc6df01b22ab40c48af300620f6c4f68d7d1cea29820dcc7cd0dbe1e6470a87971f6e50ba0c4c0d9155a0f6c018931b03722bb46cc8c2b132e250425d86c909be1dc444093111caa1fe457887cf1d6a06241a2820b03da4d1c155418980620364556888117ba2afc4f6931b03722bb461584bb0d9230dc1ab84cb09be36644cb818908fe22341a389cd1d2611cc23a8acf02521bfc5d9836724ad11fe4f6847f139a3c2c058488189be1dc40dc8aed097600c406c8aad0312224c4f68895117635dc44086c907b60d14008820b26164d1c85d86ff11ef157c598489583722bb425d803101b22ab498d8c2b1b32265c1ed8895000e002c8a294dd12a5225601881b915da12ec36480d9155a4c6c6158d9912c624ec4cb890707b627b43a2888111ea22e441987291432416c12691a106862d8c4dc80bf817e2822440c23901b200c40dc8aed1856366498d843b1cea11041ab919507820ee413892528e8b1b241ed934726ba084c1a388b50dfe273423a8c3889bf06e457684bb00620364556931b185636644cb894111662bbc6f788451a0e0beca0e44bb8062036498d81b915da30ac6cc89631276265c4be8aeb097622e421d8e7508820d5c6bf8aef0da2137c2b286b79a0e1a8612681e5001633e22b2c27107f2529a26fc1231fce0f0225dc03115d612ec06c8aad263606e45768c2b1b32258c4908907129224b41ed88b51006203457786df1afa2afc1a18bdd16c62dbc6e78249065e085c237836f03aa42ca25dc1b915da036401888bb116e37bc6bb843b1cea1fe45778af106ae56d43e786df0f32460c040841126d6159c76a8761011906e601881b91cea0d5c21d818901b22ab444983db13da12ec5418123266a0f0454c900704722b3c0a586912b922bac108919109be2b745f787451af9137e108920b1496128c6bc44bb806206e4220844303120364556931b13da0754611899712c6248425d93ed078e2da408b44bb81b22ab4018931b031206e4220844303aa308c4b1892108ca241c4ca8e750876224c1d78691165241f433b4465883a33f49988116878f4fb4512811708364cc21d7c3571afa2dac37486e71f4204a49d383c08373062401880d9155a4c6c1ed89ed11ea22ec45c869103722afc0a58a8303aa3bdc237841b19f620cc1d783c727a635f21d7c40715b9052e09183571f4a181c27393df1f120f04728814b075e05ac8024407825e12ec9f641b98062036455688bb0d22304c1ed88f503124c6c4f6834323f62d8c6e78907020e20cc0dc8a8303aa227c1e3c9750c0e2b3c26585b124e21b120dcc03101b22ab45ee823907b60d0c6e78b6323f622e43fc8c1311ea4c6c4f6812f1412001c05f8a15111a2b743638621250d062601886170c362b3c541818915da52b4803869127fd06263068add0c362a0c018931b03122a645c58abf24060d5c47d81231afa22ec26586c7087646320c4c031263630ac6cc89071292036455683db04e24ebc55f8e7528320d0c6408dcf065e1ada06cc0d9150607541f3861b006227b498d8189088606e45798c2305934bd40ddc9070752392c83e8832837306ec0c4843b181a0d84164842f006239d406c835103720fac1e392390646572463b9262878f10bc1a8949924a20264769812b1afa0f1c303903919c106ee0c4843b181a0d84164842f006239d406c835111661a440dc83eb080e501491c80ff24a20f1c6be9563013206ec70e4407854e0c8cae48c77283a2bb21e3d49918a249420dcc38b077652640dc9250831300c498d80d9150622ec45c8c13078e062457943c783aa0f9c30d803113da4a04210846f05f20ea653483a5a64a33120c4c1d507ce186c1b0889308de11ac17c8cfb059e25244aa89830852018c0c081850d8a214c2dc861d065d03661a883610062) (ReplayFast.packedGroup 6 0x3c0188439255514564468da516de173c4e4919a88730f4499686c90dfa0d0c8d8820b042622346d28ffd0b9e29044e68929129a23fc197865923421544671932902b618f214ec8a710e22094767831f0fa21e84117818b0d8e223c37686eb0dca1e2c4f68165082e4a9c0ca933928e21a2c068829d172e5572202c787194d0dfe4df88c31d390c7e8f494bb23de26fa18cc31f28490c2e5da8c8e852f066c2d1429396ea3ad415e8013137e0a4a0c5c8250dbe062c14b9159119d0a5ea5c818a852715042cc8b970c0d062e3e68e12814302642288357001e028404b829307820fcc1888265081e105c68f818b00390a4e050809b013211440079113062a0ae48f486910252048c6be85f9090e530c6468e4281430d5c007845101420a4c21c81ff11210a4eaea88612765028605089bf06ae11441e0825d0132003c01891e900762bf45b28b0481430d5c22883c10132003c05087ed052e07dc1498417037a47a44319400852f026405087ed06ae11441e0826910560a464df91e881430d5c22883c1112207ec13487390dce1d0c7d091e926861654a97963710fd0266228835711c60f0404c8e8b0e760c4405095c904d10286471835708a20f0404c8e8b0e760c4476282c100f201d416d80a1052230ca050c35708a20f045ae8d9b1c521b847bd8013106247a42ca887e81330d5c22888e3078202640fb8311080a575204cc09906ae114420b88e307820284256829184ba0a5ca978ebf0025028604c88e306ae114420b83c1001e0a0c14980a1013644ec134428386ae0a5c1488b7481430d5c22888d7262902661ab8451082e062c47183c1001e1fbc14180a116ba26fc00f8e5103de0a4c91987210132181c301850509d5028645380a111c60a0c0c587ef08320d5c22883bb0782003c04d809707e60c641858265003a15341bf85150ebe21d4a8e84eb17124a9c6e385789713003c1fc88fb2739145643f87210ada14542e085030c090dfe1bf8db48a2b15b428a85c096bb09a441581410ea647a42cf938b26850a0e0c587ef06ae11441dd83c1095a09746cd828316ba1c825c1c00f27392d764df860323d2181c2828831189d238e84181290dc235f2430d5d5058201d4ab14439a88e0a4a157cc3329323f22050c45106ae003c050886123d20abc14982b9137d0abe2288357055e0f0421c8e7d2ba910e61ab8451055e0f0443091e901422c2c007815908720c44207818b003a031c1ab84ad08a20f041328b0504721a4447184cb2a45238e1ab8451077628fc47d8d7d151a0fe459487c311c528fe007803115ce342488b443986ae1144157886119de47a405080130b3e165421c840f031654bc0a087ef16b910e643091e90142004c2ca835708a20abc6778ec52b922d72157c45106ae003c51f886123d211441ab800f0136444c1578439261a032cab180770a96003c018926d0bfa048c55b870d151a3eec5734439801e114404d9113055e2e0c21c8efd17f12e0e430800f013647a403b854b02461a440078a8d165204a42fe870d1a112186050845106ae420c4308b83241257525c1c00f2ac601d40c58e450e7521863fc845106ae0f0411c8cb9107e4c8c5824293881e52d420b40a1825611441ab83c1014247a49c581bd22d102861ab8451078208e458587f901423e847288c0b160902861ab829101320d5c00f927d10c211441dd83c1012e211c134886324660a0c0508720850f0a1c149837697030d7c9764b658ff237425b0c79901021e5a5aec3bb078209a46cd828910fe235a076c0ed01a12d669d89426937b20744b4c9111379252e1f38a8e82cf0af42268166890b376c9eb44498c2a176c2ee80e117cd07d62f9838b071e121c0fa8227172e04a41fb442b88560abc7e6431fa82215cc953844a85df09c402a86c7151e2b6c00c8ab9109a07542378ef727c223d418f82cf08322c4c17786070d221afc32a88b11e721f7cb1a829e85df281426584e9160e21a4197894b11fa16c49388020831f35f41ab815101a205c40b58013089a0f0413286b1239e180a0a7cb13151e18840a78acb06ae3e9c47d81231afa167c245815101e20344856816b0d6105461ab81fb08920f020a7cb13169e2c445478a0507a2053c57f815115720d0c4a9818f01a603ec718836f00220db460f8aa50406106420e9161116200c471e896905de2c3415386cb111a173c520899f11fe1eb43c1418f96262d3c5888a8f215e483c5898a8f215e38f416191810922195431090ad169e2c440a88ab9029e2bfc1e88a05031e0d7c2428f53095e120c586810702422b6c2ff93790c2e3c6c34886b10af60de20c7ca8f2302063c2438890831f2c4c54790af1b96460424886850d062d3c5888151029e2e5c26180d1179205ac58394232b0905460a78aff07260d44a129411085e112c07e8dcb0cf61a0c71e8685092245b4191968524ca080c786807f0d4a00747fb86ff09863cfc363901d1b05053e51d83d10726188455c8343029e034c84d8712829f1f7c84b8621215e46043418685096e0d7c6e58b97288203440b5818f02a2053c6c582991c511c4e06980fb180a22c42f580a70e252d3e4268018967f2c844564af58cae35ba00bc01715ad2bce00780308b8b465c19984d90b8a2eca578c1d320312bbe7b386590c792bb6447918895372a6c542861915a1)))) (q (q (ReplayFast.packedGroup 6 0x18a434646898c521ac2343c6290d11006e314801a803b18a400e46518c521a1a2a5c6290a95151e31485468a9b18a42a640318ca200c2326c64d006105c60b880308a7f14fc01846798cf200c233ec67d00611a0634080308c931924018416382c600c2322c645006105a60b4803082df05bc018467b8cf600c233fc67f00611a9e35380308a87150c01846a38d4600c22a2c545006114f629e803096bf1b9c00f84e71e590f361e68cf296bb009c7054b5b8cc25242052c6c90149017e02f8cde965b2efc59649c780163152001c003138d075e78481d696a32e8c1b6464f8c46193a59dcf131e310f2e1e591fa94bf1bac8d54a3fa4ea34c251bc02b17a527ae33090a69383026c60b49bb9126584a2e2c03d0b89266e31492da91ef34147c848e38dbe46a21e9ca1307a51e261ed945e8ceb185433a461d8ec238a211ecb210479003e0078788876f171c9b143b387660eda1f4c3e90c390f3e1e7946289cb026c27248c7804e496210cc75f0431220e1f68cf690eb317c9ec4871805632b2437c029195521ae0158be690c300a45e0484b80f25a122eac02b16750a5e356829686bb465c2ea425586ba0952271c6eb09c520c63738fd28deb00a437a411b86ae046a412c0971b09207630f8ce88fef195c6d547ed88862d6a0e1c3ef0385010e1f8804281030afc040430f90560c3a3ecc683224d1e6e1ae8dca8f0f1f644e047438dc632fa022c0330089194e36e87f68c97120c4f541c38246070a313d335257214122fdc64b00610efe1ed83b1962a3d641f38a7b077e0ec41ab933487633d6458a823907860f9c53d8123038646cc21d83b10bf6132c91687308bf73d6458a82590246181ca0495ab2ad22fdc01843bf962a3d641f38a7b06ae14120e1c25d271a0efc44780f709ce3f4c0e186068b77194c018458d8b1a00c455991b3162a028473b95688b332aac84b8aa88b1b2acc1f38a7b23662c540079569269e048cabd4551a12e12f43128e050fdd142e30385930a1613aa282c12307de0ef2262c88f0dd209944cd440b8dc21b8c094431f9cd62c3a14ec8d310f50a360ea83e70d86321c2384223972e2d7a0ecc0ff0aa103b65cb80ec83530874aa1419ba636263c483418b8c6e18fc0d48f8682fb196c55b416789e621a2019c31f053a08bc412800f0062066c2c6835102ce16ec3a180331e1631fc5438f09160a075432d889b083254d41c5838f0d8a0a348e641678b1a209414e88a7045e05f40b386eb2a66138a0bec00f1a120d445ba8f150026233c90a869102b2076451f4167904a0a7475a86ad02ce16f42c985ff0c0e2e5c3134167904a0a742c6819b001e08bc34386ad1d6a062c0b38c0f0c0613742cc9549098a15e40be41678d5a003c1178687033616347ab8825053a3ad40c58e3302ce01ec079817da54e0d444fd838b2a6a0a3443f41678a6e15e42d28505044500ce2c68351104a0a7475a8b75045e062c7858c7f0e861e1c01985f509864344b3d856d057a26fc009840b119d00ce0b3818b104a0a7475a858d06a23c2c63f822f0e861e1c0be831f0b764e146318f0918821b1c0cd8f5716ea003c01888b30ee21954437928d119e004c21d857b006615a42b78a6d0817169420585fa806702c41a8884d254e01ec4fd838b2a6a05d40b28203051a034443f81070b4e4bac124824b0f161bfc019935d11ee2e92019c89b112e10843df803311fe26ec470881d10951e2eb4186c48f0f43f4aa085f28e872dd475a861f227e505494680128b1b20940b388a7033609c418f822f0316003c0188771109a1d0c58a800f00621e1c2c6940715611e1ea038aa68b1b003c0188e5f17ae003c01888b30ee2106420f94ab084610844ee8f310f7e00cc47f89bb0b1a0d041a4803706fe2f0446786ff13b63c5424e8aa9227e2aaa2c6c88d1ffa29041248e79186e163440e4743962a280457e8b0515922adc3648343111a36949a385cf1ffa18f420e8439166219648d085550abe1bfc1058a41139a24a44a69329065e2bbc671815a8c7b173c2e3834313fe082c520894d199a074c0ea8b508b77066c14e818b284a3684a0885731b190ff6355943528d1059e0cd882523d2059c4df429789ba188c2ff41d999960dfa0cdc29d045e209400780310336026c04b937503b2233c34882bd0f321e6c44786eb0a4e48540ac80c714be342431e41d988a6066e4df819b03b2209478a88ce83b30c7c14e818b104a13742cc85930ed61e6c43f82db2269066e41289bf119e10ec18f829d045e062c14b8eb516ea47a478a86070e86223c37580cb2a922e5c0ec95470226519c3c3879b0b4a0ff415b85bb00f648340cd47878e86223c14e88250b221e5443f963922691d0e14e88250f2e59942c891348a2307549d14297904a26fc463831f053a08bc0c588751d6a1dac4df88cf0876003c28885ff1106041c311861f03b2004c68486870b4a150409480cb2a920a5c5828aa30bde2b2214bc5410a6e32d444d81130832166c14b431f853a20940078eb5013a2dd44df93b1063e47a451b89f28e7303bc74745a389ba13643f991528aa317c42fa861f2381131e0078e5f00610a763d0800f0062397c14e44058c1251a426e886b098d0c7e3728404853b229c43688251d9e0c7c5ba81750f4208bc0c5800f109a2bf4564829d0aa2101458245519402) (ReplayFast.packedGroup 6 0x1ec0408b41198615e43418aaa8047155c0e686bb0d72265c31b897d004510a6052850f00662ad40238aaf076216644498ab11e6227743db87b91782074c47e890312ba07340e98997085253ca5e0c50f00662ad40238aaf0f721edc3d0810f06820ec42cc889313ba2bcc2378471087610644ad8ecb0cba06044588cc31c7a2aaa052cba3021e143c0198ab5008e2abc5588f3113ba2bcc1958325065a2edc3db885110aa2bc49888c3903ce2f044b1919512620d2c3a0847501492f065d18aa90a1e1664579819d0d2e4a5c361860d17a22aaa5dbc32d064a0cac554888b0dfa1bec0f08491042a24b4499890712da073434b8bc10c1a2aac46d8bb721692f062ae86bf177f19744304ba3821e143c0198ab5008e2abc1d88ab11e62277457985130ff2201440385150d221a5c4678747120e10ec497935d14ce0cb442895270df9299e36d8ba28a2b16dc30b8c73019a4dbc0e68bbe81b7047430686570bb612744f184d3048e25e44b880db1222334432140d98996143c0198ab50b322ac4579857b01b23c543d0839b1556183432b893487371f6430f936b0bfe4e1c28d410f8a1e00cc55a8047155e0ec42cc8ab11e622774579888d1b4a171c2e78aab021e2f042658a6717a62f64554913f0c3e17fc4df86af270e091c06c88050b5e1e84988915b26ea08e4548839b12c22a9cb3e843b0a29091e12384d297b327742898a830e5207541d18a7b02462a9a123c97312f22734123891097a72bcc2cc85c71556143c0198ab5033a073494b8a8317a52f0657985990b8e2aac2878033156a011c5578ab11e62277461c88690ff220145e08bd395522f4689f87d90c3e421478a936b12c21f7428d4bc18c2e2a0c80d81cd03a629c45dfc9071747334468a439b95e644fc3ec861f0fe6258446787dd137e3d5415885470dd61e62087caf3008e3cc42878033156a2abc1d8888d0b8e2aac2e78ab11b4a27740838a67099630e461b8869100a08e4087839b154e168c5548a838c2e16dc639862b0d890e6e1cd8514821f07340ea8741021d299e3038bb317de1a44554940314f5145644685cf0b8e36941cf82491392259c28a8ba50dfe1edc66884a703a6197430b8de48a2b0e7c1248a430a2916660238aaf0a1e00cc55a8ab71cce2bca287c04715e6143c55b806b14cd16360e58aaa8a1f011c1178ab315622abc7988ab50a1e57e498886fd03ba190c02f8b991a920854790892c83171b44926943881331b444078bd4808f2ac4023803315662774579822f156e163404c8a83154e1e843d887b302fa166444d84231ed21e4447e89250316222c5208ffd04920e7c21f845f132e1a4c35f418b999e2eec1a5899f03152e5633085c70b3204749248ccf0bb64be45ae4a83956e2bcc533c17d112d02b621088fc808f2ad455889dd15e6011c55486170b6e02b428987f90a1e2e8c53386911b3a1b0c32b81d51556188453d4a678dbe45aa289c5b70c2e456c42b885d064a144c26780cd0d2e258c47988c515e2075486195bc918b1b1499285718cba29c2289c5b710ba0c94aad915b0c2e13fc27c90c3244e2312056cab5008e2aa430b85b715e6144c138857109fe13e4056955b10ba430c9138325118b31cc36286970d26197402c40ad95e62ad40238ab10ae236a45598ba30dbe1fe4056837d0f2d15c6579804715522ac455a84cb099e15c42878ba3015915c62db861713ba217473780cc8a3f2bc436240cd8b6e1b0c7cb8af0815b144c579804715522ad43fc850f0dbe1814056871f1a46087c2ff88910d2203346ce8a832239144e0238aa9156a185c2db8a91172a292c7be84910ff2143c3d084f90dbe132c056cb2b0f2e159c5338890808f02b455a85130a3e014c5488047077e2ac46a9823904862a9c09185a30c09147e0238af3077e014453d928903aa04ec09e810701a605b4555865717ea2ca2289c0ad008e0efc3048513118a014453d81d50276041c579861f1556195c7518b28815b2bcc55a8571077e2ac44ee80ad0c1223143b186230c3e29ec55581d50cae04744f18b29126a1b1407086910b4e16d428f8a710996136423784711b5210ec20c8ab3119e4a5c6c98b80918b2ad4548832d0c122bcc2b888b30c46187c5ca811314f60fe455585af07264df451189e30876106468583771d16469a056caf30ae202b455a8ab115e62e542d3851d0996137426c8da9156623145d1c7a11cbe28ba462c6df156a2a4419683bf1746235c4628f15270e23625d1c6df15222bcc83382a10406287c2a3827b0f32023411c8243252e07cc8da8aa6972b2a4455a8cc122b61e843fc850f0dbe1e644628a1f20ce235a056caf30ec6427429285a70ade40f4555860d0cae1b14056902c8ae3124425e8aab0b8e183466b40ad8ec644ac84e80ad0a4a136403b85710ade1c8481e821f15562e5c08e80d3243d2e3605a85d4971718349f58aaa8b334a2430686170b310f4e3ac83d295db1b74576455b90b2156c42e4b8984b64d925b7caf3006600ea5b2c75b04ba431a18bcdf7062e274a02fc06100bd2a0e3758a8280070d140014a5fa70634ca0c5c88b0315238e2738a5e8b8b187c2e24827904e238a1e9d00707a52d8603c955290eb3ad45b043b3875a0eca002c7a50009139641f84e484ff1b9c13f46b1ad1221d21aec6e106b91a3603a962c8c53)) (q (ReplayFast.packedGroup 6 0x38ec28b918a9647149c2fd4aed82e21b844484a9b917220544e74a5f8cfe01ea526cfcd1b4e07c24e7d31b1826265a4aec09703e201fa464c42f256a3034a4c838b071e0fac1914737932e25f43658b9119f211f487c442b91be0d44a9688910d0219fc373807b02e2212c21580ef27e617a444f46bba636296445c45fd820e4fb22f4c6a70d46004a2cec12b113d15e6336919c8a6b1ba437380f088af189460e44378dd2544a18acd7d075e1ba426286e70d4605c47d942f383a6073476b429186ae2c9c0918b231af902ae214858d01020a4422b843701560c5495a425f81ae21aa055c7a1086e165c18b8457273e014c3b482f1069e2bcc46788c90d22097c1e085f90bfa02ac448801713aa57fc4ae81d7013215e424392cd0dde01e40ff82f30a6915e678485ed0caa38f4161837884bf1a4418b80530ed20d3c12f88910dde122c24684870af218240558f088af31e842bc88b10caa355432386be8af31e8420c9157114a3f8c2bc86470b4e1b0a2cbc457012e026c1a7883d26ea2244375812907820c4495a42918b1a10a40408291086f367ca4f4291937e1e841a78af30b2651b414887f9108e15ec2d085970b3a1cdc35d8891227217fc3038107086e38f4a8688b10af2106424884b30bd21bbc896853914be3f8c3d193cd28ba191c550872d04e611c221bc0171e1251b43d0834f00f210d4a8684370caa179c1c782031e8a1cac54d86472b4a1bfa35dc51f28da1aac631895d09da273c32386bb264e29345848a8b0f5a195c362811d01c211fa526c5c70f462c0406d872a939f1aac631851f0b8e51b457d8af915ee2a143d487a71b522eec32b89e31986176c07080b708ea2d0a4aec51f002e1fdc7a6865720f51cde2d081230c0d10de1f5834f116255941c58437043a089c71e92ac8d774e0c1f387a31515191e94587a30c5b075454545998caa22945be4593937e0d3c7859087025211447fa458d80660b4405045719fde46d22b5c4dd0c0d155e41f81410b26155a287c7f3107e4c24287451f802a2b92214c081069e10a40878c310fe510a628f84288aaf194c3a995db2269147e46088c30fe6143e2748f950c0d135637486e7069e0fb4630938d15d910a6040834f021f4c2489d88cf23925272052cf0f1519020602380a51552043c1df875d010213847758aa70226188c39b8bfd0763041c09083a3272a2ec2087c3b1021e011c0528aa901022bcc5d484e1024a22342e38aab281e210432389cf1e06088c08943b1808e02945548d631dd5043e02380a5155229345798047014a2aa43aa80391556195c0878d7514f6284c2e386dd1716176c2ae811d0de20204553856b15663e8c6678b8d0c75043e0528aa9008e1b743aa83bf01021a442708a4d0e9a2a9c11c83a3020e3b8a052c10f0f422bcc0528ab30c2e277472f8ab707623e5c163822f15690b1e30b85b726de0b1a1d8caf3021e1e8430b8e5f156e029455980811f46011c39189dd0d221a5c3498e2f156a16dc68a8f7d121e37ec0fe896311de396c5de804b2181043e57980a5008e043c55a882b07621a447178ab700762dd4b3c87530dba329a1d8c10f156a0ec4023882b15e6029430b86bd0b4e10a455b803b0ea612ae36e8d35112110a6023810f156a38bc4688c01226626fa1d8caf30caa349c0be410f814a2acc30b83bf008e1c8c4ee8af30b6e043c7cb8d9d18e64dbc32b81cd03aa0b1c3d187a9018223f403387ff11e225bc914804b09550b1e81b87ff1a31043e30b85b713ba1a5c349810f1a2a3df46fd890f11de258c5de81fd1cb6069c02585290ac613fc24984d483fb19642b8410f8d261a5c30b8ea1156e16dc4ee80c10d8a23145c940c18f521e9c0e9915d11fa2e7a052c61709da0efc023872313ba2bcc459877100662ad42db80a511ae224c06086910d2e1a4c740843b01b21e8468e810f1556195c3fb89370d8a074c8ba410f808e1b94a4d883500662244815865521963a9206ccd151a320c9463640c18066029446b8ab5008e20d43728af31b3a31cc32a865703aa2aac53d90af1122188487585ed0f322cac0fe80f0814b023c0234081808e389c052808106820efc0238af32b922acc55a888913ba2abca438ca50dfa124448780c10caa196432e8657155603643c1862d0a2a42d455440d983c20b1c79088328183243c44486fd03c2329444589dd021e258c4cb896b1282030406c83b10c6e1e0ca8482a88183222c06080b7198618fc1d8c52911b6069e30b85b70a3e3452087c88b111227740e6869718e623a4360863b176e069c5d040d98c1a12744f18f5e814b222c0238af3014a2aac08e860d0cae02dc4f180d91c5e1a44594863b2416039c489892502b5036657980a5155600cc5598889156e397c01d87a10f621ecc0508b95154d0296023803306822bcc0e58ab72b9200ea040c88b15e61a4c0408ab500662acc295863702fa195c2c64081808e020455786dd1be102062d78af30d26222c44480810dfa217c660885703c20cac2c4863720b62efa040c6f1109a0d040238b6b2bf1011e5588047155e143c0198ab517462aa4040880501b230e2040c10f11160d042878033156a011c55783b10b32224c3b88ab11e62277457980a508521bf432186fb10be12442d38557004611bc23888e9087610644ad8ecb081e10440ba865d0302) (q (ReplayFast.packedGroup 6 0xb9c0c981fb117e0c744df4483a822188486884c309063d5470b41d983b2268e2e28f0a8fb710bc1a888df23e61f6c4fb80ff07ee27ec10e89ed112125463e782b51906229471e83511eae4d640c895468feb352c30141f58c3e07d45e44709a27e3b9478a89bf281e1c221c2c35124720cee81c889084a704d481c85f4847b22b430f9415047a0fdc780423da816187ca0a952d04a507d681c81f480ef1f7c590950d047a268c458807700f20e1479e42a599e61a0c1e189511a1214e43fa834f1122268c363940b00f20d8405587d9021e343c9cf833b054a080c37e83e71509343e4a884510fe9343641493408feb342429c8cf30d0601dc4a8842f0fea2f565ea88ac9a1333cc34194249a0b0f945524cf78972403a679c951069e0f0c8ab910307160e2407f807b044e14e2152c0550ece0a92677c8ad1162339607f8bd5983e23524efc95d003925469c28eb910cd10d621a910091873bb459b8b12900b1b244028bd48e7b2b5445989f911aa547c42689508d5f339438f44cf86f20f6e34b8996866710f49e2433187b623d42ac429991524d7c4554273a8da2bcc784829b13aa0a645848afb16062a2c78d945d0f5a02643d7833129b20ccc4198903120e253c21f8ce302164bac139832e8667536404c865d03a21c7434b87310e56258c124877514821204977433195e62c2457d87af03aa02643d689fd158e02ac108820b055a19740e8871d05db1a5c7a342ad91fe240c520894f111a0d8c666429b95a62b4400b932c85330a645808ca515ed0a6678485b709f214044ea946d0a26133c3fd8fc3100e145494590950dfe4cb434b93250cba542402c42538c3e1f642e2821b22ae089c1c780c98192064a10dc7f119dd032689f87d9067e086c3b4881d0192094c17688a519e5094e357913f2145086e3ec861f04a60ab48ab82270b8a207426c8f0505320e220c9c7d9227e234419f861f12ea180c2ff84d92a920a6c129821b1b42455cab292d31d56064a14dc97511a21da430f86030bfe1364aa484cb28da1f6489f833f05360d8419980fd22ae0884780805326b20eb429280ab119e12443fc86fb0e562bda14dc61f0c0617fc26c954900ea2bcc88a81211db2006c39e425380ea230c1568603222a55240288ed9027e086c12983310535230e26c8ca900a23c12156c8bf137e0cc44ef88c3055a0322679c7d926d9230e4df88c3117e56cc4ef80c98192347a677c07b1c7a17c40ca88b0933312bc850472f8cee23ac4cc44f584861cbca1d827d04f613cc27a832705e61b12674c761248d337e8f285fe99972b7c75386fc8a5f1e0c3bf88130a5d331644786ed0dd6435a661c53d0f3932fe0b48cbd1e6e05c265ec5450dd61e5a65cc6e91c4932de9dd84d6995b14f4ac44cab911e1bac0b88414994f1b746ff483d857a20f43cc4c9b9cf2095c36988e084af39e4396872b04962cba10fc21f04ae242260ec80b23d920de37288371839323e79b8c870dd63d8a643c7972cca14f403d4c7b97422e8c4e84c65916e351435e4c618df61c0c36782d310c1058e0b1864c98af2104b444c558a8617ea629c6dd192531462f48c498a7a17ea617c5e90bf530762a18796982f34fc9968c0d84160b12600c1690061147630f90b5282213844ba80530a3a15bc2ca833e97eb3c446a04bf186c23d6226bc03909ad2f9e0508ac897c7326c58844d78c3e135c0b6876327d61b84aa486030d2254c407184d702da1d8c9f586e1018e12f45c3888f216a0aec00c8af30c5201e4779930c97b34dac20849d182e21932325c7530dba27440a096370c9621fa5e9c3ed2bb12f063a994b31fa92efe4c78c28973b1b9c6324b1d8dba1d4c81f4883a93218e4a6448478dae211a223c447120d211e36c88c68e871d843a1483f81ee4ac2256c0f7025212b44df860687e7188c0918b95163a0fcc42387f3119d155ea0884b7232e1884a0892bf0ae618a4a74818d044a03b2287c8fb2aea3e9a281c3ed254a220a087c50f021d010636e87571746317c12e8b250e3220fc2418b9d0fe603dc02083c0861f3d7457986850d06229464284e511f212dc78a854b143e104c6ea801d037a233a133c6530dba1d4c7ea830f10561c6411282670282155cb35887f0a063e325d8c6dd0ea63ca438c429d8d221a9c35e882f0b4e0a72506cb5f141a1a9c81f459191662edc46a8c53024d1526322817111621b84af6936a824f1d845d1812702d205c4370926b0e3218742b985fa824f1d8432685bb0d0219fc9358549253a01ec2c88337024d2bb6a2b8d7d0dc205c41ab840b01a20df41c08bb11de90df61ab8d7d28ae2bb46d38fb30bd256ec2dd84dd06f92ede9b388ab176319fc9b54ba38dc6378a575c2fd15d52e8637084b70e312e4e2a78b931fb92e7e024902e94bf19ac5348d748fcf27645dc4743845631ec3e187208e2b1a0452f46ad82e203422d0ca3b085e0e2c1c49499149915360508d7d2b9247a407195bb0b423382120c61f097a42d43f38e051642090403c86288a1312fc4fd8715045a39a215cc0fd11221f0c8c042238c0649b457988c3137e1ab42a6822305721d0a111c22301de4994068816500f6142490f43dfa54a57641ef8b9500ee45c25cacfa50c063e0ca6b4b93854e4dac2074b8da5fa37025c5c7a90f4e20ca5a1c5b90d792d0647c80908a2f) (ReplayFast.packedGroup 6 0x211436181510b5642ec67e88f5030a06ac1b683431a1503c600d867b03b21a9c2f4818f01e10a9627b8f1a831f19ec3f182bd11aa34343e7853d26d9054635f907d0e5d03c600d867b03b21a440a886091e1203c42f84151803619ec0ec86a30d4e1a440a885f10bea17e486887350506300446a80ab183e10c420193531122063c0b88d912b2653d20a8c01b0cf6076434885e9054a054431080f19f3203ec055936b096603c421b850f29e9054600d867b03b21a4445d843b0bd20bc43519079050600c42f685f902a20ac443c415186ae35f418a93f502a2123441f42b1915e0ac46408aba856322dc40986cb13aa174c4498845263632040cd896314fa26544408921165216c42328676854b22dc45d934f0876394c2628d7c83b3076432685fb0c4241e4ae3429fa0f24cac6d742858dd614ec3cb42538a7a00c411eccbf02de20a2113c88b02f1083e2fa90d1006107d68198efe83b74344966879c83b3434c2fd41958be241e40ec8195086236ec4b041d9a3e62dc403a8960832741e4141414d850617d2087caeb1731032e142814c803710bc00d40778f5e083a01ec5ab0d261b0a00dc01b007a320c06580fd0c4a043c57980771c7a1a0c45085f3095e0a5c76c85471ea9043e065803d01fa440c64180770cf638f43428683054a2352065c03d190601dc45080cb0b2601dc01e80cb1906228415a831d0035032e03b8b211c7a006c0c9803d00ee320c45082b50036268c04840c986a2028c94b92c080ef00f48f9907301fe01dc064834f071e0e2c1f583230e75032601e91f3116241cc0ec801a80ef043c01ec01b00ee502c51d80c901fa189401e873f019638f411085f3095e22440fa86ee819700f407e859711622d843f840c980ee28eca05801b01920d3c0658e3d0d060b8444841918dfa579a064c0c900ee28eca05801b032238f40c9c5c5044d064645885f5097212bc3f89197044d032603b8a3b28162bcc00d84ed06c2174c06586551c7a1a0c2f585e705860644129946d227e032419f85c511221fd49c086910f420bac9ac838904e2450404881db16f6355437e86fb042a24cc4b688db0c6e173c2e688e68323502c1a78f251122014c81c8190819701dc51d940b003622b44588193047901de00d8893019604bc01e844b0e7e01dc191829f0cf643bc5fb814e8197006c0658077053e19ec71e861f0be612bc8cb838f044e08840948bb30c06034426e81bd0d110a7e06590ab00350a0e0188fc50c99032e0658cef069e0eb444841918ed24272065c01b19de19ec2f58191019509be3a0839e8323483c07f87d900f6187c1a8879b032235949ac80910eca136440e85bd00263b4c2ff40cb80360064622861f09c2147481c875d19bd02ae92a8c1f1161015e5ea88de8037006c71e8683164202ac3ee80570906015c055801b1c7a1f742c982830036015c02a80ab1c7a1f7415a80910dd62fe41374057803638f40558c8316421a0c34288d5053e03f421a80572822188426180cb0242487a152c3511d960adc425807f0d4a00742a38d0c853f02ac641801b11aa38f43ee82b5054a0a7c1a7838f18820b741a7807f0236166c68642a58156006c71e87dd056a02443758bf9053f006c0558c8311aa2c844a840cb8dd620a479a92e70a820ac400940ab80362c8434180ab28224b346e040ab80362c84065940b0caa0d8414f82a5069e02ac916838f04061bf4542901515a10a9614f82838506006a14fc2a500362c84065940b1c7a19541b080d30bce0a7c0558f251e120b6c7958a7f0b6e2a2a16dcb29201a392214fc0cb00360154137d40b16421a1471e867b06a21e6c772819101220e149ac876704de0a7c16d8fcd256a115622a801c8197006c59086830d0a38f433d80cb01fa5044261835113f6277c42540cb80362c8471e87e5069e1a1433d865510da0e3c1108d7d109625743f9834f071e08846be884b24ca257437380cb087611349d886070d222fdc3ed486d80361f9443683ad8bce0d3c342867b0f3606440488389091617fc302938b075a007460c486d9afa1f9600d87e50505089e1c78221044d0a0e59086831c7a1e6c14147e581a6006c152867b164219543cd8253012211cc1c194f50fb72ca454743839e12275434a86970d26334c57f8a8f15962c1c0ea8021026e04f408484f305cf1d0461b4227844e0e3a141c35113f6089e113954684a70d4419d401b803641cca1282e70fb61bac5fc413586a227ec2258d28821f22c464187cf11a9006e3f2940b147622c49a28135069e22440878af318661cec436828300363b120fdcad115f65a0c63941358fca28eca05934511620d44a12889100aa094c09a87670bea21b40fd83f726b23c0469441fb83f60e0c10e8f4090db2bcc04d80971b4e428c3f9c01d0ddd07ee4e5829f03f609ba277c4ef16fd083e10786fc87d307541f447e58fca0d3c45688b1258e1fca431c2f5103e29049e1823b0f5a06c419747e580ee22b445888d50f421fcc60f87e510da218c24890d109864c4c7c58c0113db1a54a7a4077967e01dc46a47f399ca17d22cbc0fd19ed164e2cb8592863b0d3c30f8f0b18fe43cc09484dd031d0b9e45891f3238203fc2fa42e1a2063c94029834f0c3e44fc087833f0ed242746ac85eb2abe1bba0c9c34f0fb244fc448861f0fe21fcc2f8941505c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xab465286551f350e0e1a1895305e218840978723070616dc6ce8c731f2e19548578f9901a612447188d5c87070d0c4a985d316123e5c3658fa3000622347d58a410c7a107440f41ff95762b1c56295f71f2e0b1a041cbdb15e60b840418ad715aa29fc6528d3f1ee23e8c6f481ff094d020e5798bdb05c21c8c45982e707061b2caff808315890e0e4598af30e462f6c17082e7032a0cfc0418ac514fa0d8e7b881d515050cfeaff87a3058d020e2db8af30d221a5c3498083119e0bd63fc8d1910ba191c462408388763c540418b6285cf254c5ed8ac7161218b454586cb1f4600f4142888d087a10fc19985cf120e2734105801128ba037c90842e191120d0c1a2834715762b1c56295f714fa06543c48ca51cb6197452d4291855a075414886c31872214c61242dd8dfe1bec1b18d2485b71e241a18ffd111a369415686590cba18bc31888ff15de25ac10581730dfd0ab635f86bd126a16d41794291868607540e886c3121a28442bf939683ff173c105920483b30d0c6d2888d0b9e091c17341cf883a33420cac7b711b9064e5e4897509c2401c9ea812b1a6e3354344812900a64f42055c993156101fe2a2899880df01bc00d8893032a2ae4ab48019109a1f6430f814f26d604bc0c980ab0caa38f43428b2919521a440e7835f161a0adc16d807f105102ae0ca806f0fb24dac30f90b5116217c40558491095e1e8407a84371f15073e0ea861f15fe281434886970d2625d45838289108a07641488acb06864e241998fa3177618f420e88fc835722ec45b843b0ff2146a0cac2ad0d2a01bc3ec936b0c3e006c5fb88b708761fe40e7850d035606520e7c7d926d6187c00d82dd06ae35f420781ff12c201d40e786ef14e632a20e7c1cf17910b763ec94f5163220b45e492950dce04146d742db856e1f6496093410dd644e42a342b5801211f40bc42ad80de064e00d867b02ae06ac30f90b5032617c20d5c62508ae17c49b580fb0155055e33d87e311aa1f3c458825326d503c64c788b7177e2114409883305e6197435f406f8036224c078806f157255a40a7801915b604bc30d81d5109a00f40ab8b0d0f9e06ac1c983571afa361c50c86c7160e0a6459486551162106477b847108760bdc7b983c11a160fe4145819d10520a3214cc6910d2e181c265872b10d226f20d5cb0d0c362b6c0ea803d0032213457f8a0515960d0c4a981ab160e1b247fe828905320a9648693c714790a660978697132e263447e87c701be19748c283828357208c3728045013a3ad4556415780de224c0a7861b01e22b6c0ea801b157200f400c884d15fe55a450286cb108a055c1ab8d7d05222ca40e88f970caa240c47e894f05322c1c15287a11162106477b818b199a265c0d58618854b46c437e820b05590a660978aff1572031437386e907f22a9409483bd042249fa148c39303aa2bfc3488697031e2c1c14481d91a1620441808fb083b3281423788f503b220ca144c6592341076667d890705ea3ec20c7cd7d0dd2063a0abc61b15b62bfc42281d5007a2814565834303b207447cb890d11fa28f4199810b02ad076657f86cb0c362b2c1a1888d0b9e3e8c56d884503aa00f400c884d140a18d431580210b6207643918285066623f406f9122850b1b2c1a1888d108a11bc47a8863246d076656d861b004216c434b8acb06862bfc42281d5007a04bc5028b0707063ff43a080df246e28c4a91406f80de1f8c46a87cf01e2076431086950fc622dc3fc8eb51176256421d88a50a19076600d83bf00de1f8c46a87cf01e23c244ea81d9131e22ec45b95b508761fe428d841926d622942a7828506be02c41488a1907820eec1fc828b0512319443f865d0b4e15b436185f52d06496c069902d00220dcc10988eb106624ac483815b0b122bba148c3bf1e1222ec4ea8e5310f24c0c1488e2b14f90a460e881d5208a066c4d68833143a084c99386fc82af11bc74f890680df01bc31081d9117610ec0ab8d7d1f4e2c9c148943e82af03c40ec88b70ff222ec4c7801b077e01bc09785d3115e53d4729887926062c6440986cb0c2e2f6c4228f970006055c85791810caa1244a2486fb12c629046d941578c42034c29a80fb2a26224460f883126260d0414c88770eb60db40ab92a1083243320dec5ff0c06139c21b8b9680df076400d80f11e1222ec21d82b51afa0b8419f9079037a1a242bd82db1f2e0a945428aaf1652195403742db95aa29fc5df8d41165207544c1865925850a9600d83bf1e1227544c785d31f2e0a9416e806f9afa0d5c00d88bb087627542f882db0bf20eec03783c0867f0d5c20b81ff27165754175c09b0d110a967cb89d5156629ec5df81d103aa244c41980eb0d864c9c15242e1803603c40ec8f09116e22ec21d82b51afa0d5c4ea898f075e4d3c9ad93491f2e054416d82dd8caa38f435f82c305e50b6e00d83bf116e51eca9886c7117610ec44992930bea124424386ff0df61bbc10582130e7a1dd40ff8bc515dd05461ab907902a2105c0ff95d4856b3c244ea88bb115e394c43c93031f2e21146408bbf14fa0ac60e8883283b31a54078418f9afa0ebc373844d089e04a49d8860682a30d5c83c809b089a369c2628ce10866445430340f18036174c449867b03b21a4435385e905e2063c0788b0d15722814ab4814f15fe2b6c30d8b2903aa) (ReplayFast.packedGroup 6 0x30cc51c8ffd13aa034c0e5808116122a2c3168099029e0f3c483890c84ff12dc3858e32829f072c4fe808115e617d42f68f9920f22a2c61980211471033630b89f516062c042db8d19121e34543ff832b019a017434b85290cb2158c4b18be50922124c13a90b8822f038c00d83bf002e053c0718117002d086e0e5808104b6086c3b6905884b71b7c3ea88b108324dac25f85f501a61aba10dc6df0faa2bcc71e8683056e1a346918fbf096e151a0ffc7a1180a1dfc0ba82fb035724fc4194157994e21220a7c6dd010222445e78c85068212dc1048ca7061d045e3f48af3179e321425b84e50a962e72071c01703fe1f7c00d81171c2a425c81d888f02da1f640718a1f05d1045e12d815703fe213410d801b077e005c4498117140a2b6c583814f0c2e075401e81ab161a1b7c6be8acb06863ff4113829912c602247778c9a844f035408481368357006c00b83bf043607fc0ab825b022e2b6c30b8893029e075401e8b070fbe06ac59486c30caa169c458841926d6062c8978ee9097e4f241048527044d06ae10d8117160e1b4400d8017077e055c12d8adb0c2e224c0a781d5007a04bc50286910d2e008456583571afa420c370840b2b76132c27588690e62342c11c82ef27b9008634b86d103aa00f41a18ffd1b4a2eec48385cf0c561d0401087310b6213cc09e80df1066106c47489fe822f006c00b81ff04b61f7c34a88bb116e045c21d87f90dbe06acada87992cca4dac219840104fd045e145825b0d2a006c00b83bf043622ec715931b116e263c6cc8e77115e10ec9a489632a3e0d5c6be892121061b1c370840b0162143c08b928b151204ec36184f323190a2e12d86950036005c10d81ff02ae1f7c569861711764c6c45b898f04e63e5c21d87f906ae35f463b86e108163dcc9ad850f07820fe4543828b03a20a3420d8a6284ff3cf476a87611b6909d61a2895e84e72c1ca3f88ba84b7055c00b81ff0fbe086c00d83bf0cf622c420c936b097e08242fa83410686034c1b986af04061b843718fe513a21d84348883f25f62b2a0abc0170036086c0ab8ab90d2a38ac45b8aa71afe4d3a0abc0170036086c5588157269e2acc3688ab90e5622e445b84cb1ca61a4412cd5bb1af9086e0ff80170ea61f7c5d08c8483ff005c46a8f5c83f728fc4cb41958d92185c28988070329076e68c82c4832b16dc0ca880500b9075e0e9955682e716dc0ea95d3007a01ba041c5cd0b9e34fc2ba8ca50f46082c4878a411392258c4b386970a2a05ca02ec2f30d8a1b0c32e805c80df0544361805d91fa0f6a00bc06f002e1f6430f913f26d63c5402e87e317a2421445f92970bfe13645c0405d8fb24dac89f861f03962bcc10d854b0e120d7c25784d918b5005e00d806f039602042e9805d03ae020c78481db28da547c30b8ad7002e2b4c14d8c0d0df9075e03781cb00360174631808115e62b4457b8afb0a263f0c0ed81fb04b22b020a8c65d2379020e02e801b077e01bc0e5808115e6054431081db010635f4287848b11f5020ea368c630ba6020c12d81d683b718843f1908521d6256471e86850d06229415b84fd03b63c5427191ba8107318ca3681d70f1206542db81ff0a26201440387fb0a2a0bcc562869701061b120ffcb0115861e8c2ba8343058e36dc0d341d7958e2c0c5848343271221147d18bbb1aae173c31e820b083a272421c87ad1065054603781cb0036017404085d303ae096413a805d00de072c00d83bf03ae09641398151094207fa12cc4511afa0d5c8428a191e163dcc1e083f904b212b44df8b3d23d107fe6318af30b6e0cfc34886970d260bd48f4415180de075c2288d7d06ae017400d81cb160605448428a191e163dcc1e083f9047249dc256415180ba01bc0e58b03151618b40eb801b077e09cc24881510d222ca4361865509ee4b3c2fa415188a235f48f481510ff217d461c86550e39075e03781cb00360efc02e8c6301022bcc0ff877103ae2b5c55d8a7f15a61e2436490890522076634b869303b1075e6318af3116609fc0eb8a39158629f47078513100a075486d84cb100e1454541919905d9075e3c4834303ae1b244029089032a0bcc541888c83af075c54386970d26075472d95d31bd219745314299887e042c5b1427f958e18b45458b0306863ff401e82890d924d1c152869725460a620ffc06f0396006c02e80810ba607fc13acad704b72b5400b8c1715a507fe00d806f01020efc0e58af300ba318c170895304e6124445984a1092e07fc19f86910d2e1a4c12d85130ff21fec467843b11ea201c51a425b96020d8c54341ff958e2c2454582e701322eec0ff8b2903a2195421c87a1041107fe2e786970c561d0438e8c3680bb006c1df806f0396020457993e900ba2b04b278ad115f616dc30b81fb0c4206f43488d9d18e63e5c32a85f10bda034c248836f06da1404169845f244e09d491b41fb95a2185c57d85b713e25a0c0fd878b007a1a5c32c80838cba269202ec01b00de020c3048f0900ba114c9b981ff21d602720ffc6091e1201740e580812a3e185c56b8ca5220e124454a8f9904fe54ec273891c810701bc9f4806f0396020c5b5883506be2dd4273931310621dbc12d89bf1c2e188471c4083803601bc0408bdb077e072c57988b30ba6020c31081bd00ba1a4417881ff0686254c1c18ad715aa)) (q (ReplayFast.packedGroup 6 0x4f0c066410f80361b9400b84e1061e335411c8c6905d903361e8880b101216dc30b8f7d1a2a540c1958c1d011224bc49e8a0f049e4742046c01b0dca00640468d7d2a2d023600b8ae5003600643fc808d021e3d3456b80cd0f4232f45f6410f8dca0c3c61684e104ca098c8038a8b1c6e17a43039489025604a42718012819b183457d84a3195e3fac9208c950d9e1b343348d81156a084c463408d802e2b9430687f915f627f400d86e50e461dc400c8893260e2b1c92180cd04720c0c3a8830f09962b5c7208f3b011a16c41048d1d0d36482c59840cd958e006c00c8bdd18d22ad2046c7f915f627f4276821b09da49046578397110e222450e893904b1015e90588330cd2424200dc0570032006c46a8c450869015e00c801b07f6005c631808d019a1834708805715f2427c17383bf08ae2aca02bc60d11723504894931b28a2476c4cb891112fa28944bc91dd0b6e015c57b8da924be450c2ed405780ae3292066c01b00320fec00b8ae3002a53ac170814e811b0fec631946d15ca2c2457d946f160637bc64888b906022914912931b158e10ec4cb8737022e25040f28ab50e8a0bea02bd1e32cb5006e46a801b26ce1b7401a805711564dac2b994570119015e46a801b006a4d9c32a8019002e301494c868100ae18342e383bf0bb6006498c80cd28a21a547f68d410d7e008c35e40cd8b8e00645848ab50d2a47ac2ae8357021d015ea928e108037235400c801700ae10dc1df814f003657e430680cd0caa2da417189f115f62be43d48d410f4e514498d91db0d2a2404179961f12561074072815f030d0b8e30682e30f4627e422b42e393fa2c2417487ad04e24c6c08781c31516525c1ec40cd8756015e00b87a11c9e006c217835100ae15dc03d92132a5a224401086e701dd006e00c80cd029e006c3558a1328d1006e00c82e315f62be400d8d411de21a4421d83ae85c70efc00c845305c649d422bc78928a24c6c8ed94dd132e2854516808a85c709c44fe8b090d960b8c6578a1307b22a2a229c019024a2ad455990330dfa1dfc8ed8ef1263644a40ef8aea829f053c5724437885e22aa21ad367176e1a046024057885e015a219c88d230e1c0215ac963132e45144a987451e8e0ad413a4431868e21ac73644098f42307c37d817510d5100e09185648803211441943bd8b8e198c8b943ada6324754532439ba3b20e7a136c75b04d90e1634894f487070f445654363a60e2b1c5508c5d16050cfe21794b6861f13844eb42f988de4c8423542f5932e241c47e8cd1094a4cb2177c443064a53cc36d855b12b509360f3824c839f241c44a91952616073c92742ed952e4da48c842e996122bec55087af0d960844a6e942b0dfe21ac0728a36819b51947ac814f019a2be45598a9f04661e248d8821121ea127444486cf118e0dba066c7fd28fa2164195954d29ba0332173c0170876045cad342e1802e10ec95a8117054e590ca3f42c789161bba08bc351022d053e0a78ae2854b10bc1a8923907120fc4010429fa56a4ed4464832326390a6e6488abc811b329c0464299911a461c5d342919b0e2b82146c907051729c4668885884ff171c25290f084b7113472c4259873e2234204902104e21dba10dcafb15ae0be475e86db1112222c6a38afb15ae27f45d382e320b6290c598420992d2206a0ffc6632339072e2658258829f005456f8aab0d961bf4109820b0199045e4e988c8821f2c444fe9307158e22e41a18a591b9e3f8441940e3845a2faa066cd411de21ff46fa81af021d008631c949922bd006e57c8aff15f6337456040178036038c1df80170042045c3ea86df01023d7406688c112ca38cc244839a822f045c00b80e30396008426b8f5d00360efc0a78e3d0d0a1a0c45281cb010205b430f913f0e123c541a08713053d053e00b8039097a006c0718081077e22c4104903d0bea10cc1a18625147236ec995883e822f005c0108f5d114242a2010c0170036038c04083bf0042033441a821a819b1b7c9608e3d04b5008600d8017077e038c08b80cd03960204579802115a62b5c56a8fbd029e44a46d486550d061e6c26581ff0c123c2460785d70a961c320ffcda90996279457981ff055a2afc17886211c2e175a0ffcda90996279434886970bfe181c310810714fe075467e813b0d8a16d4508943b0049008600b801b077e038c0408117019a053c32a81cb15e607fc0108c670a2636743fc87fb0d2247a44678ac5212a10ec310905d16c5008671e82c31eba22943cd86550102185c0e58af313fa2c2413f84b70bca0d7c448944108162e5c5638a8b00422ca213fc61703962c2404c89fd15e609fc7cb8b290d7e2a2c1798621014e53646be8ac684ff072c584808115e61a4413f8ac706ae11442a68db520d509fe4fe86170686008454586210e2646020ffc61715e627d45818b010b6e367472d89350d8a1a4434b8a87018218847d28d150c062b0c2309218829f072c458841926d642c425f85f50bda08249b880d306861db43578a390dc21b8c22895491b3503360e580cd0f4227945698ad715aa3ef43688b7f0b6a44a40ff8b54819b3d7445187eb11421e84a2b827f0bea3e6483c930d0682020485c86170bea034c2f68f9920f230cc51c8bfb05a627540e58af3019a3ff40a785b728d62f9432c805c829f17b47cc85f520f2) (q (ReplayFast.packedGroup 6 0x213400b8259077e096c163808d15f24cec57b88b9185610ec044891106ae24f44c080cd87261cac60584cb0d42100c303408d802e006c426824f04b20efc34c869b04b60b1ca36808d019a27e4559810f160103361c988b908860224488893d128a2604177844312c610ec30689f515620d5c1468b9302be298a046c3bf28da1a6c34c8fb9116a4d3c046881514b2033454d42c7858e3c72170ccf115810b1e089946d058e22e4a3f810f1ca50b1e089934f05c202360468b0084b72b8c56f8ae1263e2aac98888b9088621140448add0e6d096634c869b049e005c12d88930036213416382e904b222e2177d3110d421cdc3c782fa85d322e4ad38443088251fc8778ac1054e1cda171c08905e6253c17c42c786c251b434d86990d223ee499d88b505c60d3c44882c7160220644cb809327060ba49ae8a24812737dc091823901250ba6306935d12222624544928b234211ac8178a350302184a163d46d101a205452c8997019a0f9c1f28a872b62048c1ac82c70c0d033630680cc85c722d434d869905c249bc5628b011032265c9ae8a2505c604bc1b482e485c718349ae86990d3624444c48089135e2a2494591a1205e1f1c70142e1916a183434d8699101a205452c8ac3132e0f44066425b95c62b8498f8c91157a2ee412cc43b022d093e348801704b22be40cd83bf049e22e4220818f1581093e56f8aaf0d361a6434888b5102a101c127860d155e0a344f88ac12c9e373c50480071429096634d86990d2209640cd825b031e0b84ad388b885c322e42218907077e18340898e53051a0b7e681840084b7005c45c8441031e2af212cc7230d361a64348801b109a005c45a819b077e096412d820915660f2c2038ac502962a2212dc8b50d361a64348881514b22a6c0c786cb0c1a213408980cc84b32b8c36588151202248c0c7821b955629bc55e81070686227c446812f1fb1066e00d801700dd066650580890e6e25044be893d05f61e3c350415f92a61ebc4458275093a10ca066c9831a063c1c512883302be0bcc2dc846b094650da037d52d085610bc60f816922bd015e9bd8b470e2900d633f8c488037235400d803500ae1fe4037801880af1f544548bc303321b7c3cc879705be2e3c03d4035806a006400b8057077e318c066821b04b2066c57b8aaf116e1a6c34c860d051a22e4615826304b50a36613808a84c719a42da91dc84b7587c538955b0836405a0cdc893002e006401a8057077e033410d82590c1a318c7e8819b0c1a318c22b869b0d323f443068c6315623cc49888c3b00be0bbc17a89971222057c4bc85b72286497caa74259877e318c56f8ae1155632447e8878918762af426588b70d221a6434d860716da041c0918a8103aa33f409d8a7100b2110c237421b98c62b9457d8b03156a22dc087c6c90c1a1caca6e88b91856282c516874501163d8451840cd802e006401a8057077e318c82790350c1a0334401845715ed033600c8035002e413c00d88d515f62c0c5228bdf0d0219fc9b58ecc811b206440b869b116a537447a935d1429015e01a801b11aa006400b810f00ae413c7084057a50619543068fed043500d600d88d50032005c3728057006a23343aa875700ca1fe4037ce11086901963ea87990f2e287ca68906680af006c00c801700de015c0328c69155e1b94708808d06ae093c2f482bd1072096a046cc911581019602b806f0c1a023400d88d50032005c708810f077e3f440328071019a066e45e95bf2416111422185af0519033634d86990d223f441df860d1172110c4cb8457029629ec816889f020e04dc09d80d701c2016450e8cd880cb044c1df860d1172115c729405780de1834046801b0dca1c8c46a8019002e1fe440480cd0726086c1df806513e22abc12c83570336015c195841b08d211c421d81d52d0639640a582bd20a22bd42f4419b9012066a12cc691049f101c0a58a8480cb202c404860d00ca1ee43db884f2a0630740af80718056009c01492bd13b9019640588090ff218343729275049e482c45d8445120e115c02b8065206e2aa46de830f00e22a42127d2750c1a1a6c45a8c1d08ae093c195950f10bd093e93a8a25192a128c2528aa911fa36f482a86da84374a0c087865526361a5408e8187a22e36fc4d640cd811a006440588090ff201bc306801b0dca23540668ac1088238ac1e8810f155e593c5ee8dcf11ea08e4187875115a2132c2db84f909fe540c24f8058819b0064306801b0dca235406689e11b820efc22b8aa6819b202c40484411c560f4408780cd0f721edc428846f05e6044e5ed89dc819b0f4422086e50e4649d49e180cd19021fe4306869108ae2aa42708cd50bfe188c089415f85e6053e51286c4821f4a0c340867f22ae3b32037c08d00361b9400c801700de324455e8e11021e1e8404e88370bd2004c0a5859c821f35240a7917e80df005c56f808d00360064087806f1579053e6de8a9680df202c40487f913d2224c0a79469159a098403795030f721edc4288da305e64dbc36288b5030a11b20a7c6e51b7a0c3c54b823907ca3604176406f901620243fc89e90b6e185c7be8d152a062a5c1958c1d04ba070c4c589d71502132c0ea8e5b203631cc0378677116a0614774410f802e006440588090ff227a4391844107a2043ca348acd04c2540c4838a6710a2) (ReplayFast.packedGroup 6 0x1a9c0958bfe816f023402b801b018a2b2c1e880b702ee2ae41468b0715960f441a18ffd140a066c0938aa51bc2286c52b8d71087e203c4cb8963142a28944908b29000e0442093c4350fbe049c3b08ba30bd215240f988b11b4e1a0433f888f0c3907ce20c88a513fe0a0c7c9419b960e2b2c348819b154a37846b881ad0b1e26820eec88f1ce20d7a0cdc7df024d05de02b80cf00361f7c0aec5e906a210bc46f86451b4d033e00d80570fbe0d4421788df024e1954340867f00f608b491c838904f20fdc2488ff10e3d02de565801b00ae1f7c00b908b0ea61b746fc8203016e2ae44ff841911621a0433f861d03f22d7c64540c5818a033c1df94f50d361a640898057011a006c3ef810f154e2b0c146880d1856258c2c888f3152643e486a8a150836295c1068327068e0a045118b2f0099043e220924919e222e45588815068648dc47a8dcf14122eac0ee83c8819f0314a7a80c50d32015c046801b0fbe1bc44268893019e2b0c4068bb908761fb4877835111be2e4c4d782a70d0219fc3bf807b05861f2a067c69b0d3211041e88cf1249222e435d8a9b13ea20544a480cf111628b4504935703aa0be2067c81513ea49241e8869b0d32333c4e688df0caa1a0433f85dd0bb63fcc03d8495030e0b0c53140c58036015c3ef908b0ea61b746fc80c52b92314c0f98d7b019e1a9c2f48dd3105e5a242a489aa819f422c0f986dd0fbe17ec2dd86810cfe033c30e8bb0818b006c3ef8753016f194c1aa95c8811b015c00d801715d202dc55e808d08820f44444948f073622e205bc01715d2015c5e78ae129d637bc21d86911afa420c370840b1ee62bb44e8408d802e2ba402b801b157a1104a758c81263622e460987530d221fe440a89012b924c4c49191970435015e00b808d15d2183457f8b0d0d96281400d80570b8e195c3fb827f111a176c2ee849d016e0efc55c828d00dd02de05b860d13c6195c2e3884d06c203149058d750c6e043c35e40c5816e2b6c57f884d0d260314583815d1a0a0f9c1e88a8f286a2b2a0aec0d315b628140c3813102ba2a940e381d5151e0fc476e40c595fe21340628d05030e05da062cadb140a21340628a1315962a3c01b81d5130e40ba0c3c1d3030240bc238846b13060bdc483417795b62814426815d03aa0f4c547415d8d961b1423f80e18f5e23a437e4057802e0234574860d15fe2c345028057241603841df8ab900df0b7c42286cb29ba01ba070c08d01c22bfc00d8d0507ce0f445478acb0287031408b8b0681c3005c0468057161a006c0cd80e1160d045e04983170bd103865748aff1a060d84306920b0d962814426889301c202646578c470f5e04dc4ad813303160bca070cae915fe340c306920b0d96281442680e1039a07545478117154a1e3ca1d8833120e24fc4b8880f138e1cac1548585172103865748aff1a060d84306920b0d96281444986c302be0454099847f187a2b2a02bc08d15fe005c574860d161a1b2c5028057077e2ae4a6e828d108a0b7c037ca29111a0d1c43585df06ce517202bc08d00de2bfc583869100ae0f9c1e88a8f01262b2a02bc08d161a01bc00b801b01c2015a09bc5cb0b9220cc016897114522e9c4e340e191162bfc58386910d96005c5748a05003621340708a8f01262b2c08b8f17154a162c50d8243066643bc51682a7040e07b208bc351085e0fc4a5e9391071203e433f8a2681c30d845748aff160e340c348860d140a224c0ea8143022e0454227844d0cda038400985e3026e2c5c083856a82872bfc58381d502be340c3068a05159653640a1813311fa09c450d8a0b1e2d050e0ea866d01c21b141e783a08267256c48193f880af015c5748b0d15fe2c1c68186910c1a28140998093151e07542bc811586c2224c08b843b022904ce57f86cb111a0d845838d030d2218345028acb2492333ca6c8c4715b6057454781330c463c5c55284cb0b161e3c30084090e920bcc46f866d2a9e16643628491028639920aec6cb03aa05740afc7af11d22e920aec4091932112203bc6cb00ed01be348818f0d22005c0468ae90c1a2bfc58686cb140a006c56583d100de22340cd8ab9051a382456d84e107a6181c2fe8a8e80df0d0c0378ab882670fc42cc9390821f14ac2dc80e712362622078c5dd018705dc88b408d8186023445b8017263203c456f8af90cae18342e38813030e1772078c0c32632023400d884d002e03c457185c70cae291452840f1931e22dc00d884d1852204c4c180f1076e195c30687f7168503c66f78c81117610ec00b89e915c22af40af8aab021e04cc0ea8a81200e2b347cb80f0826741f407840c3849e02340619596822b4d744ad846a81870234127801728da04cca7a8259160253844fc860d24160e4c45d931b244a0b9c4808963132e0efc559892b1246096ca6e815d022a2854061821316ce238212cc60d241637bc45d88b7263627d421d8a59022e0b7c558424f811a0964127887884b3023412c829f011a22ec45b843b0ff2063c2f48265098a20c4a259152853f22bc306920b0036005c36588bb190222dc4c7931b13c2204c0378901132e394c491825b14fa0f4c55d8e09174e50c4801425b878e35d212cc08d002e320455e824f917610ec18a415f86ae10bc14f408d8d2a0232087c6ab200e51a2046c24f28da1a6c34c86910036)))) (q (q (ReplayFast.packedGroup 6 0x3eec54785c70cae176c08e80dd077a278c5028aff162e09fc24e8131041b171c2ed849d228a3d6c078413195d22ae41df811d01ba28143488693031e50d458381311549061e00b8115024e00d400d80570f9e061c36f869517ee22dc21d87f9041a0d5c43a8bd8841b1b7c8f08ed50ec201920c3c3bf0d2a22dc4c78bf70ee2213498c827315562b7c0c38fed16521afc4d6820903a6117c49389150d9208344458ff8841b18ec9aa888c830f21343b8827315be2aac4f486950cba19640c3888b0c6218bc4a98aef11fa000ca2689ac830f196432e884d0ee209cc56f8aab13d24c6434a88b7131e2fdc1c9818715c23a9c34e89b7111a245447e8347140e106c15a83272b5d061e1ab843b0ee221343918c4b013a082454b93690af6308c0098461025637ac13d4115824e00d402b801b002e061c57485c70cae045468283e718e22a3c57f8d4704b10456093834f00ae31dc00b8187292a00d457485c715fe3d8408e80d3140a049c1a78057085e0e2c1f68a8f18d207542bc8115160d077634a85c72892096a0c3c127069e005c0c386ab28d20ff41f68123200e13020c3c127006a006c02b87cf0ee2213400b931904ca0d8434a8bf70876237c32a8b290bb22a02093c1dd00ae061c36f80350036005c0938ae91596525455c85c70cae176c24890672132080c3af876113fe019420c820c824f015c01a801b0ee2213400b812704f1077600d8057030e31c443380350f9e1dc4426801703ba2ba45659495154a171c32b85db13c612448338df92132080c583875f04862b6c13e827b09e213dc190873302ee1af20eec057030e1b7c00d87cf002e0a0435594690ebe4b5c0ee88df12aa1e1c38c8c6b057e12c40c680ec8503006c02b80350ee2213400b8279818a09ce98c82658b8e1a5432b825b83e62942127c99708ea27320c3c0350036015c00b8893030e2c543b8884d049e28145748aff1596525455c85c7023a195c1a180e501ba2d442ed894308361294598883314ba1bf2127c771109a1a541278c8103f1093e06288790b8e291432b944914a1086e220888d0d920eb20c3c0350036015c3e78017085e237c1a88655030e086c57494950b8e2ca42ee8a8f01a648e4a5e8323082a3c340c68a6d0d0d086e0c38057006a005c63480c510f2291413941878036015c3e788df0caa0d4421780350ee2213400b8893043628145748aff159652542e386930d2e0f442ed85dd1a8e31a425280d3160e48e41c5818704062e94598935d264e43bc0ea832307e22a3a10dc695006b006c02b821b006908364328bc282bb1a6434d8a5502b900d600d80570f9e093c02b801b0f9e08f49b58b71006a083460a82bd1956526a106d36b08260adc10688b0806b1f3c11e936b006a16ec15b854516e50966a1a8ada82ef163c4de40f7851a1b2491294dd02ee258c07b8a1484371f3c11e821b049f19fc129421b9ad20d5c9b58411082a113c15b801300f6150c3408c00806b00d4326820d8d0201ea0fcc60d1579071e20c8da682ef1b246cc94dd111a28b44cb415d8d321a6c48080891246253c17c81d50d6a42cc2ee40f784262d9c13a40e38d321a6c17140cb938e081c5d340c3911648d401b408d8cd20dc202bc057002e023406186ab28d25254476860d02ed030e06180e3160e023400b8ae90cae171c5868a0501ee0d5c00d80570fbe2eec2ee85db13c6034c248815d157226741a2819b077e1a4c7dd8a8f07260a34065818b1a15032e2358469038e032a0cdc5c70c6e03c429682751251032e502869301962a9419383211429032e09187610a0a0fbc065872082bb171c32b85dd01a6278c5868bbb140a0d5c1c9833f085e2df491c8aa5149a0fb40ac8a8f2876445c31f85791b5a1a4c1938d0b21bd038e04680170186038c57440c3811a05740cd80c3160207ce32b8695136e4c6449380f18b8e03c2061c6570d2a22dc4c788132632265c08e89270185066e07b83572b92015a0aec08d002e05740bbd31f1c210576046869501ee0d5c00d80570fbe005c3a986dd1bf22fdc45b843b0ff23d2c32540f7811a005c07b9495024f183406240f7811a03dc5868e2b158903de02b808d00361f7c378801701ee28145748acb0b8e038c32b83d1199e2c1c2ed85dd0da22eec24880d324920d041a18ab9085e237c6749239149a0634552820302b21a1c31f854f0a5a14ac27a85d481ef023400b80c513da038e2e3801b00ae1f7c6fc849119ad03167158abc811b015c00b808d0d5651a447680f7002e02340629494819f183457140c5811a183402b8017011a1aaca3488ed016f4c7c14d408d818a023400d8b0d002e569c5628057016e2c040678ab30686049c50d8a9e819f023400d801715c6015c3ef815d019d02de56287df2b9210ac1af8ab3024e2ec2046c08d02a602da046c0b70da2221c046801b00ae1f7c07183bf03362c1c0bb8ab88337015c00d87df011a02dc44380e3077e044c36c86d11112066ca7a8ac3156251fc98d869923aa23d46e78a148337006c3a995c902ee0d7c7298c6f262505de44387df211637e4101849109be453a071c8df0caa1a0433f85dd01c601ea05bc0b7018b015c00d80c501ed03364cb896312fa24ec5168bcb019903de84183571afa1b84205817101ee27442f4844d27f903de21a88a506f90316ae48b1d01ee) (ReplayFast.packedGroup 6 0xc105896b02e64b52011c03301022bcc4598023013d049e3b887a10f8e1e6449a82a7120e09140f64023877e1c8c1de81130ee20364b278ac115f6195c4f1888d16d2176c49a810508f6430c5388b53134a21742ea802303d207ac21e8306820b3af463640d9a28a033c4468343158e195c3c48cea819f222413f8953228a1b34059c8c707ba0dba04fc3bf02262af456f808106862234579808100662b9441a88b316ea027c13080b303a6197436240b3959a098457280cf01661a5c7cb409f813e0c3c11c82ec819f2b94391877104c22b3405987b70b520362059c34312a620cc47f817314ba23cc0678397016610ec67a8d51047220c405840cf868638c45fd804b0dee1402012c01b15e6005c0938105019e51a40fc84ed0262171c11780248263006c0078081002e04140fc8343298e049e082860d002e1aaca348a130036033c007808115be2a5c36591b1045e147a082c01b15e604140078081045e0efc08983bd024e171c0988af915822bec32b811d1f76278c7d18ccf126a2da447089cd12c6247c85993788263171c44686cf0d9a09fc4a988c70239049e089964f068601bc5624105801e006c0408af3002e27a45718adf020a08bc0418ae4820b2b8c55e8b3315bd0326109841b13fd0176753888c80431a4c1ed4015820a552442594c8801f006c00b800f002a1aac23c9468802b00546ef80210036003c00b801528d21aac0198609085e0d440519297168a0dfc9658b9500261bb45b88b9b0a6e03244218e91297a1da4202402198d200560078017002a1aaca3481f900ba003c00b94690d56010c010860d00e72b8454b948f0f8a35c202ec0430eaa44f4ae44015801e005c0fc801528d213b406786ab00421834012cadf15c2147c572932d0f8a39e41624015802e003ca3486ab1426003c30680148043006c00b82d8802b005c00780cf15be2a5c36580570a3e2b9437e8f1b1a92080c3ff8014801f006c0108025001e1f542c9400f804200941a7801b002e10bc228800f0e7630cc15785a1280a07c418881a0804b00846ef812700362bcc02e85c7004a00841b0842f06a249b46f98b1b0bba034c91c8fc91b9a080c1158a4d016204bc44881590d8e171c2ee802713c604c45628ac715862a4c3fd8935177601cc86a834d132d04c60988b091602463c54f4131999e18ec31f888d0d2614b401b89cd12c6247c199816123e1049ea62802080bb009400d802115e6005c5718abd07a25314570805d17763e8c7fe85cf00ae03065708ae313d22b943e2893516aa44a43a086970559017600b8ae1068210bc02b8ae529162d5454b83990456459c91c85111501009600d8af30cae008400d86552592005c579836113d22b8c5728abd0cba19641e894c515c21feca4591290a262a5c01288ff159a245c0218a8103aa03aa010c0c100360084019836115e6005c217835101464a5c02e89f115f62b7c56086570b8e0f4408e85db13c624d45a2837f18d2233c57b843b072e04c40938475048e396c1b482568263222423d826e824f0f441cb872b0e620da43a081d50af21264538846e81b7195c49b81a680bb017400d802100662bcc2e381271a8e10bc1a880a3252e2d141bf8c692596233c009843b0bb615ec01584a5093a177406992390716080c1e189e302922b1c56180db0d922e949ae813082930d44069838b078615ec5a2837f072e052436487410e6231d4975414986a22d141bf8ad309ba370414b859b150e16940ea958c82633804395412780ba006c32b8af280bb005c55e8017003600840198ae515e6049c49a83d113d210bc1a880a3252e0d845a2837f119e10ec6348ae121124d7415683cd0d2e241c49681310f6e334402e88550db504c666593c30429049e32a88df0f4210bc0109283002e006c57986590cba00cc1e88ae513d20d44051929706c20dfc96588cf002610ec2bd93c318d22b84665908926ba0f344304021804203061a7801b002e10bc228800f1191008600d802111a24dec2178351086e307ca74818d1499015e117801a8043006c579801700422bec56f8af91582171c32b8ccf0bb62bcc32b893513c60f442e385dd01a62be44f8842f06a248e452681590c7e445c294852d0d224b2c0f892b508760e5c2ea85b7034e0304362404d8af2097a010c01700362bcc1b0804d00422ed413f85c700ae2b14937811d13c6195c217835101a6176c49a9239093a29340ac863f0a6226044bf8911018646fc8d24115921e278c4b14057802e006c5798361009a008469f82032472034c08e4021802e006c5798361009a2b8c55e8d3f194a15d410180158922005c00a89e9003610bc1a892390712008446f865529d2402403c854f0ade069c566888307e252c40a4846280430d4421783892472124400b801515c6393c1528021152e52c40a4948b19822b842d3932f04c101364fe8ae516122b1c2e386570d9604746a38ccf2492223413f85db018612744c388e5205e2464ac0403596d2083200dc115024e00d400d8057002e04c4a34949513260d5c6bf86ab024651a427683fd0c364c6434a8bf70c1a38444c7843b15562b7c54b8ae1102e258c1e088f304720134a214131822a049c01a801b00ae1f3c00b818715d2171c32b85db092204c436f871920ce1d7c3b08a1f054201947df8865046a046a098cae91572)) (q (ReplayFast.packedGroup 6 0x3c00d8081077e00d40118af311660d04444888b06860d1404f828d023a3eec32b8bb513c60d942ed8491019e049c098893501620bc4192924d08d210ec182872d16022a1c8338123266a4a3c35441318036008c5848a8b08a21f5436f9067107a1c64143928f175d049e4f18657158e2b0c49a94f30161033e00d800f01022bcc1df8035013e04741b289e3176a195c7dd828d068a0d1c1a188891166066c34980cf024e02c41928801266e11c2093c6910ee22c0c54591e907e61fe456b872b03162cba067c035001e006c040809f0686033c563409f8682008c00b8ae115ca398400d800f01020d0c00b8abd08a20d040118b5504721a7a01ac02300361b7417f801b27d200d2020c023001e006c00b87d5106a027c020835b21265342088c9cd010a03c634b819f0d7d021648f899702224de201ac01b15e6003c04083bf006a2ed41de85c700461bc4459811d0cae278c06e85db0922027c0428ac7158a24d40678fa3111a1b644e689c9132e2e2c19288011a2a216c2da85d4819f006c579800f01020efc32b89350b8e176c08e80dd13c62ed41de88b3068222241a2899d033602c4192880108e211a435c843b10b62e4c3d48b5c816328546859056810b047406e83bd0686020c042409f80461b74007801b0faa20d40ab9066810b171c32b85db13c62ed43918b09126a041424890c314e22d4c42c8b7915a9020e1a189e30cae3eec5da85c71f46333c4e688e1123e24a4088913100cb0084078405d84724efa01ac01b27d2005c007801b01020efc01186dd15e62af41a1805d15c600d40ba81d30cba107460286c506d60984101870480bb008c36e800f0036005c3ea883506b641d4a688ca700c900d60408abd15ca0efc36e8af3006a321427284e71e2a01740ce81cd2c9a2a0c3aa8acc80bb221c579834315ca27a402e8693126a16bc29587ff0c621b0c894885d0f0a2bbc23081e5073d01761a18ae513d22bcc02e808316ae2ca44768a8081070d0c32c81fd134a309442f885d0f523af4179405d910e2bcc34886330106233c48387f917161df201acabd06860efc7d189e90e46333c01a8085087e338c537839f065a0434925403593d20d0c44680350d2616a42d787ff0d86215c8ad885d0dea119c1b540358686223401a805d0c6e1afc294877b0ef22bc442c405d83fa309442f877310b900d61a180350106017420d950906d5020e74f95d31d7a4cda02ec997120e28446d6892717161b1442f901308ce0db201ac6590d6a2692012c1d5044e574c47089cd12c600842d786c28047006c0078017077e008c01286ab07fa0b44091860d15be4da454b8ae5232208e46eb402580362bcc00783bf004a020c5da85c70046020401a8af70cae278c02e8033170a2be4348819b177501765798bb5077a2bdc4f1865716d2171c2ed8afb126a0174006c6d30daa2734006874712de430c5a984a880bb2bcc7dd8a850cae171c1c988b3111a0d044ce94f308a2342c99a9000806b020c00783bf0036020457985c7023a278c043803512a6017201ac5c70cae176c24e827f077a2ed413a8035125225fc349933c810f0ef45da806e8107005c00783bf004a008c1c9801b01022bcc45989e915be3a9c57080871116173c2e6895305a22b94041819515c602c404f865d11ea107449a94f31a1502c64f48af3033a1a5c0e69297121a52ec72e89c8813f005c00d8af313d2003c04082d115ca020c571888b12a6005c00d82d115ca27a400780b111fa027a043c02300360b4400b802515c23a9c00783bf00460e4c00d808115e622cc572808703a6197447a841d0d7e24d4a7986971a15021e00b801b001e02041df8023004a021a058c54f1fa24dac3fc94ba813f11441ab88f10e8e4c4411c83770782041c0918a8107f2075409d8271009d021e5728adf15e627a45708789032a027c7539145111a0d1c058819d010a021c34b81cd252e0b7483e94bb106610644e4846b08ee05e2058d14501621edc2d48f6f03f502c641988fd124a27243a3815b262230e4268847d14e2241c320830108dd027e5728adf15c6147c60b405d877a033c8a284311119009600d93e90047003c00d80171126009401181f90c1a02041a1861b28d21aac3048033077e2bcc4f48adf15ca1e2404f8ea715c23ff402e85cf0b9a052409380b100c6074c0018bad139a258c0108130816351a435586090161052631586310c5e416c0018aee80bb0efc04083430c121aaca34809f00b904c62d786c0824f2bcc34b81cd087e338c3608b6310a6041c064c72b09961812058c3431ffa2b943c489e909da01f42a787b71fa21bf4824932d0e8e080c9b489630922126c51f8051177a134c3988239121202c426c84e321cd01f650888fd00421d1c360807d10b9027e37284e107621812011c033077e020457981130046027c2e380c92c9e2b0457d8af70cae278c49a8ffd16d2258c06ccda523ce2232064c09f0b8e036204fcabd15be3a9c5708ae5019206540ec82da80fb1184233833080470efc019811301022bcc4598723106a1b9401185c7157a2b7c572809f03a6197447a807d0d7d027e2e685cf0b8e222c4438771013e24d409385b51fa21af434b8104824f032441988fd00ce272451e83331362000c105810b024e4f0a04fc0c90b9a171c443862b0c6218bc82d8aef11fe) (q (ReplayFast.packedGroup 6 0x361c5594111801a277455b866513ce5144081d31911fa021a059c00d156a2ae455789dd156e279c059827118962acc092806b191a4b8467f905b030a20cc430897b001607840ef888d0a5e18bc3c140b395722abc39180af0166361c0068a91156e2acc06c820725c103660068ab713ce4bcc4ee88970ce220cc47e931b156608cc0828a9b14b2110c3c040b3801a2adc6c3806a815f003498d8ab702fa1a547088bf71f02226c4c7820908be4102043c997183a3084887406f801a01bc088808715ce0404579865b0205021e006806f0222021c4f88afd290a2abc57d8af70c1a533c2138b691136182c4ce88ff01662bcc05740b38b8e0362057c00d15f62bf444b89f111fa02bc4b98aff28922f848ed961f060243fc055d2230625021e0378087077e02ca043c06f01560efc006860d161e28040434111801a04445738adf155601bc59c8ae482230444557800d02ad04461df811100de02ce055860d01650446006806f0156044458a8bf107c2070c5464111801a01bc3068b0f140202ac043c08715e6115c00c4087a9ba18342e38657023a0ef4043827f126a2da42ed849d11c224a44bf933c8157003455b91df156901be006806f15562b9c56f8ec3228e27a4088803315d24bcc47e8a75263630d455e8443132e3664148406f877e0034658806f28d202ac910800d14022b64742828d29ba38248018f61053222243668953118d02ce8a380b300e204c2059c889016502ae0068081156e277455c8aa90cd633242518d47289201ac3e087bf1136221c44585cb0b922e9c2f18fed030233b447e802d1562265c54891d518962a9a037c3bf001a01bc5738adf155627a4088803315d2451c9798ec311fa29d498d8c35157a110c08a8a69132e310c570406f801a02ac0378157a9962bf2037c60d001a02ac0378af30066171c01d952901ef22341a18be680df02ac0379221001a28045898b0518564c6c07b406f815601bc59b899300d501be00680ab09da2804037815704e2284c1ec8a8c80df264c03740b3910e1b3c366805b0165055e0068be9154651dca6e8e3106d62d2c6b99417285603943668f6114ba2cb416788c682a301ac664406f801a222c444807102a201bc58540ab801a020455b89dd155e2ae4664866b0c1a512403587c111363fb42118ced01550546a6e888d228e109c21841498066323209dc1691d9e08f2098d4dd228e109c8bb94591065049e6308898822b208c3728f3309b62fb2088c00d15ce107c58f408b8bf615144e8406f811601ba082c699102622da067c6ab07a651a2064c5c71976198c32f83c9221a0b4c66340c18aea1e8c690820b108a1b2c1a18fa31ee2173c0a481108163186c7d18de91ee2173c52089c911fe259c0a885b7094d028e24f85e280e701cc55e409f862e4a3c6fb408da1b222da041c6550c9901f62a285ba80af17a4025cc550c9a05bc00940418eba438a01ac54511c6123a012c75d0dca23da011cae50c222b5a00dcac7156a357c58140179a82596c3488b22801b006c1178025001a1824011801b15e6005c01a87d50dbe0104355946907fa048c30284d90b4613748bd81f703de3fec83385670a8d00d600d8025001a182400b86ab27d2048c3068ae10f8a523c0644025801a008c00d80170d5651a401280350faa1b7c41e89bf0c9d00d60fc94690d5618243068ae10f8a523c039872b0ec601442658c0f0a45009600680170d5623b4011400f91fa240c199899712660e7c11f8216801b015c007801b01020efc0118af3013e00942e386570bb61244025800d0faa1b7c833871904060dac20c835708a20a1c6c98db4801b006c0078081077e2bcc01285c70cae176c08e80dd13c60a3404f8be9006a008c3789561126a0034007801b01020efc57980250cae00d404f85c72ac224d408e80dd051a2fa45808fa3111a1b6447089c917160452025c00f003602041df8af3004a171c32b85db0922047406e89e3051a027c5f4803500461bc4459804b0ee2419c101836b083601f449a800d0105021614987988107195c49a85c70bb6047406e8fbb1586041404290c311f901f600d800f0102027c1df802315e600942e386570bb61244378803517d2012c833820306d6106c20c87d50dbe1dc408e80dd13c60a344598ac716063ff441e807d1cf22eac2bd85a90026231c051847306bd01f60bb808d0d7e1af42c182f28097171c32b85db023a03744f1828d009624d403e800d801a223203ecb0101062b0a025cac701062c22012c035004a012c6bf80228097005c57087c5291e1cb411c801b0e4a008a012c035002e2b94570800f003602041df809f17d2008c3788af3157a3ff40588ae30faa1b7c025836d06d63ddc101901100fa078c83386d3004a2a0441e8abd15e60f144df843b119e1fe494b851302422b3428385190c0901f6011801700362bcc00780810de200d41df809f17d22af45708ffd01622b8c025836b0406404436f87d515ca22444ab807d06be1fe4595407d8e5a144ca9e87631599012e011801700362bcc00780810de200d41df809f17d22b847fe80b115c62b9420c841d083641cc32a8935055a1a4434b8a1100fa258c36288f303aa119c22f8a810ab6217c50d839f0c9e157c025872909f62b32058cae515c21dc45dd8fa30ff6522c2e780c1225239e432c889c813f) (ReplayFast.packedGroup 6 0x28456483431f462234520863d083a413447f84a115b1000e2e9800d161e00cc58587af0f5a09c45008af311661c8c0508ac906863e8c446863d083a23ac47f88fd123225ac520820b0022000c37f81d70c36129c142803d066501660068025161e00cc040947700b20284564841d13fd01660068081161e00cca94947715461bfc585868b0f5e1eb45008af300de174c47588ff123225ac0508ac906862fec7d1888d1386129c520823b1c3d00960348b4f00d2012c03780d5004a056402c91f71d86476c03f8ad10b6e293c0a58b3682b30034426949f16722be47f48d1917ea2b420a5c7a10f76052a03fc07f06be3c444c788bb2b6a10ec0b884110832226c44c866f0f42052eb0f819d02290166025806916720096006806f01aa01a4025872314022bf409891db00b209c40128ad928a24c6c0448907127a361c5648f510686474453388b910a24f0202cc00d00d22bf48ed80d502621b944268a0100de012c551947702962b643b793e70c2e418c0ab862119be132c80d84ff065a1e2498d82f308e2107402c4157801a2b6455180a51db62cea0a5c06901aa04c4037807f0c3e3b02098c00d15fa213458594531d92596c6a08ef105fa161c75881af20ed0356034804b01aa05148fb8e67015e27c447e865b0d2a384472f8c1d109e34e206ac00d00d221340378a0115fa38449bb86950ff254644058b0b01aa010409840d5801a1b9434a8a012b6a0354098c51515b103564ba8bc9032607041758c88815f1eec9784069801a012c0348b13162202bc56d8ec301aa011446140d5801a2c4c57f9147140a2a9410891ff13b623fc13a841f06d502be0348b11015e01bc2768103001a01a45028aff16222c4c025806f0ba62a9410891471d8647fc47f896b0296395a034c00d015e01bc0348afd15f652ac44c87a1026201aa034c00d015e012c03480d4822b20dc5e64069801a01a4057804b00de1d6c08a88d3020604ac3728823024a3b3c33e89c100ad0496092887a825701ac59b4115801a01a43ad80af009601bc469810315b204546258b35138a2b2208ac00d26362c2c422812b1ab60452095c00d140209c43d087ad02562b247a88c810796038a095c75b04ba04ac4178b6510fa0cd4009412b86ae05bc09586a7089e06cc0e24069801a012c0348afd15f62cdc0068afd0297234c0594069801a02bc025806901ab2c3c20f8b3711361e8403586550177027402b4069801a012c4698069166e02ce3d0806b0dca208c19c4069801a02bc037804b154651dc034868b1f8e2224a94849106de03540984069801a51dc5518a0100de012c3d080b301762b644ed813116161eb40348ac91ea22fec1e58397139e23d4524406986ae01a2098c6e51046027464380df8cfa015a034c00d15b2185c98d94771546280406f904700d102ee00683d3017501a64c788b726360414501806906f1037e0068ad928ee2a8c50083f9151a02945e380df0472288453b4115801a54a458586fd0df62114082820b092e12844cb894112fa0aa429741038eb620b44ba84e117921c6c5c485e881773c4c05d40d9801a2bf444c8425112e19c433789f1020a53943e982952c3d03560698ecf0cfa17d205dc00d0eb2187c47b897517924fcc06c829c815f003402580bb001a02bc06a8b1316220114035800d1cbe2c4a06ac00d01aa02bc025806f022a1d6c4698e5f00761e84372882310f6040c092cfb70f2d04568a3814513fa107c59b8a61263252bc3d087bf0876110c983809d11fa265c12e83570af658541e0411194ea2aea081c993105a187c5e48c8d27e6036632a85f081ab02bc0068b0f001a1d6c7158bf71c222b2421d87f906ae09749898cb912ed02be02580af001a02eea038afc815f012c057800d280e2c4a057c0af1cbe02ea043d319010d02ee00680af009601bc5008b0f154651dc3458703110e2224a9486cb0d9e1b3471891510832060405d821b12a62b24419835713920354546814b11f613a4769868881770034250899315b102be0259407001a012c5008b0f28ee4c6405d80b3015e074c03486950d821afc4c7861725b102ce0068d1d01663d4205dc0630abe15842aa86ff257a221c36786cd202618fc49480b511c102ce0068aa30f420b0c3d78d1d04ee08dc585843b04722424372882313ae4aec96240af801a4c645008b311066021e52c9025185101a60c1818506e5012e0068ab713ba2abc55c80b3154e036413880af109a36c432a8087088232040fa88b90d221b943fc85fb0c9a012c29e854502d205c443a806900f5021e6d887b51132061477093770cca040c6d886651dc21ed416982cf25c21bf442c888711121b34900808712c625f450e893b0a6240841cf83a3116a02ea057c0d904e202cc55c80af1ca6003455a8aa7155e277455b92f713ce320445c8c130d221fe40888897278619543268169022a416c43086fc81b300340598aa715722abc55b8a9101b21ed46d88cc10d66320206cc00d155e2a440598aa71572277455b8ab5015e394c4f38c8126ae22e460992f70d221fe408888970caa19340b4811520b623f44e780d905e2015a08ac6c7024a3b3c43a41118ff201bc39187a100d61eac3df86e5106626cc40d82f1190e19f402540af955e2ae439180ae8167003455c8aaf156e02cc3da8db10caa22640c28111002e))))) (q (q (q (ReplayFast.packedGroup 6 0x7946788259028a1f3409241c7813609c41c9835718ee051436880c08253000c095825b0ba61bc44268129038e2c1c5028adb15960d0c20f89ff1d6e32d444c82d50cde23f41988e7301320cca0e3c003025604a40e3822984b612fc25b80f504ba049612d84bf096e03d43b08ee7066e01ec4f6825681eb0d7c3b086df0f9a049430e8ba31052059407a8f6a838f1d8484c94f50d221a540e387ef02d219f432641c797462e84390835f040608a40e3412980061d841ab8cb5166e195432d87a118f62e8c5d085e9025211349fa425d8f421fbc72f825684b71d8425e861f21520aec3f7934d208601ec829828f2925096684c8bb90289095e0b4867d050509463b087ef0c3a2e8c56741c782e2071c123c67d0cf201ea0e3c5f518f6034c2f481c706e5029e31080a71c0a583a0cfce1b168a3c549c3819e848b264c11fc8230dca02743cb81251f6e09b211ecebb0fa622dc45c8699088d00360068556814b0034052423b801a18a211bc00d0ca108d6006831e8467003478940a1801a0282117c00d2a5d00be006802e844f0034242421b801a266a109c00d1fad084600690bc841b0034764420b801a5462104c00d1f5107f60068fae83f7003478741f5801a4b420f8c00d1bf907be00692b683db003460841eb801a0cf20f4c00d1bb507960068f5083b3003443941d7801a3d3a0e9c00d1d09073e0069260838b003479741c3801a4a7a0e0c00d264506ce0069528836300341ba41a7801a39320d0c00d18f1067e00688d8833700347794195801a51820c9c00d0e21062e0069536820300340804187801a35b20c1c00d28cd05fe0068e8282fb0034a60417b801a53520bcc00d28a505de006949e82eb0034a404173801a55fa0b0c00d291905660068ef4829300345004145801a2c2a095c00d11a5046e0068ac881d3003455b40d9801a235a06ac00d151902fe0068ae681570034587409b801a2c12037c00d1625018e0068ad880c30034347405d801a2bf2008c00d1545001e3e093fa800700340038afd0022000c579865b2435000e0038aaf00062bdc0088afb15fe513c0068be115fa22dc0d791f713e236647618fcf2c3e23fc87f8301177a02aa008c00d000e2abc57e8011006604aa00dc8b72602225a008c00d000e2bf45579407001a001c57e94ab00062abc0068afd15fe226c008865507ae03545604011801a2bf457f933b15f201ac45b869b01b1001e0068003000e2bcc0088b050cb636c40a48b0280230034003808115e6000c03785d30022318c00d8b0f2866017446b819515b2187c3fa9387168901760068b0f0d92527c7d7945316161bf468c8c0c8037000c0088c63000e2bcc01d877101022bcc0a286c91a86196c9798e67113623fc4818419128a017400d8ac71116290410582491cf20e7c0f68305055501761ab94bb0ff215c494b4011801a001c019884d0d920204579800318c600ec585807f108a222c008841d03a6062c1b584710422082c02e832e8023003457986c9006601fc4458b0b108a21340508ac908721eb447f8a410416092473c877703d9001e0068003000e00647d68011160a2c0c97991471d861ed46d88e6723b6226432a8419002e2c0402b809b05e20af4531811b2a422b0a008c00d0006001c6318fad003201bc364922526664c6c483896312760044a2a8b0f116e3f4445c872d05161a447a88441039e10747d3824d1f0a4b42008d1471d8633b2003c003000e2ac4583800d160a107c4fa92f3113605ec33883d7186a2a745619147263610ec221825106ae4cd4531944d150d001e006800300de174c631800716262ae476192f3196a230c32a865b027600c4326854506be17a40068b13083e35a415e8acb082e10ec2ac4007801a1b240038ab71a864c6ca6993e4800f21340ac800726661b24912931b120e25244cb898d12c60184031841d03a633341088d9720960dac3e3827508ea43e2003d3330d92489498d8997122a174c003841b04264d1c5039151068e43249934007a6661b24912931b132e24542e988fd20b6468405f800701d2004205fc00d151a4ccc3649225132e24544b185d302c2222c4e18e3102e6110445c80bf16c505ce0068ac9211a3d1a0b0c00d11fa22341a1834704ea2b2451f887111f61554265848082b33b0c3648d4326364f920abc6790fa2094a0a5c5e901ef150c2dd40d580ae04ec6b440c1801a2c149128963127624444c08b0b298202c673b86b68037340400d408fa66647f43648d43011e496c22292f703620be2047c6c9244a4ccc9f280890846253c0bf889a80e34d2c93c883280bb29044a640259066267c49f8dd880070034001802515e62bf432d8ed08007009457980031cce00340018071109a0094040806f0ba6017405888d7011d02c6006884d15e6527ca948b0b28a61bf403f88450416222c0588a8d1426070c56c8ac90c2e030202ec00d00062134012808100de2a8ca3b910716161b9441a80d50d163f1c44484911c62034c7758ac900ba1dbc8c0815680bb2f2402e830e81ab00340408aa3220e2c2c41a86e5109a1e843cc8eeb25421d2c187876e80ff003407b4069801a27cc11c825d005e0e5456440038006009402cc081007b501c5794003801a0094040806f161e00cca948059001a000c1388b0f00662c2c4158a0115e61bec37e88450416) (ReplayFast.packedGroup 6 0x444046869b0b6e293c0cb415380aa2ac4729914a811b01549838a60803f007c1df80550032023435589d502a607cc07481e90156082405f931b28a2456c6a4828d264e28420f9c27100aa1aac1ab89d51d6607cc55a8aab205a0e946cc8f9f13b22f820f9c3f9077e27541228b3723ee200c5f08d770f7610ec1dc82390e5a1ccc4448eb728a228c20a9c6ab077e01544ea801902a603a404d81e90156082405f80d5263651446cc81ed2c0a0a34483826311de2d4c027415380aa27547598153156a40d45558a7b20463f3ca288a5e82a727541228be11aee06bc109408d87260efc00180550032023404d80ab04122f847088445088608a46bf827102a60302046c055003207cc1df8003011a22dc34a822883e70efc001805501f607cc5548ab1156a38b46bf8ab283e701541df801f000603ec00c808d117222dc0d789d503e6084ea28819683e73c241df805513aa2c0c3168c2b25ea0ea2046c3bf000601546bf83fa803f085c09783bf00aa006400f808d029203a404d80ab041202fc0088be1116e18341318443088a1a644cb8907051a48a40f9408d824601540468213156a40d4525421386ae0914109860f117222dc21d8691078231f4303408d80aa08f481a808c847b0234109c0550479007e00180551f4e1a4400f8249041222da00fcfa711f6167c31081230a1e5104627801f0425092600180552152195445b889b083e40d2122c05524422b9210bc0550032085c1ab9335087622e41049035047b488482742179f4e23ec2cf83570c4d084e02a876d1f1d081634880cc83e72cb419488fc8373402c5ad40a38ce6028a0cbd1f71d86060e8ed899721da23f20aed377015e3b5a0a0c21717f504a622c80cc81f7187c65b40f1849239e41d1810b0e8d02c66bf80a08153026c053cbe1015501561df805480b33844406827280ab000c05880550ea620ac2554055816202040198af30006029c02c8149028a07a404d823301aa1b4403f888b0b8e173c2e680bf01420fd408d945701f60154031809901e2195432c865d015204a4008824310de387a094c7612b3502a61018129015103c6078871d0e821cc2094c4b70e1e38ca07dc16d01ea034c86e40f58ebe187c0b684bd2152065c29285bf0475029e058808100662bcc09480a700b2046c0a2809b00220d0c368824300fe171c05f80f52a45029e058808100662bcc0018059028a026c36880a7017e171c03f40a780661d842a88621014e12fc25b825100ea03ec7b690af06be06340a0405980b202c20accfdf19690506a2b930c82531634058410f809204a207ac3a30996041c5f740e5905e4e6206ec44f2325033e36884590035033644b877d0caa2c8a058c0b10006213406780f502ba1a5406680e9017e183408e86572892039406e91171fda056c49389ac819b1a5432d80cd196a2ca44ee8e07155503d606780f500de501c55c40f5800602c401c8a53019e04ac3a986dd0d2a03d471588b702361fe462f8f4b1ef2050207ac003016200e452980cf02561d4c36e8c930b8203d472f87a11782221207ac12b00721d4c52986dd192603d42a590711909033e00180b1021e05640ae80b1025605640c180e9019e4c6c05f80030ea61b746498a47002617a40b7818f0c9a079408d8655182622e41a18b69080e28220c1c0030ea61b740678c93148e17a4009818f033a05bc089864d0caa225c44d8fed0f420b5c65a8aab19ce0914559415982b202c20b1cf6925e220ca0acc00314a61d4c36e861d0cfa324c52385e902c6004a087c7530dba283464240cda8d223b435540b18162057442680030de202c408782050c1a06e40a4809b002236640f98c2b2636060c0ac814502fa1b445dc8def21aa10ec34880cc82b304ec0ac418383ca060a0accd69029605620dcc60d0425043e058810f02bb539c037410f909a000c05882710de206e410282130292026c6cc8c2b263605740a286d1021e03020aec84d03e604ac13880030276209c61581f301d205240ac81e5023622ec1a1839f02ba2d8a0acc3571ad2015c0098159089e1042109c0030de221343358cc9189a512444d8fed05ae488455892f91856339c4838e731226157c99285db0bc607548b24205955602fc4f48ae104262cdc7618d99083e12ec615931b0cde241c739891325ea0b540ea8d60837318341fe8aab017e049620f8abd07ae226a07ac7610f9a42645d084bf01e902c6001884d016204940378ab9083e226c338865b0cde01bc59b8b07154a107c44d8655140a1bc4854822915b62b2c1a183a71f823ddc1028e730132003a03ec12b00f904960588003025601f40dc8125013605146788e770452046a092c23d045253d4089825704b2049455842598a421b444068bb90e56394c6058ec31b8a0c0451842579566569c61a423d8d2a196c45b9539226e3ee43e993490c2e5122114c3571afa515c370840b107e1ab20dcc4bd0ebe187c0b693eb014e38146dd91150dc2180c41f838480fb06e43fc88b711721a4434a843b027601f454c41c78cfa01ea094c65b16ee397a092cec316022b0c6e28521047a20ca058c12b00061d840928ab901d22ac46cc8c2b26360224488893d130202c4553822919e2426455940b195623664138839306ae31dc55991370da202c2092c00302561d84094806f013630ac98d81c70236)) (q (ReplayFast.packedGroup 6 0x490417285611a3a19b44ad83d68313000c0a18175822e026a041c003001e01bc0978da1017e50d412881e50236320475d88b91826284c348836902fa0b9409d80828287000c1f8875b1df24eb426a83b2808b09c409781b502860734a348279162e2ba40ba923f008a108c0c4427984ce09b6007806b113232342118421290a3f7c0c383d108824f0c36592e120b62182133c1bf04a7000c09d8266837f000c09d835104a63f346d38c190876305422d88b90b7606fc3fc826c839b000c1f8835124f6106495381571f69050e00183f1039a09e40a18afe84f303dc001835104ef3234a42930f030d0956001821d04a903de09d8d6904a603da13ad46918c62b7c5668ea715c2279c979951b26364ccc676826f94d2392a0e6c00301fa440c89692a702ae19e42fa8283096605c20dac003109a04bc2768da1286a06d45028aff039e2b2c57494950706076497c916f113632343df800711fe106409d891f130a030c60c902f239610ec0e685cb2215098e001813b04ce000c09d835104c63f346d38c19182a116c2dd81bf0f2609b63ca85450f1a096464341b5a86a21341328151000604ec0da8267857e2dc437692a70fa2330a0dac00302763684a1a83f106a2094c6d38c19182a116c0da85bb037e151439c42658006368413889e915be2af41e8808f14262b82131c003254e16fc09d87d10a7a21ec73d85ba81ef000c09d8c190876113c45d80130d2203da129c00308324a9c44d89bb0fa2195412942619682000a12fcc590005097600190811131096e1f381f480ab015401e4127801e2c0c57b860b09461ed409341d783ae2b6a12cc7070005095e08d83d501a909461e8811a84930f9c543424587ca0042120c7970f320c2429e8543056650ba11ec65b1bcd087e18c80028313003c6318b0715fe073c5658b1715d21b246a192490bc645dc0c442178ebe39c2109c09f1bcd07ce27086a7285107762e3860d0d2a195c6d981dc83d7003c00187a10852099a0f1c12b194239a20cdc7bb0f622c220cbc0031fb641a40e385f482b3196c71a4153912e582456341418f6a05fa092c4e1200e3b7a089c003069e4f54448411180061b74aed410f99922a02011c0230211043600180fd0bed04264fe8e0715c903ee8d680be81772f5c21180ba81d350b400140db9a5a000a064ce07150102ee04c943b021d02e603584c681533a34001408180920f8a03fcae10c2a2a1a02cc0bf00de183402c4071800601ec03087871fb6193428385192a2901a6001835d1af9015600190a90aee0902025c003097a42a40b6803d1bba41a2023d33320c201c201ec679224d00e633c8c50803f000c04f939a801f0d84001c3bf0006015455a800f15220cb40408ab928a203a44ee801f1ca64bdc82f846f24b6060a00fc003001e2a4400f8d8700aa000c55a808101d2470c8198d48801f007c00180550102012c3ab8ab51572514407489dd001e394c45c92f720be1fe4b4486b119724ec40ce8182801f011c00f400380fe00e405f80a900de2bcc2e3803d02360d0c02a80ab02920efc00186f1111a3f8405c8063126e01a452b883301761b5c667884713922fec00787ff0b5a456a007c833001e043451e40bb829223f44da827100aa02ac00f872322ea46940c98cc10b062082034c07f015201bc5798039017e02e40318937077e00f408d83431fc2171c446814900061bc400880bb083623fc4988069028a333c423814080d3007c62b8055106a01a410f8b75276102ee1df807f015201bc5798039017e015405c8063126e184401e811b06863f842e3888d015605244ff86f50cae24d406d40b9877e01fc01c80bf007a046c1a18fe1015201bc57985c7111a007c0a480030dba1bc43aa84e111da2ea43a680d503d6051411c8cbb03c61b5c67a865f0192042443740a980fe00f408d84410686007c01c80bf00aa02ac0a483bf00061b747f08dcf2a4222e45ee87f9183a08e483a88fd0ea2018c24f85b30996184427c403980720efc001807f003e02a40378af301f63214a2b84e5096e41c478a854b033615a47cc831a8153007c03f803902360efc02a80ab000611045ee88b91de208e43fc81451062301a01cc3bf00fe000c00f803927d201ba01cc01f0072018c02a80ab116635fc02381450022082c914407f817202a400f807f007a107c1df800311362cdc9f787a101762bcc3308ae3106a027475a8b7516b102ee3d08655003e015457494cd0cc202ea05cc07f007a488409240a9848a01fe1df8003003e107cae4834106be226c1b684b70caa42da023cc5f164a391c206403d803e0efc5e78002803f007c01e8af3008e02fc2e380fb00fd011e02a803d0156007c023809b0152046c1a18af31b4a052405c841b083a03ec0fe814500fe39e42e7899f13922e2c0d840b981522c5401e811b0136007c023834300aa3ff40a4800306da3ddc069816d00c604440fe81c300fe39e405c8b2e822303ec00f403d803e00f402340fb80aa02c606c819e80ff026c00f804700aa07f40e181c10e4e01fa054c01f077e02c4001408d835e052403388fd146226c44cb8da90f9237d200fc0550032007c0a980a9011a05640898a74815301540f280a8811b023402a8019077e007c0a9836323ee2fcc9188ec30d3651440c1408d80aa00641df801f02a6000c07d81132462) (q (ReplayFast.packedGroup 6 0xa10dc00f12b5085e9538002842b32cc0014213a4f6000a100d2a90005078e8a4800283bb003c48241d99832000a07fc0ff000503f607e8002839b0e0400141bd801e08520d6c38f0005068e1c88002831f0e2c001418986a2000a073c00f01cd050e2168002827f08b40014119844a000a088c22b000503e610e8002813f0fac001409987da000a03ac3f100050196001800115e601641a882b90cb600cc0508135109a04bc44b889b0f42106416b8065061627a454b8abd291e2b8c211852111fa2b84a1d8d71101e133a032c00306a2016409a8001006602845c68af3057208dc93688a70c1251a43af83df044604fc7e48b9680b3000c02c8001006606cc050811b028a0174579835100ca026c1e9806319b6086a032c14929b201d405f85c70cae492430685db111a333c4f1849d01862734494806480eb000c07e90af230212442b989a7209501665b78000808b000c1a88e6308950006001809900de0d440008135109a01d434a805901361b743a98111008a078c3f08bd303ca22ea022c099000201d403780451c56046a02cc003001a016203ac00306a2000409a807501f2027c36e87530222078a04fc00306a2000409a809901f201a4095806f03ca05ec45c86df0ff2090204cc00306a2000409a811901321b743a9811103c61e8472f80f88133000c08c809f15b6185c0008a05109a04bc04c8e07001a2ba204cc003013e2814583811915b60d4400081351a0a2a940c48acb0486185c09580f902862ba40e792f9112e226c20c82d7031a2c34290943b01321e44a9188fd06f2265c2668a0b035a00dc1ce418d800604ac1a886df0276439412089550bd21e4c2dd41898006027c1a88001026a302400183ed06a2073c109409f8002027c054d4c50005028e0548896813f000c05181190002213404f800d02eb04bca34865b0616031204fc00306a204d400183ed06a2027c11e40a3800604641a88001026a028c36e87532bb6078c07cc0030f9a1fbc216816901f23f248af40a38006003c1a88001026a01a443381190de22134097812b028651a40ba8c1311721fe40c4931f2b623ee49a492f919924c6c70c8ce71ce62b141b480a283131f3436f824082eb4b94221844508824be44f081c519923fb444d890705ae117c1d288328287000c1a8813501fa5044a1285090cfa1fba09ac00307e208ac2be80e8816b003c33085c7267e4b7c91792f926320b5c6098ce71ce64dfc2af85550bc2404c05a82a282330004086884d025e01d40c48001021a01d432d8045109a077203ac0030256010c1a880750f9a1b7c129813b042e09040778119105101d6001835100ea1b843718ff102e2068a03ac0030ebe4784aed92a700f605a407c8fc929910116001835d23c22f4a000c04500020174122813500ea045e00780bf00c61844037812f04364c6c08b81e50236304c45c83690402400a08bc11700060c5c2f4818e822f05d40014075801e000409a80bf00ba0114122806f029204bc98d807503ca046c60988b906d20b941e9866d07ae19a40b9935d12b501d60018001026a017442680750136016408b4135800600040a180fd008a01bc0c681e517ee22e445d87f90d225044a128621037a434433e867902f62e6c64792a70269063600180fd06a20fb49cd8db91465050e00180830002050c03740e595c24c640c640478cc219944f48a9715be011c57040b3a44a1f9a03ac0e500050006426812f025601d400080b30cb651a472f830b0f4201ac0e68ae8816701d409580b30152225c64687a1047d02ce001804500ea1dac059812b06a202a444d84190e7e0c8c2078f431e1a1a9418640b3800603f41a883ed2736440c51983230832226c44c86550f4201ac2fa90d11ff50006022812b109a08c40ec822102a2219c13380b3000209bc4dd422180062134022823103b20d441f6822083b304bc57f8aa51a0a0762118c00301fa509400186550cfa19e4646807b0276212a03ac045109a04bc1188aff154a34140ec8075010507669798a05039e2ba4a4a81d922de226c97c8007106623c44c283530df2081c51485da84630114426826304ca01d432d81dd912e0774062418d88464f9203ac00301fa42bca08865509723234953823b13f601d40c68b7104610996001826501cb1d6426a80e484cb196c00183ed1d0e3232131c12b008a020c132886702a202cc3ac889904c6225c137d4851fbe5294136c6cb112e061493a8f1b20b6350c0338903130225142208c8119223ac49e188151bb1054613681b504ce0542136c1f9190218346318a9715be2b8483092f3297e29a2072c0e5089e047a132c00307da020c1a8822181ee09da0dacc63152e2b7c570931b297e4184979826f27c9020e00180fd0c4a41fc2f9867d0cf212bc03d89fb044205c442540458006020c037804502872fdc21d89d303c9020e001804507e2213409783510106050c56d865b0c2e226c185841924f62ba20a1c083008a050c0da94690cb604ac138884d025e397c136830b0f42073611f82748287020c022884d025e050c0da865b28d20c2c13a8ae8836b000c1a8821e8107000c022884d025e3684a1a80830313281457494951c0d020e426865b025e0994306830a808b011402e8003001e01bc0a4812f06a2020c031931b031209440f2811b1172304c1b4821f017e) (ReplayFast.packedGroup 6 0xeec14883fe801b01ac138800100062c0c57d962104b627f40474003831208dc0ab813b042e01ec6d380de8003007c0c495c9003e010400680270006000404d80510002000c02080bf0b8e019400f80ab031201d40888043005e08c403181e301a618440a281c309de177a032c0030f4200bc000801f004e0624ae48051831231dc0b040418006007c013818915e604cc00181e500de0004053402f803e000c0c480750222010c1438279052a1c7c1188063017e1244a6884b50ae6034c07786110bbe20942e38c2e803f000c01380010156007c008802f032633043fc8003000202ac19682510082014406c8b448083046c579806f03ca543c640402f8006007c0088001004e094402e811b015605dc3db87b9008210ec0f2802f01361b240f88d708083000c00080ab065a0524a0986db0435007e00f804104e20004001802704a2017408d80ab0292062410f80bf0b8e0194042809b0047036401140858d9241245d2932d111a492424e834911ce27344998333148606f2032c0410006009c028401f804e0004001804100ca05dc3d0805d003e1b1c364809b106a02141ad401f8f4200040bb80270006010403280990312087c05f85c7015601743dc87b7023605240979249111a0d2414c86632a9e17740e98b490c461a4400f40998006062410f860d017d01960018051823638ac03740418002000c013825101562bcc037813103ca2f8404d88b90ff201740c48041043e045a013c003000201440378099015606247c4843b17c2009c04d405995c22ba40028ae280a30284228811f252e08ba01ac1e104c900c657d8b030f8233b200fc07500a22e5475a883b252e3c540aa8a2a800700d472f800101b2000c011801f0031008e6188b451e2a21044df88ca803f01940018023006200d432d889b05ae23b4062817528d2171c5da860b0f4a007a011c0351cbe00d40328003000203643d08177033e1b9400c8023142638443fc879925420c3a011c0350d2a00c432d8065000204bc0118db110f100d600181892b9200d444b8031290a00040bf865515e600640018017051e529201ac00115e600c400181890f4205dc02c86e5013a05bc02b86a702422ff426485bb006a14f410b806116e203b2022c141290900c6022800d0061011600180fd215e0a3c884403181fa000c01886dd010617d402284bf0e2e08b2041c6790cfa08b409f807a808b03f40c485f10bea0a4c25b821304fa051c356403180020194018808300061dbc02240698482091c107404581fa42bc8c08b5f0cf2130a018c0030002062403a8095052e106410b8045113605dc32a865b00b214f40b7803080cb009c00140598f4204540bb4027813200040c4821d1f12048c06e9005087611443038c1b0031007e09785dd0302019c47f8981122e27ac073400380020364097801f00ca016432d800310ce01a400c819f168a01cc3fc860d023a397c013819b29fe381c3d2893521d2069c97c89e3153e53bc21e8a3480d3000c00f8059014638ac084400380ca000c00081890132036c7c482ad003210ec3b68e87213d016600f800300022bcc00c806900b20fec05188b90882042202cc00300ca01a4135823d00022bcc00c801f25ba1a440518109011619540938ebb0d320162093c001021b2b9457092e517c1042600089e1158e2af40e2944921d2514497c8182814700040fc8441117218348274065803e000c000818900ea0a6c088804304f2106414a82311132226c3d0817f0e3e1e94a6884b5294a2644077401f8006000414380fd021a003485791810eda19f432a829d112e1e8413740038002036400f800300ca067c01d40658cb60004097801902021a54306811d1176392c08494491cbe009c22187bd02b9000e00f800103122bcc00c81010cd618342e1889b2892106444b8fed0f4201640c58099043a048c151800304d207dc9e5895480b304bc1e8844111720a7c172400380ea09c40008af3003e040400c866b1136108c0c494351f120a8c0eb843b0bd2049c45c8003289d007e00080d9031203f410f801f215e460405186550ae61e840bb8153042e08b40cf83230032255471586ed19550006032818900b204d400880010066028408d814515e60acc05f85c70cae183466790bf13c6024c099d5c90135024e0a480fb0da253641218d7106961cc4407824e80cb000402c8af300ca07ac72f400f801e04ca001c0930005005600a800285870cec00142bf949a000a15dc74300050ae66748002856b0c7400142b38572000a157ccc500050ab62818002855752dc00142a78a2e000a152cdcd00050036006800285470c5c00141a98352000a150cc7100050a7e0078368853b1f0c001429ba2ce000a14cc00f0e910a5e2258002852b15f40014293a842000a021c04300050a4663f8002851f31a40014095812a000a146d26d00050a1e8378002850b40e40014281aa8e000a13ecfc90005086610c800284f741b40014279abb2000a13bcb87000509d61c6800281e703cc00140918122000a077c0ef000503ae00780ea84df362400142679f9a000a132c00f10c1098e9428002823f047c00142459b82000a120c84b000508feabe8002847b5774001423ba11e000a11bcf57000508c66518002845b27ec001422ba6b2000a112d38f0005088e9da8002844329ac001421d9bee)))) (q (q (ReplayFast.packedGroup 6 0x324445b9311266608449128bb9035e0662006c18916d6001c001803300de21342e9805d0002035404d86c907ce4ccc912934b1226260c006801101aa08cc0f4869503a2089c02480ea801b00cc003806f17ee007c0f24003800600a45794003804a000c0068c8d002e198401540178006003464680250caa00640c3817f002e5212015cadf1cce2b92001c029001a000c00dc001003656741228113179200f4373821700290096006806b004a22645bd8c8d030a00ac332866108422ba4571802f810e20ca015c001005e14e4006806b0006009444c8c8d030a2dec0c381cf290a00ac3658f1b021e09b403b905b11fa247c7ef849100021aac0188f2700924c6c1f140318eb207cc2708125105e1d3c18a85bd00d900be006806b004a22646468271005706140358b7b030e073ca4292e10d960b4c82d883304ca25ec00581df0a5d0096006806b112e196c006806b0002009444c8419112e1954001818900560fdc161818e805735f4ace82850dce05c40a64025804a00a6006803a804b000c00d81030005006e0c4824505865674373817100d100361478003801a2bcc001818900360094035946d014252bc44b84190cc201cc115820303210096010800c80372dbc0064013954a2c1c58894fb16190036006806b000600ac0098035112d004e015800d28da01ac00180010312174c00d889711321bf43328667083210841018029106623fc0d686fb12d6034c0098aa5160e2a3c58682072876290401294c7001202f409c84a68027004c0438b0080570034035802b00a2225ca36803120b6073c0018c6300d62264210889728da061c0da80b302e500ae006946d00d6000c015889718c600bc018d46d00d62bdc57f8af928f608146f7402f9132108400081850caa174c0c486fb0086097482d802f0922187c1fb88fd0bea0e4c48f80d300622a3c1f48ada8063000498d93e5150e0204569402b801a51b403586090002010c77d400d801a000c000853918c600ac00081f50032075498d92f5184606ec6159451160500ae000861b03e9003600687710006318c0188035112e226c16b804100562ba40728ade8083000c00080351136225c16b8c6308460104022801318062ba2022c00100fd01060008e0c806b011c64b403180060004631800d109a1aac0188ae9154a2bfc5838a8f039e45bc3648b2903aa468497c81370d8a351c2c0847e8063003400180f702a1004e98c93e4801b001c001800d0cb6000c00083f70312225c44d87a108320abc7ce8f43064608aa006c12b000e06248438a191e1620fc068816502d63b3c15a88290ed621ec28585950d11001e0c481570276085c6d3826700ae0adc0e34003800e02e4001800715e61dc4019800d0cc2004c015c5c70cc2226c2ed8423084200ac91588970abe019c47589811256404c23b81b8802700046b386151b622a12006c003000e00cc5798271000227a45408ae51e462b7c7538ae107ce02bc6d886fd0cce190c44c8d432092106441988fd04ca241c0f0819d01e24a5ca5d8abc800f000c138803100d651b4003884d00b2018ca5788970dfa108c210867304ca07848884007802600c4a36806b000609c40009385112e318c44c800700ea00340c293db00b6350c37e80351119004e018806b000609c40008189013e03747118013113210646318c8d001a195433085e90bf6193429f949902e203e40d1403180c201046318003020233240c5800103ea040430a962125ba110402292f90d361a6445c81d50062213c36240618002010463181f50006040430a8189013e037471180130af6018433085c7245e225c85f867505ae58842af9319106600c4a28890680c3027c711818901ba004c12a802700ae05a40b884e30ae60182020c771000609c4000884d008201949c28c63001a19842e3922f112e0b5c03a8e07245642fc97c80d70abe39cc22488ff1a8e472c379849d03ce2ef41a489a90e622b0a03ac00d000218545478a85011e2a1a006c001001a2a02032c041109a000c13880010312027c0288c6301920034915922f01a610640c7400d95d22b7c0068ae080a300043554041909a000c1388001031204ec12986ab18c6009c9c281bf15d22bfc5838a8f039e2b2c8b786c922ee4be444d81d511fe240c20c80c3129e10447fe843b05f1009e0c4809f01ba35a40a58012800f2bdc0208afe8007001c26380070006009ca36806300a2062cb13801880c72bec57b8aff000a2be2013c003003e062c0138afb15ee388457f4027800e007c44b8c630ba6196c44c84190caa09c40c48057005e369c15e86c71e1a1e7c0d486490115000e00380031cbe009a028c09f00a1006ea368aff15f251ec00d405183120972021c8970caa447a013d46d000e174c1388027112e318c0178af7236e01061708af8805f22640c286fd1a86416c13288eb0ba207844464027a8da001c0c4809f1c4617a412e91b715f251ec0664003800e397c0014007800e1ed457b884d00d6007c010818b1c425882003c06b000e008601980b0801b0f9c047400780d6001c000801f2709001e631806b001a007c0038ac31c562c1a003c06b003e174c1388001004e2bfc54787c10f7e1b2432d889b0846001c47f8917130a186c0ea8b2901d640bc36281670041009e0478e2b1581007e0c4809f04aa35f450c86eb055e) (ReplayFast.packedGroup 6 0x43400186df0002062400982bd002a085c1528f9d01fe455200ac6df0fae330a009c0570caa225c3d080030002012c01c8083255e065a007c2170312076420781692609003600580031afe005400694cd0026003c44c400d800635fc84f953107f6005c00f800513fa003200fc44325f2000c6bf8b0913f2182c8118a31121635f200ac00b0032002c0018d7f002a0164572401796022c0c757845d2751005600580031afe54c434880170452005432a825e801f1064155400d9ab64be43688bb9244a1114015400b801a174c0018001003e003c5028b07151e525458686d125f2002c56594d924920094015880f0e5639e42c284d123a61df2015c907132e3da444b88990ce602b2012c0010312072421f83cf005611aa005c00d0006007c0078001151e4be45868b070da2174ca4a8a050726008433085c72456225c11f8bbb01ae3da43c8809f03ba25c4552800b03c246640f38e1f1351003e2e9884d00060004007802129ea1a4497c80250c2a27540178d5b006251fc6098d5b0c2a332498d81d50f6606ea018c6d1101a04a2017c00113aa00940138b0080571064014c0d3054900960008a87151233c453e400f80061bc433085c7245e4b7c99f82d725f2003c30a90bf0abe00bc739400f80022a1c0078a88804306246be94570dc2102c0b880d101e61fbc01082a7039a0df2010c2190572322c141401f8ba621343788001031235fc00f922f08320a9406994992456104430a843b016a525200fc7cd0dbe4394150813b031a015c2f485bb0ad2085a00ac24528ae1b844e8400f901a007a006c00d0006000400a802b004600a402980f5001e00944ea8020805b01e409f8200804b0004001802300a603d4012402b816e2ba2014c0030002012c784802307ee00945478aa515b648ec0ea8049040604f40698274804b000478489d529ea4c6c34c8025150e51fc54e8b0103aa38646ad81ba804b00044ea8025004f30ac6cc81d526360b22012ca8914f20ed453e402382221d8415d8fe50fde03fc1164015801a000c00a8ae115d24c7ca4788b70e561a440e54015800609ec114801500022754029800301ea005c010cb07151e2a9458680bb15b5005e0008159002d007e61580ce802f2a1c73b8a88802b000413d80530452003e00080f51e11003600186df0f9a0a84000818913aa00345708ae915022a5c6158d7f07ee2af4a9e92e504424d5c64091d1034a22e497b8e190bde1a4401f888906961fe4083810b137221d44808963132e2cbc495803711fa2b340ad84730a9e4dfc12c8070801b000c36f87cd0542000470a80071afe09ac11e807d276e48ec10188f904c20892001c001000603541f3800f15e6000c02e800d017e000406a861504fe005405585c70292006c00b8145014205dc0ca81791a9e3dc408d81e1093a4d841a58a5b139200b416688ef009e21643ff880112c6195ca1e401b8b8e18540ff40178042003a00ac0010006035400680bf0c2a003c01980a104ae2bcc2e3811b028a333c0d9805d03d2047432b80e1009a42fa007c00300ba01bc00a81451ab6005c0558195041605e4106965b1a8244a40074017909a000c037800d017e000406a8015028a356c02e8d0303660f9c30a814903d2005c98d810501c2006c0088907132e260c4198a25173e40c200dc00101aa0f9c037814904e2007c45c88bb102a038a00bc00300ba00540a281b3000203541f3800d017e07a4070806f020a4c6c71b809b02fa4ccc67880891222030439b894512f2032c1544015800601bc00680bf0002035400a80ab28a20f9c30a805d029207a498d91db120e24444bc80170036361c0f2401ba8a2476c98d8997117211bc1958853029d005e055806f0292026c11a820918763f44145866d0af2396c92f4015909a1dc4001800d017e000406a83e700de18540f48273263604ec00a809b002e10ec0ec8217028614f44f74017917232745324015800601bc00680bf0002035430a81e918464c6c3b8827307ce01740a486c92666241c4888997129225e400a8011019628b42bc8f6110664c9c50b401584e2009c0f282f8801f077c4a3400d801a003c011800f00060034055806f002a05140bb820b1de2007c0c94015851e003e001805d001a003c010800300ba003404d80ab0ba605140bb81fd02f22d5498581da801f026c055806f041251445f08c3b1caa22dc21d81e5141608e402f894105f608340c48a1907810036001805d000203540c4884d001a05140d9801700360f9c012882b014208cc0f48891193e0b0cace86e7050209c4070800f0d2259e446793b10876181c23584190029003e0a481d120fa003a012c003001a051400d806f00ba005c012801100ee000c00080d52632052411981e91c221a5483e8a59056100960378bf7003f10ec11181e48037005c006801a802f000c00681b3028a017400080d50136005c1f3801f0142046c11981e9004a057c00883f7048635c461b87f9101e132c5ba80290d22181c0969351047500a6000800301aa0174144814903a223f410d83331dd10096001800d002e007c050811b0136051400080d507ce5364138884d00ba052411981e90512057c007865d03a21a4434b8693120e25244c182f9205e10ec38e88cf0ff2068200fc00300de05f470840178006026c00681b3028a0174579806f02fa)) (q (ReplayFast.packedGroup 5 0x1fbc08e814300510036000800901aa002c05f8615000a00cc05082570236051404d8af301f60d2400180250cae42fc248809305720042005c009000a000c0008189000e02840058891001a09dc152400d8006085c25f80010312224413b816d0bea19540f7400b8012001400380a10236026c00180010046004400583f70486085c25f87e11bda000406a8003051a015404881fb040609d2004c001000a001c050938500122bcc00181890d56275400782a501a6526491581d915c22a0455e8ae31e2a536493c80250af6241c006400f801210645c180048013001400380a10011002e0018005014200041fb802d15e60624152822b01fe046400582bf08aa031a005caf30312103c20882c1018e025c00e40098002000c0c48891053a09dc2fa8dc90549001e0c48c770005001600280a900050016002809b0012001c0f281ec800f000400280d5000e02fc30a800904ae046c04d806f0292000c0c481e5185633c464080251172304c4b18997028a1fe436f8a2f054221d475a801126ae286c2f7803f11120d2c01b8107137206dc23994828013001404d800101aa001c05f806f00061bc461580090156082411a81ed1afe05140e181c10da244a42c58a0b128225f417d8fdd0f0a023423e801b19f10026002809b00de000c00380bf0002035461583931afe05143688d0721f22ee49128445011224444b1893d12f2002c2e38bbb03ce0774126800901ae02f409c84d28017000c0038d7f0041001e00180a9000a01bc04d80070156002c0f28be08017001404d8015028a002c002809b002a05143688393000e02ac037800317c2111422180c104e208a2003c00500de000c0008023000e0fdc0bd809b0046004408d824300021b7c517826b1c2a08f4052820304c209d2003c007000a026c00a81450017001473b806e800f000c011800500de002c003817a8017000c0118228800b000c000818900160f0c00280950a710016007800b0002252c12493850026001400acd7f0005004e00183c30312000429c8111042a4e1407482a11ee6580c9c14005a70600141f38a8a801f002c1e18003000214e49c2811104c60aac1008277083212fc61f400d82c63da41c3400b800602a4006800f0016281458394cd161a2c445f1889711322d54b218b4d2046061417d855303550036005800d001e427ca3f95a7000a4c1a007c00b0032003c005800d0d2a4b72007c00d0016000c00080130ba64b743488015002e275400f800f08762f841bd8c1328a22a1c5618025132d007e36f853d0fae32b44c885bb0a6605c200bc5d3000218540228e2114f900560008b03151627f46b380268027) (q (ReplayFast.packedGroup 1 0x185400680ab07ce006c0038145014207f43688b5502360094894824b1b5a06c43c282cb17150036004800b017e001457980030002062401980a1001a) (ReplayFast.packedGroup 0 0x60624ae4800515e6000c00080090292035404d800b017e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2432391 : (runProg 6 (evenMask 217) (s2432391,get4 s2432391 0) p2432391).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h48 h52 h58 h59 h60 h61 h64 h93 h96 h105 h107 h122 h123 h125 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u29 := (R u93 Z1428 93)
  have u43 := (R u107 Z2170 107)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2432391 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2810,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z840,Z3935,Z840,Z840⟩,(R u93 Z1459 93),(R u107 (R Z2218 u105 105) 107)⟩,⟨⟨(R u7 Z287 7),Z2909,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R (R Z977 u52 52) u148 148),Z4021,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,(R Z1661 u161 161),Z2365⟩,⟨⟨Z468,Z3376,Z468,Z468⟩,⟨(R u7 Z1127 7),Z4153,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R Z1825 u52 52) u164 164),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u6 Z650 6),Z3670,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1307,(R u7 Z1967 7),(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2832,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z876,Z3955,Z876,Z876⟩,(R u32 Z1496 32),(R u107 Z2253 107)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3198,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1001,Z4044,Z1001,Z1001⟩,Z1705,(R Z2408 u43 43)⟩,⟨⟨(R u107 Z507 107),Z3425,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u32 Z1168 32),Z1849,(R Z2593 u122 122)⟩,⟨⟨(R u7 Z694 7),Z3754,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1345 u59 59) u155 155),(R u71 Z2003 71),Z2753⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2850,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z905,Z3977,Z905,Z905⟩,(R u32 Z1541 32),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u1 Z385 1),Z3246,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1053 u69 69),Z4070,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1741,(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨Z557,Z3519,Z557,Z557⟩,Z1216,Z1890,Z2632⟩,⟨⟨(R u71 Z730 71),Z3866,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1374 u123 123),(R Z2059 u112 112),Z2771⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2886,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z937,Z4001,Z937,Z937⟩,(R u32 Z1595 32),Z2335⟩,⟨⟨Z434,Z3321,Z434,Z434⟩,⟨(R u70 Z1093 70),Z4117,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u107 Z1780 107),(R u121 Z2522 121)⟩,⟨⟨(R u93 Z609 93),Z3611,(R u93 Z609 93),(R u93 Z609 93)⟩,Z1269,(R u6 Z1925 6),Z2686⟩,⟨⟨(R u1 Z800 1),Z3909,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u60 Z1391 60),(R (R Z2142 u58 58) u170 170),Z2791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2814,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z850,Z3939,Z850,Z850⟩,(R u93 Z1466 93),Z2223⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u57 Z2927 57),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z982,Z4027,Z982,Z982⟩,(R u65 Z1679 65),(R Z2377 u112 112)⟩,⟨⟨Z477,Z3384,Z477,Z477⟩,⟨(R u71 Z1139 71),Z4158,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1829,Z2571⟩,⟨⟨(R u70 Z664 70),Z3696,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1317 u122 122),(R u7 Z1974 7),Z2732⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2836,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z884,Z3961,Z884,Z884⟩,(R Z1506 u29 29),Z2276⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z3205 u122 122) u125 125),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R (R Z1025 u5 5) u29 29),Z4051,(R (R Z1025 u5 5) u29 29),(R (R Z1025 u5 5) u29 29)⟩,Z1716,Z2422⟩,⟨⟨(R u107 Z516 107),Z3445,(R u107 Z516 107),(R u107 Z516 107)⟩,Z1176,Z1860,Z2613⟩,⟨⟨(R u7 Z701 7),Z3810,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1350,(R u48 Z2013 48),Z2757⟩⟩,⟨⟨⟨Z161,Z2857,Z161,Z161⟩,⟨Z913,Z3981,Z913,Z913⟩,Z1553,Z2317⟩,⟨⟨(R u65 Z402 65),(R (R Z3259 u123 123) u125 125),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1065 6),Z4075,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1745,(R u57 Z2490 57)⟩,⟨⟨Z567,Z3545,Z567,Z567⟩,(R u57 Z1231 57),(R Z1901 u69 69),(R Z2641 u123 123)⟩,⟨⟨(R u32 Z745 32),Z3897,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1378,(R u57 Z2072 57),Z2778⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2893,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z947,Z4005,Z947,Z947⟩,(R (R (R u32 Z1609 32) u64 64) u160 160),(R u48 Z2340 48)⟩,⟨⟨Z443,Z3326,Z443,Z443⟩,⟨(R u70 Z1100 70),Z4122,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u107 Z1789 107),(R u121 Z2529 121)⟩,⟨⟨(R u93 Z616 93),Z3633,(R u93 Z616 93),(R u93 Z616 93)⟩,Z1286,(R u70 Z1940 70),(R Z2695 u124 124)⟩,⟨⟨(R u1 Z808 1),Z3917,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u60 Z1395 60),Z2158,Z2796⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2819,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z860,Z3943,Z860,Z860⟩,(R (R u93 Z1477 93) u125 125),(R u60 Z2237 60)⟩,⟨⟨(R u71 Z308 71),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z990,Z4032,Z990,Z990⟩,Z1693,Z2382⟩,⟨⟨(R Z496 u43 43),Z3390,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R u71 Z1148 71),Z4164,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1833,Z2579⟩,⟨⟨(R u70 Z673 70),Z3703,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1321 u122 122),(R u71 Z1988 71),Z2739⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2840,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z894,Z3967,Z894,Z894⟩,(R u93 Z1516 93),Z2283⟩,⟨⟨Z368,(R (R Z3209 u122 122) u125 125),Z368,Z368⟩,⟨Z1034,Z4057,Z1034,Z1034⟩,Z1722,(R Z2432 u112 112)⟩,⟨⟨Z534,Z3491,Z534,Z534⟩,Z1190,(R Z1875 u5 5),(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R u71 Z714 71),Z3817,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1359,(R u48 Z2022 48),Z2761⟩⟩,⟨⟨⟨Z187,Z2863,Z187,Z187⟩,⟨Z924,Z3985,Z924,Z924⟩,(R u93 Z1573 93),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R Z417 u105 105),Z3292,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u6 Z1073 6),Z4106,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1758,(R u57 Z2499 57)⟩,⟨⟨Z576,Z3555,Z576,Z576⟩,(R u121 (R u93 Z1249 93) 121),(R u6 Z1912 6),(R Z2646 u123 123)⟩,⟨⟨(R u48 Z752 48),Z3901,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u60 (R u32 Z1382 32) 60),(R Z2086 u43 43),Z2782⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2900,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z951,Z4011,Z951,Z951⟩,(R (R (R u32 Z1613 32) u64 64) u160 160),(R u48 Z2345 48)⟩,⟨⟨Z451,Z3352,Z451,Z451⟩,⟨Z1110,Z4136,Z1110,Z1110⟩,Z1803,Z2541⟩,⟨⟨(R u93 Z625 93),Z3642,(R u93 Z625 93),(R u93 Z625 93)⟩,(R (R Z1294 u58 58) u154 154),(R u70 Z1947 70),Z2700⟩,⟨⟨(R u65 Z824 65),Z3925,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1415,(R (R Z2166 u105 105) u122 122),Z2802⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2824,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z870,Z3947,Z870,Z870⟩,Z1481,(R u48 Z2241 48)⟩,⟨⟨(R u71 Z312 71),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z997,Z4039,Z997,Z997⟩,Z1698,(R u48 Z2390 48)⟩,⟨⟨Z501,Z3417,Z501,Z501⟩,(R u71 Z1155 71),Z1839,(R Z2588 u122 122)⟩,⟨⟨(R u70 Z679 70),Z3746,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1336,(R u71 Z1997 71),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2845,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z898,Z3971,Z898,Z898⟩,(R Z1533 u96 96),(R Z2298 u173 173)⟩,⟨⟨(R u1 Z377 1),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u93 Z1041 93),Z4062,(R u93 Z1041 93),(R u93 Z1041 93)⟩,Z1730,(R u48 Z2444 48)⟩,⟨⟨(R Z551 u140 140),Z3500,(R Z551 u140 140),(R Z551 u140 140)⟩,(R Z1210 u96 96),Z1883,Z2624⟩,⟨⟨(R u71 Z723 71),Z3823,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1370 u123 123),Z2034,Z2766⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z929,Z3993,Z929,Z929⟩,Z1579,(R u48 Z2331 48)⟩,⟨⟨Z427,Z3317,Z427,Z427⟩,⟨(R Z1079 u150 150),Z4111,(R Z1079 u150 150),(R Z1079 u150 150)⟩,(R u107 Z1774 107),(R u57 Z2506 57)⟩,⟨⟨Z580,Z3601,Z580,Z580⟩,(R u121 Z1257 121),(R u6 Z1920 6),Z2679⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3905,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u32 Z1387 32),Z2135,Z2786⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2904,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z963,Z4015,Z963,Z963⟩,(R u1 Z1649 1),Z2360⟩,⟨⟨Z459,Z3359,Z459,Z459⟩,⟨(R u7 Z1120 7),Z4148,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R Z1820 u52 52) u164 164),Z2560⟩,⟨⟨(R u6 Z642 6),Z3651,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1300,Z1952,Z2706⟩,⟨⟨(R u65 Z832 65),Z3929,(R u65 Z832 65),(R u65 Z832 65)⟩,(R (R Z1427 u96 96) u124 124),(R u107 Z2203 107),Z2806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2811,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z845,Z3936,Z845,Z845⟩,(R u93 Z1460 93),(R (R u107 (R Z2219 u105 105) 107) u123 123)⟩,⟨⟨(R u7 Z293 7),Z2910,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z979,Z4023,Z979,Z979⟩,(R u65 Z1670 65),Z2372⟩,⟨⟨Z469,Z3378,Z469,Z469⟩,⟨(R u7 Z1129 7),Z4154,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1826,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z651 6),Z3689,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1309,(R u7 Z1968 7),(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨Z35,Z2833,Z35,Z35⟩,⟨Z878,Z3956,Z878,Z878⟩,(R u32 Z1497 32),(R u107 Z2258 107)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3199,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1002,Z4046,Z1002,Z1002⟩,Z1707,(R u107 Z2419 107)⟩,⟨⟨(R u107 Z510 107),Z3427,(R u107 Z510 107),(R u107 Z510 107)⟩,Z1170,Z1850,Z2594⟩,⟨⟨(R u7 Z695 7),Z3756,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1346 u59 59) u155 155),(R u71 Z2004 71),Z2754⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2853,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z907,Z3978,Z907,Z907⟩,(R u32 Z1543 32),Z2304⟩,⟨⟨(R Z391 u137 137),Z3247,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1057,Z4071,Z1057,Z1057⟩,Z1742,(R (R (R u48 Z2460 48) u64 64) u176 176)⟩,⟨⟨Z561,Z3521,Z561,Z561⟩,(R u57 Z1220 57),Z1892,Z2633⟩,⟨⟨(R u71 Z732 71),Z3868,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1375,(R Z2061 u112 112),Z2775⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2887,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z939,Z4002,Z939,Z939⟩,(R u32 Z1598 32),Z2336⟩,⟨⟨Z437,Z3322,Z437,Z437⟩,⟨(R u70 Z1095 70),Z4118,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u107 Z1783 107),(R u121 Z2523 121)⟩,⟨⟨Z610,Z3612,Z610,Z610⟩,Z1274,(R Z1926 u166 166),Z2689⟩,⟨⟨(R u1 Z802 1),Z3910,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1392 32),(R (R Z2143 u58 58) u170 170),Z2792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2815,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z854,Z3940,Z854,Z854⟩,(R u93 Z1468 93),(R u48 Z2234 48)⟩,⟨⟨(R u71 Z301 71),(R u57 Z2928 57),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z986,Z4028,Z986,Z986⟩,(R u65 Z1682 65),(R Z2378 u112 112)⟩,⟨⟨Z480,Z3385,Z480,Z480⟩,⟨(R u71 Z1142 71),Z4160,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1830,Z2573⟩,⟨⟨(R u70 Z667 70),Z3697,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1318 u122 122),(R u7 Z1976 7),Z2733⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2837,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z886,Z3962,Z886,Z886⟩,(R u93 Z1512 93),Z2277⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3206 u122 122) u125 125),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R (R Z1028 u5 5) u29 29),Z4052,(R (R Z1028 u5 5) u29 29),(R (R Z1028 u5 5) u29 29)⟩,Z1718,Z2424⟩,⟨⟨(R u107 Z519 107),Z3446,(R u107 Z519 107),(R u107 Z519 107)⟩,(R u32 Z1178 32),Z1866,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z703 7),Z3811,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1351,(R u48 Z2016 48),Z2758⟩⟩,⟨⟨⟨Z162,Z2858,Z162,Z162⟩,⟨Z916,Z3982,Z916,Z916⟩,(R Z1560 u29 29),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u65 Z405 65),(R (R Z3260 u123 123) u125 125),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1067 6),Z4076,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1746,(R u57 Z2493 57)⟩,⟨⟨Z569,Z3546,Z569,Z569⟩,(R u57 Z1232 57),(R Z1902 u69 69),(R Z2642 u123 123)⟩,⟨⟨(R u48 Z746 48),Z3898,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u60 Z1379 60),(R u57 Z2074 57),Z2779⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2894,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z948,Z4006,Z948,Z948⟩,(R (R (R u32 Z1610 32) u64 64) u160 160),(R u48 Z2341 48)⟩,⟨⟨Z446,Z3327,Z446,Z446⟩,⟨(R u70 Z1102 70),Z4133,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1795,(R u121 Z2531 121)⟩,⟨⟨(R u93 Z618 93),Z3635,(R u93 Z618 93),(R u93 Z618 93)⟩,(R (R Z1291 u58 58) u154 154),(R u70 Z1941 70),(R Z2697 u124 124)⟩,⟨⟨(R u1 Z811 1),Z3918,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1403,Z2161,Z2797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2820,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z863,Z3944,Z863,Z863⟩,(R (R u93 Z1478 93) u125 125),Z2238⟩,⟨⟨(R u71 Z309 71),Z3158,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z992,Z4033,Z992,Z992⟩,Z1694,(R u48 Z2384 48)⟩,⟨⟨(R Z498 u43 43),Z3412,(R Z498 u43 43),(R Z498 u43 43)⟩,⟨(R u71 Z1150 71),Z4167,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1834,Z2580⟩,⟨⟨(R u70 Z674 70),Z3706,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1322,(R u71 Z1991 71),Z2742⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2841,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z895,Z3968,Z895,Z895⟩,(R u93 Z1517 93),Z2287⟩,⟨⟨(R u1 Z370 1),Z3211,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u93 Z1035 93),Z4058,(R u93 Z1035 93),(R u93 Z1035 93)⟩,Z1724,(R u48 Z2437 48)⟩,⟨⟨(R Z548 u140 140),Z3495,(R Z548 u140 140),(R Z548 u140 140)⟩,Z1193,Z1879,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u71 Z717 71),Z3818,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1360,Z2023,Z2762⟩⟩,⟨⟨⟨Z188,Z2869,Z188,Z188⟩,⟨Z925,Z3986,Z925,Z925⟩,(R u93 Z1575 93),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z421,(R (R (R Z3313 u96 96) u112 112) u124 124),Z421,Z421⟩,⟨(R u6 Z1074 6),Z4107,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1768 u43 43),(R u57 Z2502 57)⟩,⟨⟨Z577,Z3557,Z577,Z577⟩,(R u121 Z1251 121),(R u6 Z1914 6),Z2674⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3902,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u60 Z1384 60),Z2117,Z2783⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2901,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z952,Z4012,Z952,Z952⟩,Z1640,Z2346⟩,⟨⟨Z453,Z3353,Z453,Z453⟩,⟨(R u7 Z1113 7),Z4138,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1806,Z2547⟩,⟨⟨(R Z628 u69 69),Z3644,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1295 u58 58) u154 154),(R u70 Z1949 70),Z2701⟩,⟨⟨(R u65 Z826 65),Z3926,(R u65 Z826 65),(R u65 Z826 65)⟩,(R (R Z1423 u96 96) u124 124),(R (R Z2167 u105 105) u122 122),Z2803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2829,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z872,Z3948,Z872,Z872⟩,(R u32 Z1492 32),(R u60 (R u48 Z2242 48) 60)⟩,⟨⟨(R u71 Z313 71),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z998,Z4041,Z998,Z998⟩,Z1699,(R u48 Z2392 48)⟩,⟨⟨Z503,Z3420,Z503,Z503⟩,(R u71 Z1156 71),Z1846,(R Z2589 u122 122)⟩,⟨⟨Z682,Z3749,Z682,Z682⟩,Z1339,(R u71 Z1999 71),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2846,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z900,Z3972,Z900,Z900⟩,Z1534,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u1 Z379 1),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1043,Z4065,Z1043,Z1043⟩,Z1731,(R u48 Z2450 48)⟩,⟨⟨(R Z552 u140 140),Z3501,(R Z552 u140 140),(R Z552 u140 140)⟩,(R Z1213 u96 96),Z1884,Z2626⟩,⟨⟨(R u71 Z726 71),Z3824,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1371 u123 123),Z2040,Z2767⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z2883 u64 64) u184 184),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z931,Z3994,Z931,Z931⟩,(R Z1585 u96 96),(R u48 Z2332 48)⟩,⟨⟨Z428,Z3318,Z428,Z428⟩,⟨(R u70 Z1086 70),Z4112,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1775,Z2511⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z3602,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,(R u121 Z1258 121),(R u6 Z1921 6),Z2680⟩,⟨⟨Z792,Z3906,Z792,Z792⟩,(R u60 (R u32 Z1388 32) 60),(R (R Z2138 u58 58) u170 170),Z2787⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2906,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R (R Z973 u52 52) u148 148),Z4016,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,(R u1 Z1650 1),Z2361⟩,⟨⟨Z460,Z3372,Z460,Z460⟩,⟨(R u7 Z1122 7),Z4149,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1821 u164 164),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z644 6),Z3661,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1301,Z1958,Z2712⟩,⟨⟨(R u65 Z834 65),Z3930,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u93 Z1455 93),(R u107 Z2205 107),Z2807⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2812,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z847,Z3937,Z847,Z847⟩,(R u93 Z1462 93),(R (R u107 (R Z2220 u105 105) 107) u123 123)⟩,⟨⟨(R u7 Z295 7),Z2911,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z980,Z4025,Z980,Z980⟩,(R u65 Z1673 65),Z2374⟩,⟨⟨Z472,Z3380,Z472,Z472⟩,⟨(R u7 Z1130 7),Z4156,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1827,Z2568⟩,⟨⟨(R u6 Z653 6),Z3690,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1312,(R u7 Z1971 7),(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2834,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z880,Z3957,Z880,Z880⟩,Z1499,Z2264⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3200,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1003,Z4047,Z1003,Z1003⟩,Z1710,(R u107 Z2420 107)⟩,⟨⟨Z512,Z3441,Z512,Z512⟩,(R u32 Z1172 32),Z1851,Z2607⟩,⟨⟨(R u7 Z697 7),Z3757,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1347 u59 59) u155 155),Z2005,Z2755⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2854,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z909,Z3979,Z909,Z909⟩,(R u32 Z1544 32),Z2306⟩,⟨⟨(R u65 Z396 65),Z3257,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1060 6),Z4072,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1743,(R (R (R u48 Z2461 48) u64 64) u176 176)⟩,⟨⟨Z562,Z3524,Z562,Z562⟩,(R u57 Z1225 57),Z1895,Z2636⟩,⟨⟨Z735,Z3895,Z735,Z735⟩,(R u32 Z1376 32),(R Z2063 u112 112),Z2776⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2890,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z942,Z4003,Z942,Z942⟩,(R u32 Z1599 32),Z2337⟩,⟨⟨Z440,Z3323,Z440,Z440⟩,⟨(R u70 Z1097 70),Z4119,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1784,(R u121 Z2525 121)⟩,⟨⟨(R u93 Z612 93),Z3613,(R u93 Z612 93),(R u93 Z612 93)⟩,Z1275,(R u70 Z1935 70),Z2692⟩,⟨⟨(R u1 Z804 1),Z3915,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u60 (R u32 Z1393 32) 60),Z2154,Z2793⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2817,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z856,Z3941,Z856,Z856⟩,(R u93 Z1471 93),(R u60 (R u48 Z2235 48) 60)⟩,⟨⟨(R u71 Z302 71),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z988,Z4030,Z988,Z988⟩,(R u65 Z1685 65),(R Z2379 u112 112)⟩,⟨⟨Z486,Z3386,Z486,Z486⟩,⟨(R u71 Z1144 71),Z4161,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1831,Z2574⟩,⟨⟨(R u70 Z668 70),Z3699,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1319 u122 122),(R u7 Z1977 7),Z2736⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2838,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z889,Z3965,Z889,Z889⟩,(R u93 Z1513 93),Z2278⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z3207 u122 122) u125 125),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1031,Z4054,Z1031,Z1031⟩,Z1720,(R u107 Z2425 107)⟩,⟨⟨Z521,Z3488,Z521,Z521⟩,(R u32 Z1181 32),Z1869,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z704 7),Z3813,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1354,Z2017,Z2759⟩⟩,⟨⟨⟨Z163,Z2859,Z163,Z163⟩,⟨Z919,Z3983,Z919,Z919⟩,(R u93 Z1571 93),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u65 Z408 65),(R Z3261 u125 125),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1069 6),Z4102,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1749,(R u57 Z2496 57)⟩,⟨⟨Z574,Z3547,Z574,Z574⟩,(R Z1237 u29 29),(R Z1904 u69 69),(R Z2644 u123 123)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3899,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u32 Z1380 32),(R u57 Z2081 57),Z2780⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2896,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z949,Z4007,Z949,Z949⟩,(R (R (R u32 Z1611 32) u64 64) u160 160),(R u48 Z2342 48)⟩,⟨⟨Z448,Z3328,Z448,Z448⟩,⟨(R u70 Z1103 70),Z4134,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1799,(R u121 Z2532 121)⟩,⟨⟨Z619,Z3639,Z619,Z619⟩,(R (R Z1292 u58 58) u154 154),(R u70 Z1944 70),(R Z2698 u124 124)⟩,⟨⟨(R Z814 u145 145),Z3921,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1404,(R (R Z2164 u105 105) u122 122),Z2800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2821,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z866,Z3945,Z866,Z866⟩,(R (R u93 Z1479 93) u125 125),(R u60 Z2239 60)⟩,⟨⟨(R u71 Z310 71),Z3178,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z994,Z4036,Z994,Z994⟩,Z1695,(R u48 Z2385 48)⟩,⟨⟨(R Z499 u43 43),Z3413,(R Z499 u43 43),(R Z499 u43 43)⟩,(R u71 Z1152 71),Z1836,Z2583⟩,⟨⟨(R u70 Z676 70),Z3742,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1333,(R u71 Z1993 71),Z2745⟩⟩,⟨⟨⟨Z88,Z2843,Z88,Z88⟩,⟨Z896,Z3969,Z896,Z896⟩,Z1525,Z2289⟩,⟨⟨(R u1 Z373 1),Z3231,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1037,Z4059,Z1037,Z1037⟩,Z1725,(R u48 Z2439 48)⟩,⟨⟨(R Z549 u140 140),Z3496,(R Z549 u140 140),(R Z549 u140 140)⟩,Z1196,Z1880,Z2621⟩,⟨⟨(R u71 Z720 71),Z3820,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1362,(R u48 Z2025 48),Z2764⟩⟩,⟨⟨⟨Z189,Z2875,Z189,Z189⟩,⟨Z926,Z3991,Z926,Z926⟩,(R u93 Z1576 93),Z2329⟩,⟨⟨Z424,(R (R (R Z3315 u96 96) u112 112) u124 124),Z424,Z424⟩,⟨(R u6 Z1076 6),Z4108,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1772 u43 43),(R u57 Z2503 57)⟩,⟨⟨Z578,Z3598,Z578,Z578⟩,(R u121 Z1252 121),(R u6 Z1915 6),Z2676⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3903,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u60 Z1385 60),Z2122,Z2784⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2902,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z954,Z4013,Z954,Z954⟩,(R u1 Z1644 1),Z2348⟩,⟨⟨Z454,Z3355,Z454,Z454⟩,⟨(R u7 Z1116 7),Z4139,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1808,Z2548⟩,⟨⟨Z633,Z3645,Z633,Z633⟩,Z1296,(R u70 Z1950 70),Z2703⟩,⟨⟨(R u65 Z828 65),Z3927,(R u65 Z828 65),(R u65 Z828 65)⟩,(R (R Z1424 u96 96) u124 124),(R (R Z2168 u105 105) u122 122),Z2804⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2830,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z873,Z3949,Z873,Z873⟩,(R u32 Z1493 32),(R u60 Z2243 60)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z999,Z4042,Z999,Z999⟩,Z1701,Z2396⟩,⟨⟨(R u107 Z504 107),Z3422,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1158,Z1847,(R Z2591 u122 122)⟩,⟨⟨Z686,Z3750,Z686,Z686⟩,(R Z1343 u155 155),(R u71 Z2000 71),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2847,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z902,Z3975,Z902,Z902⟩,(R u32 Z1539 32),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u1 Z382 1),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u93 Z1045 93),Z4066,(R u93 Z1045 93),(R u93 Z1045 93)⟩,Z1733,(R (R (R u48 Z2456 48) u64 64) u176 176)⟩,⟨⟨(R Z553 u140 140),Z3505,(R Z553 u140 140),(R Z553 u140 140)⟩,(R Z1214 u96 96),Z1886,Z2627⟩,⟨⟨(R u71 Z727 71),Z3825,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1372 u123 123),Z2043,Z2768⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z933,Z3997,Z933,Z933⟩,(R u32 Z1589 32),(R u48 Z2333 48)⟩,⟨⟨Z431,Z3319,Z431,Z431⟩,⟨(R u70 Z1089 70),Z4114,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u107 Z1777 107),(R u121 Z2516 121)⟩,⟨⟨(R (R Z604 u5 5) u29 29),Z3603,(R (R Z604 u5 5) u29 29),(R (R Z604 u5 5) u29 29)⟩,(R u121 (R u93 Z1260 93) 121),(R u6 Z1923 6),Z2683⟩,⟨⟨(R u1 Z795 1),Z3907,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1389,(R (R Z2140 u58 58) u170 170),Z2788⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2907,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R (R Z975 u52 52) u148 148),Z4017,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,(R u1 Z1653 1),Z2362⟩,⟨⟨Z463,Z3373,Z463,Z463⟩,⟨(R u7 Z1124 7),Z4151,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R Z1823 u52 52) u164 164),(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z647 6),Z3663,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1303,(R u7 Z1962 7),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u65 Z835 65),Z3931,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u93 Z1456 93),(R u107 Z2214 107),Z2808⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2813,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z849,Z3938,Z849,Z849⟩,(R u93 Z1465 93),(R (R u107 (R Z2222 u105 105) 107) u123 123)⟩,⟨⟨(R u7 Z296 7),(R u57 Z2926 57),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z981,Z4026,Z981,Z981⟩,(R u65 Z1676 65),(R Z2376 u112 112)⟩,⟨⟨Z474,Z3382,Z474,Z474⟩,⟨(R Z1132 u151 151),Z4157,(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1828,Z2570⟩,⟨⟨(R Z656 u142 142),Z3691,(R Z656 u142 142),(R Z656 u142 142)⟩,Z1316,(R u7 Z1973 7),Z2729⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2835,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z882,Z3958,Z882,Z882⟩,Z1500,(R (R Z2275 u112 112) u124 124)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3204,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1004,Z4048,Z1004,Z1004⟩,Z1715,(R u107 Z2421 107)⟩,⟨⟨(R u107 Z513 107),Z3443,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u32 Z1174 32),Z1852,Z2610⟩,⟨⟨(R u7 Z700 7),Z3774,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1349,Z2011,Z2756⟩⟩,⟨⟨⟨Z141,Z2855,Z141,Z141⟩,⟨Z911,Z3980,Z911,Z911⟩,Z1552,Z2311⟩,⟨⟨(R u65 Z399 65),(R (R Z3258 u123 123) u125 125),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1063 6),Z4073,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1744,Z2488⟩,⟨⟨Z563,Z3525,Z563,Z563⟩,(R u57 Z1226 57),(R Z1900 u69 69),Z2639⟩,⟨⟨Z739,Z3896,Z739,Z739⟩,Z1377,(R u57 Z2070 57),Z2777⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2892,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z945,Z4004,Z945,Z945⟩,(R u32 Z1601 32),Z2339⟩,⟨⟨Z442,Z3325,Z442,Z442⟩,⟨(R u70 Z1099 70),Z4121,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u107 Z1786 107),(R u121 Z2528 121)⟩,⟨⟨Z613,Z3632,Z613,Z613⟩,Z1277,(R u70 Z1938 70),(R Z2694 u124 124)⟩,⟨⟨(R u1 Z806 1),Z3916,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u60 (R u32 Z1394 32) 60),Z2156,Z2794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2818,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z858,Z3942,Z858,Z858⟩,(R (R u93 Z1476 93) u125 125),(R u48 Z2236 48)⟩,⟨⟨(R u71 Z303 71),(R u121 Z2943 121),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z989,Z4031,Z989,Z989⟩,(R Z1687 u105 105),(R Z2381 u112 112)⟩,⟨⟨Z495,Z3388,Z495,Z495⟩,⟨(R u71 Z1146 71),Z4163,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1832,Z2577⟩,⟨⟨(R u70 Z670 70),Z3701,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1320 u122 122),(R u7 Z1978 7),Z2738⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2839,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z892,Z3966,Z892,Z892⟩,(R u93 Z1514 93),Z2281⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3208 u125 125),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u93 Z1032 93),Z4056,(R u93 Z1032 93),(R u93 Z1032 93)⟩,Z1721,(R u107 Z2427 107)⟩,⟨⟨Z527,Z3489,Z527,Z527⟩,Z1186,(R Z1874 u5 5),(R (R Z2617 u52 52) u179 179)⟩,⟨⟨(R u7 Z706 7),Z3816,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1356,(R u48 Z2019 48),Z2760⟩⟩,⟨⟨⟨Z164,Z2862,Z164,Z164⟩,⟨Z921,Z3984,Z921,Z921⟩,(R u93 Z1572 93),(R Z2326 u125 125)⟩,⟨⟨(R u65 Z411 65),(R (R Z3263 u123 123) u125 125),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1071 6),Z4104,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1752,(R u57 Z2497 57)⟩,⟨⟨Z575,Z3550,Z575,Z575⟩,(R u121 Z1246 121),Z1905,(R Z2645 u123 123)⟩,⟨⟨(R u32 Z751 32),Z3900,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1381 32),(R u57 Z2083 57),Z2781⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2899,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z950,Z4008,Z950,Z950⟩,(R (R (R u32 Z1612 32) u64 64) u160 160),(R u48 Z2343 48)⟩,⟨⟨Z450,Z3351,Z450,Z450⟩,⟨Z1105,Z4135,Z1105,Z1105⟩,Z1800,Z2537⟩,⟨⟨(R u93 Z622 93),Z3641,(R u93 Z622 93),(R u93 Z622 93)⟩,(R (R Z1293 u58 58) u154 154),(R u70 Z1946 70),(R Z2699 u124 124)⟩,⟨⟨(R u65 Z821 65),Z3922,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1409,(R Z2165 u105 105),Z2801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2823,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z868,Z3946,Z868,Z868⟩,(R (R u93 Z1480 93) u125 125),(R u60 (R u48 Z2240 48) 60)⟩,⟨⟨(R u71 Z311 71),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z995,Z4037,Z995,Z995⟩,Z1696,(R u48 Z2386 48)⟩,⟨⟨(R Z500 u43 43),Z3415,(R Z500 u43 43),(R Z500 u43 43)⟩,(R u71 Z1153 71),Z1837,Z2586⟩,⟨⟨(R u70 Z677 70),Z3743,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1334,(R u71 Z1994 71),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2844,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z897,Z3970,Z897,Z897⟩,Z1526,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u1 Z376 1),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u93 Z1039 93),Z4061,(R u93 Z1039 93),(R u93 Z1039 93)⟩,Z1727,(R u48 Z2442 48)⟩,⟨⟨(R Z550 u140 140),Z3498,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1202,Z1881,Z2623⟩,⟨⟨(R u71 Z721 71),Z3821,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1365,(R u48 Z2028 48),Z2765⟩⟩,⟨⟨⟨Z190,(R (R (R Z2880 u52 52) u64 64) u184 184),Z190,Z190⟩,⟨Z928,Z3992,Z928,Z928⟩,Z1578,(R u48 Z2330 48)⟩,⟨⟨Z425,(R (R (R Z3316 u96 96) u112 112) u124 124),Z425,Z425⟩,⟨(R u6 Z1077 6),Z4109,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1773,(R u57 Z2505 57)⟩,⟨⟨Z579,Z3599,Z579,Z579⟩,(R u121 (R u93 Z1255 93) 121),(R u6 Z1918 6),Z2677⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3904,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u32 Z1386 32),Z2126,Z2785⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2903,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z957,Z4014,Z957,Z957⟩,(R u1 Z1647 1),Z2354⟩,⟨⟨Z457,Z3357,Z457,Z457⟩,⟨(R u7 Z1118 7),Z4147,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1812,Z2551⟩,⟨⟨(R u6 Z638 6),Z3647,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1297,(R u70 Z1951 70),Z2704⟩,⟨⟨(R u65 Z830 65),Z3928,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1426 u96 96) u124 124),(R u107 Z2201 107),Z2805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2831,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z875,Z3950,Z875,Z875⟩,(R u32 Z1494 32),(R u107 Z2251 107)⟩,⟨⟨Z315,(R (R (R Z3184 u58 58) u64 64) u190 190),Z315,Z315⟩,⟨Z1000,Z4043,Z1000,Z1000⟩,Z1704,Z2398⟩,⟨⟨Z506,Z3424,Z506,Z506⟩,Z1163,Z1848,(R Z2592 u122 122)⟩,⟨⟨(R u7 Z691 7),Z3752,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1344 u59 59) u155 155),(R u71 Z2002 71),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2849,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z903,Z3976,Z903,Z903⟩,(R u32 Z1540 32),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u1 Z383 1),Z3245,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u93 Z1048 93),Z4068,(R u93 Z1048 93),(R u93 Z1048 93)⟩,Z1736,(R (R (R u48 Z2458 48) u64 64) u176 176)⟩,⟨⟨Z556,Z3517,Z556,Z556⟩,(R Z1215 u96 96),Z1889,Z2630⟩,⟨⟨(R u71 Z729 71),Z3854,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1373 u123 123),Z2049,Z2770⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z935,Z3998,Z935,Z935⟩,(R u32 Z1590 32),Z2334⟩,⟨⟨Z433,Z3320,Z433,Z433⟩,⟨(R u70 Z1091 70),Z4116,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1778,(R u121 Z2519 121)⟩,⟨⟨(R (R Z606 u5 5) u29 29),Z3606,(R (R Z606 u5 5) u29 29),(R (R Z606 u5 5) u29 29)⟩,(R u121 (R u93 Z1261 93) 121),(R u6 Z1924 6),Z2685⟩,⟨⟨(R u1 Z798 1),Z3908,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u60 Z1390 60),(R (R Z2141 u58 58) u170 170),Z2790⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2908,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R (R Z976 u52 52) u148 148),Z4020,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,(R u1 Z1655 1),Z2363⟩,⟨⟨Z466,Z3375,Z466,Z466⟩,⟨(R u7 Z1126 7),Z4152,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R (R Z1824 u52 52) u164 164),(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z648 6),Z3665,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1306,(R u7 Z1965 7),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u65 Z837 65),Z3932,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u93 Z1457 93),(R (R u107 (R Z2217 u105 105) 107) u123 123),Z2809⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2432391 ok2432391)
