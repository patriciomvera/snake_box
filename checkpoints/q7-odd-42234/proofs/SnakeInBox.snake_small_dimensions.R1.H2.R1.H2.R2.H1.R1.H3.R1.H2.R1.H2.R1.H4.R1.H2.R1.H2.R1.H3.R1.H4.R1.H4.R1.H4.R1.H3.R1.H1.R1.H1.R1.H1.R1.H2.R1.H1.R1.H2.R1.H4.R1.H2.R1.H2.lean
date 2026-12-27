import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2108816 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3326223) (lf 155653) (lf 155653)) (node (lf 11745435815) (lf 119858042454056) (lf 11745435815) (lf 11745435815)) (lf 117111478853827) (lf 1144036915261587614)) (node (node (lf 1695889) (lf 3391811) (lf 1695889) (lf 1695889)) (lf 499757) (lf 58829979607107) (lf 8121032777)) (node (node (lf 10134659209) (lf 3195245) (lf 10134659209) (lf 10134659209)) (lf 103916265447573) (lf 941365585509941392) (lf 132507192090855)) (node (node (lf 2214846487) (lf 15704563818) (lf 2214846487) (lf 2214846487)) (lf 103916399665325) (lf 119311441764553) (lf 8523833403))) (node (node (node (lf 73733) (lf 3391773) (lf 73733) (lf 73733)) (node (lf 89464347826474012186542088) (lf 109963645616186) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 56630687883331) (lf 15772475619)) (node (node (lf 1712273) (lf 3195211) (lf 1712273) (lf 1712273)) (lf 4228243495) (lf 1679437) (lf 136904835670185)) (node (node (lf 1269787) (lf 3539315) (lf 1269787) (lf 1269787)) (lf 1515577) (lf 14295916739) (lf 9372026984762366017742)) (node (node (lf 8191210140627843104918) (lf 12483354682) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11732696719070832476190) (lf 12765696388745191374922) (lf 1720444884832075838))) (node (node (node (lf 1630343) (lf 3162411) (lf 1630343) (lf 1630343)) (node (lf 8560118009301034123400) (lf 139651399532616) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8486430125394151096454) (lf 61029808136231)) (node (node (lf 14161207443) (lf 3473751) (lf 14161207443) (lf 14161207443)) (lf 7583703087) (lf 14832738501) (lf 129207851638955)) (node (node (lf 102815008776339) (lf 3359103) (lf 102815008776339) (lf 102815008776339)) (lf 1531963) (lf 12544200348022960848916) (lf 1153054011731804368)) (node (node (lf 15235063971) (lf 16644104312) (lf 15235063971) (lf 15235063971)) (lf 11806195463340117327904) (lf 999920078253867162) (lf 141304291852528))) (node (node (node (lf 1286277) (lf 3522869) (lf 1286277) (lf 1286277)) (node (lf 129205167038635) (lf 131956025983066) (lf 129205167038635) (lf 129205167038635)) (lf 128107668906183) (lf 1044962122311188646)) (node (node (lf 117110136348821) (lf 3514795) (lf 117110136348821) (lf 117110136348821)) (lf 3959840803) (lf 14966972615) (lf 69826572574827)) (node (node (lf 6241361941) (lf 11275378728) (lf 6241361941) (lf 6241361941)) (lf 103916399583387) (lf 47834326425623) (lf 25233924200)) (node (node (lf 99517413499043) (lf 14630920282) (lf 99517413499043) (lf 99517413499043)) (lf 14161584323) (lf 14832853197) (lf 3383707)))) (node (node (node (node (lf 9518817198302440767492) (lf 3227925) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005338427555) (lf 136350717116456) (lf 127005338427555) (lf 127005338427555)) (lf 954873085387358340) (lf 193520221159456)) (node (node (lf 1433759) (lf 3342661) (lf 1433759) (lf 1433759)) (lf 11879686309) (lf 120410416455883) (lf 66528037642281)) (node (node (lf 12416376969) (lf 3309935) (lf 12416376969) (lf 12416376969)) (lf 101167217803412) (lf 1728595) (lf 140203907735783)) (node (node (lf 4228112407) (lf 16644087928) (lf 4228112407) (lf 4228112407)) (lf 12685107357) (lf 14564384969) (lf 13946306040904549089338))) (node (node (node (lf 1122437) (lf 3359011) (lf 1122437) (lf 1122437)) (node (lf 128104447402149) (lf 126456320278586) (lf 128104447402149) (lf 128104447402149)) (lf 98531217821735768159698950) (lf 15772442787)) (node (node (lf 3422724115) (lf 3178833) (lf 3422724115) (lf 3422724115)) (lf 11879702699) (lf 630859) (lf 1117020816129196200)) (node (node (lf 32437673615379) (lf 3424633) (lf 32437673615379) (lf 32437673615379)) (lf 8120639529) (lf 14430134419) (lf 9372026984762097385646)) (node (node (lf 270365) (lf 14228185172) (lf 270365) (lf 270365)) (lf 140200551866543) (lf 12765696388194831515674) (lf 141304358887615))) (node (node (node (lf 13490266249) (lf 3309867) (lf 13490266249) (lf 13490266249)) (node (lf 32438747504683) (lf 128657088397396) (lf 32438747504683) (lf 32438747504683)) (lf 1646665) (lf 13208364209366475784230)) (node (node (lf 46731190509587) (lf 3440987) (lf 46731190509587) (lf 46731190509587)) (lf 91882494582086001678942224) (lf 5436465223) (lf 129207784521898)) (node (node (lf 837756402579759250) (lf 3473791) (lf 837756402579759250) (lf 837756402579759250)) (lf 33539064422427) (lf 121510330785941) (lf 9445818464106941382832)) (node (node (lf 1017906985415508131) (lf 11275477032) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 1441185969377509408) (lf 1810525) (lf 3219847))) (node (node (node (lf 1679517) (lf 3440955) (lf 1679517) (lf 1679517)) (node (lf 129205167022243) (lf 131956831289446) (lf 129205167022243) (lf 129205167022243)) (lf 128107668906181) (lf 7584161895)) (node (node (lf 1252017190627065862) (lf 3424613) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 33538661834789) (lf 1712209) (lf 62129856897071)) (node (node (lf 10537361557) (lf 12483338298) (lf 10537361557) (lf 10537361557)) (lf 855787295844155546) (lf 1540278906820018198) (lf 206716307046456)) (node (node (lf 810742502000967812) (lf 15704662122) (lf 810742502000967812) (lf 810742502000967812)) (lf 15235342531) (lf 995415378645057692) (lf 3326217)))) (node (node (node (node (lf 1204359) (lf 3211543) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 116560312827956) (lf 1384489) (lf 1384489)) (lf 43435608825923) (lf 843875)) (node (node (lf 1187857) (lf 3342663) (lf 1187857) (lf 1187857)) (lf 1433647) (lf 129207314784459) (lf 132506789404873)) (node (node (lf 14564139157) (lf 3441009) (lf 14564139157) (lf 14564139157)) (lf 12819308695) (lf 5704933395) (lf 140203907735727)) (node (node (lf 12819112095) (lf 1187847) (lf 12819112095) (lf 12819112095)) (lf 1564735) (lf 16711885013) (lf 17181671612))) (node (node (node (lf 1105927) (lf 3211559) (lf 1105927) (lf 1105927)) (node (lf 128105521160357) (lf 139650460008506) (lf 128105521160357) (lf 128105521160357)) (lf 118211393167559) (lf 811077)) (node (node (lf 5570224147) (lf 3391829) (lf 5570224147) (lf 5570224147)) (lf 12819226795) (lf 6241755205) (lf 7449960523)) (node (node (lf 10404224882845128286226) (lf 3539321) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 16711622837) (lf 1744981) (lf 7584210993)) (node (node (lf 2885984291) (lf 14630838362) (lf 2885984291) (lf 2885984291)) (lf 1144019321196232862) (lf 121510733439179) (lf 140754603065534))) (node (node (node (lf 630801) (lf 3244337) (lf 630801) (lf 630801)) (node (lf 58827831861283) (lf 119861129461846) (lf 58827831861283) (lf 58827831861283)) (lf 57729796874309) (lf 131407277777095)) (node (node (lf 10182981046450943836164) (lf 3277149) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 132503030833321) (lf 7449731143) (lf 7584178221)) (node (node (lf 1286173) (lf 1105925) (lf 1286173) (lf 1286173)) (lf 94902964506261946789871642) (lf 121510330671253) (lf 1007667)) (node (node (lf 3557072931) (lf 12483436602) (lf 3557072931) (lf 3557072931)) (lf 5033730115) (lf 51133398294605) (lf 3293443))) (node (node (node (lf 385041) (lf 3309887) (lf 385041) (lf 385041)) (node (lf 1053944578930204834) (lf 136355146301546) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 8560226109437932765320) (lf 66528037642343)) (node (node (lf 1237139) (lf 3359079) (lf 1237139) (lf 1237139)) (lf 31339638464533) (lf 5436448841) (lf 61030076833871)) (node (node (lf 12684894365) (lf 14228168788) (lf 12684894365) (lf 12684894365)) (lf 4094124085) (lf 122610110881991) (lf 136904835801273)) (node (node (lf 56628003282983) (lf 16644186232) (lf 56628003282983) (lf 56628003282983)) (lf 1613893) (lf 140202699612367) (lf 3260685)))) (node (node (node (node (lf 1597587) (lf 3162395) (lf 1597587) (lf 1597587)) (node (lf 57727649128485) (lf 128654940913716) (lf 57727649128485) (lf 57727649128485)) (lf 56630151028807) (lf 7181492323)) (node (node (lf 663569) (lf 3457353) (lf 663569) (lf 663569)) (lf 7449485359) (lf 129207314768067) (lf 128108608430249)) (node (node (lf 972878685320429716) (lf 3359091) (lf 972878685320429716) (lf 972878685320429716)) (lf 12752191638) (lf 6107586627) (lf 140203773485263)) (node (node (lf 14966579355) (lf 11275395112) (lf 14966579355) (lf 14966579355)) (lf 8523341871) (lf 51133398278219) (lf 69827243663423))) (node (node (node (lf 581639) (lf 3424553) (lf 581639) (lf 581639)) (node (lf 6789194545579406164104) (lf 126457259802696) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 127007486173379) (lf 565285)) (node (node (lf 10134659219) (lf 3539285) (lf 10134659219) (lf 10134659219)) (lf 16040583343) (lf 13758980293) (lf 109412288176132714901618730)) (node (node (lf 120407194837147) (lf 3277179) (lf 120407194837147) (lf 120407194837147)) (lf 12416622761) (lf 51132995510293) (lf 141303419363561)) (node (node (lf 6644129827) (lf 15704580202) (lf 6644129827) (lf 6644129827)) (lf 4228325409) (lf 122610245066907) (lf 17249067257))) (node (node (node (lf 9887797121271134814212) (lf 3391797) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 102816082665643) (lf 136353804124246) (lf 102816082665643) (lf 102816082665643)) (lf 12101532530700077006856) (lf 127008828350631)) (node (node (lf 117110136283283) (lf 3408225) (lf 117110136283283) (lf 117110136283283)) (lf 1080961228892078224) (lf 16040730831) (lf 925741)) (node (node (lf 2214830101) (lf 1187845) (lf 2214830101) (lf 2214830101)) (lf 94905178115550791936065562) (lf 972894631594852500) (lf 1666398938913718322)) (node (node (lf 3557138469) (lf 14228267092) (lf 3557138469) (lf 3557138469)) (lf 6644392003) (lf 12839352759550854397980) (lf 3449251))) (node (node (node (lf 647215) (lf 3440961) (lf 647215) (lf 647215)) (node (lf 3288703013) (lf 139654620758136) (lf 3288703013) (lf 3288703013)) (lf 1663051) (lf 66527500754985)) (node (node (lf 1761431) (lf 3506535) (lf 1761431) (lf 1761431)) (lf 11363446580124630417428) (lf 101553901283135817486237712) (lf 69826438291535)) (node (node (lf 14832607389) (lf 14630821978) (lf 14832607389) (lf 14832607389)) (lf 33539064504349) (lf 999917878962176150) (lf 136904768684216)) (node (node (lf 10847144907794593103878) (lf 102265856147496) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 5167980613) (lf 1144036915530088654) (lf 3211535))))) (node (node (node (node (node (lf 286725) (lf 3522835) (lf 286725) (lf 286725)) (node (lf 127005338443943) (lf 126455112319016) (lf 127005338443943) (lf 127005338443943)) (lf 117111747289283) (lf 6241787937)) (node (node (lf 1302663) (lf 3424579) (lf 1302663) (lf 1302663)) (lf 11879686315) (lf 12175256455500821782594) (lf 8121032745)) (node (node (lf 12416376981) (lf 3309933) (lf 12416376981) (lf 12416376981)) (lf 103915996881045) (lf 1080978823360118928) (lf 140203907735787)) (node (node (lf 4228128799) (lf 16107044869) (lf 4228128799) (lf 4228128799)) (lf 103916399665309) (lf 136903762043093) (lf 8255266907))) (node (node (node (lf 172037) (lf 3490077) (lf 172037) (lf 172037)) (node (lf 89464347826477860678582280) (lf 116560715481146) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 56630687948871) (lf 15504007363)) (node (node (lf 1204243) (lf 3244363) (lf 1204243) (lf 1204243)) (lf 7449468967) (lf 5436448843) (lf 1117024664621465800)) (node (node (lf 32437673631771) (lf 3252619) (lf 32437673631771) (lf 32437673631771)) (lf 3825639465) (lf 14295916691) (lf 9372026984762366017710)) (node (node (lf 1318945) (lf 13422362631) (lf 1318945) (lf 1318945)) (lf 12819325103) (lf 12765561280206010400794) (lf 210015244632126))) (node (node (node (lf 1122313) (lf 3195179) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034107016) (lf 117661971955796) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8486466154191170060422) (lf 13208364209916567371846)) (node (node (lf 14161240211) (lf 3490135) (lf 14161240211) (lf 14161240211)) (lf 3288703017) (lf 990906280989769924) (lf 130857656139978)) (node (node (lf 120407194820755) (lf 3383707) (lf 120407194820755) (lf 120407194820755)) (lf 34638710399027) (lf 1531274456545656852) (lf 1153054011731804336)) (node (node (lf 11476983971) (lf 17046683655) (lf 11476983971) (lf 11476983971)) (lf 1441185969646010416) (lf 999920078253801626) (lf 3162371))) (node (node (node (lf 1417349) (lf 3178809) (lf 1417349) (lf 1417349)) (node (lf 102816082649251) (lf 136354072559706) (lf 102816082649251) (lf 102816082649251)) (lf 128106595147913) (lf 1071984270166769830)) (node (node (lf 7822230220957683957892) (lf 3539297) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3959840787) (lf 16040714439) (lf 62129856929839)) (node (node (lf 6241624093) (lf 12080021509) (lf 6241624093) (lf 6241624093)) (lf 105015911211163) (lf 188022327492678) (lf 206716307046456)) (node (node (lf 99517413531813) (lf 15435874321) (lf 99517413531813) (lf 99517413531813)) (lf 15235326147) (lf 14832853149) (lf 3178761)))) (node (node (node (node (lf 1204357) (lf 3277077) (lf 1204357) (lf 1204357)) (node (lf 15503515811) (lf 139649252048936) (lf 15503515811) (lf 15503515811)) (lf 954875284410613892) (lf 23622975520)) (node (node (lf 1695903) (lf 3162439) (lf 1695903) (lf 1695903)) (lf 12685025453) (lf 129206509478091) (lf 62129453998121)) (node (node (lf 14563860617) (lf 3342703) (lf 14563860617) (lf 14563860617)) (lf 103366241058964) (lf 5839167571) (lf 132507192058063)) (node (node (lf 10551816850933027127318) (lf 17046683653) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 12685058221) (lf 16711885015) (lf 17248788669))) (node (node (node (lf 1220741) (lf 3391779) (lf 1220741) (lf 1220741)) (node (lf 128105521160359) (lf 128655343566906) (lf 128105521160359) (lf 128105521160359)) (lf 113812943986883) (lf 1053968771877191842)) (node (node (lf 5570207763) (lf 3211601) (lf 5570207763) (lf 5570207763)) (lf 11879702695) (lf 5436448837) (lf 1117024664621220008)) (node (node (lf 50029859659795) (lf 3449251) (lf 50029859659795) (lf 50029859659795)) (lf 1405189058262892584) (lf 14698569923) (lf 9372022478413690945710)) (node (node (lf 88521290514576) (lf 14362001415) (lf 88521290514576) (lf 88521290514576)) (lf 140200551866527) (lf 122610379350227) (lf 141304358756543))) (node (node (node (lf 7379454313395251101828) (lf 3457327) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 58827831877675) (lf 131955623329876) (lf 58827831877675) (lf 58827831877675)) (lf 44535120453701) (lf 131407277777123)) (node (node (lf 46732801122323) (lf 3490139) (lf 46732801122323) (lf 46732801122323)) (lf 97318524526761) (lf 7449747535) (lf 1071985919098699946)) (node (node (lf 981871590655615122) (lf 3506559) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638576115739) (lf 117112149942421) (lf 1153054011328954544)) (node (node (lf 1351717) (lf 12080021521) (lf 1351717) (lf 1351717)) (lf 1441184869865881632) (lf 6241869909) (lf 3227907))) (node (node (node (lf 1679533) (lf 3522875) (lf 1679533) (lf 1679533)) (node (lf 837765199746654370) (lf 136354877866086) (lf 837765199746654370) (lf 837765199746654370)) (lf 128106595131529) (lf 8121032807)) (node (node (lf 1252047976952643590) (lf 3457381) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 33538661834773) (lf 5436465229) (lf 69826572574799)) (node (node (lf 12684861595) (lf 13422362629) (lf 12684861595) (lf 12684861595)) (lf 103366643761306) (lf 188022327394326) (lf 141303956185305)) (node (node (lf 810742502202318980) (lf 16107044881) (lf 810742502202318980) (lf 810742502202318980)) (lf 14161633475) (lf 122610245099727) (lf 3178765)))) (node (node (node (node (lf 1335431) (lf 3227927) (lf 1335431) (lf 1335431)) (node (lf 26940786663461) (lf 117659824472116) (lf 26940786663461) (lf 26940786663461)) (lf 47833655337027) (lf 876643)) (node (node (lf 139273) (lf 3375433) (lf 139273) (lf 139273)) (lf 3288719403) (lf 120410416439491) (lf 132506789404841)) (node (node (lf 14564139169) (lf 3457393) (lf 14564139169) (lf 14564139169)) (lf 12416508055) (lf 6107619411) (lf 140203773485287)) (node (node (lf 14966595743) (lf 1105937) (lf 14966595743) (lf 14966595743)) (lf 4228341807) (lf 16711885001) (lf 1802428))) (node (node (node (lf 73735) (lf 3227943) (lf 73735) (lf 73735)) (node (lf 128104447385737) (lf 116561655005256) (lf 128104447385737) (lf 128104447385737)) (lf 127007486189767) (lf 811045)) (node (node (lf 3422773267) (lf 3424597) (lf 3422773267) (lf 3422773267)) (lf 16040452267) (lf 630853) (lf 7449960491)) (node (node (lf 10404368998033204142098) (lf 3162491) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1515689) (lf 51132995625029) (lf 62129856716849)) (node (node (lf 2886000675) (lf 15435874311) (lf 2886000675) (lf 2886000675)) (lf 4228358193) (lf 121510733439131) (lf 140754602934462))) (node (node (node (lf 368669) (lf 3260721) (lf 368669) (lf 368669)) (node (lf 10994520702001000833058) (lf 126458199326806) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 12101532530700077023300) (lf 131407277777063)) (node (node (lf 12147925139) (lf 3342685) (lf 12147925139) (lf 12147925139)) (lf 797232803100295312) (lf 14027448523) (lf 876621)) (node (node (lf 2214830107) (lf 1089543) (lf 2214830107) (lf 2214830107)) (lf 94905178124558541550665770) (lf 990910679573217476) (lf 811091)) (node (node (lf 29140078370853) (lf 13422362641) (lf 29140078370853) (lf 29140078370853)) (lf 5033746499) (lf 51133398294557) (lf 3326211))) (node (node (node (lf 647185) (lf 3350935) (lf 647185) (lf 647185)) (node (lf 1417261) (lf 139653681234026) (lf 1417261) (lf 1417261)) (lf 8560262138234951729288) (lf 62129454243913)) (node (node (lf 14429642899) (lf 3408231) (lf 14429642899) (lf 14429642899)) (lf 33538661720085) (lf 62127843418185) (lf 61030076833839)) (node (node (lf 14832378013) (lf 14362001413) (lf 14832378013) (lf 14832378013)) (lf 4094124077) (lf 122610110881943) (lf 140754200363224)) (node (node (lf 56628003266595) (lf 17046683665) (lf 56628003266595) (lf 56628003266595)) (lf 4899512387) (lf 140202699612319) (lf 3293453)))) (node (node (node (node (lf 1597603) (lf 3195163) (lf 1597603) (lf 1597603)) (node (lf 89462576903014139050622984) (lf 131953475846196) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 56630687899719) (lf 6913024067)) (node (node (lf 1187977) (lf 3490121) (lf 1187977) (lf 1187977)) (lf 3154468903) (lf 981897982156300482) (lf 136905372803273)) (node (node (lf 972878684649324680) (lf 3391859) (lf 972878684649324680) (lf 972878684649324680)) (lf 12349390998) (lf 6107586579) (lf 140203773485231)) (node (node (lf 12819095703) (lf 12080021511) (lf 12819095703) (lf 12819095703)) (lf 8523341855) (lf 51133398278171) (lf 210015244730478))) (node (node (node (lf 1122439) (lf 3457321) (lf 1122439) (lf 1122439)) (node (lf 8560118009301034123428) (lf 128656283091016) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 127008023044291) (lf 1603338648525766692)) (node (node (lf 10403094675) (lf 3359063) (lf 10403094675) (lf 10403094675)) (lf 8781505959783715651750) (lf 14832738507) (lf 131407411962059)) (node (node (lf 102814874558611) (lf 3309947) (lf 102814874558611) (lf 102814874558611)) (lf 136901614280873) (lf 1531274456545771588) (lf 132507192074449)) (node (node (lf 87650737709102135901454371) (lf 16107044871) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4228259873) (lf 122610245001371) (lf 17249067249))) (node (node (node (lf 1286289) (lf 3424565) (lf 1286289) (lf 1286289)) (node (lf 129204361732267) (lf 139652339056726) (lf 129204361732267) (lf 129204361732267)) (lf 128106595147973) (lf 131407143297191)) (node (node (lf 12147990677) (lf 3440993) (lf 12147990677) (lf 12147990677)) (lf 3959857203) (lf 13893198023) (lf 1639371844128178220)) (node (node (lf 4093911069) (lf 1089553) (lf 4093911069) (lf 4093911069)) (lf 94905178124557991190806554) (lf 990909030104334484) (lf 1859795)) (node (node (lf 88253503491431971867082756) (lf 14362001425) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 97322144410151951708749891) (lf 121510733455565) (lf 3482023))) (node (node (node (lf 9961593105864873607174) (lf 3473729) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 401453) (lf 58829979623499) (lf 8121098345)) (node (node (lf 118208171532435) (lf 3539303) (lf 118208171532435) (lf 118208171532435)) (lf 11363464594523139899412) (lf 114912858317001) (lf 69826438291503)) (node (node (lf 8117414157133615939732) (lf 15435874309) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4094074925) (lf 972895731106496662) (lf 1153058409375531192)) (node (node (lf 96218610196643) (lf 109962437656616) (lf 96218610196643) (lf 96218610196643)) (lf 5704851525) (lf 1004422578034032798) (lf 3244303))))) (node (node (node (node (node (lf 286739) (lf 3178773) (lf 286739) (lf 286739)) (node (lf 15503532199) (lf 128654135607336) (lf 15503532199) (lf 15503532199)) (lf 117111747322053) (lf 23623073872)) (node (node (lf 1433735) (lf 3490115) (lf 1433735) (lf 1433735)) (lf 11611234469) (lf 12175328513094859710530) (lf 7047028777)) (node (node (lf 14563860629) (lf 3342701) (lf 14563860629) (lf 14563860629)) (lf 103366442524836) (lf 1080978823360086160) (lf 132507192090831)) (node (node (lf 2080595991) (lf 16107217008) (lf 2080595991) (lf 2080595991)) (lf 12685107381) (lf 14564384981) (lf 8255266875))) (node (node (node (lf 303109) (lf 3490079) (lf 303109) (lf 303109)) (node (lf 89464347826477860678565896) (lf 117660227125306) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 98530627489893313900199942) (lf 15504007331)) (node (node (lf 1543675923) (lf 3260747) (lf 1543675923) (lf 1543675923)) (lf 7449600047) (lf 5167996997) (lf 1117024664621465768)) (node (node (lf 32437539397651) (lf 3375481) (lf 32437539397651) (lf 32437539397651)) (lf 8120639541) (lf 14698602707) (lf 8855513644349823500462)) (node (node (lf 2214846493) (lf 13422878792) (lf 2214846493) (lf 2214846493)) (lf 12819325087) (lf 12765696388745191374874) (lf 1720444884832075838))) (node (node (node (lf 9740061023700435124228) (lf 3244331) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1400875) (lf 119860995244116) (lf 1400875) (lf 1400875)) (lf 8486466157489772093574) (lf 13208364209916567371814)) (node (node (lf 945840594210685075) (lf 3359067) (lf 945840594210685075) (lf 945840594210685075)) (lf 7583703085) (lf 1695823) (lf 130857656139946)) (node (node (lf 120409073901723) (lf 3408255) (lf 120409073901723) (lf 120409073901723)) (lf 33539064487979) (lf 119311307530389) (lf 1085498367650955440)) (node (node (lf 15235080355) (lf 17046757502) (lf 15235080355) (lf 15235080355)) (lf 1441185969646010400) (lf 990912328639266970) (lf 3187075))) (node (node (node (lf 1679493) (lf 3359035) (lf 1679493) (lf 1679493)) (node (lf 129204361715875) (lf 139652607492186) (lf 129204361715875) (lf 129204361715875)) (lf 119311039013061) (lf 1071983720075411622)) (node (node (lf 1237015) (lf 3375461) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 16040845519) (lf 69826572574823)) (node (node (lf 85837127663781805736280084) (lf 12080685108) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 104466222637226) (lf 1540278906820018198) (lf 25233924152)) (node (node (lf 774711505958748292) (lf 15436226662) (lf 774711505958748292) (lf 774711505958748292)) (lf 13624729795) (lf 14832804045) (lf 3211529)))) (node (node (node (node (lf 1335429) (lf 3326229) (lf 1335429) (lf 1335429)) (node (lf 15503581351) (lf 102266661453876) (lf 15503581351) (lf 15503581351)) (lf 954875284611965060) (lf 193520221159456)) (node (node (lf 1695919) (lf 3211591) (lf 1695919) (lf 1695919)) (lf 12684992677) (lf 120410282221763) (lf 66527500509225)) (node (node (lf 14564139159) (lf 3375473) (lf 14564139159) (lf 14564139159)) (lf 846777897163456660) (lf 6107603027) (lf 132507192058031)) (node (node (lf 10805829787) (lf 17046741118) (lf 10805829787) (lf 10805829787)) (lf 12685058205) (lf 136903762026697) (lf 2097372))) (node (node (node (lf 1351813) (lf 3178789) (lf 1351813) (lf 1351813)) (node (lf 128104447402121) (lf 131953878499386) (lf 128104447402121) (lf 128104447402121)) (lf 118210990497987) (lf 7047241797)) (node (node (lf 1812127763) (lf 3342673) (lf 1812127763) (lf 1812127763)) (lf 12819243183) (lf 6241787981) (lf 1925227)) (node (node (lf 50031738740763) (lf 3473785) (lf 50031738740763) (lf 50031738740763)) (lf 12416622761) (lf 14698569875) (lf 1974385)) (node (node (lf 1335331) (lf 14362402902) (lf 1335331) (lf 1335331)) (lf 17114325167) (lf 122610379350219) (lf 140203773386943))) (node (node (node (lf 237585) (lf 3178801) (lf 237585) (lf 237585)) (node (lf 58827026554915) (lf 136353669906516) (lf 58827026554915) (lf 58827026554915)) (lf 40136939708425) (lf 128108608643271)) (node (node (lf 46732801187861) (lf 3539291) (lf 46732801187861) (lf 46732801187861)) (lf 132503030849709) (lf 5302214727) (lf 925803)) (node (node (lf 981886983952629915) (lf 3539327) (lf 981886983952629915) (lf 981886983952629915)) (lf 67624193450027) (lf 121510599237829) (lf 1007715)) (node (node (lf 29139809902627) (lf 12080783412) (lf 29139809902627) (lf 29139809902627)) (lf 1597507) (lf 6241869901) (lf 3252619))) (node (node (node (lf 918828892453732484) (lf 3277117) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1053937981860438178) (lf 139653412798566) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8560262142083443769540) (lf 7047274569)) (node (node (lf 1252047977422446598) (lf 3506533) (lf 1252047977422446598) (lf 1252047977422446598)) (lf 29140480991253) (lf 5436465225) (lf 69826572574767)) (node (node (lf 14832345243) (lf 13422862408) (lf 14832345243) (lf 14832345243)) (lf 104466155389082) (lf 1540278906820018198) (lf 141303956185273)) (node (node (lf 1368103) (lf 16107315312) (lf 1368103) (lf 1368103)) (lf 15235375299) (lf 140202699612375) (lf 3195149)))) (node (node (node (node (lf 1597575) (lf 3277079) (lf 1597575) (lf 1597575)) (node (lf 31338833174565) (lf 119858847760436) (lf 31338833174565) (lf 31338833174565)) (lf 56629748359235) (lf 811075)) (node (node (lf 270353) (lf 3408201) (lf 270353) (lf 270353)) (lf 3288719399) (lf 129206509461699) (lf 136904835915977)) (node (node (lf 828750302433935496) (lf 3482023) (lf 828750302433935496) (lf 828750302433935496)) (lf 12819161239) (lf 5839151171) (lf 131407411994831)) (node (node (lf 10671579287) (lf 1187975) (lf 10671579287) (lf 10671579287)) (lf 4228341791) (lf 1117012018962530504) (lf 17181671612))) (node (node (node (lf 188423) (lf 3375401) (lf 188423) (lf 188423)) (node (lf 128105521225897) (lf 117661166649416) (lf 128105521225897) (lf 128105521225897)) (lf 127008023060679) (lf 6644342821)) (node (node (lf 5570256915) (lf 3473749) (lf 5570256915) (lf 5570256915)) (lf 12819226791) (lf 761933) (lf 7181262891)) (node (node (lf 10404369013426501156891) (lf 3187075) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 16711622825) (lf 51132995624981) (lf 7583965233)) (node (node (lf 3422871587) (lf 15436144742) (lf 3422871587) (lf 3422871587)) (lf 4228358177) (lf 121510733373595) (lf 1153061708313116862))) (node (node (node (lf 630813) (lf 3309873) (lf 630813) (lf 630813)) (node (lf 10994736874783114616866) (lf 128657222615126) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 12101532526851584983048) (lf 128108608413863)) (node (node (lf 14295408787) (lf 3318163) (lf 14295408787) (lf 14295408787)) (lf 1080961229026328720) (lf 14027448519) (lf 876589)) (node (node (lf 1946378261) (lf 1106053) (lf 1946378261) (lf 1946378261)) (lf 94905178124558541550665754) (lf 8117540287063797563540) (lf 811059)) (node (node (lf 3020234789) (lf 13422960712) (lf 3020234789) (lf 3020234789)) (lf 5570617411) (lf 6241820749) (lf 3350935))) (node (node (node (lf 385055) (lf 3375425) (lf 385055) (lf 385055)) (node (lf 3288703019) (lf 136355548954736) (lf 3288703019) (lf 3288703019)) (lf 8560262142083443769480) (lf 62129454243881)) (node (node (lf 1302679) (lf 3424615) (lf 1302679) (lf 1302679)) (lf 11363464596172608782372) (lf 7583965261) (lf 69826438324303)) (node (node (lf 12684861589) (lf 14362386518) (lf 12684861589) (lf 12684861589)) (lf 4094124061) (lf 122609976533143) (lf 140754200363192)) (node (node (lf 10846892702916925472774) (lf 17046839422) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 46734412128323) (lf 140202699579599) (lf 3326221)))) (node (node (node (node (lf 873787397950718084) (lf 3244315) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 89464347826477860678582308) (lf 136351522422836) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 47834057990211) (lf 6913024035)) (node (node (lf 1319057) (lf 3539273) (lf 1319057) (lf 1319057)) (lf 4228243499) (lf 1053955576194228418) (lf 136905372803241)) (node (node (lf 972878685320429704) (lf 3424627) (lf 972878685320429704) (lf 972878685320429704)) (lf 104465954029718) (lf 14430150867) (lf 140203773452495)) (node (node (lf 14966579351) (lf 12080701492) (lf 14966579351) (lf 14966579351)) (lf 69823216705583) (lf 51133398212635) (lf 1720444884832075838))) (node (node (node (lf 1237127) (lf 3506473) (lf 1237127) (lf 1237127)) (node (lf 8560081976655523119240) (lf 131954818023496) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127008023109831) (lf 1892455)) (node (node (lf 14161191059) (lf 3408215) (lf 14161191059) (lf 14161191059)) (lf 1450033) (lf 14027432133) (lf 131407411962027)) (node (node (lf 120407060603027) (lf 3342715) (lf 120407060603027) (lf 120407060603027)) (lf 16711622837) (lf 1531274456545771540) (lf 141303419314385)) (node (node (lf 11208532131) (lf 16107233392) (lf 11208532131) (lf 11208532131)) (lf 4094107681) (lf 120410684874907) (lf 141304358969585))) (node (node (node (lf 1417361) (lf 3473717) (lf 1417361) (lf 1417361)) (node (lf 102815948431523) (lf 126458467762266) (lf 102815948431523) (lf 102815948431523)) (lf 110514274869385) (lf 1071984270166999238)) (node (node (lf 14295474325) (lf 3473761) (lf 14295474325) (lf 14295474325)) (lf 3557187619) (lf 14966972619) (lf 1957999)) (node (node (lf 6241394717) (lf 1187973) (lf 6241394717) (lf 6241394717)) (lf 105016045559979) (lf 990910679573102740) (lf 1851602)) (node (node (lf 95119098552483) (lf 14362484822) (lf 95119098552483) (lf 95119098552483)) (lf 13356277955) (lf 14832853205) (lf 3514795))) (node (node (node (lf 1302673) (lf 3522881) (lf 1302673) (lf 1302673)) (lf 4094009381) (lf 58829174300739) (lf 7584161865)) (node (node (lf 14429642899) (lf 3391851) (lf 14429642899) (lf 14429642899)) (lf 11363464596172608667668) (lf 132505178595529) (lf 110620845065368920025317422)) (node (node (lf 1302559) (lf 15436128358) (lf 1302559) (lf 1302559)) (lf 4094074909) (lf 999917878962077846) (lf 8523833451)) (node (node (lf 11342766243) (lf 116559507521576) (lf 11342766243) (lf 11342766243)) (lf 5704884293) (lf 1144036915530088606) (lf 3260687))))) (node (node (node (node (node (lf 548883) (lf 3195157) (lf 548883) (lf 548883)) (node (lf 11745419427) (lf 131952670539816) (lf 11745419427) (lf 11745419427)) (lf 918844288368394372) (lf 23623073824)) (node (node (lf 1695879) (lf 3178821) (lf 1695879) (lf 1695879)) (lf 12684992683) (lf 12175328519692063703115) (lf 66528037642313)) (node (node (lf 14563942551) (lf 3285391) (lf 14563942551) (lf 14563942551)) (lf 103366442524820) (lf 1080978823225868432) (lf 132507192090799)) (node (node (lf 4228112411) (lf 16643981317) (lf 4228112411) (lf 4228112411)) (lf 12685107373) (lf 136903762043081) (lf 8255135803))) (node (node (node (lf 565253) (lf 3522847) (lf 565253) (lf 565253)) (node (lf 92919941079177) (lf 119859250413626) (lf 92919941079177) (lf 92919941079177)) (lf 98531217785703672605851654) (lf 15772442819)) (node (node (lf 1812111379) (lf 3342667) (lf 1812111379) (lf 1812111379)) (lf 91277957943850287122169894) (lf 6241755211) (lf 1080992019110232232)) (node (node (lf 50031738724379) (lf 3408249) (lf 50031738724379) (lf 50031738724379)) (lf 66524279119913) (lf 14430134467) (lf 9372026984762365821102)) (node (node (lf 270367) (lf 14227767303) (lf 270367) (lf 270367)) (lf 17114325179) (lf 12765696388745191309338) (lf 141304358887647))) (node (node (node (lf 9740205138888510980100) (lf 3260715) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 25841543503907) (lf 126458065109076) (lf 25841543503907) (lf 25841543503907)) (lf 8486466157489704943750) (lf 13208337187768711561254)) (node (node (lf 1220629) (lf 3391835) (lf 1220629) (lf 1220629)) (lf 7583703081) (lf 5436465227) (lf 130857655943338)) (node (node (lf 120409073868947) (lf 3441023) (lf 120409073868947) (lf 120409073868947)) (lf 33539064487963) (lf 121510330785989) (lf 1153054011731607728)) (node (node (lf 15235113123) (lf 11274616849) (lf 15235113123) (lf 15235113123)) (lf 1441185969645944864) (lf 999919527894007962) (lf 3195139))) (node (node (node (lf 1417373) (lf 3391803) (lf 1417373) (lf 1417373)) (node (lf 129205167055019) (lf 128658296356966) (lf 129205167055019) (lf 129205167055019)) (lf 128107132035269) (lf 1908841)) (node (node (lf 47830836371475) (lf 3391845) (lf 47830836371475) (lf 47830836371475)) (lf 31339638579221) (lf 8781650092566125297862) (lf 62129856897103)) (node (node (lf 10805813403) (lf 12482723845) (lf 10805813403) (lf 10805813403)) (lf 104466222637210) (lf 188022327492630) (lf 206716307046456)) (node (node (lf 810740302977712260) (lf 15704342545) (lf 810740302977712260) (lf 810740302977712260)) (lf 14161600707) (lf 14832803997) (lf 3227913)))) (node (node (node (node (lf 1597573) (lf 3162391) (lf 1597573) (lf 1597573)) (node (lf 8486285992611741450374) (lf 109963242962996) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1630279) (lf 1859683)) (node (node (lf 927837191354318982) (lf 3227975) (lf 927837191354318982) (lf 927837191354318982)) (lf 846773498580123812) (lf 129206375243971) (lf 136905372803303)) (node (node (lf 14563844233) (lf 3408241) (lf 14563844233) (lf 14563844233)) (lf 12819308711) (lf 5704933443) (lf 140203907735759)) (node (node (lf 10805829783) (lf 139271) (lf 10805829783) (lf 10805829783)) (lf 851282596235411612) (lf 14564368585) (lf 2097340))) (node (node (node (lf 1613957) (lf 3227941) (lf 1613957) (lf 1613957)) (node (lf 128104984289445) (lf 136351925076026) (lf 128104984289445) (lf 128104984289445)) (lf 127007083520195) (lf 7047241765)) (node (node (lf 3422740499) (lf 3375445) (lf 3422740499) (lf 3422740499)) (lf 11745452199) (lf 663629) (lf 8255299691)) (node (node (lf 50031738707987) (lf 3506553) (lf 50031738707987) (lf 50031738707987)) (lf 1515701) (lf 8043744303020015894674) (lf 7584211025)) (node (node (lf 2617548835) (lf 14630469639) (lf 2617548835) (lf 2617548835)) (lf 17114325151) (lf 122610379350171) (lf 140754603065566))) (node (node (node (lf 368657) (lf 3211569) (lf 368657) (lf 368657)) (node (lf 58827831894059) (lf 139652204838996) (lf 58827831894059) (lf 58827831894059)) (lf 57729796874311) (lf 128108608643239)) (node (node (lf 10182836931262867980292) (lf 3178845) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 132503030849705) (lf 7449731147) (lf 7584178253)) (node (node (lf 981886983818403986) (lf 57349) (lf 981886983818403986) (lf 981886983818403986)) (lf 32439015923739) (lf 121510599237781) (lf 1007699)) (node (node (lf 2751766563) (lf 12482723857) (lf 2751766563) (lf 2751766563)) (lf 4765294659) (lf 6241869853) (lf 3260675))) (node (node (node (lf 253969) (lf 3309885) (lf 253969) (lf 253969)) (node (lf 1053944579064430763) (lf 131957099724906) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 7969930299079227113608) (lf 7047274537)) (node (node (lf 10671546515) (lf 3539301) (lf 10671546515) (lf 10671546515)) (lf 33538930286629) (lf 7583965263) (lf 69826438324327)) (node (node (lf 10805813397) (lf 14227767301) (lf 10805813397) (lf 10805813397)) (lf 1548349) (lf 119311441748119) (lf 141303956054201)) (node (node (lf 56627600613411) (lf 16643981329) (lf 56627600613411) (lf 56627600613411)) (lf 8338874188302428700867) (lf 122610245099679) (lf 3244301)))) (node (node (node (node (lf 1335443) (lf 3326231) (lf 1335443) (lf 1335443)) (node (lf 31338833174537) (lf 126455917625396) (lf 31338833174537) (lf 31338833174537)) (lf 47834058006599) (lf 811043)) (node (node (lf 401425) (lf 3424585) (lf 401425) (lf 401425)) (lf 4228259887) (lf 129207314800843) (lf 136904835915945)) (node (node (lf 972865490509791368) (lf 3506545) (lf 972865490509791368) (lf 972865490509791368)) (lf 12752191654) (lf 5839151123) (lf 131407411994799)) (node (node (lf 12819095707) (lf 11274616839) (lf 12819095707) (lf 12819095707)) (lf 8523341883) (lf 1794139) (lf 2089087))) (node (node (node (lf 319495) (lf 3408169) (lf 319495) (lf 319495)) (node (lf 128104984289417) (lf 119860189937736) (lf 128104984289417) (lf 128104984289417)) (lf 118211393151171) (lf 860229)) (node (node (lf 82814444134824463330082835) (lf 3490133) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16040452263) (lf 14027432139) (lf 61030076801099)) (node (node (lf 102815008792731) (lf 3219847) (lf 102815008792731) (lf 102815008792731)) (lf 2039993) (lf 46734814781461) (lf 13577312605488242360368)) (node (node (lf 3422904355) (lf 15704342535) (lf 3422904355) (lf 3422904355)) (lf 4228325425) (lf 122610245066955) (lf 140203706269886))) (node (node (node (lf 630829) (lf 3375413) (lf 630829) (lf 630829)) (node (lf 10994736881380318609451) (lf 131955757547606) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 12101532530700077023240) (lf 131407143526599)) (node (node (lf 117108525670547) (lf 3375457) (lf 117108525670547) (lf 117108525670547)) (lf 1080961229026295952) (lf 14966989007) (lf 925773)) (node (node (lf 6241361947) (lf 139269) (lf 6241361947) (lf 6241361947)) (lf 94905178124558541550600218) (lf 990910679573217428) (lf 679987)) (node (node (lf 3557105701) (lf 14227767313) (lf 3557105701) (lf 3557105701)) (lf 6644359235) (lf 6241820701) (lf 3416479))) (node (node (node (lf 647199) (lf 3408193) (lf 647199) (lf 647199)) (node (lf 3020251173) (lf 139654083887216) (lf 3020251173) (lf 3020251173)) (lf 8560262142083443753096) (lf 66527500755017)) (node (node (lf 14429708439) (lf 3457383) (lf 14429708439) (lf 14429708439)) (lf 11363464596172608782356) (lf 7583965257) (lf 69826438324271)) (node (node (lf 14832345237) (lf 14630469637) (lf 14832345237) (lf 14832345237)) (lf 33539064504365) (lf 999917878962176198) (lf 140754200232120)) (node (node (lf 10847144907794660253702) (lf 98967321215016) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 5704818755) (lf 140202699579551) (lf 3162383)))) (node (node (node (node (lf 1089541) (lf 3277083) (lf 1089541) (lf 1089541)) (node (lf 89464347790445215167578120) (lf 139650057355316) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 56630151012419) (lf 7181459523)) (node (node (lf 1450129) (lf 3162443) (lf 1450129) (lf 1450129)) (lf 7449468971) (lf 1053962173398212802) (lf 132506789159081)) (node (node (lf 972878685320413320) (lf 3506547) (lf 972878685320413320) (lf 972878685320413320)) (lf 12752044182) (lf 14698586323) (lf 140203773452463)) (node (node (lf 14966841503) (lf 12482723847) (lf 14966841503) (lf 14966841503)) (lf 69823216705567) (lf 50033349713947) (lf 210015244730430))) (node (node (node (lf 1368199) (lf 3522857) (lf 1368199) (lf 1368199)) (node (lf 8560118005452542083208) (lf 136352864600136) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 7896134315035445444742) (lf 61029808365639)) (node (node (lf 10403111059) (lf 3424599) (lf 10403111059) (lf 10403111059)) (lf 3288719401) (lf 14832771277) (lf 131407411765419)) (node (node (lf 120409073885339) (lf 3416479) (lf 120409073885339) (lf 120409073885339)) (lf 16711622825) (lf 1531270608053633044) (lf 141303419314353)) (node (node (lf 11476967587) (lf 16643981319) (lf 11476967587) (lf 11476967587)) (lf 4094042145) (lf 999920078253867210) (lf 17249018097))) (node (node (node (lf 1679505) (lf 3506485) (lf 1679505) (lf 1679505)) (node (lf 129204227498147) (lf 128657491050586) (lf 129204227498147) (lf 129204227498147)) (lf 114912455614601) (lf 1071984270166999206)) (node (node (lf 14295670933) (lf 3490145) (lf 14295670933) (lf 14295670933)) (lf 3557187603) (lf 16040714443) (lf 62129856929895)) (node (node (lf 4093878293) (lf 11274616837) (lf 4093878293) (lf 4093878293)) (lf 105016045559963) (lf 1761367) (lf 2039929)) (node (node (lf 99517145063587) (lf 14630469649) (lf 99517145063587) (lf 99517145063587)) (lf 13624713411) (lf 121510733455517) (lf 3547567))) (node (node (node (lf 1433745) (lf 3547567) (lf 1433745) (lf 1433745)) (lf 368677) (lf 58829979639883) (lf 7584161833)) (node (node (lf 14429708439) (lf 3178861) (lf 14429708439) (lf 14429708439)) (lf 103916265447589) (lf 132505178579145) (lf 110621361574202983892762670)) (node (node (lf 2214846491) (lf 15704342533) (lf 2214846491) (lf 2214846491)) (lf 11658617006051033448476) (lf 999917328870719638) (lf 8523833435)) (node (node (lf 127004935774371) (lf 117659019165736) (lf 127004935774371) (lf 127004935774371)) (lf 97926090784102505085681668) (lf 1144036915530023070) (lf 3293455))))))
set_option maxRecDepth 524288 in
private def p2108816 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37c5858c5302361574235804a97bf2f7c5f34c1189ee22c43eb88d90c092f7e19e80e5186e1de4563c59112de2eac563879e976b2f7c5be4b5f92e60cf42c5877717ce25cc19e858b0eee1de40728951003e2e9c58a839103da2df44b587bf13062d7c6084b7d8cce1a545be8bb498b3199c3478c57980a25ea62ac33d0b16037c28e8b050232155c2fb81730355314e333869712f6301437288eb0f3a1f6c4a44bfb834604725becbfb12f5255e3a8802500461e043bf896712ee2df41c28765124e1f5c4588bab188e25ba10dc957043531461c5878e989f18643388c4d8836190a625c51f0eb931264a8801f0f021dfc3be896712ee25fc3ae8aaf01b2051c0624c478bba1e4a60ccc190ec12cd633c868d166a25ea400c02700421a1c61147d580f61f544004bb1907622645d84c4587921ccc3054c4387221e7a597c667004e00845ae869712d62cbc4bd4c4191e2250c4494c3f97660bf261ec5130b4930ee5dc883498730c843bb4c3787222e9a61ac8b1127e23625afc027004213dc3398b5e9867150c618c5c90f1930be42c88b105f21d5c29f4c2d87ba1102615c6590eb930a637c879a984f13dc3054c2592d6308e27b845898430cc43bc4c1f870a1e4a5fdcbfb180930760a3836c9837199c3a5483f8fbe20fa60cc9270fae305e4738c04907324ac41c4c15833e304e15a83b0982325ec32a820b152215ea607c9410fc2239431d4c0d96d22c32602c027004a2d1a597cc0508362cbc47c4c0b8ea6158a604c6e5180f18443214c058cce07b410286a112f625ac20d8c038c22191a600cbab12dd2ffe30886e50cd219125fec2050cbd2ec6013802500422c5419881ed0eea199c5da8221176225aa5fdcbd5106d2fe62188b1c97ef17d45fac71d0f5d2fce21a865c97e308145b74bef8f362fb65aa88d6970b1ec45c287b297d70ad40474be98fb2236a5f3c7b913152b1e563894097cb1a3c3b94be386621dda5f0cbd910ed2f7e0f68b1497bb182c5edc4cb0f352ed601280210cce1a845da4bd9927e21625ebc4f713052f5649f88e697a72f243b14bd18d361dca5e7c3dd0aa519263778648979b10142a94bcb8fb224a240cc93510312f26494892b10f12d763508b5c978f24dc40d4bc587922f0e39a860a97832ee442b4bbf96ae1e7a5dec56309a21e6a5ddc6eb0f352ee63f089410f3d2ede1c28366976b08844af4bab804e008c5d54bb386de1e3a5d8c45512be2ebe20d8bad840a25ea5d5c50b0a7d2ea629f896e974f0cc418c4ba58fb620ea5d1c5eb092e171a5d0c7090f612e7e21d857e973b17943c64b9b96aa215a5ccc33517292e5e2c18776972b081418d4b1f804e008c58f4b938b062e4628e857a971f00940108b1b04412d0e5a1883a971b0e143c74b8b8dba197a5c4cb7905e921863ef8860970f0e243c94b858bee1c440474b838a7e2e065bb88b096ff1f844a0879c96fb258c5bdc2f916f321645bbc7d716eb249c3b24b738f3e262a5b8c767124e24fc42c82f896df0cb418d4b6d8fba22da5b5c4f708b222543eb88e70c752da629f8b6791d6245445a4b65916e2d8e470885e96c324fc4584b5f8dca11643ce8b5511252d7619d877896b70be431d8b5995ba21725abc92516ab250c4a04b4f8c222d3a5a9c64316a32c444924b4f804e009431d8aef0ecd2d36494892b12212d2e2f6857e969310643214b478c2218ea5a2c899168724544964b4192821f84492876492af255c001894f00f607e43fd8b3f924620ca432c7e110c92cf64ac8951074a0e8c0474b3b8d221c243314b3985b62cde012802305f12cd64b58b33886a2c72598c22516372c6c41d4b2f88aa2cb63ee889a965722fc4958946965310d4330488f9246223a593c6190eb12c9620d84549647144c590c4230ac52c7e286853e963b14742c0857a96371f6c496876696331d9c576caed10b12c5e286896e962b0cc418d4b13903e211e48388469623250c4784b0f898201b2586c3fb0c752c2e06f833d0f160c1a584c7830a1a1d62583c4bb0f192c1628e85830af12c0e149825295ff138c57f4b0184d21b2a57fc2b9011d2bf63de87ae95f7189400e4af98c261ae257bc26306d92bd619b831686d309641b44af387560ea40474af18e1e1eec3d74aef91ce2bb649f892695d7245447b4ae9818e14f2573c3a706cd2b961d585f70f6d2b8e291875c95a71fac5694ae186ce067c2e04adf828e170256ec7db11d52b6e3a78ad987f614ea56bc5670a7a2b5656388ba95a71b6402c4ad1874e1eda567c6210eb92b363dd8acb8e061ec2564c0cb0a792b1e3f088ae958b1f84561c8bb0ac52b060f6831e955300240ec8aa8957f14b4295801c957b17840364abb8b1215ea55cc7f90f9301643e487ec956f1b7c3224ab58f8a032c559c7c300112ac631384990d912abe313862900392ab60668aab80122aa602c87c3126a1faa552caa50fed2a9e44f8aa5926a22a2551c3870f252a8624b85f10b7d2a7e21a8576953b002403d87c7126e1fe254dc7f900f52a6648c894312492a5e1f183df0d852a56199811c9527103c3234a918a4e14a400e4a8f83fe1982546c0f90af52a2e3388762951319ec3b14a878a42148c06f801d03be0c22542c0df0ab12a0e33887609503285c3388a1a94ff291c3388a4a94fb29ec535866914e929ee335867b14d1) (q (ReplayFast.packedGroup 6 0x10b400e81fd16dd255e10d80011136086c000895710012cd64a38a8797961d824abca870b1e25ac4ab8973000203945b78b0b17592c9601380211679226648a8898950f000410d8a8710012c2e592867716692a1e19080e512b2254400f80df150e04642ac855702e6130403681e30611255e585895712c52cf622a8b3591321f6c49687609617086c192800092af03942c2851d0af6086c190801f01be046c2ac855700922e3a44dc32912bd200619289628437000401280231002258c10d875116f5086e000880112c6086c4b78b77185d086e10d80011002258c0728765124a249c3f087d71282216459c896712ae0c621d9cb7901ca2cf210dc0011002258c012802300420ccc4af8b3512e61d9444d8925124e24b44c187e10fae1f6c45d894110b220ec17c82fd0eae1eec4c5879f0f362c2c2b1818907320ecc33c84d104352cd600080e5166a2c2a5b5c00101ca0094011866b0ec6249449387e10fae23c442c82f90eaa253a585c00101ca00940108763124a249c49687e10fae1f6c4a0885910762ce4110896703da0c7c4abc391074e2dca400c001004e008c5b5874f16161d94493892d0fae1f6c45888990a7e25bc2c2858f12e625ac4ab880113161eec4c147dd8fba2eaa5dac20b06352ebe60b897a971f0f74260840696d72c2c197800116d61d94493892d0fae1f6c4588899175625bc2c7896b164a25ec00080e5063607b4102895f0d1a2e3a592c027004219dc5924b6b81ca25cc2c4896b06320e445b54ba9985615fa5b5c0010eca249449687e10fb6250444c880113061eec5b94b318eca2eac597cb61124d1f7645b87630fba24ba585c32f0002039418c8391161625cc3b2892712521f5c3ec88b110f22eac4b780df02320c1c0d1836f07892c2e072831b06320ad40008b0b12de2e044ac8951004e008c29f8b1f0a1225dc2bd85790bde13840474b0b81ca037c585811b044e0c22585c0e512b2254400f80df0a3a046c2ac857b08ba012a563c027004a1a0c31d8b8f0c1e07b432f489b804a008434482c7166100064c38ac7064200043ba889b0eed087e3ee88ec8003261c0008ac70e9a009c0128021043e258c191895f1616199c350869d12d62dac4c14b0b81ca261c0008ac70642087c4b1832312be1d3c07589730ef2164c631896b115e1f8445d8563175e0c6a10fc987158e0c84072895912a2007c585876b043e2ea44b98ba7162a2cbc6324ba981ca261c0008ac706422c2c3b5821f12d6199c3a7802700460084600896f17ae14fa10fc667004a00845ae869b18d2257c4c188e7058e1f5c41b8b1503da087a563c001130e2b1c5d4889b16f92ea63a8874f004e00940118b5b12c60be442f87dd0ee622dc5d44b5b867a1dd2563c0010ea21d34013802500462b1c3338bb516b6258a5dac98700021d345638c370eda1dac3a780e512b225440138023003e2ed429f896f01be046c025822d162930de3338027004a308e45a87db11d618ea600c001130e03944ac8c550a3a31244c54ac780021d443a78987004e00940118ac71616258c17c885f0fba22dc3bc8ba98b222ea2585c98700021d3c072802700461de42c885930b1625bc4b589730a7e22bc3f088bb12822c2c4c58c370efa25fc2b187a3081e106c36e897b17bf188432e4b0b8f72261a563c337130d00064c38b0b00020edc44d8c38929f3164323489b8cce009c01085910b26162c4b7896b12e62f5c5d543b786421dd2000cb0b130e000444d86670646257c34b86a10d3a25ec4b58983180a239c3eb890f0f72262c37284f70e6e0edc629489b864203ac4b987790b26318c4b588b10fae23643df87b91306262c27b8ac70772182a075c58b0ef100064b18b0b130e00041908bdf0ed6199c072895912a20094010801f174e2c540f680eb1306226c4af82c7043e20dc3eb88b111ce31a4025811b01be300244dc76b165d03ae34e8c668003261c585832112c62f7c33380e5004a0084000894f01d62e9c58a880f03da1f14431832b0422319c4c182c7043e20dc41e87d70fba239c44d8c6912d6260c0138021184531a6333869518ad319e3b580e512b2254400f869b18cb012c08e811b02de06440d54bdf8ef2162c5ef89729617261c5858c3b12e60cdc01380210eea199c3bb859318c625ac5ebc8b1116a1f5c3ed889511d62f5c22c4c638b223002630c70315f930ee2c58b7d866e1dda585c98716fa2c2c4b18025004630ec2c8859312de25ac5d58c2f116e1f5c3ee88d90f7e1ee442f898313160bf427b8ac7076a182a61dc3370ef21efc3dc89831876262a62fc85717730e5c5dc4c3b8cce0394012802106320c6c1c881ed18a6257c612cc3b04412df64c38b0b12c603944b9858b066e317c4b78c2f0fae225401380210f7e1de44c1866716fa3092617c027004a008c6174c5f804e008428e8b050af61de420784e10cce2df44b58455112a1f5c42c8b3c96fb2df462cc1ed06352f5e62c8bd6967b2ce44b38b3d063131763cf8c5b9656158a5f3c92b117d2ec656a856296bf250c45d4b0b96be0cf40728b0b0eee16444b78bab116a1f6c5d84b0b96be0cf4072895912a2007c5ef876b1616262c5d38b15075e07b45978b7d0096047408d816f03552c2e5af8bdf01ca30dc3b5833d01ca25644a8801f0f3e25043f088af11ca2eac62c896f1306) (ReplayFast.packedGroup 6 0x25341e287df8fbe21f264dc6ef0c851dbe1b780c706420c0417e89cc847b27a411e87d711e632dc4f8876f0c26072c66389c903ae2734050809f1992164c08289d50d0a0c143668b150632326c4f681ed0f161d1c3ba86dd0ca632e2664c1cb06111dbe65b876f13e1331e04f809b0472090c0f686670d3a1a5c4f68ab713c93316198830498f3027c04d8c78996f08f43eb8927196d330e4f28cc18cd61d8265fc41b0c8d32f6333876099771bbc3224cb78396027c04d8ca113921d84333824306421d92650c6830ec108f611e89c9196e328265cc64513c932de0eb832f139932d610983c2995314545594ca1994208f44e481cb03ae2734651c0df06113286654823d1392075c4e681cf03aa246c45889e90da6276428581cb194218e429d4ca18c26142c4c889590122175c02c87eb0f8a1f0c1978ca3060a0fdc1c2800913a20b8c6504ca9847a27240eb89cd13ba0cbc6544cb38b921e4a658c3f10ab532a611e89c9039e075445889e91322256404885890b0a27544ec83fb0da632a40638caf8a8614fc656c5d71957143c2888aaa9953027404d80f90229329e3478ca58f7e1dd2651c50b0a7e1dc606383088edf27a43b787710e5532863c28758993f1efc3c64c9d86de0c1264dc07f00fa0e141d88c998f721e3263dc5dd0f191cae6378c6c847b1cac4f281cb13d2027c04d8c7b040a08f264bc6dd0e8932561c8831e992700244188c91926e1f1a645c1a915732ae403d427d84fa09e41e5472b93d21cac6364c79866a090a395c1cb13d2322c3958c790ede27c43b089250fc225043dd89f510671bbc3be879a8f9b01ec3fd87cd106607d2241c6b90952120a63cc613013e026c11c824303da1dac4f88761124a1f8447886450dde1eec4fa472b8c7a072c4f486130142027c04d808100fe322c31c87470e961b74395869d0d3e27c43c68c79047207b43228c8f91e232363f089250ec131e64f889d51162322c30983210ece24943f088f10c86106c4ee858513aa106c4ee840f0b92276463c853b0a1204342bf4c8b8cd619b44f88c898b262752643c6dd190b07b43224c83864a0b6c1b882f49903184c050809b0c762c3436683f113aa27b434f847098ff31b44f44c7d8f761d2a63dc69318d931e61fd841b13ba17b44f0850d0b9614ea63bc205063d31d63f5805898e71cac3a34c7183ae2c32637c0a1013e1d2a636c6cd13d931ae3a289ec98cf028404f87090e89319616f8ab298c7103c1f8847095671f145594c558e8e27b2629c41b0ac530fe61f892e989319ec4f64c3f96da14f261cc47113a92e8e2928ba2921301ec37e87ff11aa242261bc24b04a216942d08127025e120423d8aaa957703e455d47a1872e1e8244fc935113d30ce1ef84b9081530be0de83130611306628f85c0982f18443098a6b0e0229c2600c20504812ebe3868bad8412197a5c8cb0709352e3e260840a964b2c9433e867f13f52e0e3348a5296e700f4020857f13592cf6050874a96631a145204b25947a1a145034abd913628e43428a02913719b433789fa907714942e385bf0afe02fc2f181489003178c55e43b38866197210dc3b312be00041948021004a20044b5868d0ece24b43ed883b044207b4072831b0002086c1d9895f11360cbc4b14ac78b0a2e42400c3b312be000410d88011136258a4abc7090e81226e194802500462dcc3b248018766257c000832901ca25644a8802500420cbc44d897312ae25ec598896f0b1e037c40081190ece249c49687d70fb6239c41d8225058e260c3488ac70e1a1c2c0478b0b83220c624abc0010cf22d3a44dc32f00020ecc4af832901ca009c011858912ae25ec5998435113625ba4abc3b312be000433c895695231a4432f49578766257c00080e5004a00843b1892d0fb60c6c41d81ed04412006341800087670ccc00083b312d620044b980e516162c92400c00112ae200400080e516de2e3c59e495792ae16144b7821b004e008c54889270fae22c46194b778efe1e7a548c7650001255e19980e512ae2a442bd4957881e00041d9896b01ca2dda44dc57b0a122e0a1d9c89b12c600044ab89730766163c4b78bab11621f5c4938b7b864a1d925b9c9270fae216461f4b6b95de1d821d9c89b12c601240728333023a046c0b78001064a25640d5808b0765255e4ac80e50b120124199811d023605bc00f889b12ae038c2948b730af1255e199889b12c603940008b3312f62c74207832516d5226e000889b12e6255c2c78bac92af000444d897306720124072811b01be2eb244dc3390092039401380230b12047408d81a301be25bc44d857b0a12149429f89771162172c3eb88d90c0d226e44d800112ae1f5c493876092af10d45d7489b81ca012419c85890236037c00f8667113611d4239857b097a149c205489b800210d45bd421b8002086c44d80010436255c4004a9192a2007c5488bd783fa0c6a5bbcb77164b2e544bd495780022c944b98957175b25bc5d588b10fae249c3b08b8f800203945b7820516f719ac4bd4b2580020394592858912d61a045b78b3d840a30644bd4b258002255c4b780e5004e008c59e8b250af6142429f88b10fae249c5bd8760964b25ac2078b2516f71a044b54b778cee2c9259ec21b064203944ac8049023a046c0b780d3167a15f45b9c19303552cf60728951003e))) (q (q (ReplayFast.packedGroup 6 0x29ec5448611124a24a43f087d911e2236c321872f0c0934e609085a49a6f1ee45f14d358b0634ca690c0c71a4134ce3dc8b7c9a632ecc17a4d2f813a026c19080f90b0a04723ebc5ed0b56028404f87bb19c633243a587470dba1eb438487d713c934b607c8ac68faf27a430c86670a3a01fc03e805d00b634b44f885830d361a743bb87d7139134b628e85850c32199c3b089250fc223c4695c643081e2a323ebc7d7139a0e3c0eb8d2b0fc223c4321840f0af603f43ae814b06da071c1364d2b90ae239431d876f1a430fc42ac47d780be2574180875d0ab20f8c20346bd9a221d722d5c05f00b616ac35e85ed0bd11af62d589d900be016c4fa85e90a4a16b42d78d2113da1cac3eb86bc9a4f075c31d46bd813e02843a3870113ca1b743f58d270fc225043d18391072e27443ae86bd06d9349e33388e5124a1d844f8869b0d3a27544e483fb0c2218ec0eb89cd196f162c5f147d78fd6199c2e4807f132a01744ae878b0e721efc36386c313e2071c557876104d6249449383670fc21f5c0798391128222c4062879f018e1d3c29e47eb8142027c69286dd0e021d2c4f2878b0f7e27c43f588e792821f844928cc08fd71e6c3d18781072234a2395c72b13d11f163df868f0e951cae4fa877d0b9226444ac80910e561e6c3cf86dd054a1bd437789e518e627c465b892712521f5c3ec88b111ce236c303818300f61fdc3e287eb1a4a199c34889d50c261b4c1fd8b0d0a8609fc0ac80589a4b028404f874498e7028404f87bf0d1e1d22395c9410fc2249465b89f10f7e1ab4050809f010201fc639872a996f027c04d8cb69a4327d42d5805f00b617a429285ad0b92276469089d51a4a27c433d8761124a1f84478894119d6349c4f44d2986ce2742693cacf13ea028404d805f12ba279437286110c8a348c3d1864303da102c1c8840f08de15cc18f4d2593ea028404d807f132a017c4ae85871a3a279437286cd13d219a43088d23081611bc20785750c8623d43ec89470f460e443ae8319063e18a419a820e9a47189c3ae4d2191d6235c46c87e10fae25044588d2113d233ae3be8cea9a432b6c3cd86dd0dca1b0c31089e49a3f1a1c4758be90ec13476050809b086a1a542c384749a37161c3bc4d19928e345e49588f49a2b075c17a8b591619344e4a58b6d0a752e065c0853c8d6f1dfc4628919128216843ac879b08f2183c35b86dd0d8627a2640c6210d852b5e07c811c8b57020403e86010b5601f404085fb0b5e2b5c2e48c809a23005c00c862a9a1f22f449f891a99031d744ee8c8113e21ee466f8acf15f6153c06287db021a1dd23edc6670fb5337e4f289d913ba322456ac50b08360fec2b18ad50a7532064ec89dd013e026c3af8595190232de3b2876106420ca43338cde99031d7c28580a1013a026c03f899500ba016c4ae8925124e24a43f087d70fb222ec45888e711b6159c2b18cd70a76181430380e5014a103c06383f1079e12ac0d480c508e20454557866713d22bec687826d196e32043528cc9065e0e3c1d3836c9a1f27a44c88959012206b400487c30f8a1fac36a805895f726544ae862315f5343604e809b1a170c8408e4ad793b2277468589f115ae172404e809b023a045c19080c70eca2cbc66b4be997d224a2685c08100fa2df43dc860097632ec466b4d0783ae0bf25a3c667081e028404d841b13aa11bc1f881d7168d340e163822299eb103c2374ad793b2172456b89f11a06341a56bc9dd01ca142c56b8567018e22ec67a87e1139a34264928b7a9a0f027404d805b12ba03c419b80e3023d340e6818cf49a0b11dc4ea4cf5813a026c67a4d0381ca2774680c0c715af142c56b45ab80be016c2d585e899ff2d7c4924cfd8d1a1d9a67dc07d00b633e6061814a99ef11d44ea4cf5865e047a672c05b12ba02f40714ce38142027c381874699c303945d34b3d93d21f6c3668ce08fb727a4671823d13d2184c3ed86cd13da1a6c4ea8b0d19c91f6e47287e10fb61a6c59e89d499e70fec678c50b0a751f6e3b5878d0b9227b447387d711b21f6c4ec858d13aa23ae27b86048fb7172447587db116a142c29d83fb191133be36e864299db027c04d8335180133ae370879a99d314b40a44c6398c6158a673c40f08e1338e3668ce313d933962c889d899c727a4050809f010201fc395876b18e71a3c6394b3d8f7a23c459e4cdd866a0c6a2a7c23d13d2184c063854f13b233742c5859313ba275428583fb0a7e22d43ed88eb161a1b343338ce193da1cae3df872a99bb27c44f4823d0a9e27643098cdd13ba16244ea8b6b8d022dac5864cdd93e227a411e854f0abe165422489e9047a153c0638111013e026c66e86670d06337e33589c91802279266ec9d90a1626444ac80910ec2249449387e10fae22ec4a088b119ae14fc36985c90bae0fdc36a86cd00b227b43f58cc70f8a27d4445877d0f36158c37a86ef084d153e06380a1013e164406f858f0a9e27c44e689d50d021d8449289270fc21f5c4a088590d9a27b466389f50efa1e6c36e86ef0e8a279434989c906520bf466dc36f0f25336619d877499af142c29e4b3d93d2184c050809f167a1d1c34786dd189a279254cc75915321d9a66ac20b0cc9334e105866099a3017c02d854f0bd1333e2e48606999b12742e34ccb872e1e7a664c7bb0f1d331e3dd878c90fb) (ReplayFast.packedGroup 6 0x17744ec86b713da1cac227852501fa25744ca881a8faf1adc4f6844f0a4a16ac03e808100be1eec6718d6b1b0a1ecc3d789e50dba1f5c3b0892d122a23dc321840f074e20ec3ae83ed09391ade22785dd0d6d34fe3be879c9a5f1b041b64ba98dca1b844f2862113d11ade2d5844f0a4a1adc5d48d2f0eb934ee292875c9a5f25744ca8d2f0afe03f46a24d2f932a02041f4858908811cce39983c89753113c4ec86b70a4a16ac040805f0b1203e44ea857f0d0e10ec5d4875d0b8e188424e4b45968a114a5d4c0f90a4a1d745d4860f15f60c6c0a38321065e0ccc4e889cd13920b6c1b88d1499df1c4c3d74aaf99de1b0a46fc0bf06cd1ade2d5844f0a4a1fe2227c05b00be17a422789e10142027404d85c911be27c435b89ed0cf62abc4ee85131a3e1d844ea8925128622ec2b18567081e039469f4aaf8b56113c4ae805f0a3a15dc2bc8aaf13ca357c21d84070ab202e469d4aaf8b56113c46f89f10d6e27b428e8577081e15e4697867b12ba26543088a8b125a245447b86430dbe27a407e881b955e1d7235bc44f0b561adc4ee851d0ff303e42bc47e183ae0be235bc8df13e216ac35b8d8513ea27843bf844f1322027404d80910b92144c3f086670d2627246338761124e24a4492893f1256250c42c88c711b6251c45d85a10b4a181c3cf8567099e02b40c28153054a039403d81170ff2037c49b89cd1036075c64181309b0b1eec38487ae98cf1dfc3ec47e191be27c44f085130d6e113c050809b1a4a319c36e89f50efe1e6c4a3892b117e24a42b18761081e1a0467b46b791be27c422789e113ca19ac30886b71a4a1b743f089dd0a2631f44ea8d83883635ce2b186431a832bac4604c7d8142026c4ca808108ea11dc20084468fc31adc050809f18fa1adc46f89f113ca19ac22785ab13ea31bc3c58d408d6f279435b87e09a9b2d5c3cd46b791be27c4335844f13c216ac2e4878b0f7627d46a089dd0d6e32f26a0c9e10efe36146978d1d9b0e1e7a3f0c8df13e2279433589e10b561f8468e89f50f5e1b7446f89f10c2219ac22785ab0142027404d8761125a245447b8643081e35cc4ee841b1b26275268ec77f11ea1f623f0c8df13e219ac4f080a1013e0c8468e89f50efe1f8268ec5ab00ba016c3d983a70f1e0cbc1c748df91be113c5be48f58142027c6a648df889e27842d5895d00be1e2c3dc87bf13ea27b43bf88df13ba14745828d8511ea15dc2078d2913ca347421d840702061562694c669181234643cf48df93c21ee44fa87bf13da1e2c22785c90a26237c6948947125622fc47589d51b06028404e809b08de11d42a8876d023d34a64f0877f0f3e1e6c6948cfb1a81237e289877f11b2237c49f88e1118e252c2d2879f024234a26c9c46f0aa2047a6c8cd190f3523d628e8d850aee1de4333840f13c21dfc040805f0f3e251c49588f51812279421d86510c9a126c3618d429b1f35644e64d8d81ca045a6c5c391062d34a61c883971a5136262898c529b0f2d5c3b146b78a26249c4948925127e24ac4a188c7128e1ada6c2c39100fa016c1cb89d106ce052c67d80bf0af11ade3bf86b70b4a1e7c0908391069634a26c1c40f0ac5360623c86c29aff24544894d7d89ee114a6bdc7611af32cbc29d4d778a2635d620d88eb1aa2158a6b9c51d0aed2d8e45b8b6305ed35c649387669adf24fc122886706a5359e372841b18b61e6a6b1c017003614ba668c7611987249c49f88b115b1306e1638bb307851fee3fd807a96a72d4c3b0444f93c216ac04e809b00b6017c2e485e919a2330c08a85850b1e164419089dd13aa27c4289844f13ea358c3b389291256236c47589ed0f76306c3d7444f8b2227c42c289dd0b1e27542e48d67089e27b45f4c68717d223aa227c77f0b92144c227879f03121e6c15286dd1322024469286670ed2249c492893f1286231c45d85a10b4a158c26680ad1adb01ec3fe8907102a03a2227c947128224ac4a188bf1252235c2b18769089e181260dc6dd0142027c38487d713ca106c2b188c1122a23dc60d86429ad7028404f8c1a9ad334bc3b44cc381ca330c4fa8d678efe17242c2858f0b2227744ea89f10a26159c45d88c31286238446b8925129623ac303879f0f3627b436e8d250cce0ee43b44d6597da181a661c5ab0b9216146614be997d21da26b1c6670cee1a1c4f28c6713d9330e4ee851313ba03942b388bb1286249446b858f0b2227544f888eb13da1eec3d787091985358647088de9abf147454f4d5d8032051c6664d5b88de27526acc09d01360cf42c88d489aaf03942b54d558e9e159a69fcd3f022d354e1d387b09aa32d7c46b47d78e121c0c4f2861913d116ae3eb85ab010201f42ee85fa9a9f1b943cd47e18ec624943f089410f36353636e87469a9725044a1890c9a93037c08f4d058142026c33386811a09351e37286710fb32cd43cd47d78fae1f626a2caaf1a871b344f44d4199d61b944f48acf13c934f604e809b01f234d619b811c8fb316ac040807d0bba17fa3ebc7d713da16ac2e48d3513e2347c4ea85810fb234f269fc55108dd34f604e809b15ad34ee57d875c8fb316ac2e487d713da34d44f88d1f13aa147419087d9066634ec58e80fd0eba2bec3524d3b886a1a9253dc6df11e3186432147d98fae27b42e485ab1a6a27c4050809b0b0211d4207843513ca)) (q (ReplayFast.packedGroup 6 0x36fe3f28c91992200226dec5c90b7d36ee13383649b731a843ba4db7837e07a26dac049022936ce0e183649b6301242c9811c9b5f0a141b24dad91761d823bdc6a10b0e1dea552c4f9154a01ea6d5c26906c936a61f8863a9b4f17b43db4da58d9a29226aacd550c85346e3508d1a9b471a843bc4da18a2629126aac7530ad122ee4928943117624a449589471aaa1e6a6cdc2af0d89030e06186bc911724d44454d95840a0c5a67cc20b063d33660cd819f1609334e33b841b0ec233fc2b54c238c4a334a5f5c75d06ca0dac1d28cf897cb0e9457f4b898ea22e225e8c5e70bca01b25c9c06900d60e3a5c2c33701f22e1408e846316e61dda5c2c16f161606aa5b9c57d06320c6c3d58c149613067c1d8489b8cd61d8c5a886468caf226c32b803d007e2c544ce48b18d3a336232bcd9b0cae1ef45c288b1055a1c443de86571b362f44611874695e7246c3ac4ac58896181245fc3fb146d22c632b8d9b1161226e6cd87bd0cae157c44d85ed0a4a1ecc3d78b730e2222c61d7808e913722fc458889a917f366c32b87bd0e1236145f2868f0f6217dc2b88663116f00fc5f548b19b36195c3de870319921ec445f835d15e61b1c00a8b909137366c3de8bd10cae1fdc44d85830ee61e3c6ca86670d3a0dbc6cf8ac5172622c244dc7f71b361ef45e886570f1a33242e4889b1b3e2b1445889a5136226e44d483fb0a1a14ec45b8b0911c2247a6cfc7111b3b0ea43d84d9b8bea2bc26cac7bd17a2226c6644d37805600bc2ac4d0f944628845138c8d8a1a2b625e8c58717a1226e45f87110e1e1c0c32b87bd0abe331c44d85ed0a4a17843d98b73011e065c0cd85c70afe0f9424e489b998e05e464687bd0cae22fc3878711158a1c0c384836f1a1e01ac69b89b51372186444d8b929a6f023c2fb87b303362c142f44b93807a01044d28b931331343e663817905ca0e3a66fc1d707f62502646c7bd0cae22fc38782e50d3a1dcc2c38c230e952b1616d8ac48e971e343a5817918df0a2c1c748bf8f7a22fc2c587728e870ab43a148bf8f7a195c3d887af0bea17dc1b786670d1e1a6c34e83ad117e023c16d803d008226d44d289990c222e4e1918d15172626a2631c2ad0e8d308e28084bf0f19195e2af8657198d2b1645f88b1007a00fc47b48b1811e2bcc45848bf9342023c459c3af116317dc3d948599382023a3fbc6110c26299a3f6c9350fed1f1e1ef849c8b57298c2c68a36889f1d646878562848f087c4f88657089e16ac050809b0b9217744ec850b048e27943e386670cf61a044f689d51b0a34944fa86dd0e0227a43be879b128e24ac45988bf18c614ea3e3c657089e17744ec850b043e27c42e487611af6249c494892507e20ff41fd83f7127e24ac4a188b110b2236c45d853d018e27544f289910142027404d809112b2158c2b386050c0e103c07280a5099205642388115084e1a64190888d139224dc3f688070f8e0164067800903a60dec16e82f4848f195c22785dd13b2142c10f89f1048e33043edcac51249091e10f89f10cd6091c3e1cc8d1175091e32b840f089e177410f855f0b9227c43ed85950cd6276428580a1013633046bd892707e20ff449f8471116214f406389f1198224a449588db124e24fc4158421084618f404e809b0ace181430380e5014a069c0d48115048e0ccc3524247889218444c8809112b21cb434f84f9139222a44558935126e1f0c3fb87ed100e002403d8059019e07bc0e882dd048e06ea561c2db05e92506611853a8fb71f6c4ec48f7874e0c7a3edc66b0a1633046bd892507e2250c55f8ac2843f31bc4f687db13ca19a43088cdf0cae113c2ee89d90a1616ac03f895d0102017c2e4821f139a34dc4fa87290dca35cc6ca8abf19d6102c54b89e8843f19a430889d90a16027404d895d00be087c4fa87b91282366c55f864311e623dc49f89151162230429e8569018e36326cdc40b1b330f8c5a3c52b0eb9087e33486110a16028404d86e515aa27546b9840f157e11d41f886a10a76272445b821f168d337e32b87db089e17742e4855f19bd3656285809d0136251c49588b3117e14f42b3833d018e039408a4d5f8f721eba637c44f0bba27643df86570fb627942e48c6f0d362b544ea4d5b8f7a1dca67bc1ed0c8d2afe050809b081e106c6ad49418dba1b943d789f48fd716c43ae47db8fb616ac6af87db089e18846ca895d132a2afc2d885b31b2e27442ee805f0a56102c32b89d90a1633dc2e489f50fd627b43c089410f3e0e4461cc20b15e92506050809b128e25044958943117e235c2b188eb081e30e26cbc2690d91365656787da9b2724ac4594d8789321b0a67bc69513aa1a3c32b844f0b9217744ec850b07f614ec458893f11b233da6afc7b919dd33de47589ec8fb727a43ed868f18d91f6e3ed89e90cae113c050809b0b9217744ec87730a161ee43df89f513da1b843be879b128e25044958943117e235c2b188eb081e33da474c92b11d11f6e32b87db18fe35163df8c6e8caf277432b89f10b16277432b8d3d13e11f5e3eb894899c71d5c29e4aaf8c2219bc69348979256225a41dc5811abd206e2078aae8e571ce436146b78c1e1d7232bc44f13ba1adc4f685250b561cac2bf857910361d7432686571a49206e2278525132a02042c4844107d21d723ebcaeb0c851cae22789dd0fae) (ReplayFast.packedGroup 6 0x35ec4938925125e0ff41fb8b6117b2230c5af8d6119ae0bd430b85630c0a03340658377007202645554e01918637fe3088a529bef1ecc6fb4dfd94aa1c4c5294df79bf637a46fb8a09145e2f0450e4df79bf637a46fe8a23133e273c4fc8a0d144e289434185cb0a1a1d846338927124a24bc5b0888516be2d546b08cd70b4a16842b3879f0c0a03340658df69bfb37ec6f48bb89bf729e44c589c313e6282c5188a5b1b6e293c5328a1f03ae144c3b087870b960c9c16d89271af62d845ec888511860ff41fb853d05ea169430b80a702aa37e61bb8aaa97830e5c5e0893e9bef061409884c7054a37d65e38a9a8c5b172c4cb895f138e1e7c3cd839f073a1b746fa87610cce19ec5038df711b6364c412862d0a7537de30284e90e8137d62e58927125e2d8444288c31ac214f42d285a10c2a185c30280a7098e2a726f9c3271422285434185cb0a1a1d846338927124a24bc5b0888516be2d546b085a50f3e04b41ce8a111336272c50a8a130b9614342b1853d0c0e16942688159014e2a6c40380ce9be3144c2b34def8c0e2f742ea8ab897732ee46f6c3291bd70c944fb4bb98eca2ee4492493f86e224fa6f4c7810efe289a6f3c25b0d8d37962fa85f70029378e26b84e108e9377e27a84ef1571119623284690e8936de3418a0a99770acc15b81c8981308243324b8584d21b125a7c4dd0d852bce020803d0af5271626b85049383186465d49bd833205224dcc4e50e5226d60448600936300b401583088bfb18a43ae45f98bfa022c2fc49ad810e020c30049a98a42348a4d2c6230cb9012e04d804a9343147c2ab855301c21f1c0a485c4933b189c314801c933315640bb8552932b03f418c499380d205224bcc041007e19924aec669140525561848307051a07924a8c58d12871a543bc493f85b60c8c0eb82f488bb163c3bc851d01f22e1458e811b08ba156249ec49907dd24ee3348c089273087c64f49378cd62d3a00ec985003924ae4ba892a924725c449149219312248248fc98d123d24764c0891c923325b448c491592ca2452483c97d120d24064b0890091c325a447048d592f22352047c95d011d232e4ae88ca918f256c463403b805200ea018c953006121ce00f8872926b00b46db49338552377a025c0290095011e0498046808b024c02240478066011a022c0330089023e4aa808e802b005404740138026023a008c011011d00764de801c925726b400e492393520072490c9c10039247e4e2801c923b26e400e4919934a007248ac99d0039241e4da801c9203266400e48e19342007246ac9b10039232e4ca801c918f264c00e4085810a0072041c08300390106020801c807f00fc00e403b80760072018c031003921ce4a8801c810f021c00e403d807a007202cc87300b100264398008902f21cc40b47e990e61fa2406c873101901ee46a807a8fa323543e847f1920e1fc23e9c9070fa51f3e48387ce914b241c4524853920e214a3e5c9230f9520be491882e9027248c4094809924620223f3c9230fcd231649b8900914324dc4504843926e210a403c937100d212e49a884a908324d4420480f926a203a412c92b104920864958820918724fc57943db927e0f6a0ddc93f0375059649f8164910b24fc4634867927e219a411c94310451ffe4a187fe90ff250c462418b90fe062a05bc87f016d21ae43f886a9007238440147fd91c21ff23fac8e10fe9220e47088ca9103238446142a7922a0a9a3c4c9390f11212e4998788905724f43c4482992761e223acc9210eb1209e48f8758904b24743ac482392321d621edc88107b5208644183da900722141ed42a790960a9a0ddc82b03751ffe41481ba8317209c0c547fd904a062a0b2c82102c91fd64118164816f200c05b407b8ffe01ea3f8c7fd00f501663fa80588fdf1fbc02c47d38fe20162004c7d300111f463e880088f9f1f3c00447cb8f960022580c629160130de3c28c369a2b1a1468a4d5d8a5a357244dc61111351e863c087a0989f1b7c62746498c3219225f2c04117c936c619f8db09ad71eec6b54baf8c4a2eba164c0970591034601180d083b700940ed40e9806a03a2076c03501d907d601b81f483ef00dc0fb41f9806e07e2212c039084910a601c8428884f00e421343ff804e0ffa023c021008d0116010804489f3026427c40cf8046033a6dbc2851b6d377e04f8dde9a7b162c69e4c2d808230b2676c69719d92e3e0178b8e8a0b028428244478082111a21fc041087d110e0208442888b0104222444180821102204c02f0811012e01d804a8a0f0284283450181421402281c0a10a05038e01580e285a7027c16942d7813e0b5a16cc09f05b12c0e13a8b0295ff010457f42d5813e0b520f5c02d03d506ae04e81aa841f00fc107440b805e102a203c02f080d1036017840c83d300b40f441e5805a07920f3c02d03cd1f1e25c87c6986700bc6194de183be078c1364ddf85060b526eec4970b7d376e24b86c8964f10f4332491b927e246c5934dd9892e1b0a543c681150d375e24b86211bab1c543614929925624a46604dd3892e139a6e8cbcb0ec9373e024811e90b724ac42d48fd927e23f26e6c19906cd372e13083648fdb1fb403d48f1883623c26e4c1a30c19371e0b082f69b8b136c36147f380b223543f94dc38a26158a489c913122a23726e0c89908ad)))) (q (q (q (ReplayFast.packedGroup 6 0x211412a4e3f8b222df2254c5131c1e12a450f83970f3e251c5f385671c7b0394712c3370631380e0728318999f272c4cd89cd12c6259428986150c2e0e5c3cf8945129622146b0878d0b92333c5e885a10c0a16940d48273094637ee0978aaa8953144c70782db0952282c3ac88c31c491d664cb895f05b614c430a8617072e0dc43cf8947128a216c4338355024e04bc5598591100a1ddc068832105ed12a67078dfb18620b6c28987590a261d7c30786130f1a087c254879f131a29cc5e8893f10ae1e3c43f82870b4211e436444a98c26185c30a8513128e25145f388850ac6159c2d285a1007200040978e03095138ee6488e39902203a26fdc2db0a26383c6fd87589c6f20243f74dfb9c3a37ea70cc4f708ad37ee30b86150a261d7c70788bd11b2158c2b38039000206242528c310c0a132449f839310ae2a6c43f8c91015a16926f9c58d1a1f1a543b944a58132025430543b7876e0e446f984a51446259c4cf89cf13f228345138a250b96075c2868d0f145e0c9c34187651af6249c4968925125e0fec1fe83f716c22e945af8d610a7a158c30280cd019613246fc8b8905021fbc3f3888f0f96011c21381ef044137e644285a51c661682687ca23144e172c6fc8b611bee343a6fccd5f1bf2289c5128a230a1a075c2e588bd11b2158c19b87770eea164c3338a21158a25026fcc6110c2628a43898a2a894b12943c387851402285452f81d71bf2298c1938371171137e66af89e185721c641d787dd93c20054008801311a912966fd84a513fa29145218a11149a144c16d83270eca249c4618e190f5d12962528a5913fe25cc4ed89ab14a2284c19381d70a1a37e2252c50b0fba27dc50e8a150d061d844938925125e2d845af8d610ac612942b347dd8a161f744bb89af13be28045318e1383ae0c9c6fcc7651c16249a3eec2db0a161f745048df9104634226fcc7dd1c261eba3eec5cb0a161f746fc4e2b901e03a26fdcdfb13fa29145218a110a260b6c6af87591c3318443098a470e2629226fdcdfb14a2284c6af850d05b6172c70c88af104618443098dfc9c3314ec1fd8df7146937ee2858dfb1402285416d8d5f0eb218443098a5d0e26297a6fdc50b0b9637ec4b1899b1abe38ac70c8b61110a230c29e853b0b4a0b8417183f7024e2acc714c805019d38664e5899b12c6172c28588bd11b2158c30284c91c3222bc5b6887f0b4a1684093812f07a6128c71488269c5718443098a170e26286270cc53b07f637dc5074dfb8b96142c3af82db1bf2357c709882716da37ea709c6110c26280c3898a049bf7142c29d83fb13f637de2c98b7c9be7384c7078df71bf61e7c4a389451296364c5f38bcb1ac2386471b85130ac6159c25289fd1be62932252c885163e172c29e85a10a7618143038159014a0f4c25283fb013238aa71bca591be627fa715c0391c5538be16d88c29c3328045318df39be61d92709ca231462259c4cf8a0d144e28942e58de90f3e38bc286894716c222145f38d0f19e2335c2d285a108920fdc06680cb1c6537de7078df7149e25bc4d38a45148628443cf851305b6251c4a28be7104a221430a86170c261e342e485a50b4204bc3e588a30952158a6fbce0f1bee296c4ff8a5114261e7c0eb850d0b96384c4a24df79c1e142c6fb8a6512ee26bc4ef8a01142a1e7c0eb8947128a382c6c983210f1a1ddc2e48593117e14ea6fbc50b1bee287c4b1899b13961e7c2e58947128a252c6c98be7110a358429d8cd70ac6159c2d0860707f60ff41fb8159014a38aa6fbc75f1bee1e7c6fc8a0a9bef0b6c2858947128a364c5f38825110a2c7c2b185cb0b42133470c43b79bee1ecc1db8a231462259c4cf89cf141a289c51285cb1bd214347178b61110a343c29d8cd70b4a168422483f7019a032c719888116be252c46b879f0f36181c0c184cf054a38d66fa81309c67158c2b38e15030a230c09882dd1c631f2c40e4e2f9446289c2868de90b96273c4cf88bd11b225142b185670c0a181c3cf879b0992060415287d50fe22244456881f1c6216944648d931a1e14ec717844907fa1b9427c4e31830202b40a981309c5f288c513850d0b96343c29d844907ee109a716c3370ee90ede70783b7143e28444b1899b1396285450985cb0a1a38945b088850a7616942d083fb07fa0fdc0968127025e38ac2b1888112961e7c3cd839d0696133c54d88c30c2e3242715c4cd1c2a230c714c2e10f96228c713c7ef0daa121270ac6110c2e386a707c7810f0e29921dbc3b7149e2f044fe44a9899a12a424243b785b6383c2868e151416271c4af89970b9638945b088c30a7618441fd8635140627ec7058695076d38964a28cca9c47230c4a24e158ebe38546fcc50d0b96387445e88d90ac6159c302800106460264264803903ae143471186150c2e386445788b910fe21842d285a11586049c09784a31bf1386630b86150c2200e429d8cd707f6032c70c4e238a1a388616d87598eb2387e430893e9c3b2f6449f4e1b8072133470cc4271c2f00244484e159782296a709c9ab13b625cc16d8b611186382c29d861106420fec5298a351c231a543ba4e0f94ca2f045004e0d986214ea705c2db16c22f6446182f91586185430b80cd01960ddc5598c751c131754703c3fd0a7538162428e038f96228a3eec2db064e1a0c0eb87650fba) (ReplayFast.packedGroup 6 0x317a03cc29f00f23af46f68a089d7f03e475d4ebd864601e275dc589086a15ea75cc20b087a3a8a75bc093012e089275ac3fb0d0a14ec3a98b0c9d670a64151821c9c171d944938b611c1539863f68a9b18ea3a841fe85429c171fb43fd8a9b18ea3a841fa88530f95317e5ec8bd505b6075c3418e9f1c15214e28880cb17010fd628783f50a7508665e5886880f30a7c03c85970432332a423cbdb0c0908664a3885b1cc23a9c16d8b37129a1f7c4a2886717960e5c1b88e8107860d541a98ac305ee0afc10c81b101961d8409989bf103a207c3e5884710a6095203cc39700f21e7a14fc29f0646317a758c8d911d53abe69e89dc9d5b112c3054c5f853e075c3c7836f18be2b0a589c1331626095274dc5931a1d214e287861f10490bbe314825f0d890a7e4cb895f138e0b6c177839706e21e7c4a3894517ce219c1aa8353053e01e41908ead0eee162c4ff850b104a158c2b381b909a20f5c74d4079929a1f7c4a28867128e216c1b88397132e257c4e3859715863a0442980789d530e5c03c879e85df1e6c4a38be7128a219c177839f1d523ab619082db06e20d540c287770b1627fc755c50b0acd3aa6177839f0f3625343ef8e8186e237d60d383c485df25844e482ef04e620043c6485386ee0b6c13b839706a501e64a3885b1d4e25343ef894510ce0b6c1cb83711bea0f0c1aa82f700f2029c099881f10a61f4c36b82c885df1e6c4a58d6105de38e62eb8e709c27142c41242ef9c261e6c2cb82ef0642252c6b0894510ce251c42d895f138e0b6c1cb837106aa0bec05381330eee207c2c987d31d2e27ea177ce1306421e6c4a28867128e2f9c6c9895f138e0b6c17882ef072e0d543bb858b13fe142c66b85671d4202b471c4e138f36251c42d8ea71c263a02753c2db06f23a9606682f69c272514433894710b6265c4af89c705b6165c1cb83711bea0bdc1aa835300f2032c0d88133103e211c3e986d304a937d64a687df128a219c4a3885b05b60e5c1b8835506a60bdc1e180a702660a4c6fa4e0583ee38143c08e129d470054008803e97731bdc5dc4e878d9a29d2725c1d70d062c645614e0583ee3814709cc7b149d381663d8e0513f9381e06888090ff5381616d8597072e0dc41918e4b0f3d0d2e26e87c683ef383c0fb834b143e284450a89cb1336258c7028ccb05c60b842e5850d128e25144a58d93110a358429d85a50b4218141fb83fd07f6049c2638ab3115231d436c84f89c0b266c4b18ccb0b9614344a389451296364c41288851ac214ec30a86170c2616942d0860507fa04bc2638e0490d71744703462d90d625321a5c1f70696383c316898b138627cc5058a4f14ca143461d8e1314f118b60fb834b1c1e3a1c3164ea18bae17543e44e6185b6398274fc2f91d3b1d4c29b863a9d372a6c0568c9096b32d6417c4e998a1e14445594e978baa39a274ac68516192b6628685cb15b13a065d98ac29cff23ac519462d85b627f4500850d0b9630ec5048e7f0a1a18b273fc9471296364c5e58d610a7a14ec3b087650c0a181c06384510642068c4fd858901f204620fbc34b1c1e3a040fb89f71cfe2874749c6831d193a4628d87ca9d1b0e5c1948d1c83ef3a0474381f69c3b1d8c70e89269ccf1b6c02c890483ef07dc740834b1c1e28141cb879f128e2f2c2c28b7d141237b43b186810cd6199c4fd8a030c42399a0fbce810696383c7468a0103ee199c7448a090d0219ac4fd8a031666399c311862501e624020fbc1f71cfe2822736c6cd140d07de4cb895f138e39b463387611d221bdc59f81f7124e184c16d88c31cee146c3e581d104a206ea748cc670ec21bdc37a89250ff62d54747c39f0f3d3a367438e809d171b345304e898b061dca743ce0f17813a164f189b315713a0e0eb8d209d030d2c50f8e2714f239fe2c18b7c9cfb1a6c73dc6cd14ed34865ea8bd90c76348417c4e798a3a16143fc4e778c3e39d628c88c29ce707c40f78a9c9ce306a43034e6f8b0a154a6a6cd4d0ec539b63778c669cd71734734c4f10c09399e41d8b3317e613940ce85fe9ccb0b1c1e14e6381f20c62730c3771cbf074c17a4e5d9116221a72dcbd10f19396653784f71475395e61a853a9cab21a44648c3706a5394e3728bef11d539460bc85e89c9f2cac3cd4e4d858e0c8c1e14e4b928e25144a6885b10ce1f7c17b8355078a054c053817f02660344404881c9c9320540744e478c321bbc722c8c3199f25143cd475989c610fa2a6c54d0f1912a60c285a8876f163c236434b8bf20d041db84a91c1e0d2c3ac4bb995361b4c3e4434b9c1e2ee450f89f712c6266c4e58a1d142a1a0c2898ccf0ec2319c4938925110a230c5af8b5505c20b8c2b185670f3e13440c4839d06961fec2d483d30f95390e1cf839d15712ee67078bb91c8329e4713ca0b1be724fc5768b7a97732f045dc8a088953383c254875994b627fc5e08a128953383c2548a6514022f0450a44a99c1e12a41c885130eb2287c4b1899b13961e7c6678947128a252c5f38825110a35842b182e105c637cc3e588a31862168430285a5099a128c0938e269be710842098a171be6283a3acc3910a260b6c3ac88231186215c4a2879f127e282a3acce410eb2282a720c6130c2e185416d83911782262c4e1893f06460dc442b8bd910ca21dc1aa8353078604bc15f82c30f96)) (q (ReplayFast.packedGroup 6 0xd4c10c87629c83026404b87369bbf075c75b4d29807200d42b44c1b80b222b2605c2db06f2306a55acab518e91ff61b88e6488bb106c1decc0b0c8504a6347877880f3390450f80791eb21efc0948a1a842b251c68b893a825327dc16383970f02272c4cd879f128e25144a4894b129a2f9c4338d7f1ac21f7c7b483210252112434584f700961cdc36e86ed0dc21b943758a19142e18843628245042a068c0d383bd1e661fec1a98a1310261d5c17180e90acd08563048f57078d04a61908397058e1e043cf894d0fbe25246bf894510ce251c68b88e91296272c4cd8963141e164c4a18f3d142e1b947b08d290c221b5c5ff8737042a07c436c84ef1dd60f3c0948a1108ba069c1e3837518ea3a6455982e31049117627781f11bbe39cc1ba812505c60d52094ca0f1396266c4e68963068214c422e83ff1426221c3f68ab3034e04a407387fc9ed30e5c3c0879f129a1f7c4a48d7f13ee0b1c4e5899b12c60f0c1e4837506e6069c7b5868b09ee3da439b4f6b872e1e043cf894d0fbe27dc16383c9034e0f0c1b98375129235fc4a388391396266c4b18a0f1ed63dbc39b84f51bbe1f243f28047044607c47b64f6f8cea3db67988a169ed7272c4cd89631ed31bb43758a9b0dae1f227b3c7651ecb24947b1cb551e253d8630e81ef0c893d7e1ef8f5d8972101a7acce41143a27dc3418f589eb71b643e44f599c82287c3c08e8d13ed3d5e2e48cda9c832dcc03c8e4114161efc53b82c706460dc40eb893f0cfe21745ec8ba510ee087419b83c31eab07b46c54f538fce1fba7a8c7df11c52fee5fd84529c832dcc7204f4f88263cfa7a6c1a902c2181a7a5c6cd14e53d2628e85810aa53d1e2c285569e8b147c2ee85569e8712e42e24f418d361de2796cf2d14c11f5e37c84190fae30a279fc5150ac53cf633387789e0323ac51b4ea98132377a5fdcb5f11252dce780807917822fec4fe8371072e1efc503899712be271c3c082db0f3e251c4a28867110a0d4c1228b73140214342e588250b4230dc30784790d9228125b9c781072e1e7c16d8371128a219c1a98355128e265c4af89c70682165c79e89ff1d52162c1908d0f01f22dcc2f7804b1deb046c08e816f03553aa616d83710f020e5c3cf894510ce0d4c4a687df128e216c5618e8104ee3aa25b9c593066e03e477a8b731406103c6944f3d97ce0b6c28585631c963aac41283d7030a06e471d4bfb978201e478083970f7e281c3c082db06821e7c4a3894512962f9c6b085911e7a280419b8f3f009627ec27b8bfb13fe147473c8e6301f215ec66c8f189e7f272419b894308ba280c4ff86110a26230a79ec59105b61e041b88397128a219c1aa81210a3e17742e285c10aae154c1ef84dd01aa1f1c2fe89009e770cdc0754f3981ca3aaa79bc50b0ac53cd644684249e6703e42c5811c9287164c4a14d3581f2162c69a4f318b261a54797c3370ef13cb66878a56953f161c54f4bfb8a26159c30580e517f53cae43f88d69c9b0dc47264f298f021e7a793c3dd08b6101a786cf0d0b7d3c9634187629e3f175c0668cd69e033c4c78f8f01128d3c8e296875c9e43103c6964f1f94122f063c08bc09e2b173c78a4f1d8c2629c278dc6cd14e13c6627085fe9e2f13dc475815d0c153c5609385a4894f169425385a89e271e046654f1183320312787c6f517713c360cc85c49e17182c25686069e1308343324f07806600dc0eb82209e0b081c18b4f0389a2114a70cc039006638644d14dc785b6371a77cc6dd1df1371e1bc8dc69e032f2c6f687649dff103c22b4efd86e20d520e6c1cd05f13bee02284569df309143624ef789da105c22b4ef58a4a3afa779c9cd0022005400989149de314742ac4eef948e1b94525498f890a229c02c898f00113bb60c280ad02653bae308866f0c753ba65bc82f69dcf16443bb4ee5802a0044771c01312013b8600989209c6f38dc0684edf8ad6158c05880e89dbb029428b85669db71bbc5354ed989da182a749c0f90235392e28b80ad0acd38361938e4a9837033417d4ac98a222b223a5c4d10ac507de62d8c2880f307dc03c8a1f0e9631ec508474b8f0227dc7498a1d072e1d2c1908c3b0eee284c2c9850b0f3e283c4a383fb1b2638323a5c74b1876284a3a5c7810f3e251c4a687df129635845f3850b0ac6364c47489cb1336258c1a08c1b14361d2c0ea878f0f1a0dbc2e483c50786181467881a703520afc26483fd15713b5e1718ab28e971d2c3c64ed58c2628623a5c5c90c0a3ad42748a0f0f1e1a6c3a54ed394361b9450b4ed194321b8450d4e938f023a4c4fb4ecf8d063b365df87609d971fb454d8ea11d862e0429d83fd07ee31d40648c909d930fec22a4ec78d222fca762c6170c2a3242761c50f0a223242713c7ed15361fec3e58c751d420fd2702c1c304d5343e292858b0ff10a7e0eb8c8280f338140fb80790f02282c3a7874d053e29e4191898d13ea0dc44f989c313160b6c71384490b26343c53681d7127e19bc42e885f15ba2e945b6878d0c76172440083fd07ee09cc29e8ec1819a032c63a87ef15663af63f381ef008e0882713cd1514810a7e3c08e2680f301e45058323053d317e2858a5a853f282c14f8a79066e1ddc2c98a4103ae317a5b1cb6319ad317e1b88ac310ba217c56e8b6d18623ad214fc3270eca249c4f989c31316) (ReplayFast.packedGroup 6 0x2d7c7f48061005600a418c83a5035604521fac02b005a0fd48274e9381ea023a1faccaf001e003400581071242199c3b4892d11322e944938bd916c22f54828897112a6007c7498985202e258434f869312da241c1fd8611161a09fc0e890530196033482d84af096a0fd422c8ab30fc6011282dc95b12a6007c3e48c750fca415e5598045082a1152829cbd916c2256c4a9801f0a7e150c3ab8e99096a3a9463a50178cce256c4a9800f001a007c00581d7156a246434889071dd60ff41fb8eb105be0b7455987cb1d820bf41bd837d0fdd3b061fb83fd03ae256c4a9801f202e3b0413d82249d63075c4ad8953003e0be472f8ec0956b075c4ad8953003e0fec5868eb50ea61d5430b8615096a14fc7528e5f15693a4e657800f001a002c08389210cce1da44928b5f125a2e944938bd920a225c43968e9312021a940eb82c70d9a24fc10e891d11c207b43108317074a0e8c047871520ad3a4e3968caf001e003400581071242199c3b4892516be41444b88e930d464184007800b001a1cb4749890712621f7c4968aeb00c600ac014802d0722411c11c81ed062a2ffc4c683a712d20dc41e281a31b693a4e0318029005a414a083c1070eea1ddc82889711d26164c4ba896d18623ac27f2c1a71571041e005800d001e26c448a905112e200ac01487bf003a3a4c4ba850b20b6164c083876b12da045415583fb0cfa03944808eab117a2f545b0853f0db2032c7f281610a75417e3a8879aa0a3414482f50698732419e1cd8ab8a0bf003c005800d20be2482832c7bb0f65418e657876919821a0c4be8d9512c1417e006800b001e26c448a802b0052416c2c2897516f624945af8107022a03946f88b0ba0262352083c061020e2c2c0d5505b80c200ac0148fd2995f003c006800b064232bc491905b124226c41928914a0b70c84828c061005600a42c88fd2995f32bc45e90511312416c8314e938b163a4a82dc00d0016003c19089b1122a018401580290646258482d905ea0c70c84830cfe90631417e0318029005a08e411f869d208d4176336861106320c5c07280f903da25d4285841b1f65416e18a8115032206aa657c00d0016003c19089b1122a32bc1918900995f41444c48321195e0aac1908ca4995f003c005800d20b6241c3088b6117aa0c844ad8953003e199c34e86a1003a25b41fd8b0d04fe1b5c4d8891503a20bc4657505b805200b47c8c6971f214146190802b005a414282cc02b00520e4418a8feb078d415e18d866501ca103c21e897520ab142c2b45053840a36548238238a0a30c94827c30912c941362df84e50d85412e38c85f10f6d41260c1879ea08f0ab416a50458f6e1ce43d94fcb875a3f2a821c2b5041d410616f88c2a07f0674107831e854324c43ef892717b2003c006800b120207b465a8391054132d607c831e85430e9c4b48371196a320a14ac2a1052940f60da81af05e90a5614a83c2a077106c27c50398e6a0f2a81bc02b005a40d61c2830aa0670b1c818c4f70e6d397e1bd8e5e84f30dec17a8279078540be06580b6a05b0df40d49022a0571ee43c74ef18b0a3bc2814c6930cbd409e133836c9ea73d4c022500b8b0a402a812c26707520db2752c37d1d49408e3b28bc90789408620b8562a03f18bc3b1501d8d2e1de27efc1d70d0a3f7a80dcec31535406637a87eca02f1f8c023501599fe15a2809c02f005640462ee900f8a3e156a806c77f0f3e16941c8812106cd21b63e9886ca017147469b5009911e109a803c82312493a061ca8e809fd3039407c8fe89d1f1e0474750058792056c1e15003895612b467850019ffe0f140ae815919ad3ffe0b1815f19ad3ff62c485789ff7336c1e14ff983a23b0a7fbc1d906f60bd27fac27f15713fce13386c48c632d8446186310a753fc621a897c9fdf24945af8eaa9fdb03947f5c1a302293fa675589749fcf3a6441681da9fcb075c4ad8953003e1b5c7eb8b0c9fc7185430b8ab28557018c014802d047e090c15582d49fc335843054fdf87f62c3417c87531e793f762c58fdb867e1dda7ecc2c704393a4e01580291d253f5e30a861715553f5620d8a7a9fa7047c08d818f831e06aa7e8c50b1ae93f3e366801c9d63142c007800d00162b541fd897d0a761a3c5b08eb100393f3634a843e9f970ebc0474fc98e223f1e1d687b09f8b2b240ec81d1019a3f0e1fe8fc187ee2aaa7dfc1a30c0d3ef630c8d729f7713742e24fb9832606aa7dbc33d1f6b037c1834fb38ad23ec66a086469883310422b4faf8842108c54e4fad87160e340364b0f8f1e1e341c5838d161d396e1c38e5a9f570f742234fa991e619127d3c367050e0db27d2c29b0366094a7d1c2c70d121cda7d0c75505e93e7e1d383649f3b185c16e8824955307445544f9b8c2e3e6616e88c29f2f0cc418b4b6585ee2d9429e4f958bea1c743db4f938c46189448e4f91840a0cd411f4ab78c322ada7c7c4051e913e36009801500793e2e380865e9f1314546484f87805600bc2ae4f858af613846164f8387e2154a7c0c099012611644e94f7f8a1a16927becaed05ed09de0d8827704a93dee34387609ef3142c7bbc56719fe1d927bac0cb0f953dce097812701a13dc65b688269edf0b041e14f6d8d9a29527b5c6c31ed30f9426d843e9eb3345c5f3845c9e7b2d9429f4f338f3633ac3728a668433))) (q (q (ReplayFast.packedGroup 6 0x3f1466b49858efe1e6a4c0c58f022d25f6366891c92eb0a2c16a497182d605224b6c6dd0cc925863d6857e92b70a14135495382da052a401c6210cc90a861cd87a283ab0ff41fb8aa8811f2c84210848710050196308802d00c239cc54d821d04f61f22030c1f11d661912016c1d5039e2aaa014c50b0a7e075c00783f705f20bf416f8fff0f960a043f7401f801600fc01e82db11ee2382007c1d105ba0be2006cb2f0a7d002e4ad8953001e003400f800b195e00b419b832f0666248448a890103ae1a0c3b48927124a22145aa8b5f0542263401489810c261df436a80611246404c80588d512ea319c6f8879f0a261ac40c485a90b42055c787406197aa18ec4b08e9d019a25b446140298016003c006802d065e2454199890103ae0cdc4908caf0d061da44938bd919062384014897d0c42018418790530e2a371433240618016003c006802d065e2454199890103ae0cdc4908caf0d061da44938bd919062384014897d12e201846eb81a1011e019480989228343188438b8ff280cb003c005800d195e00b419b8921066624043418769124e2f641978915054226340eb8c8311c224bc6b0892516aa24b45d2895b12a6007c0be80f5028a0c7c1b381a103da0dbc0d18969043a2e2417e82bf019a37ba030c00b001e0034016832f122a0ccc48081d7066e248465786830ed2249c5ec8c8311c200a44be8621125a2e940308065130a0d9c0a5808b01ea126c18f81ed043a0b1c4c4498586de003c006800b005a0cdc490832f122a0a844c68333120232bc0eb86830ed2249c5ec82f50eae0bf405488d50efe320c014897d0c4224945aa888512b6254c032879f0f360e6c1cc86dd0d8611e424d85a10b5213140b08e3492e3002c007800d005a0ccc4808337124232bc3418769005225f431082a1131a24945aa806512e223543bf879b0dba1b0c26e849a92e3003c006800b005a0cdc490832f122a0ccc48081d7195e1a0c3b4892717b2320c470892516be24b45d28bd5005225f44c2836f05fa0bd4809875512e218ec7f480cd12da0c7c0f68968930b18841b2836704ce06642dd8dd5011d0a86005800f001a00b41978915066624040eb8337124232bc3418769124e2f6464188e1005225f41d382a1130a2f7e3dd8ba08543002c007800d005a0cbc48a83331202075c19b8921195e1a0c3b4892717b2320c47083a7124a2d7c4968ba5005225f416386cd043a24740f682a10c421c4c332831f12ea103c6ab4b698e261ec2585c7bb0f6126264c287010d850aae34283fb16d20aaa4b0c95b003e2d845ec82f905fa1d5c1be89610a7d00a60168333005125961bd81d905f9018e220857e805300b419b8028805f07b4015c0e5063d00a64c48509001e0034005896512ea2484660892516be24bc6b0802f005600a42b18c530ace103c48c80e500c6248c2c78f8708de045c2e484e91b91018e007800b001a2484660892d174a018a4c4c00f001a002c4808b0b1312405c4908cc100c7249c5ea8062961700b419b800b001e0034491896512ea2484660892516be2c2c007800d0016144c62989190b1e34da4c4c66f005a32bc5d28988956b04b41ca818a80c7003c006800b120219bc308802d195e0cdc1978921122a33040eb89271dd62c345ec806292d30b0c0ea821c92cb00b45ef800f001a002c4808965206e24540eb866f195e3304493892d20162f545b08bd9174a25c47758ab500c725a425983f71d82018c7584989925a3a4a4b4c1d717aa2f6477582fd05f20a041be896c92cb003c006800b120200b44b28969195e19bc49f8bd9124e1da44c49017866e00b24b2c32f12c93fc628685cb1af53f7e4a2879e9f972efc6604e938ed22f7e19b898892db256c00f896189660fdc0318c7487eb03fc18f42f3841e0adc6cd42ab83ae3f7c3aa8b0c820f1bbc69f406392a6007c16f82dd156500b6015802d00c625b4179904e80c7003c006800b020e24841fa8961003a0aac4808caf0cf61da44968d7f124a2d7c828897117be263474989750a16018c207856920c203944be831908663f2a031c00f001a002c00e802f0052019423884e91f461b3436e891d0a06018c006808d09ae134c3db86c7074e09aa749c02f00523a4c2c484729d27003c006800b081e10c421a8fcb120e0c5c0f6889a97bf003c006800b020e24841fa8961003a0aac4808caf0cf61da44968d7f15d62f7c2078e9312763fc44954bdf805e00a4007800d001611c42748fa30d9a1b74372891d17be25f2749d05112e2142c007800d0016041c4908961003a32bc33d8769125a2bac4928b5f081e24ec2b4897d01ca10cc18c905320b926c6274847092c3405c4b4800d0016003c4d88915020e2484179891920b241748318319062e249c5ec893f12c20804749505d92d20034005800f136224541b883f5020e24846578029005a0e443b28e0d126225843ef8243057a0f0a82cc3f5001e00340058107124241444b88caf005e00a427e8471081e10c42198975120e142c3b28cff20c1414e1d283a3011d0bce1fa800f001a002c083892120a225c46578029005a1a041fd8769124e24c45ea8b6117b21f7c55a8961047e08141218907057a184458681d103b2414c179905920b9418665785691136039462c505b83da08fa80bd05112e232bc007800d0016041c4908765124a) (ReplayFast.packedGroup 6 0x31fc685893913e2199c22d8b1d0aee02e4636869f1392268456e892d0ec60c9c06f89cc934341d463f83f1048e183c03e80810c76075c3c98cc7139a17fc1c289a0a0ef27a483a893913e2091c2a589f5198e31b283ac05f18fe163c6854c49989227d2839c76115de18ea63fc2470eb6156c2a9854f0c52189c63f4c4f991e313a838c14706d5417604e809b064203c408a4d458eb6162407980629837056460d84f8967b22ac27c4abf957e279249ccb3d12721dac82e4c898a16360a59ecb3d175335144f64b3d92722cf433e8c88967b087c3c6907113ba2cf44f28939043e028404d805f0ed61ee44fa8ba920c6251c5f38d171276117420789d50b1a41ac2384b3da0e2277459e8938a0e3162c49c506f86de0bf259ec62116792afe3108d4292731d6c10f8abf13b2154c1f18557127241b63148c7f81aa232a49cc93918fd2afe82e8abf0f7e27b2835c3e30815418e5d48ceb0f3627a43c09062957f14c482e821f00be1b344f487b90c4218a431389f513ca232c2058ba9157e24ec57589490f42418e4e886290c4e232c3ad807f00fa02043cd87a30efe0e443ee81471a5e171255fc75b081e2afc4ee80fd0af541860a385c4a0bb087c3c650599a321e72711cb5f18a5342e1f1840698d72f5445e4bcf848e1e32587c5131c462dda3f0c09f0136081419982408cab027404d832f0239073616e81cc8ac32d7c5aa90210dd615563a7879a8a972c3c83085610eae14242a589e5179e199c3b0892516aa091c32a892718d627545b0892d11322d7c68589d920b21e7c3cd82a503122f6403f807d01024174779906309961bac22989ed07e21a4c2aa89c9018e1f82831c99101221fec4098edea0c3152c4f28bcf0cce1d844928b55048e19544938c6b13aa2c3c5b08b5f1a16276482c879f0f360a9436e818917b22644048807f00fa256404090210ac61fec207841320ba199477982051f3627243e5832703ae029416f82f8a0bb2f3c3338761124a2d541238655124e31ac4ea8b0f16c2342c4ec90590f3e0e440728f83865e0c62635cbcf0cce2c3c072865513aa152c4f2805f0eb6188c12384070aa61d844ec892707f62d847c14bcf961e03942a589e50142027c6868765124a2d545e7862113d21df43cd8ceb0dba31aa5e7c65513aa152c4f28b0f01ca34343b2892516aa249c5b0855f0102091c68589d920b21e6c36e865d087e14845e7505980fe01f4040805f0efe1e043be87dd13a227a428f8553080e0f7c2e286c91fdf0d843c94d0b81ca027404d850b07f6342a7c1c09d0136142c685c53f018e045a587cb0f13b219544ea8fef18a92c3e32a8d0b0ace14245874d0b8caa2754440892f18ab1a043b04c438f86159a587c247161e154a3f0c3270fc12c3e02f840707c61d7232ac54b13ca2644050809b12b2112458786670d321a443b089c913da249c4928bd516be19542b585671176103c3a985170a2a1bac237842707e2223431d81cf192119562a58b0f0cce1d844928b5f16aa249c5ec8bd5013a026c0728d0b01ca279404d809d022e031c08e86991392199c050807f00fa020432a832f08de3bcc1f881d720a1195620786550ac61d3c621831e961f152c4f289910142027c04d809112b2017c23a8477081e0f741f8840b161e1d94493892517aa2d545af85630ad61d3c3a985170a2a03943cd879f0dba0e441528189063e08144e486830c76073c3a28c9113da1bac54d4b0f813e027404d807f00fa0204190811d023e02e406f88cb04163bcc12083271391152e1238cc1124a2d7c4968aeb124e2f645b08bd50abe1e5c040807d0c0219ac308809d013601fc3af83e10a963e0c2ab80c701be3bcc58780e5023a0c84007905d157e0fc431d81d706662722587c66b0142027c6d686dd0dca31522a5c09d013614245878c530ace2afc4ea80e50a9626027c1c6111f0618ec82c86110c7a1e5c2af81d103ae272482e841b13aa31f434f87c0a0bb2d7c5aa8991012225642b1856b0c8e0ef43a785170a2a0a8c37c879f0f9606243fd43e180fe01f4040805f13b2142c2b18abf07e2102c619853b07c2172c2df87dca0b32734829c0df0aad414631d875505f1413e23a8fab08ed40de34e9017866a1dd2809c38506c93d7654b8f5ca0170c6c82183189fff0c141c1c381070601b27f4c7d512153f163cd856309a2109a1decb1116be0ef27ddc88312953e3628e8f8c9f5b14b42f781430b813e362c185529d2314647484f87910a1dfc2d08f7f0f3e133c0c380a702aa0a943f887fb1536207c3e58ec502620b844614f3f8efe1d844938925125e319c6bd888516aa35841fe83fb1efe1e7c4238605030e0a945524e35870e1e3a0abc5a90b42061c0ab8e349d8323a442d8fa10c753ae6101865e9d63197c32e842f04160102751c6331f413a7606c80e102953a4e28f8fbb1831396e0668e39186a335a452c485114a207a6eac4f50baa18126e4ca0f1436284c339841b1ae61b7c50c4d6b8f0e230a624cd6b189137161628ab89aaf0f3c79f4b0f8a12158a005c00b161d34de0058e5a995f002c7d64bd180163e32597c00b1d712bce0058ea2810b002c04249ad801626b2041c00b010500f6005803c810f002c043403f801600fa554c00b15e50106005804092f3002c4bc498d80162f42400c00b100101b6005806c9313)) (q (ReplayFast.packedGroup 6 0x8ac4c88091089213dc30581a70ff6204c76f840f0cba199410286aa847b27c42a5855f013e1b74692869113aa165404f86dd0fc21d844928b5504560f84665879f13a208f402fc05f0eb908f61cc839b0a961d844978d61124a2d7c04f8991012225644f4823d0c261bd483987fb0daa204c5dc8edf03523ab23f0c22b0cce1a0c49c409f813e199c45889f10d0619ac4e487e113c922c604f8667116233b44e4867f175131e619b8ca49163027c333805d13ca19bc33489c913da0cd463c908503d21efc4584c7d83ca0c1204fc09f072231f44f88761125a2bac4928b55197241e267dc6110c8932e6686807f00fa02046d6879b18ce03943a687dd063e421c0f68cf9197131f604f839713a20e4463e89d919f6251c5f38eaf1c7a3aaa67dc22b19f61d72686c9dd211a1e6a67dc22b00fe01f4040879b0efe1df43ee8d0d13d131f6115875d0a3e148c2908cfb11960db40e18af487c308ac03f807d01021dfc3ae851f0fb9027e04f89e50c22422c4f88d3d13ba1e8c4a388e91b262f9c68b845d0c86103c4ea8797010201f430089dd13ca1844050809b07c227642c68c7d08de1a841f889c90c76075c6c743e193aa087c298859307c134f68458d3d13e14236115807f00fa02043bf8d3b0fb9027e04f89c919da27c4845c761124a2d543d1405b84561d7402e805b060a07940de826906362fac072851f0a4a276475589dca11306f40f2409f8f46251c5e58ca113e225343ef8247045601fc03e80810eba42244e8879306de0e14779809f064639944f6508980fa01fc3cb83410762084403c85090f46251c5f38ba701ca159c75747c5928e2f9c755409f8142027c3e248f58dca27b43df88f4a10f14b429588caa10b027c04d8243037a0902841c243048206f40f4508180fe0174465814704d541fe1f28440a0fb1cd41e4507b93b2147483c405f8102017c28f85230a42126c58088caa0f308ac3ae50778f3e41d60c48566a0c7142c6bd4dc5858237126c0cd810b414176063811499c333842b34f5b83860db25decb5f16aa2ef256fc52d15bd35164c8809107320e6c54d4d0d8a5a14ac465826906da16f43644d05928e1e6a673c4990b7d2afe16383ca92732ff44e4476f9eb62a6a3a4c1d71de5153e07c8d0c84571d244ec893913e2017c835854f1a0a08ac4f2862113d2091c4c8809112b21dbc4f68abf0ed224944978b551ac21b4c36a8cc713ea1df471c879f0f3631d457dc3990736406255fc54f0456279457d80f11a19153e11589e50c42153c55f8d45047a1d244ec893913e21d6c3078765124e2f546738ebb13aa1a045864ce7927227c411589e50c42153c3b789ed157e1d944928b5f00be1d2483589d90142026c4ee85950a161a4467385629a8b08ac4f28afb0e92276449c89f101ca03cc7bc89dc957f08ac4f2905d15f51dbe55f822b8ede24e44f8874913b2091c83189f5198e27b46a186290c4e232c115863d00fe01f404085891a8a27542f690751a3d40e681c860aa0c724e44f8876f0456091c335874913b21d844928b5520c624bc6b08e3920ee16244ea5077927227c4335874913b21dbc3b0892f1ac2249c5ea860f012225645868e97047a09fc3568e668edf08ac31e875b01021dbc4828a8c8edf24e44f887490cd61d844978d61124e2f645b090770456017c83582470142026c23785750f260dbc3a489d91322027404d809100fe01f402d89590102047408b8321018e1dbc1808ef301c638e417b80a30eae075429f507784561d6c3fc50758b961f72482c3e9088108ae49c89f10cd61d244ec89dd0a161d844928b5f0456314c4ea422b810218f4482893913e219ac3a489d913ba1d844928b5f0a16017c83580a1013611c4237822b20db03942b34c7f817e1702482c3e9088d08ae49c89f10c7a027404d822b06420c6c18c81c520861a7c4f68d430c4e232c192906d139908ae49c89f10cd61d244ec89dd0ec224c43ef892d15d6249c5b082470c1e02444ac822b0f260dbc63f89cd192a40041e1827b20ea33c483984b5047a1fbc02c86ad105e241436d8c6d058e19140d781daa0eb091c3c9836f127227c4335874913b227743b089310fbe0e144e88c95078609ec4938b6120021e34307850b0eb601fc03e805b010241d405182e30292230c3c0878713ea1f7418f87ab0b8141d63a489d907ee0ff41238793070a274449c89f10cd627743b089270a1618f43078991013a026c04889590fde01643e58905035a0b84461878513d21b6c313872d11961a9419c906d81a6045263fc2470f260dbc49c89f10cd61d244ec876112621f7c4938bd90a16183c4c8809112b231fc8398b8905fa0ff41fb8f9b019a032c3e5831f0fde0e446b4c27b078531fe49c89f10cd61d244ec8761124a2d7c4938b61125e142c30789910122256411e863904fe07443568cf10a7e12d406680cb0fde31d43e5889f0b96023a115c60f127227c43358761125a2bac49887df0c7a091c03f81ed038a1914107869f045627b418c839118db1cc47fd4749848e1d6c63f83e320ea155c836874893430c7c11583188e9327a483b89dd134231b449c89f100be31fc68590750142026c23a843513ca19ac207874915d624b46b44749927227c4335860f0142027c64d864313ea1b743dd8748934341dc4ee89e90eb6091c83a855700be) (ReplayFast.packedGroup 6 0x1c6c3d84e058a1619a420d83fb09ee2fec6294df985721c926f7c47308ea12f42054dbf83362bfa6cbc2b713bb016c4ee4d8f80b617dc6f280130022360e01f803d063d34a66948d829a8b08446a24b7385ca2dca391c05b02d201b2390c721011a1c8a6c1ce4b1c6535662898df89a8b1e5c03c402d804a00b20eac02503a9350e01c8fae96e71e5c5b94d3d8efa391a692c0371ce5343633b8d82989f19dc6274cf792f63a1267ac3231cbd33b63c38f1499cb0f4c70d43d987b23852665c7831ced32e62728b4e9937186464d4ca58ce63f52649c77f185130263128c08991718a46cb4c738e26200a624c2af1c092f3e26d907e92b706fc4ad4ba98c423e4a26ac47309aa11da5c5c05b0026004400a890687670ecc4fa4b4b8e261b12579c6d912712a467438a7093eb016c0088015002625e24f8c19d063d27b6504820514d527a606a80c4916f016c45b49dd80262bca4eccbd915852756183831706de0e441e148c5918a2a6a4e4c41b08a60ef44494991834e322a2a2cbed0c0908ae5b08cf0843f0e9c18b40a18ad62cac3cf409d81f20cbc18d409b81be020619c830880ff164403ec33f0ef101760f68b8a80b7017410f878d00ba016c3dc89f480bb08ac3ae89c9013a026c02e89f113221d844928b5f022a039407c89dd0a12159a02ec9f1010201fc03e805d139226443b0892516be08ac04e809b0eba3394050851f0a3a04743ee89dd047b03946f840a18a8a339202ec05b13ea27244f88991179e1d844928b5f124e2d843dd89ed045601fc03e805d01021d74284823d070a27a418480c701be276429f853d07e20fec2e589d50fba14944ee80a106320c6c6a187a91c0a1b12050c0a1013603940828cf50ad127a611e822b0eba14244f889c913221d844928b5f013a026c181811501ca03e42b389dc93a306fc0f249c993e226443b0892717b227a44e8807f00fa020419783331de624fc4e449e9864227c44c8805b13ea2f3c3b0892516be24b45d287bb13da01fc03e8081065e0ccc1d38ef31392075c163821d03da0c7c072810301f204344ee8df10fba3d1475589d890db21b41bf49e5883e190a4e6c58f0aad26464f8805b189125662928b4a91eb07f418b48cb808a032c6df4297878a0f2c14b82c88fc31a8423b46ff9fc224ba2a7cfe90dfd152e64981f4848f1c24548423d848e1e4a04fcd1719ed024668c87a280bf14743ae405b847a3abc3cb809f0dba08f42a589e519da0cdc63989ed0dc227a402f89d90a16272416386ed0cfe08ac03f807d12861d744ea854f0122159c0728ba707620e1402d4091813e1b7411e854b13ca31cc4f684f70f2e33b437089e900be276437686eb132202444ac8be711b6182c71c8dd50db23f922a7c9d907f6142c4c8809d013601fc03e895901023bcc672832303ae045415580e501963aac45e88c117aa2e9431d821d0c2e3b1441881f880bf08ac6ac807900be2742094c5910251152e11e88f5013d08f62a789dd13e208f44f2866b0ec224bc6b0809f0df21bec37289ed0dba34944968ba5124a2d7c2a587e1139a182c3038b55012225645d4839b0f3e1d3c2b18c530c82275427c858f0d3e22ac4ec89c911963a825d4c99101221fec3ea8813115a40ec76f49cd8cd6264404889590352069c3fd87ed102631d476f86410836275434f89c911970ca44b447e18cd61d844978d61124a2d7c4c880911e16069c3fd88131dbe106c4ea858f13b2142c32ac5d507fa35ea2a7c09f047a279437786e513e203e43f0854f0ca91f8607c89f1047a27943358761125e358404f86f90c2202444ac85890b0a27544ec8b6b175209fc6a28e391d2e1f2232ac66b0ec2249c5ec8bd5013a026c048807f00fa25640408117023a195406383331de625944e481d71dd60bf43a4c4b306fa399a11ec9f1013e1b7403f807d01021f843b0892d174a08f44ee89cd0a9e232c37689ed1a4a1a4c4e480f91d6619543a448cb847a27744f8809f0dba1f843b0892516aa232c846879e919708f44ee89f1139a153c83d839713a20e6c04f87990dba1f843b0892f1ac224b444c8ba5124e264404889591c72232c65289d507f63a5c7fa84ed1e05329604f86dd0fc21d844968ba5124e2d8411589910122256421a8bf31d8e199434c89ed03da27243758969039e3b2a465c22b1196275421a8bf31d8e199434c89ed03da3f644e448cb96c22f54115807f00fa02041fd8b0d0ea61d5430986310a7e27a42e580c70fba1b14361852504d21264465908101fa03124e6c23d13ba27c404f86dd0fc21d844978d61124a2d544968ba51322024403f807d12b202042c489d501f216144ec89cd17520e443cc839b1c720c6418f8321065e0ccc0f68ef3139225a40eb8def077608725d4c3fb0ec224945aa892716c22ea429f874f0f3d2ea61fd8761124a2d5404e809b00fe01f404080c7022a0cbc1998ef31392075c839874d0f3d27364f8809f0dba1f843b089310fbe24b45d283990dda0a644f68d250d2627241948eb30786072c0eb836f139a0f861978304847b27c404f86dd0fc21d844978d61124a2d7c11e89ed0dd61bb41f089d50a96027c36e87e10ec224bc6b0892516be24b45d2822b012225642c789d90a1638e46ea8563081e1974332869903da272419482c712d2088c49cc7c911631f9402343e193da))))) (q (q (q (ReplayFast.packedGroup 6 0x19ec651901f9eca1d8a6fec51d0a42148c86f8a250a3e29443c3854914ae27546fe8a13203e438e1978308a03f1474290852321be289428f8a510f0e152452b89d51bfa037c5094e01865e0c5a6fec67b125614243ad82db064a0dc470081c9048a383480f876313fe21a4493835311860e44308861314a629546fe90e118e6197c58cc699087d275628e854914ae19ec86f8a250396275450983251632320a4eac51d0a46148449581df13fe07844c681bd0a92295c1948a8912621f7c3c982c705fe0c0c4ea45498a3a147c52890df144a1e1c2918521125614243ad9105131a15248838a13064a0dc48848a5b19920a1c14681c921c6380616d8e0d0ec627fc49381ff1c0144263c383970f3e407c4a3510783c20e2c18551058a3a147c52890df144a1e1c2918521125614246638a5b072e1e7c4a3885b179632844ff9105203e284c3b28ca38642328a80fcbcb10b60b6c1928c83203e2092882c1cb03be320c50951038e3e1ec2880c619217d08661cb8218a1ff07f45b950fd86d6065c0a550fb8746004a87cc4e10f3619943778a52a1ef1e4c879c38921d70e1c03650e588f62ae286fd0eb21ca437c4928b5521e543d63ad86c4a1e7147452d851f14a21dfc291852112561d6c3cf879b07221b741b2836d170a0e2452a814b0dde065467c8a52a1d743ac878c7bb198e43be3c790ed870e2632875c51d21ca437c4968aeb0a461484495851f0eb6295c33d86cd14aa1b1464586dd0e361c646fe8b91002633ec3d481ed06da43a60ca831ea1cb14748728a5b0a461484495826914aa09744c68cc721cf1b3452b50e58a3a148c290892b04d22954309851f14a21e0c12e90df124a2d5449388850682276c4d585091046439437a86f7131a307c3cf8a1305be1ac40ab50e58a3a148c290892b04d2295428f8a510f061e6a871c51d0cd6294c2918521125607fc34189fea1bf437c3b250e18eb61c743db84e10cc9437e28e90df064a284a86fc3210a3a148c290892b21c20c6c06f90c521bd43860fe90df865227fa86ec41b089d35a61408d68a1b7052c036819721b30e1c12e8364a1af1c143838010a1ab435431386291201435636186c905661c1477150d381aa27327ffc66b0d06280a02dc05b1ffd002e02d800a9a6f016c69b4caf80b632ba5e8c05b17a12cbe02d8b2e8027016c009401180b6004200ac05b0029379602d8de4931b016c4c64be580b62f92400c05b10012bfe02d8afe80db016c0364953832e254a868c50b200e1d92867c2f505f218ec0af84b30fdd4336348870b219710cc33150c980b627740088015002601043314ad786662b5a863c05b0bbe176c03650c58a42148c18481df0079430e0b88fb4a1830c9454550bf85b60c948038a8a82471fbc09187faa17b0c8c17a50bb8666398a770c05b002a3b8242cc05b0be217cc42c50b780b642dc2fb85f5002142e664887c905ba33d285bc05b0bee17d40098de5124142d63d88d97063d0e0e02d8382a1671a542c9846c9dcb016c3d887af17ee067c1d68ee4a163016c295806d100212342df50af80b60e241c3835f00da200424885c29dc7016c00a8ee29b7f016c18d86611b7e197a856ca7d0ec142ae26f90a98a4a171c4ac85bf214f05b47564dcd833e3732851cbfb0ad142863d18d1919f50246372809117fd3c462ed85c493c3016c4f0878d212e1e3c1c58caf070a12ec6f48a312142428c85286270f661ec447084e50e360044788819d06020c62852c6c90d860acc13550a380b642844f0878f070a1e3484b8de9146232bc25d838b131a18a436486c305661c6484c87b30bfa17dc6b150a180b627843c783850f1a425c6f48a31071632bc25d909d05721c6484fc3af2133016c0098011002a23824f0c05b0f1a425c2e482e50682383c3c3878f071632bc4c684bb148a427c531909913c24276361909d0d8d426670787b10f0e383c5b48a5d06821d3c381871b0e3242643ee8a83124e24944978b6116be358429e87b302fa1d3c2fb8f4d14a2159c76e80e9019e201c408509f80b61e3484b8e0f0f0e1e3c1c58caf0976427c3d987b109ca1c6c3ee819d174d427e02d8341213e1b2436182b321361c641d78012a13f016c1a086290c4e235484d86c705721c641d78010a13b18a484dc2b104d54266516878714c1425e02d85e1195e1e3a2aacaeb129223e444086e50aaa314a84acd410ad53c463ad819d1e21125626d83e50935049600d849504d902de3e48c910192049405b4b298d322ca2849c0fd063d424638f87b69e7f19ac63385cb0a1a1b9479f4ead832a3ab2846c19f2119423e34083fb08a542360cb85c0a11704fc1b5508784c21b12842c4310aed42061a385a4a0ff1bbc50c507b9fca286a83ccab315a540ee1d783ad1de53fd628687610c62249a279c4f307f2114a7f4c70f0f5d3f963668a189fc3091414740fb81f6020a077c0ef01053ebe03c8a0c9f27069c7544f15841a197a781c8c3128a1e92484cb5510fe1e7c3cd85a1054a133c4844ec789761272762c1d713f13abe2e385bf02da0522756c0bf02913a1e33e8d7d87f635f2742c66d0cd228f273bc05b00222f42556c50f03a22ab225bc4d3096e140a739c1a31b61397e10083169c8f06ac0b78049023538f619a836d0386083a719c2b10d8938561d68e149c3717d438c87ae9c2b) (q (ReplayFast.packedGroup 6 0x30cc85091f90b8a16fc8f191f308d202348f391fca3ff47fc3c0877d145547fe518878514e547f6300857b1d5a47ee0b58792a3c302ec8f051f98a5614b404251f78af618028f9c409081a00644c9446788ce12f420651e788b60f7420450a1a3e642848f391f521f547ce85091e723ea47cc00945718ae210fa8fac19f032e30628f9d1f30c5247a28f9c08923ce147c00d8017230e05248f0806923ba101a8f8c263039147be1d483ab0025479e8f390a1186647bc0cf90faa3df170c0a290faa3db46cc53451eb9942282a8f4c2b91c65479e850801b081630cc8ef8069002e05242e191e70b8a149430051e7802e05248f2c5c323c71eac3c651df833e065c2e151c9875e0eb400950a1a14247248ef84690116147c00b8e930aae47860b48148a3bf022c85091c90036005c203806902923a4a65fca5b14da32fc52051dd88d2155a8edca17142628646528a0e801b00343b051d9823604740b780e2a3af186432251d59496142c52b51d39492186452351d19492364452351cf944a142c51151cd88d2116c2bb51cb98a629528e4d0a1011a022c00d8017081630cc0348149076246c62f885c2a14346c485051c79432075c50251c58efa1e7a607c7f7181e41cc76dcedb14e1470e6f68768a33f1d8453550a1a142006c2058c33081201a4035846908d61a7c8d4875b233e470c60f81eaa3871e4c1ae81c9062a0c3c7dc811ca383470450f4c0f981e1e728dfca6b237e280a8e0ca79141646fe0eb9072a14346c485050df8676437a8dec33b060946ee7de8a56a373039418d4fbd94ee29a453791ad0dde3ef28daca7714d2364453751ad94d2106c51e50a1a35a0e9c00d83910cce102c619840900d6322c234846b08b61a54350872123521d6c60f879303d60d740e481ed1cfa46d485051b78efa36428dac09123671b3453350a194d229bc37790a09cfb39f420451b1a3363a4a8d7c6250eb946b61d391ab8f821e328d4d19b0b89469e19c8304a34b184c83951a394921b3452551a19eda295a8cfd19d091243da8cec5c323370d7c3c9519980361a8c20486251895465e1c4806ca32b01b48c9c4910d85422e1c1908aa323066c0ca836ca31f075c1918220a30319ac8c08cfa99cf14ac673518d83e2462e3798644a28f004c8a3518987f62f545b086d3155b2c345648543155a14ea73ecc3308161b0c25e8a731cfa11d28c3c51f1d261f1c2e24ee98ab6031c774518599e214ec2868a50a307097c364518196a21d9a8bfc2e3104545f638987b6a2f718843898bf2a2f315248bbc58520a53bc62c28ef101be155c260898d195e0c360f1830ca2a306a47a948718fca01121d0c87107413bc606f8ef09f273e4c1e451398d56198a6fdc1271bf544de1948e64a24730cc2384d8f8bee363a41dc83b166617dc2fa8e769dcb199489489589c3b1eec8834d8f8bea27725e8cf2301052d363448a3509ee1da45a68fa28cb706641b68dcd050e09b221bc4370bea196c3d587a71b1e1ff6106831f22a215d4604465b886e17d42fb865b01fa00441d690b48cb710dc2fa85f70cb61ec477283a7075a40ec19390992192199c70e465b886e17dc38f87090e26379489b9154886f196c21b87af0e121ff232dc0172286196c1d683af2271196e8a187b70cb6424a21bc4370f6e42448ab8cf922b2448c01f831e886f0eb41d787a9226e44e45e880870c4610dc18a866497a32f4489947fd97ee1ecc8b58ded07220e9c1d683af2076426489b8011120200743fe868917a545d60a28b8aa2e70df41e551718e222c2a8b7c3e30aa542162c09084a2db080418f516b875a0ebc00a516981f239e419991679bca4596100831ca2c7156c0828552a2c30ccc8ae515f8d32432a8a9d1430bee454a21bc015086e448a865c71d2195258634c8205086a2ca461186630eb645448ab8960a2bb0ebc07a831ca0531c24814515b9d16297a8acc43b0081455e07f9124a2ab3f3c48e5153a28617d4008515187ea0c7c84991252252452c01e43f5875e0fd28a7c3330096045a5f2c43d17ca0e8c1d29132a29b3484493514b887619928a4cf4b14ed451e0088015123d4516272819f0572004a8a1c0fd0a5215fa8a0c7170e2a39da89fc5f701fe0ebc0448cf90cb6448c2bf8529010544f624c90a4a2770cb46ca5139887610f40088040a26f082c31280130e3a2c9a89ac0150022004c4955133a19227d4326875b0afd44c61068b2f0afd44be120823f05120b52896c7190f6d44ae1968e5ea2531894311803ca24f08341d68316a24b1c7438f8e76a2473794293857ea24304540b381aaa23f2fbc304511d8a16113a88dc6c70d86071c13550198dee4062686c6ef0c32343280ac50b202a1d8288ccd9f0f621c3c73b51178a1a172c5c05113a226170288ac51f1832444e2df813f092201b2888c75b0d85443e295852d120d44365ad8be30b261a9a5f0c3c317c20bd26e5c3871b95442e350858d00f944263c28783144d441e3c7878d0bca32ba72bc5cb07f6395c302510583920c14137c28704dd43fe1d690909b231bbc6c889c0a1bf077c18247598cbe1d643304dfd833a067c67c49d584ca004a2a4c9d50a3a152452b867b0a3e294486f8a250f0e148c290892b0eb637f452d910514260b6c192837121fe086412281c8a20b147486f8a251bfa296c4ea854914ae) (ReplayFast.packedGroup 6 0x1f04117851f1866499c296840b00d205242e1878d23ce1494284875b207e2a5c2f887a7137a2a4435286670ec224945af91a10ace03944d049bd93ea30244bc422fa4ce40fc3c687c124ce08bc7868f5f08d2022c3e3849108d63c9c81f8a970be64ab42e086a5031a065454a49939efa1d8a138c75d134218a405c422f845e499c81f8a9704e21a8c352846908b6264c7a2878d1eba47843e08e930f4e4a7c4d080b9817200f24c9d267081630cc03485bf0b8a05244de80170be248c438d928484e308bc933903f152e375c9548f110d563d74234845b25564ab4300422fa4ce49bc81f822f0d4611a493f840b186601a491a85c4845f08bc933903f235508be933926f207e2a5c2f885ed0f8e171494989930f263d143c6816b08d21e9c93284070d564664101806b172609c419c82bb045e0c224c9d20f081610244c9806b0d321c7c16c8c0924b94af62f9929d0b854aee0a489d509ca170a95cc6c305661b224decb8f081630cc034806b0b8a3c3475689bd002e15ec4dc86010d8e02341354de78e36379a95bc1dd03914a362df84970aae3d7494692b581121ca2959c71b04b61b12958c14301053c4634c8dd70c424aa47af840724da1b0c78880690e2e066493252ada55a45f2957c2ef00d94ab63108dd716d217cc3d38c730d8a0abc4fa52ab8c42375c2bb8b330bde39dc8a086c50cca096c62452a98c42375c5c7840b186601ac3648f0d13aa4292953d25f254b0804950c333062d4a4638f82030cc949de0f18304a4c7498c8c3927d0aad498626f87c6a07f2a5c930926723ee40fc927869f00d212e493685c525261e4c4de80bf24ee2e4a8fbc75b0a3e1e34619872aa07f4984948869108b611a454b9267198e1e343c9873923ee10147a28caf25264a340ba838f092e0bbc9508601011240fa8fbd267081630cc034806b0b7e1714786911b137a02fc04691f6a5470c8418e52a18af602e4554529f8c52275436251838c52460a945c13902864a2c036529d832a050c18f81c301054a6e18f929981e200f294bc57b252b1d7407e862900794a4e2df927d0b894a467af86a9251f1c04640528d8b823d7439180bb25170bbc0415289a3c20c2a942cc3324621b1c2e282af1d5a0c7a93cca21144a49c66298a28a4c32a5c1f8866724c247fc93c85090a3e14945c7840b08121284348869f0fee1e4c5c9928524e24a1e0f68e00a50b27cc4e18a3114f229b45058a4f14b647ac8398d7b124e249446185d716be0b8c93d802ca4e349c43b0892d124a2bac5aa92831382280c7468a28a50749a43cf528186320c5c01e82071ced49e6933926f24f211a4235926724fe30cc2e2840b00d226f405d8ead1f72045a93fd1871e8a49f60cc91e0a4f710842b15279a4ce49bc54b8f5f080e17140348793137a3ab45c980bb24ef49dc354832d010208a418e52778eba193c18f5275841a0c7a939c5eb0bde15ec4ca8e771e0a2aa2938ca711b2229aa937c5bf24c630ca936cf5f080e13042df526b8dde1e82934c3971455499e2ee8b8ea4cb00440a452638b7e3d7404587c6a4c32a5c82285f30be245c492fc9dd1cee0c7a92ec2710576193c3ae525b83ae469292cd2590dca1b84533525994d21bbc537525785620ab41475255a34646848318a90a4a70ea42f88014a4a309843644a979b322a5a920c761124a2d54920879f0e9e35ea927c69f080d2a5e54b85dd249d374e2f887191ba5493e5c78a96a49b47a4130924b8d8a1b2424b872886c70d8c2e35249833639da71ace351001491e8318922a48b485465c819f0029490e01d8238a42b14ac00c8499242949065248a4f020e291a91fc17702f20c2a8edd1db143548f651191cf1af548ee5118a4f16e628426edc25f002618a46ed4c638572318a91ccead0b8d48de30786650fed48d60618148a43302341d852158b8e46760b6819702913d0e1c1830a952f2a5c8ce851f0f260e1c1c4835f1e8601b28fac6c30d8e1d6c1b185c4a3bb149490a4ddd8a5a377400850a1832e020c29685c0952f4864850923523ea2a5c3c68f5d0f560ec27aec51f0b7e17047af91e123b92a5e8509219246a47d428f808d057248bc54b8f5d010a11a422d855723c202e460c8b1d075a180291acc3323be48bc91892010b7e32e4272906b246701ac84e52319866264c00a85c508161d6c03590a4a45f0ae46f3909ca4372b7c90d85bea45b004426e90618a5a4182915c72713e93b467688a1ea45328a43728a2ca44f28bc53c8b73143948965178a1d05b60d52911ca73148229dc52d8a6d0836142c30c86df1ae5488653c8a71147e296453581070836346464d4efd85b63bf290fc0791461487659c8966a433467490c919b230d486e3e383df010d48668ce91f50a3e461c3c691e11e8a11a47af85bf0f560ec404685850c01485e7628a0ca0ff41fc50b52158bd600540088aa8a41f116c8f2c3dd087d46a619c8306a33b4794619919d0f1a1eac850920f0a5646a2909cb5516be1e7c8e5c74f0efa28ec8e58a66a42329cc30991c0a41f30cc2048469241a149429689aca41b17140a3920b955226b2904c011003947ce0089154a3cb30cc8ef90a123e647941d8520780f2481651586cd1459479661991df2406264c8f252038be216fc900c52b0a5a021a4c9c0150022264c20551fd818625c43c951f38112))) (q (q (ReplayFast.packedGroup 6 0x17cc8818014a513069c54d4369870e0da2942c261100136662ee80b19b3202c2939c5eb0bde0052927c4e50e4d48864b89288a4372cd4905d2c50f35472e50881d713f943ae3c9840321d5436659f81f49e1b3c3451d504da5221aaa786ca4914ce295454bc50b18a5119e26b84e50e8d08be2958f0d209a4ae400a40b188ce08bc3c980b1070e49ca058d0d90162119c1178a97069641843c687b90ed61db43ae91cb241548363be8e7aa3ef299c5398a3b14aa29bc92c8555189947463de8d9ea397071418b50d9a3a21e4c0588467045e2a5c6d78389070e1e3403687b90ed612e49064f8196be4a126c1c7a70f191f3639c878c81631e4c54b822f01621f346d784671b0536be64585bb24c5360e6d78d2f20c2360a697c5bb1a5d36be6d784b921e536be2e28d2786c21b223e6d1d1016111a65ea8eea81634a8c3968469243647dc0d687f708ce08bc6d78a9707e2199c86c834b0b8a3c3469382110d3e493c20484a10f2634dc1b783610e721cfc0fd8013098a17ac0588f81137e27bc5388a6b24421df41cc839b0f9a36427c0c7f70ec224b4492893111322d545af92130fbe3e04839827f118a472c3cd48c5a0fe0a9496c86ef136e1b6c1cd88c4a5b326cc192839b0fda33dc42690f983520a5a058ca7924ba02c20fdc1fb057502c63b189310fbe24945af892d15d6290453689c31316296c65f8cd31e9e314c14a80b10a95349e234921b1b5e199c3c983f106de484487c87f72386249c5ea92d90efa28646938a04a5b3470c4938bd50fee49bc83f863b03ae4ab650186ef1409436611791f708ce2a5c86c52a3a43646aa118c1fd062e08c40e4525ba4b21e6a90dccc7045e119c91a814523ee11a454b86a521b217c495350d9a1b249ca8fbc46908ce08bc54b866724360d2c8308921120e24748fb925b045e119c663921b069641848aa528598a61d4c32352738b7e170425c813f00d949be6f68d4ca4b7247c37792318efa35328fbc03d007e4a8a8f3c14506d94746233822f1546444a799c3271a9911a62338acf08ce08bc23486911ebe199c6d7869320c246bc7994f899536145c7c44f3387e23cca234c467045e11a48c38147235e4552870c4e109ca1992234c467045e36bc20584091866479c035869920c23c342df81eb235617c48aa862523a2194c4de44678a3e102c6d78467081211ac2348069186614b454b878d0eda438407181ab023d438694283189e4f28ec6b38a6e9cfb1a5420444678a5a147c1178daf152e0fc4333840b0812119c61991e700d643843c6879306de39f466391f70d3e1ce40f58f331e4e05141b681c324dd3c9e79387f7238243e65048a1d14d629c40eb83230dde1df47608d049e4f14943b089250a121d6c79384e70b720db40e1802b21f13c9e3ad8f269e67248448a890124b6247273ec22f0f261e34870851f186614b43ad8f330d861b2473e87a724613cce8d5852d21c208bc8aa86a50f26147c619875b152e3ccc93981c90462087a939c1fd0d49438628f84090d2246ac28f840b00d636bc204869903d61a448f38c330a5a08bc54b92ad21c24552915c085010e020c915523186c2170a870c75b246249cc6d990e123a149ce3ad8f3306da07242dc86530f6d499e933801ca1f32d545af856714aa296c3be90f8a4c709a41b64daf845e2a5c9399263098215448638383870636bc7a1528d9f9e2ea2939cb8f24c5499e627891ca4c7307c1175231828a17cc91851b194e232845024f3386c2098c91891b11e6547c627b841b214547468f880129e6717cc0094f278026098c10381c89cfb322c04386c325721ca2117ca97045e4b64933878d0f261dac3b687bf1cfa2e4c793840b080e147c7a292630d421a549498175251a1374036927313721804177819d201539f611792670f1a1dac3c98caf09724b8c933822f0f260e3465784b90f1a1efc3b6876b25b22a5c333840923ce11ac34a8ba71f2e039475681ed0b86171473189b90eb644448ff87f7236a39f492c91d11e66251c5f38d170c8a4b967558a52a57b4af436692be936b02344da52e38a3e4a4c2ab52e1841a0c5a96fc0b92015488e9118a4ea5bb147c94991870f8e4b6e04591e0a5b308bc3dc8c7b171e1e3296bca03127e285a96ac33106121d74969c1c112a94b462858940a59f03d473b52cd96aa2d7c9668f13239d4b367899278a5971d844928b5f14b6317c6294103862e040c18f52c9872e2882962c79f258a49a2963c9dd1cee0c72962c6ef25554b0e2bc92c189c2110295fca2d16e6286a95eca2b16e6286295dc0bf00794aae1cb8a28a50b067494252a9832a15fa942c1950b85317e62f8a4ea4df4a74937831e82f705ec036504d892e4132937c19d0b8549761928a1ea46b17042e285f10f8d44063c29100a4631edc93085c2a41f0d444328892957f09ec39b429d957e280a12ac35906aa0a7412a41398d7e097c2e1813900d92d1627b841b16892cde59b8962a07f081c18f4f7d948e290c6298a329e2332ec8fc422fa07e499c3c687c11e2208bc3ad851f18663df43649267152e4af28ccc00d02c235ea7bed267045e14b428f8f11010640fc7be91aaa00f401c3b04f7d8112022c6198a970be6170c3db819519f21c92788c22f0a3e102c0358069186614b43ad92671e221b0c36492bb21493c46933878d207e) (ReplayFast.packedGroup 6 0xa3c83881cb03ba2dac48c4363807a00fc5b7405380a61aa433380b106c62e6c799906f8a3e17749824f3394e21df45358a091b2207bc51786d3149a1df4377879b129635844a38d9313de26fc4c38bc10daa38e463a87d30fde3a644058d3d05c61f2c1fb80cf0a7d2e6e0298a6b06c629c4377877d0162282479985dd183e28740eb83230f362e6c8374f3380a629ac1b18a710dde1df450486a90cce36443cd81f103de251c4a588e910b6345c6b0906b149a1b4c50489ef137e261c224872d2636287497c81d706461b541fb8e39262a31d429c8f32a63729344f789bf130e307c2e4880104e64c5671c92858c0a1f242648e8d91563a321b1c0530d5202c49a18a0906c628bc5e08a1d195e4cec3c788010e720bbc1978307060a034c142931a86c71aa402980b126860d8c6dd819f07463b8424b87050d8e4a148fa436380a61aa405893431b760d8c1d183a50eb64c04770530b828a3e9c98a51bf970a24843138d8686c70e941d18ee1092e1c141b186c6970b18a45c251978df2108c321511589f21812771c3a507463b82746ca9b09f2069c304495fa18e44523ecc62709324c2a029c6a900a6147c2ee80b126091d2602382248b6b025404b83c880a71f6435686a90e5a199c02989e3136625ec5018a4701624d0c3b08927124a2d845ec8b550e921e7c3a6874f0f02382451485b5142e075c19391bf17120fdc1408f748e930e4493780791b7628a2029c7d90d5202c49a184490e5a199c02989fd0ec2249c492892f16c22d546b087490e9e1d443c08e0913f216d44af89f69beb0044771495f8ec224bc6b0892717b2271c4af86ad0e5a38e41928b879fee399a3a4c9c7132e257c3cd8c290df64d042e485d50bae4cec98e807904e627e45c3806c80a702c49a186ad08921cb43338e8d0ea21e0402989d712de288c2da8a1123960ca4650892717aa2f6417a8cf50e923baa2daccaf26762784400873904c216d436340538e5a1d844978d61094a014a60dc5c9100214f4303860504e6306a029c761125a2bac99a8611265e1d3c4938b611c122f54602892f1ac22e943c086ad0652014c71c8df507221e641cd91970c861724998933f89921812746d343267e3a322dac5b506d53a366508e8d124a288c5aa879f072236ea99fc611065232846a68927125a249449786fb17aa2d845d28aeb16aa3584602932f094a4cfa9a1c49109fe178426153418c0e181482487ed115212bc27c533f8f3e0e4461486110d5a11243968e8d0736014c998919709224cf627f84c2a32f4cec5068dbb9b76372c8cb533b995e1e4a998c7ed0fc60ca42e488010c0e09cc1dd80471d96073c1125175915213e26fac92516aa3c4c49887df0f464ccc37c8df49b770d9c1b2813f2661241e8898261070e2ac483889070c524c046dd917506d54cde1c8933725554ce61c8839714464cde6e59112927b189c49e533583e21bec67d533392621f7c6b4533184c201b2997c039006e191a996c6291b564c047f9836b032e004a889c8012225490637d90cf87321e725dcc49109851f66354866717721f648679240a63b01643e488ad153613e4824860aa4832814533897f136e279c1728a490ec22494497893116aa35843ef83291e2638e4515931d0f461be437d92411ad237d2920c3fd0baa49026fac7c910da37d454d531d870a0e448098ecf87c2274614289d08fb31df45dc87d914063b3c937c39125560e148098c1f10020a141f047d98efa199c37787d8a19f02c498e4bb98fee1cb43338bb913ce26dc4bf8a67143228140eb83270ec602c44938bd920de014c5244f75864e1b6c47f89030fe603340e68f3398ca0be2029c1d7064e1d8c4938bd50c760fdc259892d15d62e9403089310fbe24945aa8bd91e661be4029839b1ad23dd436d875112063a943f94053864e1fb447f86db00a63fdc16f80649eeb35a436d88ff12061fb43f9904906fa0f12799c1d7064e1d8c4938bd50c760fdc4968aeb17b23d84799875119ea433c7ba82f89773199c9378a03142e075c19386d50ec602c44938bd920de291c50b8a03064e075c5dc506f8bba403c3c980c720dd2ee63b1892516aa249c5ec897b1366278c3be92310dea1e7c1cd8bb9265703341be82fca4df1bbc3be866724dd4ca644483fea64f03f42168040a64b29a44e08a6e95db43045768c82a6471f043c753218f261244657531f8f1e0a34400531d8b1e2a1298cc61b0c852a1628f8a84a4970bcc98c8207249511862bf84610af13bee3f38efaa6372ac44904ef990d2251c1a98ef90f394c660e182f2a62f49643ce5315a18e3062989d22d15bd4bf697e9202a62317c47f4530f9c6a1e3287dc3a521f50aee1b682bb028a004a986cc8b04d2072424b86c5056e1ca2985c42d07dd4c2629585c10b7e04fc246806ca60f147c86393058b1e154a770c0111dc13fce3838ff29b7747a46dd5303979e15fa031c0151cee018a980c4970e0a1b0a97fc0df0ab54bf62498086a5f7124c00a506b94d6326c5384d998a5600540a285c6881729048188a768163366405884c1081614ac835875ca5f329ac5048aaf14394bde39287b6a5eb3ab42bf52f38b663e9a978c0850e494bbe27b8a32a48f3b84009924722694bb63088c4ca5d7186432352e9850e1b22973cc3519e1471e8e38940a58b0a1c15d52a38be2)) (q (ReplayFast.packedGroup 6 0x20cc4a38d17189a206c52c482d8bba206e28f80b11cdd1cee0ee872314e21df453586ef00a61a7c51f89ef137e261c3fb82110cce165c52683fb103620cc6c887d7128e25144748d931a2e23f43698b0d20d606bc36a84150e7620b4517473b93de26fc4c38341183e287465585d718ea210444f873a905b27a40ed8fe7105a3b5c461481b949a29c451f8a6b13de26fc4c382110b92200413988c510362b5452c48c587f61df43fb8107181e251c4a28d931a2e1b4c29d89c1155a06bc7f3481b872242ea391c1dd00a6199c39191ff24351c8e34f82110e5a199c391851f0bba02c460f8793201e0dbc87980c709421d84492892f12622d546b087df094a206c5338a170efa1b543cf879b07321bd496c481b8ec224bc6b084a512621f7c4928b55124e2f644198a19064a3ba44b287510f3e1e6c61488c48e471fdc39187610e5a249c4928b55195a206c4f189b312f6299c523877d11fd206e4928b55195a24bc6b0892d15d6249c5ea8833180a4cbc4f38a4910362daa656ca39106628ea391c5c90bc22004139872293d30b6c0e88aad195a230a47fc6d30f361e7c36a86f70dea49bc50b8aad0bae0e6c67b481b84fe307c50c8e970db62ab448185d70fe51c8e3b087f70e451cee7d284828e4724bc6b0892516aa24b4575892716c22f5439d8c05265e12944198a3b14923a5c1fd8b6b155a150c0e5872314311cee5b089e3136625ec51c8a67148e1b4c1fd8b6b155a150c0e58a170e47031c7a1427189e21f9498e41dd80a61a7c39686670d5a02c40ee8a6b147e18441388723145e1e0439d8daf128e25144a58d1710ce35847998a1d05b6209428488ff149a1e4c5c9878d201e0e5c77e873902ea0484036881b05de248405c89e891ff23a447f8b0c9e6702c499c933a91ff09fc4df898705b607444128e9911fe3a5c36d4daf8e464d4239dc5dd1b5e2932391c0b10f9a1c8c2488bb920c21cec8df47238f9a43da138c0530d3e077451f8a6b0e4629341388a2f0f0236bc9a88947128a2f9c4338a9714b214942e085bf0242124499d8a1d072e3bf26d7c3fb13de261c356872d0b9220041398f13128e252c6c98d610a863a5c30381591ccd09c67f993491002444c56f875b266e24820eec05304e207723e6c8010b5e241a138c69f0cce3ccc1388a390f9a2cd451447cd92f6278c05886ad0e5a199c60f8a170ec2249c492892f17aa2d845aa8d6126c21d443e68a470f26403c1b78325018e264a3e6c74d1d2e4d6a138c6670d3e3ccc05886110f9a147c3c9878d201e0dbc39e81750ec224b44928aeb16aa206c5dc933b00da0e1c9aa82710ea20c9477442718f3e0e4413847cd8c221ab434f872d0cce1f346d7874f0f02259c4e78a2114460fec5b5919926ba35ea6d7c69f0f9a199c3b0892516aa419c9a547cd8c22199c79980b10ec2249c4968925125e2f545b08aeb16aa2d7c6b084a526c21d3c3e68f7d0a4a17bc99891951b5e1c1c86b927312454656248881b20c2248a6d7cdbb23ea1264491922d04ce43cc83847cda6c21d3c3338c050c221ab43968e0926b64d943d183911b5e1f346dd8dcb00d212449b49194a6cb1b749b2806900d612448ca8b0126d341843138918a6cb36ec8fa819f09324cc49b2535b95b62c342eb935aa6cb067c48c83a324594d86058879f072236ec99cc49109861cf43c64f338b9220042ee85ad0b5e1d84493892d124a24bc5ea8b6115d62d546b0890726d21e6c3cf86dd0d864aac3078c05265e4d92483c38704c20daa0eec0530e461a7c3338f3303ba1d844928b5526ae241c3ad910f266f1e3413487390d890776333869f0e463ccc356872d0c221d844938925125e2f545af8d61180a129499b874f0f0207745108a2307f62dac74b936083bb1a7c391878d0e72077299bc761124a2d7c5aa89270c223ccc3cd879f0dba077499b875b0a12149436187931efa230c24892c9195e2a5c1fd8b6b14260bb400653378ec224945af8b550f361b743cf81dd2672419e3b0892516aa1e7c3cd86fb185224bc6b08611125a2bac997892717aa30147898a2116d609fc83341dd8c22339c0ee8adf170a1424292892b18a62462799c5c90ec2249c4928b6116aa3ccc51c8a4707f62b6c6bd879f0a124cda799c761125e35844928b55125a2bac4938b6117aa17243088c05265e3ccc9b293698f024d9e5108adb14454d9640082730f361e7c61486fb25923c4c833c4a514463a5c71c90669ff32f544618ff90c754d261688ff3070e4d229b1c371064a0f0a5cdc8010bc22e6a391c0b10a3e177460c85bf0f26339c3c6900f09221ce4391928b070e47829b0d19926b54d7e51282db14253cce4008f3303b94d7625a935b84fe399a5cdccaf268107767f99113070e0b4413081dd173641c449153598162154a9abcf1314514d567898a0ca6a7026404989db0836115a9a8cf13145d4d3e10089dc87b710541ed534d928a3c4a9a5cf1314452cd659a8f12955b0fec5ea8b61155932ae2a1853b019a32aa9a4c26120e2077449053478a3e154a9a2c38124ed4d060f191a6a66318a49809331002544f600d862722794cc6383929e9037189c24c881b07dd07760ee825f051d4c760228458a637124464552f983a23b2a845d08b24a312443644ff38c4e12649808ff31b31422e845806c9e671d6c2d892509737) (ReplayFast.packedGroup 6 0x320c0ea81d11df31b5c6554ed7a526403a70bce1708493a7e3ab8ea49d1f142c6674e2f84c241c2667c7810366333a483c6cd14d106ce3c08e2e816b014c05a8a9100a602d44838667036646cc02987c11d3e241c05a92590cce06cc7f290c1124a2d543d0878d0bc243cc2a5c6cd14550a6e28f93048433292430282a11c721e8c1cc8ea88367496450d8a6f064a48c205ac90700a61a94108821914d629d474f836f0f823a3c3728611143a26fc4c38a2f0f020e5c16d87a1128e251468b882510ce2ffc49d83d5244a0d4c05a81b30536152a747d0f30bc21e32746c51f1399086602987c104321e32656c49121e5086648380530d461a9433385dd100232b474f836f070e0a2c1998ed7009208e40f68219128e345c5e58bff0ec6323e1928a1684333b5c10c8c8f0f4228a2647c1ed191e2ffa10cced70dca1bb43758ed31d1a0c944f189b312f6291c514860f0ec61e0416d82191d1e249c0ee88c30362406a76bcb3514593a7e02993229d1b1b743728ed30d8a28a419282450f020dc416d82189ae31e041cb837105b63be2656c0530f824c7a483c0530d4a1f045cd878c905f1f043fa482d8a4a1fe404e8e630bd617bc45b47f5a12e1e3239fc1e300d90f6e176863a83f709a40e441db8c52072202dc16f02e20c1a029c05303f61a7c5208a7914da199c02d851f0bba1e4c1b780b10ec224945af81db143e4974774875718a620b452d41db80b61774058851f25fd016e02981fb0d3e29041088a6d0c2229e44e1898b13e6199c52783fb16d61d84496892f1132358471c8e9704fe31d43f787e700b6287c0e88e99001a032c82b405b80a629b430881fb0d3e290453c8a4f0cce1d84493872d125e358474b8b6b04fe262c4f98e390fe6240c36d86ad0fde20bc63a881910ce08442cb82e500b6076c51883db23fe336c67441fb8d5202c4837805314da29e450583290cce1aa43b1892717b207ec518921f127e0f6c7998a7323fe1b4c39f43db80a629b430883db1ae107ee0298a790d52282c19486670ec624bc6b08a4f1c7229b4308892701622f644e1898b13e61cb402d8a1f2382075c25983f70fea1ab40fd8f7507224cca3faca791416184433391c109660ca43b1892717b2262c4f98a730fea1b5465687ee83f74d0c6dd405b83f60e1460f88010b5e241c02d4d9181560342626c511019d2a962c7905293d331d448fce9922fe2aca39ec40f180509c60f281c1037e422a0fdc05314da184462681fb07b628c41b78a790cce1cf450f925d05b638343b189931416249c0638bd901623fdc8078a31143e199c92e8763124e2f64641869f14822d845ea89c3131627cc3968a4f123e1ab413885d526b627a248fca3105b6270c4c589f323fe29cc461853523111cf60298a6d0c2231340fd83db071a02c439e851f1832403c75691e10602423418c473d989a32bc0298a6d0c2207ec1ed80b10f1a1cf4261838d09423ccc53991ff05ca28c453c86670e7e29045e792cb0a4a4bd42e0473f8cce293c3b0892716c218444e1898b13e61a7c50586d5154a175c63a87ef10121cfc83981cf1d3214fc46182e3019d1cfe1fb853311860b8c1708ab287b729e42e485dd0bc22004657827304e107ee626805314da0f6c6268389070e42c4029880115be247c87980b10a3e306498385bf0f1a0d841af81450d52122439c873f03f6451a1edd0f307120e1c858880115be247c98d8a79070a49741ed4c4d989a1e4c6b8c053146229b43088a790b9217744008a4f04e609c474f86d31d1a2a96333876112621f7c4978d61125a2bac4e1898b13e61cb4224869f14160ca48c68d911b5e06a41ba860d154a0f12138c667149e1d844968899124e2f645b08a311386262c4f98a1f24ba487c1b882db159224fc6418ea70d3e35c40ea81d114823fe41388caa9d3f29e41398a6d0cce293c3b0892f1ac2249c5b085c90c22262c4f9872d1d3e0ff483985430396031c8714e9f9c72399a552c395154931360298c4d00b61e4a1edca1f0cce29cc53c8763124e1b545ec86111386262c4f98a4f0da61fd42eb8c750fde32b434f8a4107f62dac96581d11d32003429280cb0b7e2acc23c83da995b287c4e1898b141648440eb83f70a72073417c82df0f951fd653c8a730cce1d8c49386d3143e1b544978d61125a2bac5ec86111386262c4f9872d0fe9016e0298a7314da184453c89c3131627cc39686670b9217742f08801149e09cc3b08927125a24bc5ec8aeb1ac21b4c02d8a1f24ba1fd68c48a410d3e282c0eb918d1b224cac6d7405b8fea0dac142832f00b51fd60298a6d0682293c1398a790cce1d844978d610da60b94656861102421fd4746d3410d511fd6333876112621f7c4978d61125a2bac13989c3131627cc39684490d3e282c194918d1b2236bc0d487f5078a031c1c883829b5f1f247464d918de24c543214cad931627cc71c886c989b32b44008c4d0e721e3a6b8c7510cce287c92e8763124e2d845ec8adb05ea29040eb869f141533a600282e103620d4c1ac8395026532b656f8ce7123e09a49964c4d84c23fcc1779071123d303e4f4863a955b077447949c185620d9a47fc2db104523162df8ce90b85206e0638cd68e7709641b2472383ae0c9c6b881dd97aa2f6474f88c280a7199c029869f03ba1fdc3918a6b147e29c4377873b0bba)))) (q (q (q (ReplayFast.packedGroup 6 0x199c03181510d4a177490280530f6e0e443d7878b011602c42f188010d461d74688862b0292071c0e085c7051e12dc26d82bd046e11bc3b08927124a24c45b08bd910ce1f7c11889e9064a1b3450d49e98f6e0e4411887850b1227a2118d3631431054603186a500a6054438d8719046226263fa87a9131140b63c9933b071a3f0624888c493130cb491642318cce014c0a887190e363f044c4852d0a561d6c09cc71b0e321e343c987a91726268473b803d027208c24c4c51f0ec2249c5ec852d0a4a14ac3ad85c9100216c4364918312b60a1c470808310e6469c779898919053f060a88fc10b7e1aec3ae4fc197363f027f0c4ef0c093f0640085dd0b92014c0a8871b0e32018c35186671f8241bc3c7828715623f82589c3c3078a0a4c0bf8b129fc31d844938bd916c21ecc1d7903b2392004497a90989f83054402987a90bc609ae135875c93131d844938b61002a491c89a88c700622622135c6bb247226820a8c05302a209ac3db4c19a3264cea135cc190eb60eb41d7826a997b184450b426b8f261b1485589d5050e09aa60cc75b0b621b0a0a8c05302a21fd43f587b715420eb41d788b71cee2dba4f4c5c90f5e1edc3c5839113d11f665148a23144a1844868415180a6018c3518cbd12621f7c493886702a2249460c86670f5e1edc1c883ad075e1f647e085c11542048481d8efd21313f061c8886717b22d842e488010bc61e2c90a82731bb606ac7e089e906420c945088a13122a335c02480f120b927a613985b51fc2285c4cd8a1112c6284c308850b19e240048688e0907ee27a27f0c2db19060dc49b181cb06a60af47f04fc196c2259c4cf89cf1446283491e91cf1c122b247cd8325205a3f020a8c0531832018c35186670f5e1edc1d683af0fb205443f593210b7d1fae400878b268105463db83af075a0e4449887df124a2d7c4938bd90e9e1ab43cb859725961fac2e08ce71542377481d8b8b24ca004c89a801d118e00c4439892319060c949b18151164207440ec8e8125b30b0470547eb8f6e0ebc1d68391124e2f645b085c910021fac90a827325b240ec00892f5a26a320c92388c7006221cc4c4c98912454b6649388670ea21d3c24b80870b8e1b1c0518121048a0d444938b6106e20dd44e58a1112c6382429e87ef1012033a8e6c37114351f668e687d908c203f473b80870c5234ea965cbd916c21d443a78967139e288c5068789064a38247fb8ea50fa5306628f85dd183148869108f110b86137c392528b811602243924c4f945228b45108a25189e28aa93cc5c723064ac2939c61911fd49be79c831aa463350c2b1506fa0de1eca855c7191bb141be15c852520de118457f90ab1ced48b696380f51341486e0c8819b023930662df84911832339c9458f5d9eba419a908cff30f61435e3dd8c7a82cf06340b39264a0a712ec2e350459832403c0cb91e080c7018c0299053208a45c442c505380c6014c3dd8ff2a0370ac436385ad0f193fe63dd90529fe70ebc1d693111dc13f9e1d68ee091ff1e1447f49e985c227a214fc9e326a6274a031c0531ff2018c14f85f10be60e9c88c90b49b5f17246634723998e20041c38cc8853f014c80d806380a63fe47f3806308921a7c7f985f10be617b43338cc70ec2249c5ec8c7b0fee1cb42e4880104e631446d790d71bda0a7c3c28722a1af3bcc82bc3ad22e11c8e16d872321a2415a391c2db14861c8c4ff429f94320a7c5024daf8ec224bc6b084a5124a2d7c4968aeb0fee259c4cf8a291456289491e8a23239e27e471c83fd164246346d75057927e27f27f9c0531ff22bc40318ff31fce331c4008c5104e61a7c63d86670ec2249c5ec87f70f5e411436e87110722415c86b87852163286449f8a04a0af37b43b089310fbe24945af892d15d6249c5b08967133e28a44e78a2b144a426451191cf13f22834800817d164246347b08e0a9fe714947f9846126224114388924880c7014c7fc86670ec224b457586a900c642c42f885f321aa415a8e0ca33146a283c28588fea37f262464151959452289451091cf18a546263a7878524f1435636e87111716004c0088015226a4bb448c50b180a63fe463d86670ec2249c5b08fe70fee331c2e48801216209cc62890d721a945fe5238a4325da28ca86bccc71002314449293110f5e411438890d70a12208c16d903aa1af178c2f083af199b499400a8ccca1ab259c4cf8a0d139e28ac5109189144542c69b3878514922b6c51d40638a4a17b47f99311208a1c4483780629f132f6416d832506e23a04461903d1f1141be2f6819b032e41bc2e3508b86e20c9416d8ee8a0df1184981506b970a0212833c51f0b8247842ad4fe79fce1a7c02987031ff24c4482bccc71002178416885010e8d414e38187ae9ff31eec029422f8c4e12641174fe79fce014c33391c3124e2f647fc8801198d1fae31487eb0d85406e1d390449ff3014c3818ff90f764c443d787b10be6406c2d68cc6a03748bc7798011213224fc86a4ff980a61c0c13086c50d8e0e9c69790449fe717b43d7493d8a5624f27f3c0531eeb1eec3fa4e358022248a05ac0f30079023e0478ab280a702d40298a790d461f043fa925d016238d2799c0cb03a938d671a906f149d38d63c68a7714da1fd450f90c1124e2f645b089c3131627cc2e488011c6a214c1398a311d4e) (ReplayFast.packedGroup 6 0x326c6fc836309be46742e3875b02a23b2a64dc80105721c6490a878f1bb627740088975051a490a480c46102721ee44808df70d4d0d8e06183629203326c09c84611abe1ee43d982b90d363fe45788cc906de24021b1c0190a5a0d8c2e349018fee40ec1d7916b239239dc84c80111246402c16d891912020c8468a4c9b8272118462cc7b9212e326207ec0fd2015303e5168a7714d2292c3c086111f79118609c8d0f0272118435083351ae2326c3338c0f1452291c5368a531472142c1fd84f71fda3c4a607c6670c22272452d8a4118be293c20d83fb09ee35f4851889301ca2c4462c8cbe93931844372855520f23a3c36c86d707f613dc4e48a2512e6276c4d587810f42251c4a288e9181d41e65098e05141d3a3e5108e8f146915565198a430aaa45fa230cd710e5a326c09c86670d4e1124834852508c2161c07e826b0aee0f9426d80411a7618a498a50699e5a3ebe03c8a289e5b184491d8faf00f2487c4b389cf144a473c4cf89f9242e1b941638d730842108c7968cdb058e0c8c83c85d70baa41a283cc2c7064618449688e5b07fa41a683c8be10db241a283cc2df05ba41e2796c3230b9220049688e5b04e60ff43f787e71026011c1128837106a2d845aa8b5f15920a840748eaa9ae3326c09c8d710d421a745258a1b14d218445168a770f020b6c09c85971f7a157c7964fbd94ae46b488e4d71993604e47de8a2914d2291c5368a03142e0b6c34d8a3925ae0dc4191885b1a2a183c6b887f69f7b4c8c7de51df9ee214ea7decc9b02723ef434d8a2d14ee286c50391d50f0238863088e209f7b04e435387bf19361e342e48fbca37f287c5208a0b18be337a7dec079144a288c56a8a20993704e498286670662326c5148a69148e29b43c083971f7a1a848df8a3914a61e7c1fd84f70a163fb64a3894b1b26225c5f38d610a7e1164755860b018e010c7f64fbd993604e49828a69249646ca64dc13919361a849828667237e3ef48ef87f70d9a47da8efcfbd193646fc09c86a10fea1fac673840902721fd43f5833b0d42199c8ef9325144a288c7028a20a3bf184452d8a4118be293c1fd841b09ee428c60680e5195e0e345d3849123bd4c9630887f50fd64c1437287a1128e345c32281ed162a3e5c0cd83b1011a14145dccbb926753ef664d91bf02720cec3508fbca37f04e435090a70ed61fd27dec61102724c145258a3d0cce475452b91ad181a46fc657838d0bc2477c2488fbca3bf477c4625315893a01a42f08ead0b81326e98a813926464c8464d53239a1e04e2990d3052596152c7a587f70cce1e844a38be71a2e19140f68b1501ca1b3498fca491d56295264dc139262a4c143538667145a29dc5258a6f24b21e844a38be71a2e4c9464d81ed081e2c5498f85250b0e15da98fc0e51d56295a98ac1392497492c982c7bf0fe94c0e0658fd6a5f3074458952f58836155449d52f1a57e29da95ac08b25694b2e92c86df14e5310662086429f7b295c8ea8fbc88bb345c5f3845d14854ade01e8b14a56302e44aa52a587f62902939c3af1b2e39dc58a51bf974e03948df524ba4421d6c9258b151f2e066c932d1e907611dc60e58770a48f147c910523d93fe284c19182db1a2930361fd8307060a031c0e58c0ca47306f401f4c5d88363172853c525214e15e2910c3310bfa4b543ae900b0c4e02e28dfcfb303da0c5a853c577179e09aa83fca5b0dde29524f4d07f143d262651d86ef148109be52486ef149d09ae2df90a70b8d05460fe92b704de1e3a09cc15100c62a440a889e900c61a9402987190e3609ac3ad852b0a5a248484689890271423640085b12305268667392b10b8109ae0a889e900a61c6c38c8ee100c61a944d0815113d2014c031826b0d4926862e0908d032a2682135c5e30e361c6477083af04d527a60a8806314ea27a478d4fe7819a3cca4f4c15100a63f9c4f4849722213f9e02991bf1542054402989e993d23f9a8dfc80102a2014c8df8dd9256627a477051bf90020bbc2f1815100a6018c35186a50c4e2484882c9e9199a3b840d584970b8e0ccc07891e11b693f9e7f387b69c27384c52c505d94d24754537927314352e6e6418a1886c7137c24e4237945228b45108a2b1faa2892118c5dd20cd054603186a502a2014c33382370a5a149428f852b0a121d6c5cd8363251608c476581df24413b2e296852b24024bc2118c761124a1fdc90291bf0ec224c43ef892516be249c5ec8b6114ce279c4db897f1432292452a891d05b608c41928e81164206b41c98ff71d950d8e284851f0a4a14b429587b7072241746668363065a1d6c0ef81fd22094176902907b0ec224943fb88ff04612e6e2e4905d100108de0318151046e1a945cd85bf09be37e495287249737018c35286a302a2199c2e485dd10022e6c82ed25520de1d844938bd916c224943fb920520ba46fe36691bea45b0a547c451bfa3aa23fc50d505d804e279c4db8a19149246fc52a4b9b81f21182118c2db0ec224c43ef892516be249c5ec8b6114de299c4f389b712fe292452a82310a160c94641827916420b0474092f8846f0544029905d046e018c5cd86a4a0df0e2c9a0423782a2014c11b905d8b8227a48fe423780a608dc666c3ad0f6d08de2f185e102a2014c11b8ccd13d30ebc3db42378bc608dc249c08b0032124c0a485c6846f)) (q (ReplayFast.packedGroup 6 0xfec7438fd1112a2f545b08b0d0a7e032c0b082f1090d30862cb88cb145e30844274f878a1a3e1a0a7c017029d2c3e3bf8b0e81fb005c07e51058bba4412899c5ef23b9434e04a90d28ffb0eb43fe465b833e196a890c66d25d93bc619c8ef0a05f0b7c8174ff38e5a3fca5fbc7130c422da45fb87af0bee47a44fa40658cde01927c4c0371f113e1e0118f8680532eac0144e8f812a3a3a484c77f121102de76180b69cab1e0c72a50dba3c244825a6c3291699395e2858e56829f436c0a741f7884607da316c7810c59441693f8ddca1f3065c94e50d3804245423fec71f0ff9396e73b91328cb7022432d461d8bae396a0f9c61d03e542a615c9272a14f19bc99a438380d60e0a2a8c55125b942860cf90a0a147189c922509f8c324632842d14f02313bc628e8ef089e719f4279506b8b96181282dc5ed215140be288902e905b0cbc41650238e3641aa7f9c63d25953ebe90a8ce69e67067c9294f2d8a46434a66ac62519a93c9e28e90849e23157c8bc41cd864e0732597c20d165d37762ee934696c71d6c788457189c215c2092c08d02492ce63e48c75153607cc5594ab798ea49ec5594a7b872a069c81149e59506249c5ec8c83064a24c43ef8e81125a2bac16d867106e2264c06680cb1356276c4b98ac3092719c47fb81d10dae382c63a86e713ca2aca1a2c095012e0f2a0b3cb7b12621f7c4968aeb124e0c941b889a713ae25bc5238a4923a61e1453d8ab7084648b2071c345119604e42cb8a6b149a296450e884f05b60dc44a780e302ce184459c4167819a175c5b140e3943a0c841918a0900923b2c071852d01e20c6418d83af075a22dc6ee87190bc64412071c9210c4e14ac67384990bc620042e3826b01c6124c95981671b693b2e47a81fd075a44ba747c1a7246137e60d3860683e71ba40f9864496731ab42cb885f94ea0dc416d8a4d14b2142c53589ef137e261c53e848701960bdc42e885710be2f645758b5f16da21dc5908e810db22b0c730448786e2142c243885d10ae217c5ec8aeb16be2db443b8b211c123a0436c8c750fda2b0e37482950c89121e1b882db0a160bdc56181d903a23ccc36b837118ea1f2444f8ab30842121c43c8e81167223e43238643052a35163738a9a967322042b1448788422f9c4108b21090d253e4658a90811f032c2858e091fee0744799805918ea229c047434591961cb41a28ff91672259c4e78a29145e288c51291cf141a28c45bd8325124e24944978b6117b22d545af8d610ac638e45c3894f0ea20b7416f879f0736350a4a7c9cf12ce1ab44a74b8787321bec3d14b3991960d147fc872d0b2e213c5c38b39142e287c4738f1296731ab416d83250eca249c4928b6117b22d5459c8ea71e2627cc62f894e995318445364b879422293c7b28b7a909f261c4df8a6b149a296450e8a790a160b6c1b88781072e3c4c4a3894512962f9c41288671ac23aac30d861d244a38e47768e4b1c610d164658345145228bc5158a0d16f624945aa883314621eec57887af20ca1c4484f4345970e1cb42cb8ca9142e258c4cd8a1914261e1430c850b1a2a287c03c89e9072e08443d08d3d128e25144a682e105c62f9c47e87df1d56158c211842119220024408884f114e03a42418075034e092c1a282c9078d3456578903b20c932a665482db06e20c943b2892717b2320c17b8ea50eca249c5ec8b3916c20b6c68a8a5313b626ac52a87850c32230c29a85371fee07443698caa9a2b1d944938bd916722d8416d872d0a1634543c289e7129d34563fb90d09953232c5358a59143a29c428582db0f0a18644618945184249ac53c4c219196303e3dd8ff320c92e1e4658a4d142229248e98b7b05b61e1449388c314862dec4938bd905b60dc419282f7134e25bc396851716f6249c5ec8c8312621f7c1b882db064a38347fb81d11952201442690f901a1253e7048b86919704e4465894f0b16429a4a7c5871e5d232e7478ecb1bf2253c610813911961fd482d8ce70f261024657838d17721244462808b0a09232e6078b83139228a44bd89b3148e285c9558a390f02142c6a2879f09ee0fec33e89471b26225c5f38f9d0a7e11647a788ca93933a144e44c0f981e286a610c139184211246fc8e8f027234549788faf0cd23cb24a7cdf91d1e296c5278a6d14ee253c6bece051481253e09c8c211bf23a3c53b8139243e345452084f714b629b420d8673067e317c527861107f635f4851889301ca2c444a74ecb9d1e37e409c8ecb01d60cfc19e92069d973a3c6fc8139066e1de42c9917f23da47fc8fb8f6d23fe47dc765850b0d9a3c9a8fbca2d23aa295c51e919d872e3172316c3970f4218b477e517f94da29dc5208673244544763fb88c29363103c4d8509780d64cea83cc79302d60e3a82dc33d0f1620043f58779060a0c1c0f0810520153fb64a38d9302a13ef62c38579264e15da5c1ca5317062722607ca2d05b6303a765ca47149e09bc74285549d1f04e463c4df98f7204e47164ddb903204ca654c51719511176372867308b935c695c895b0d9130862c98c209a2b164c03e446d881e13a42364c9b8396416a574c3af226924067898461836625121b1c58b00f905463ab8ae9060d04e609c81510a3e31ec2ee876b26b10546230890102721ee43c68139066a1ee43d983af0d3a357c15c85e11002) (ReplayFast.packedGroup 6 0x2f9c31d8e0900523aac1fb80cb01ca42e43f28337008e0c6c0f6918e9c6b35042aa861d14d218444f589830a16084471a88db1b7a46b47428a3d0ac60fec74b88bd11822f5444c8b0d08aa09fc7a94e358a162f9c62988899b7a28f22aacd411c62290c523896f13ae269c5278a4b0cd21b942aa84491b7a27f48e58323058e1b6444388791222251c39b82a1170e3aa40d49172910f1b9436c86d7058e0c8c334861111d220e468b863b00c224ec8cb8f61079e0ffc44388890fda2acc02c839b05be0df45f04e318ebe038c6e9c7b9261d34466888f229b9300e401a80371f65356e6ad8147204936f62c98db98d4201f26adc71b04ce408c31384990d951dbe308850b0cd235cc21188db128e37545c382a10edd35063af80e3197f1efc9874c2f863238f418f4b838f361b745c24ab19d1e181a490c627168d134e7f382f487af164c7a04249996614f2071c3d7145e29ac071861114b229e45358a4d0a161e041cb8f13128a251c5f385631d56252c6b08e39129a1f7c6c985970842219c526850b137e27bc4c38e0911860b8c1708ab30f9631d440e83731dda0d5c13a8249078e069c6a140e387ae29ac30880e285ff0bfc3c940e387ae134c0718a1d145e1e1453889e1185e0f5c0718a1d065e24822d6c5ad1bce2002490c921197e2e0c3fa88010f160c144e881e115624b7a65fc30912aa0c1c4e8862924a232ba490c7f50fd62482269c3d701c628747ba8a910fea134c617c7ab10b2217e197912b06323c1495891f91a45134e07183d714d628747ba8a5915220cbc3fa8a4d09a6217c2e48b83a05a0ebc4dac0f50631248667389b5170647842e085c30a5a125c49091c925012e0e8a783af11e926d6184830703be0e34657914f1f81217e51782e105c61fd44df8987149a26d40a88cd7071a32bc1c5878b018e124442f8309118a42248ae49b58a1622bc5b08b5f11b23aac2b18df9084238ea42fc15119ae0e3465780c709220c2446281df229d134e2858827089e22046b0840f1d56039418d8319056a0ebc3d489dd1ba6134c27491111b7a1812427ce39019d0f5e46580e3109e184446580e307ae213e5238a531452285c42789b514da2c245c1484f98b2285a1ebc8cb01c60f5c5128a0d14464c14516884f136a28c45848f97174e07b40728eab11822bac5ff484f919617c42f99099075a3e5c15b840d8f721ec21ebc8cb01c6213c206885f136a2c246178a1314b60f5c52b4c2f9196217c4da8b09081a26e46a08cbf00f20cc47cb8ba7041e07140e18c2f020a1de43629320997f103442f88cb136a2c246a08d5b1f2e2e9c0f680e50a16159c4608be715d6251c7899037148219cc65f4d5b936a2c2419a8a1f072e4d544a38be71d56039418e81ed0121350650d8a7717072e9c3c083970f3e240607287c490bf103446589010f72217a480c7b90fea142c2f885f30f723bcc70a8df71b91217e3fa8a1286770cec6dc440d881a4c146ad440d919617cc2f8840d157a39dc4ee8b14881b3bcc81d840c909f232c0718a1118b24c144da8b091496293c1ebc397012206e60f68f9681c706e453586110372293452c8a2f01c6165c172884f07ae29d430e8859052224043c2885f06420c8c50483ad1cbd2406517837105b629642858a6b137e27bc4c382e51c26209c227886916da22042118eab090e2a6c1ca818524490f5e42c87110f76484211bd01b22e106e60718597046e1d343a987550c2226cc523897b14a628a41b8890114da4aac789861d128e25145f388671d56158c1aa835307ae392c77681b91c6124062f885f30f722e2c70a87f6846f038c11b8a53148e142c5148b83120229b25c1c5f30be22e2c55e8a690f722e2c3668e1514cd2af61d6840c92e3030c4b849c98022005471a440d8f7a1c443d8423781c60b9455e840d046e28c45168a23144a27247028669206e41a211bc5f10be61ee484c8df71c5a38548ca86671a8208da22ec5c9193110360718abd081a0b9422e8079206e435452b8b8314b5435628589011afa29da81bc59300921a846f18601033a064c6d8445d81c62af420685f10be6117452b87b9226a38547b6445d85b60cdc3dc8df71c5a1a9c22e903718623f4281bc50b12320eb470a820114760c743c280e5118622f4755491980220054009891888bb40dc51e440d9496103452783971e26251c4a6845d0fbe28cc7268593066e368c4fe440d8f7217c46fb84450d9a2924206878c9c6b004c491440d8be617c42f085ad100210346f39183127a38d280bc6a1202d2af655e8a2514461efc6fb8a21206f30c456a4abd957a40da6add17900f12af6071917f05ca356c8bc8abd146a0dc491e4abda2fe17c42f987bd157a1e342e485e110022b5428089fb199224fc145885d0e8e2bac86a4c1b9c12306a8bfd17f206f1efc172903700f145fe2f985f10f7e25bc52189d705b6356c519841b0cda45e44fe893f0646217442b8bd915d60ef443b878d199243546018e810b5a2004143917f0d8e29228bfc78522a2113c28b86f11a4945e63df90369ab71a6c2c98d5aa2a31454210844ea29f339c490852d134130861ca8efc81c7232c535861101c5253e06685d70a79121e70486d90f923a84178c0cd0a79038e4658a6b14b228bc17280e3147e106c2cb8a4d0a1626fc4f78987184229d44a786730d5a))) (q (q (ReplayFast.packedGroup 6 0x198432e82b70e4d07ae10381eb04e3188413885e11aba44ca138c20715be44ca0f5c8cb03d509663708a4883d745c41038adf1a4e09c434a875d0a5648ac104872704b22d8c1b28387202607aa104c65f0412070c8f390c884e3081c6938adf0a0a1d74295843f081248ac8b9872704e216f481151738cca26f40e191e6a2e3453c1034d279b7612443c98d270b85453e19a8d94a2671894873c6232519437e3308d970cb9435626f84db0cb941a632f84e30cc1232e46588009313262451c4dd3866a343a246c48d0985232e979875c85070b4c141828b06c909c61b6825995be098c12c93090109081e13882070bda374c465503792fe26dc4f38ab8a063010401e857ea05b126495c502b9dfa4be41a94de181f20cdc6f08e62859f0b3c1008240840f081c1388f3b8f7e30ea4e0c9c106d5084e33486d70c2213dc77d83fb161a2afc22c860b0426434a281c47508e612f42814e5f867a03aa416c6110c760fc45dc457386e221e446d8e8107863a5c71c8dc4840f09c42b9882d0b0e081a416c2710b1615cc025882d04e134ae510903313f120b641680f9066e03f48ec4c598b0e36e22b9c2710b160cd462c857323fe09c429287790fee4524333925923da496c4a38d171a5515ce13885730b0e36e4103cc591196397c2c3852501f20cdc2bd831b01fa10b4103803e8ae709c42b986a71e7515ce1388c59119617bc2f58335205615cc9a7831aa05709c462c88cb0bd6149472f80f922da15ec15882b9179e24143654ec78b8e3b1c2e0502588e60f8c6f74d4b9a9640ca72fc5eb0bde004c8994d0f8746397a62cc2711a1e09c419f80eb0d423162811c793098643ca7fdc28d03d53f062928577179e16fa7a9c3a3225d2f5e07c8bd69a1f343c07c83371cc617ac87d900a9c5f161c3b9c6a10ee5378645b831a9a0300f401f831a98b3162c2928d0f01f234ec2f589050af51f166f089d08aab1f1441942718ebe038c2aa8c5904e2340452a8555260a439a680c5550ebe038c6808f530c4e38ba680d3050c52408a138c555260a09c262cc385205509c6138875f01c615541c28c1f10020784662427184e231643af80e30aaa3f048d18c1f0b921d6c198900b25aa03946804c598ebe038c62c85549f8315547e08ffaa03749643d14ffb86621d74805852b25613f063af80e318b30e147fd91bc84e3155498282709763142c5d842718aaa31643af80e30aaa09c431386291c5d3d2e4e881e5051a41c2717c3851f8238bc7a542718ebe038c80d930d0ebe038c2aa901b03be0784138502384d20e1480990df198a4934138501b9ea615527fdc1e31f83200460f4f539e4624847a5c03f256d3d0627f84709df719cc8184e3ba4021d72718c5c91ff538164ee8e7711ed372644c8efb0ff535067d3826c98e3236c43c85c90c061e4c1b7903898cb13dc6e287369273108498c41d38fc631d402381d3044924ae2f9876f87561eca2aacd411c6215544e5899b12c6285c5098a111436287c7698c6511b638e43b744878cd218442858d730842108c6c98be71a2e1b6436b8487129e3aac8538f610fde2a6c458c0e70f9515562aa8d411c6222c44b989db1356294c52d8a570c2219a4372892b09ee1b5c36c8c6b11d231c449c4c6b928e244446d8e050c1524e61fd84f70cd218444748d93112e2c3422c81d119563a84438492b9a8222c452b8a531c62296c37285550ebe038c49c89471eda24844958b6787221e8a495cdcb1b762004248931b20c224aa49cca5714a619a44ed89731072216c36c8b6713fe0c8c0eb82c70dae0894995893896cf36f451a48b18aaa38c463588b112f626cc536861d16ce280c191867f1b9238ec1fd81d711d2364c7608f571d6937265018a6d0c3a278c4d9897b1b9238ee46d8dd51c761bb437586d90e5e33dc747c1a70c1538ee4a389110cfe0b1c15087a30e6e0e6471ac6d91d51372633f82c703ae0c8c28588e91b2620e442d8be70dae00a411285630196011c3f187e51fc642e41e7863a96cf29b430e89b312f608445b384f70cfa372446d8911128e375430581a71c0a1bb437586d919ed38163d183bb0e6d37261fd850b11d2364c44b8be70a7e11647a780cb008a1f8c7f18ab303a22c325b3cdbd147122c663586690c2215542858e310ebe038c6e48e0516ce22c4372861d18ca35f646d84a50edd22c66be844911612d9e5d58b671809319668b8bff03da2f9c75580e5066e0c6a458c3410b2e262c4f98a0b06460b1c4588e3b0d5a0c8c16388b111b6184428586691b92187463286e90dce1b5c36c872f0f924a243054c658c3a0c8c16381d70c22142c3348dc90dae35cc36c84210f9231d43f2884b18ca20dc3a44c6591863e6c63248b183ae142c3348d931072121c45882249c0b18442aa850b18d619a46e48e311b7a38d446d8d7d0dca187470284a512d61dba71ac89717ce345c7428a411d562ffc0728e349d0b106c7434e3d96c2121a71dc9471222184428586691b923fcc7208f4b19d618744bf876e9c6b07b466e4c6b8aaa38c46a0875f01c629a43088e35140e075c3378e3b152e31ac5864e3b864618744f5898314ee29a471d887911b6251c4198a6f1c7a35a473384af096a181271ec3911b9636ec490880109224c6c830801c9c7719bc0eb83230c2227ac4dd89830a1623a46c9883910b6) (ReplayFast.packedGroup 6 0xb362ee81030bda147c16685bf1ebe419c7d68b631a750b3608183dd0bda147c166871d0b662d8c2ee85c11a4e051410442cd8bda37f428f8ae52192177416643dd8bba040c2f6851f0b7e17047af83dd0c9619449548f5c8c9717b46cc43dd8a3e17b4325410387ba040c28f8b4722fa3ebc936917d0bba41125a3c3dd0e2618842f88219168e1cac6c190b28e571c4c310872b093210fc6cdcd9b18e51cae310892b0e560ac45b44b478be217cc60483dd0c421c4c10c91d11b3a10fc00c8b469b3b413486f43dd8bba0f74081851f0b7e3d7c97f851f0b7e3d7c2e0823120f2022c03591e70939366682287b691bf10fc46f4d838c463c521eed0d70bba0f722edc71f0406197c8f4866287bb176c1ee85f30be2366486443dd8be20f74311843f0bb61c7c46f43dd8bb617cc2f881030a3e42cc86f89ad07ba3b5a2edc5dd0be217cc6048d830bb536663d38c7a9b0717c42f98c091b06188c058808501aa403a6c1c71f02064414784851f0ae20f741f28ed68207040c31087131ab608646ec917d075627d210cc5f10be627d2081c5dd198e177410c81030a3e192e2e0875d0c96466c3db4219820602c42f985f1181208642edd1c723e508662f985f11812177410c8085028e03548994219a3a2177408186ab138a188c94883e52045040e28f81030bb637f49368f5f043236622edc1030be217cc1a5820923ca437c311921120c202146c190c88207040c2ed42cd8b7e2b7c16642198c4608622edcdfd15a20e9c38e930b1c090b3686a862525f9040e2f885f31e861c246ce90c90f560b34807820d02051406340868313f50b3686385db059a14043a24f438bba17c42f982090a3e156c06a92231b3a1eb47a15223938a1e9c86480850c4626b48115215927e27fa135d31504d542ce2f885f3216548462ed8d0b0162437a903c2030cc547de0d483c49e874a8c8aa4d9d9b3a43221c0cf4307020a141b551e98c4610fa8f3c6230eb947761d69274a2070eb488151d38f7238fa8e8c7b918f52f860eb837105b62f827d5cfab0a05471e2f885f3002946fe0088015007505be0d5816f02e6155a061c5c701863aba8dec0d50ab12a162c8833d150a4636058877896bb16345ae517f9aa2182a8b9cf5f0d8d45c62c88fdaa2874b5c51447738b1a1dca899c51f246a403a873c5f117e92ea63478ba89d731c5c75c50b3887e437a7e6c205066a36fc6ca4f4b944228b434589f8935b43541f290de92571c5c36547bd807a1ef43dc892a8f7b00f410389ad0d1e1ef48e8931117531c2486449ad807a081c4d685ed0be22ea434a8c091f9a3d2a604c01b002610fc38f8c089e9700f44d682070be23d2c00a89dd003a40960208c7312f92ea601e89ad0be2081c1048ba91f9b00447a5c3a90f72440a65fc33d12850826312801323de1c7c1044ba9807a26b42f882070f722ea41d491029753005400e8fa70d9a2ea25c7c71f010a10bc4d249ad807a081c6fe8f4b135a32fc5c7801280b7016c0d54cbf840e00f465f864b1abd32fe7a58207007a37f465f801513ea0074389897c9e97081c01e8dfd171e00426fec3a9212126b64d68013197f081c01e8b8f8e3a357a4d6c03d040e439c7d3821904e2424400a42198e3a10e432e403d840e00f44d686250c4208640a2819f1ab9086665f821891bf083433148b78eb610d42c390250af604243bc4219843226b410391330c9e237c9874219807a08642708de10c01086610389ad0c421894311875b0c1e00f445b808d0bd6135c27280870cc6051c9898d410b922e3c102830f1e961dd43c5880104e6086245bcdfd116e00fc3314dfd9bfa43243318085055e30726fed24f056630740424d5d811235025d7cbaf002526b601e82071aba1a3c71d89ad175e37f40094e3b89c2139432e4d5d807a081c6ae8f23135a006c8d78d3b0b7238ec044819f24c61c9c1048fcd22e526b6791803d0eba14ac29289aca0e329dc33e8a409da3295c8ea85629c77004c131836d04e20ae434a843f181135066a0836c9b0f0abc159865e9abb00f410390e10eba082c900425984b2292a69fca3d0dc228ea5a3cd8712f100f665f803c8b67051c5a38ade83d71074559403d807a16cc3ad82070c4a188c04381470b8e136c26f84b715be2e3c25d85c90c42183c0f5880121e609cc8388285261e450c10c864f11bf1db4078831a84330e443318315061e081406283052166468c0638b25237e468c10c91d50a163db210ccb25234614f445788b516aa2b7446f82191da22c341fd81d71cda471a10ccb6111b222bc5aa8d3f12fe26dc10c8a6e8b6707ac6ae82070eba00f48298e3b06be16cc3c94e3b9c76170a829c4df09b6335271dc5e1100243cc12ec25d06d5357671d803c968f414c6ae4aff8a5614b47d34271a1be22dc57f865e807b081c13881eb040e43ec01e403f85721c9a01ecf23168e1d74295803d007e4c3c3b6831a968f2d1c7d341eb997e07aa7d3c03f00821982693c5bf0b82051486f83e50081237e51e8ceb1475232e00a8013206107ae10381eb1a4e14942f090f31f4e10f42bf88df16c6232a7d3c5e10a4a34ec3108d5d16c5349e2928adf0eba2d8e3118625206107ae10381eb16c6188c3128087028e2b7c7d3880096c7232c0f58b6318730234045852b25f616fa5b1c1eb15be081c61c80868b7b)) (q (ReplayFast.packedGroup 6 0xec38f813d089217b41488761124e24944978b6117b22d7c6b084a50596292c4dd898323aa295c5378a1b1da238244a783250daa103c9428029091a281a014c1d7005214e48d242cb807617b43b0892f1ac212944928b5f125a2e944938bd916c21c7c09e82cb1b4a175436689b714aa28642858563081e0da4502848d8d32481a1b4c32503ae0b1c014821d0a7207b491b9072859700ec2f68761124a2d7c1d4871f06d204f42f985f1091a08245c78c1d20c209146c382af08f2183c331840f05961b3479b8a54859724bc6b0892516be249c47e8a43149218142b1874f059512361d485b9105a1d7400b80190c9e4a6a165c72f0d7104f601d85ed0b2a123409e80e30b5e313c3b0892d124a24bc44c8aeb16be41746b091db1e1a4624192837105b6366416589931a3e13dc06385390a6a182c22c91010346010c5298d8d1d550b2e51c8619238104f601d85ed0be204f42e48a910596199c2ed8b2485971d8492a8925125e2d7c6b086051cb21b3451e8ac51da1080e9778a4a827b080c8f1813c840717b42f885f3181247e438f875d0c46237a09ec5f10bda17cc60491f90e3e123435582030eba1b7c3118793172612742e2813d071e0b2c962448d875212343d383690f1912361d485b906d21a8c35e848c8b5f16cc51c868714d112361d483690b7212343ae4369900216bc1b445b98b722bdc8fc448d8752271401d879321e6343c811848d0b762bdc0424d0f87c610224d6cf0d23da36643668a9714791a8e35183a90be217b44d68019183a10fc1578662935b17c42f685f318121a8c4e280850dbe26944d691e520451a8e1d489c50bda17c405890f7098612342dd843f06da0abc68786a29b33290c5258a331faa291a687d1390666343a168c2d1051d360e27e8740930301244c04d378eca33046474d27840a432a5d6cbad0b8d32963888ccc848f0834123403ba1ae00ea64bc3ad207d2d1e1998049059d154649391c288b7272c6ef89c6888b1c6c666429b8092413a0a4c683140d040e6c386c4807700ec08185dd1e5900ee081829b0802111428f85510a3e00ec2ee85c10536040c20291fb00da0f740a4403b8536177408184450802116c2f985f10bda163c3c680b10f4e3eac94f803a88b717cc2f886210e2626f410c897908b62d1a620c08b092e3aba2a8c5fd0105111614d85dd020611142a88e8c8537177414d4bad89b60f947634263a516098a5b1c3a90e7511162ee8444968f1b7c5d64ae5896212ac3024aa38cf6286a14dc29b0205257e0ba8792922b004c8aa482d8eba1b7e311862501091116081879321e60e1c2029306846308c45104263832e1eda0a1c1430b8d08c68908a248207111408182630a3e177411885fd13411116131810312be0f762ee8aa28463147c2ee823119ce49b2177c61b22a10b663ab83548207435c8e885ed020617c4222826305b226fc4f78a3f10b229ac52c8a750522356c38d841b0ce613dc1ee845307e20bba1eec4f70ce6106c449889916be0ef446e8c530ad61b9c3058517030235b2177c5dd0a3e404449e92930922035406e92af01090b662ee878d0bba27148e885ed020617cc2f882630a3e14c42cb86df05de4bfc1f88a7d1ebe0f749498761124e2f5416c882c87bb26cc4f18a3914a629a45c5829109ee1a1c68f8761125a24bc44c8d6108a63c5c3058417034e2d1a177c263020617b42f885f30f561e9c36f8915092212647af85dd0a3e404406a80dd00da0bbc1ee49158a62177428f929320220fc448a8ae5147a268c4e98a35141e288448c867115060c941b882db052224944978a7b13262d7c6b08f4d1dba034440287ed0dce108c1de4ae58a62177428f929320220fc448a85970cee1d84493892d12622f6444c87df053e2b944d5913514ae2894509829109ee347c19284531b8e3a0420c8b478faa234c25a85d895cb19dc3b0892516be24b4575841b19a6314c07287531582191a48ac9b313c628e45298a69142e28a46478b8b0d0e13dc1b88b7b05b60a4468f8a7b132624b4492816111322d7c2298edd082e381a36fc7a70f56177428f875d1a5e1b1c7f785c48b6719c433b8a3c857716cc53342638576098c08191d10bba31ec3dd86df0b0a3f0236fca3f14d629d43398a710dbe13dc30c8a590836329436886cf188223e468b8d61122240cc869860a8ca30e9c3d9464b89d2325a2d9ca55224228ea15dc5dd0575122602581148577435c2d981030a3e098c2df8bcf0b820aec2bf81951cee137c5688f5f04610aee8e8851f04c616fc08184891ebe0aea244c2630b66147c2e085bf02062b7c0a28fef23364bec1b290f309122e2c89a89190026499a2d9c08d0a3e098c2df87c7011240446ee9067022202240468ad11b2e087a131d0d704c50f76470908b12290b660e590e2859b0eb48b642638bba098c2f98103059a47f48c342cd84c617b408191d10a3e0aee97f8a7d15221d84627892d15d6422c8ed42638bba474408182cd18960f742d983e30c56098c1b281c51a1601ac2f985f11a6e1e9c15d92a705b116ce08191d1059a147c80785530222458c18c43dd8be617c48e380130c550b362f985f10bda3ccc1d491ef10b22e2c89a801124ce2462081c103059a0f742f685dd22fa188428f8aa10b8241140cb80b104e10f7638986210bda37f46ec8ae51cb5) (ReplayFast.packedGroup 6 0xa454842378d9e3192014c3a91ab604f401d859714fa08dc1599013005108de0168ccc8053157c1b484490051059e09e802d046e04e40b3871104331eec3a1821882cf08dc09e802d088a0eb401d8a4b149a00b42af8089011a059c6668d971c01091e25b9122846f00ec01683a90432356c8d142198e221eec3da413d805a43fa081d0010b6a37143e48373078500c61638748805b17cc2f8802d0026471c0088041006200ec10389dd18e624745d48fce806300b42f885f302062e2c42c8013238e00444638873006217b489a803b1392381484c813d003a3dd4779820985b618745bd832506e2249c492892f126229ec5b08bd916be35843ef82f71d563cdc06584231ada03a41c9881104f2082209ec02d10b2040c2f885f3171600ec2f885f31392381484c8013238e004446380311cee27742f691350c2204f477987f50f560c7a09eca83124a2d7c79b842312621f7c4968aeb0ce20b6c19283711586091a081c02d10b2471c2f985f10022004c4ee804118e6247470290990f0a17b489a803b1392040c00e8f750e123bcc10c832505b6183c8684103a38e17cc2f8801100262774812402d827a00b401d82070c421c6c2f885ed041a3c2432f8695205a10fa017c0351ad900b609e8237027a00ec2f68103005e16b453e86290c4e02141d68d5b01c61d844978d61094a24c43ef892516be24b4575892717b2028c14885db007200b45298973144a295c71c82cb10be284a165c2db064a320c74082ca805b04f401d85ed020600bc2d68a7d0c52189c0428d5b01c61d844968aeb124a2d7c49783ad0bb635842528ba5124e2d840518eab01ca0c64166831f064207b471c802d065e124a016c50b007228b451489f908423824163802d0439176e30785ed1e6e294c32381ed01e20c7a2d6c13d1ab61c6c2f985f1253e4acc89e8f230109124e2078039075a1d844978d61094a24c43ef892516be0a4475580e5192e124c21185ad0e56176c50d8e811ad91cae19091651bd9176e1488d6d034e0e545e245ad8a161d844928b5f01463b74042800d07e224f2123c761124a2d7c75589310fbe0dc474082471325124e3b0892516be3aac072803912621f7c4968d7f052229a46478a1706e20b6c74089931dba45b46b68a0309de13447d142cb8c22124a123cedd1ad900be09e8d5b0bda00ec08180e30522290c5258a4714fe288c1d682470c1e1d84493892d124a24c45ec8aeb16be1f7c017885f059500be2b5802f0c8d091e01d82910bda290c6ad8a23075a16b43b08927124a24c41238bd916be1f7c16545ad8b5a1c6c60c42cb93ae25bc508832506e20b6c64182f71d023b740e88d42848f24c43ef892516be24b457589271486275c4b783bd0ac61b9c3a787530c8e07b47c48e011421040e2f6813d0e3617c43108103048e0834395865e846f1c6c3dd8236820704f4310871b0596199c08142cb80760b2c52685ed14b229d409e8d5b145e27bc4c386210e3608341d685ad0cbe176c50486ab058e11247008a1d0c3a0c8c49f81d710ba2e9436b8af30449176e09e820d0e36200c20786210cbe356c01d8a4d0bda29642f985f10bb61a6444988990b2a302451f843f16be23748fc84f709324154305929301ca068c84245db8c423ae434c8e87147d0b2e09e86210e360b2c3b086671e290b2e165813d0c4200ec2f6871b124a2d7c2ed8ed1081e3c222edc13d0c421c6c719892d113204f431085ed0e36356c4168a25041a200c32f840f1d0e28d434c8e010bb520b609e892516be188438d8f37081e366a36fc9f9242e3f62165c03b149600ec09e882d0ec21b7c20782ca905b188433386891d7227f236fc6210e363c22165c92516be00ec2f68a43059615aa35ec927142e28a416d878522391a8e33586811471176e52c8a131be627fa22fc45f0e8904f682b813c8b73288490b861316d516be5268a23142237cc4fe413d827a07ae01d82070f72440a09eca910bda468401d81eb14fa1d844928b5f027a468c75580e5075a3e0a1b4c761124a2d7c4968aeb135907ae548813d03d619ec3418a07075a44ea0f5c03b0bda1d844928b5f03d629241b48a5483d700ec2f68761124a2d7c3668a4b06d2295a09eca910bda07ac09e84490076165c07342099d421f24801860482cf290c5088a7f02ce288a073ca7d0ec2249401480e720ba28b2073cfe50ec224bc6b084a5124a2d7c4938bd916c21fdc3668a4912fe26dc52a8a6714562e6c78f832506e20b6c047c08f132500a63b0892f1ac212944928b5f124e2f645b082910752039c52589bb1306475452b8a6f14363b4478f8e090ace0c9436a928501ca00a48b68a0681cf3f941a08761125e3584252892516be249c5b087970d9a29244bf89b714aa299c78f850b1e6e3aac36c84231c12108463a90371096039c7cd8ab283d72a44104803b0bda07ac551867b23aa29bc5168b7b0c2614d647f892483d71d8449281eb23aa29bc50d8a2d093b184c47f41eb8ec224bc6b084a5124a2d7c6d281eb14260da675582cb81ca47720f5c76112621f7c4928b5f124e2f645b082910d9a25fc4db8a5514562e6c2858f1f1e6e0c941b882db03a207647048c750f923a044c98a9b019607aa104ca9107521c7c09e803b0bda17cc2f882cb0cce2a8c1048b8f183a0abc331840f0cf63b4467f8b7a8597)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d6c31486bb134249e440047eb8fd612445e8882d0eba16c499d482da286207619988f48fd71fac2e385c3211a443a3f5d0f90d911cce01d8101005a3fe401486bd14fa1d844968aeb0a6a091c36e89c9148e0ebc391ccfb03da03d418f4247805a00a435e81391ff200ec3db8faf10be47241d7844700222e2c541892d11321c8c4e491bf048e3a1448c4723a2223aba35ed17d0e2618841d789f48be7031c2e48cd68a6b0404014802d0a690dde38c83768a6b0e9c8258dcb1b7638144008491028a170a1bbc4971602480488982610d8d0d66309867b200d092e55987cb18ea2074125837702660d6226cc42701d215a2237c3af22d604360088d00820718944aa4101820200b46078a90820300a40168103021a040452b906515e22ba2086ca6f20ca2bc41d791c922d6004448e41018202040c086803b005a00a430c846f15e2136451685f30a6a29f41c8803b04121d844968aeb15e228b409c8983137627ac2628d110e46281c19686bd0f5e1b7447891d7147a07b439947238ec2249c369850b0f0a186446182e105c624c43ef892d15d62d8419486d5200201644568723213e389a391c92516be20b454b84f88d7b0cb43f592fd03be07f48d38975047514d60168af1020229f429a45f3943641746844535805a2bc40818a2d007604043b0892d124a2bac4d6905c89b3040c016810108de2bc4086802915a20e9c36e84e309b2245450d8b7b125a2bac53e83a711e2475c51e81ed043e25f418f446f821a186401d802d00520824285846f0be63dd468a9065075e426429a8b7a8be7217c97b446f95a20e9c83287248413292c8328af1075e2722086c02d0076291c5338a690be6142c7ba8d150d7a2dea081c1031ed904268028f92820700ec0168101021204e48d9802908de131439186cd14560824541892d15d622644938b610ce21cac285872d0fee34447428e09147626b41c8810d0c8a07b4081832106522814399c049225d040e541850b124e2d8470489e7175624c43ef90010e6637140818e31078607c466b836f140a031c8d4410d93ce2a0c262872d0dba1ba43d7810d06420ca450280490fd63b2c97e49ad8f6e321c700420993ce2a0c4938b61175619c4395820914311cce4978d61179637e4638882c8e4700ec6d2446f8e5a1c943db83af239245ac84c89c90022247428591011de60cbc680410d92621f7c4938b61020624c43ef81a70e6620b2084c72d020200a40168ad1074e1b7439284e309b224543918a1314aa294c8608671125a2bac8eb81ed043e0c7c1998109021a27fc2378b4c8e4700ec0808029074e1cb40168ad1122a46cc36e8671150624b457589391afe390439284c509be0d043cb85970d9a292450c83250e462a0c4938b611e3e142c4db897f125a2bac33887f70db2382459c8c7505be212c868497d82120434237c475016211ba48ac385202638041f081c310b30a1413647238eca24c43ef892f1ac224945af83a7034e37e475585c901ca0624901831f078a0dbc6d945f38e4629a22edc4231e6d04060168d85007600a42f985db149627ac4dd898314ae29d45168a6f23aa1e1442c82e50202281c309832919421a0c868892712621b4c17182e116c21b543ef89150e3a1edc1c8900118ea1f4c559880b07ee033c006491590be237e41489dd1c01217e1d791c922d6482242cc78514360c9416d861321a1176e2ed8f1a820344ec1d78100905b24bc6b0892516be3aac0c0860a8bb700a401685db064a0ca441683af0d9a2864502810197e2040473b482d86421edc38e87d9936a4b1a2edc5f300521d944938bd90bb61d0c1d7854b0d9a1f6450c882981ea3e0a3ecc93f140a08148b047b5807200d482a89aa8bb700ec3b289310fbe24b45d28d7f124e2d842f9802d1b0a00a4262871d0f6e0e442da92051b4a1ed408085db0e561b34502897f14aa0b1c89b850b200238241e4836f06e61fbc63a81a7065e1f9c3f68305039608947598c65008d04068738d8517e21fac0808c3903be021c9008c7e8f6b1d9449887df0b6a13144938bd916c21b344bf89b714aa28645cd900103a20b6c740827925b24d8a3a4c20522bd04065f882050102469c196810112ea08e23a1c011002a004c4be472b807200d480a89aa8be700b40148ad1074e1c7470281451a8203d467c40638022018a2f8d0d308b117b61fd868116d600340e580c7206905262ed814914e9176e33f867b141116b63668a3a892707ac53a826b8d0228f20f5c67b0cfa28fa09ec3fb147d018e00a8914805307ac09e8063005a00a452c85250112023466683ad0e36365c8498eaf04d60f940b34369881e3a1a031c13d005a018c53a8d5b1e3504f60168445005a329409e426b811a09ac64b808485973a1c507421994463a1c51040639b0a018a09ec02d059604f41b48a6f215a29a430c892d15d629a466686dd14fa08621b4c02d059604f4856892d0d9a2bac533867114ce333436e87f704310b2e01491a08433190c207816781f22562014c13d005a00a4031c71100c60862014c02d088a00a2081cbab02062a6a073c8290fb100a601d855f027a00a40718a7d0ec22494044808d005a039c51682cb20b9039e09e803b0abe059c01480e314fa1d84496889901120234016859723663a1407382cb999a365c1d68e0081cf157c07340299ab6) (q (ReplayFast.packedGroup 6 0x1b641038b0d0dae29940e885cb1955241607c91d891e3224c5af8d88911308145944415882a106454e47718a4e48e418247338f56459a231c463009514be5ec88c31f360bf416f8ab306fa31d2114c6970ee906e653485cb15aa2222095c33701be164404d8779045208cc18b8733023d04160958a6f066e157c2cb81b9020a2f8c3dc8a770efe14bc4a38d9317ce1dc465f92211196292c6b185cb19ae031c4aa48cb9f6e037c3c58caf10bf10142ae452f8f3e3c4c3cd8391145a1b745c28dcb070a31f2082c1b9025629bc19b855f0b2e164c2c88723147a292c45785cb16aa2b5453486210eba358c4aa80d3020a14bc5d383eb07221b0c3898b7714ed06e60958a6f1b7a28f40dc85911496172c56a8a69105718843f5c6971f9906e66de8a3d066e144c3bc8be3203a199c3dc8a69235a29dc3f586110efe230462e8aeb072206e4323412b866e144c2af86ad10562d84391877917c6199c3dc812b140e36f480e91ba8257157c4158b610e460cdc3bc8667025520ae3c18613066e144c2af8983137627ac45e882b14ee1ee45be8df716b638fc3918a3d0cce292c4578d890b960fec3698c0d10fe29a496883850b42169434b8a2d09021b5450381cf1bf520b680e8205172a1a5c085912e9057251445e87830a261e7c1c88ce08fd70cdc6de8a3d1b1229a46f887c581ca2e52095c3310d5a1b4c36a85130abe1e0c3098b61110a1c8c5f187b90256173c67685a5145a04841c289c106d61f14182412b94ee0cc43c18983137627ac10886ad18ea1fbc0958cbf0ee22f9c4a3818b8f3e2bec3cd412b94ee260c4dd89eb24b649648da8a69128e25340f681ef03e2345c18b831b232e24e41c880e50fda1f2c0d3812b03151dc6198804b1be203945d3811d0e67486c02d47238b2e164c2c88a3d14960fec2e591848d7b1dc429f46bb833a171a300c7d51122142c75585631ada001c21345fb8cd633045a88c02885710b421585c78bf600a430040538052014a2d7c50d0a1629422caca611be2295a29ac5cb07c9134e0ef81fd047d0f964938925125e2d845af8d6119e2370c30283f113610dde0e58d710c1e18ea070c0e1067a1644861811e85973f4452d42198a1a2992104c8b516c2226446c845921a618320a1c1d712820aac06580cd1fad040619a901d040d030e2c28a8c811f239c4194063a54a293a01dc0150022004c48e402d87ca10fa014c02d011e1ee43d983af0076023c103802d1abe1c4c3dc8bf51b0a00a4031408f8286134c517803b149a023c014802d01863fe453a810120961c6424b8ba30b2a0e4482d8121143a103c21886c706e20b6c51f8245241e3a1a0b3d13f07e9050e080808f005a2bc429280290076030c38c849717462a84825837720b604842e48801072216542078431087a09cc3638a7d048a1d84493892d125e219c44c8d610432050c0b382cb1435059e16d837106a1050e1048203146616bc306845709e6084486940c38202023c016808b0a4a050c26980c309b6059a269c02d0202023c56884e302cd08ee7368a048287040404780291f2a10f438e895922a60c547724101805a023c292802901c60ebc0478da7005a0404014852501c603fc4ac823b085a050a11dc02d0052023c11d852501c603fc4ac89050eb9050e292875d0bfa1aec0a19030848f03dc7fe423b805a00a435e8100843308645164101805a023c014852501c60404292819b032e2eb44ac4101805a00a4047852501c6369c832872522ae44fc4ac8cf921264562071c0111195023e01d81010a6a023c0718dd7020214d4016803b011e038c01486bc82732d845ec84d30a75039e0638db4811f00b401481010a6a091c2ca87190f6e3fe401d8723027229f411d808f144a295c5098a530c222792047c03b0e5600b401485951ff21ab43cb859701ce1d844938b61175624c43ef892516be2f64497802d0052165438c87b7072213147fc86ad0b2e1ccc2e389eb14364734308832505b63c7c0478c828b8f3fe42628719092e1edc1c885950ec2249c5b089310fbe1ccc5d5892d1132219c5ec81390116165c3f589cb197a3a14507882b064237b40248ecb225e480418a90db0b8d20ae285892716c238245d589310fbe24bc6b0892d15d61c643db8391098a400436c90ab0eb6310455080a30b9233c46fc83f716711fae19282db1e3e0dc46418e8126c609e42da89930582032c7058a9b03622f1c09983508e672eac28589e314d2323c50b8e091059039e3b0892716c22eac285892516be1cac4e78a29145a283470483250db23c7c02c87f31056039c7cd82df156d1c8e0808dd7048d165638c84970f5e022c855875b1542171c363878b23c2256c185423b944629f43b089310fbe249c5ec8391142216bc399832505b60dc49b181cb06660bdc1e282bd0476090c06381a3062a01242ca9084848f091c080802d1ff2295c01486bd14a62a0c4968aeb0ce244d41d787230f6d1cce5118a4b148e2bb45084247820214d412386dd005a00a435e8ff914fa1d84493892d124a24c45b08d7f16be1f7c399850b0e562eac3f5839110be1ea41d78e410fea42645c5903b0bb63824192882d9d023c7c6e293628fd704040168ff900521af453e8761124e24b45758bd90a6a091c3f5882d0e471b74391482d8052497a3f5c02d00521af45c589210fd6) (ReplayFast.packedGroup 6 0x37546fc86050262102e26388a4803b45e47ee9017045215bc3de801d14ba29a4529817b147100763de818d0ade044c2e4801d13a6268c4b58a3d146e283c51a83350eea199c20588db11b2235c6c98be716aa335c29d8df107ee03945768319074e2902205c61d1bf241ac27a84ef1b8a2f4445788b516aa2d7c6bf8df10db2039475483190dd22e1c1d3840a97a341ac2778df909ea1844564853b07ee2f1636c87c91672204447c80e9110237c200ecad514a200745d6c8eb14ad2ea65d981389747358c8d74b9b87560ea4008456f8ade08a619a8228971f17dc008456fa02e080c51985c9148e15bc8d14b8b9466290c0c68d748adf1ef452283350eee181446d88d717ce2d546c48a430ade0e441d3826d149d15be47a8319132a15bc691808296fb283c54b8a1281af035c0414adf99ce2b7c0414b67932a020c31385270eb92d6e1f586c296a30cc480580890336083c7cb4b4d84d20daa30dc61b1ce92bce2bd8af30aed2cee71d90de95af1c5438b8010810f021c3b048738a5a14ac041426b8cf629820f5c6e114e9021628988728107020c042408783d609aa042c087010a0042554c2050d26255a4eec70d0e1600424abc6211f15254e33f8a00924719ec5254919a13a1eda470c32f1cc523563488956918f2ddc5958df090e7316c5bb47e183a2001400782f502be38da3eec32d268a263460f47cd875a0ebc69380108ee301243fc80f915ae064c723474380521b14361909b00d61252346c79b054a1e7a2ddc3af0021130649f8a0084db1e8c3cf877f0dca2982116c5dd0079044e1c2878f0f7e1ee41c2833d060e034c06d8fb50f7a0c1411680410226296c5278a6514ee27446de8a4102f713dc72b4113870a0cf418380db060a3ed43de80d300820a1403681bf1a02044c4e88dd304da189c3c9848f0d861b740bd8b6706cd05ee4a98829029501061c280408227251c6c9833d070a3ed43de8305060e034c116818d018e044c1ee877f02f50f765228cd714a108ce6a78a52845b397c2c5833d00b6027407c823308c61dc42bd417b929635844a28885128e364c1c2833d060e036c06383050f7e1694090836b13a20a143c9806d098212fc302822d0b2605ea116c53d040505ee02487e08227172460f4041a1fa404a01dcb5510fe403200fc8d911ae22145aa900c803b30d464640158eb20f9c33040139cbe162c02d809d01f208b4231857c802300ec8a380130022005400f801d0082038c3a18b8a803f00ec8a380290fba004c00a80110082038c5c589dd16fa2d446fa810d1dc22cec48c868d0ece249c5b08bd90f76007c779878d220e17246468922803f1eec00f81d71a6100ee0868ee116a237d41948113124a2d5401d86dd169900ee01d80e3171600444ee8013002a0104401403b93ba39dc64a810d1dc22d446fa8329022624945aa91c50075044e08687651dc1038e73b89dd192a00540088013021a3b845a88df5065219e45ad91470ed224945aa863d1cee2774083803b171e1dfc3c088d511c20f7489a8525063e402c0718aa90f461b743e691f5092216ec879836b02260444130817a87bb04347708b511bea0ca433c8769124a2d7c00a80130022157c1ee8923152e004c00a80110abe0f744918b511bea0434770867916b6451c5c7874d06521da44968aeb232e1e04470877f11aa1d3c4928b55020e00ec4978d61124e2d8446388731cee27742e387a30dca0c7c8578c1b0f252b96572853a87bb0054008801316b6451c5c7878111c21dfc46a810d1dc22d446fa83290cf21da44928b55020e00ec28f83dd0b8e444a5c7c10d1dc22d446fa83290cf22d6c68e914696b739dc01487dd021a3b845a88df50cf20054009801116fa1d9c4938b5b0a2644d4286892300822b1a5becb511bea04341948ee096b7005400980110c2200a43ee8b7d1de6007c461878716b52df631e801316a239dc197900a92371e0c48d4b5b9c0a23825a8c011002600541998d00969b39dc4ee8c950f452cc67278df09653144c3bf8d668e872774639874295ff1e046a5879a95f7144c86e410d866e043257bc5cb15a9043600a80130219187e24285a28a2b145430f88c2926718843809086847324d4499823895e715d40ce90de95db1dfc7c3879a95d314341fd8c110a75016e19e8d351cc6064402d4ad3818e037c29e8a4e958b299452d917f1b110f7e0bc862709820f7c974806c956f277c01489f28c6302a43184aa18662329a115c22b11792a768668e7695231d6c2958aff04161d62543c75b0a5614b47d381ff0eb129fe3df8b8c93eb1e7c5958f3693cb317c014818d831a16bc521418d8b5e36820b8c171031a06aa03ec583018601f24e4d0f306cd26b6516893b1451030e4d687b90b061474350876d0d2e03e473c80c3134213844cc8ddd1f7217fc69a8cd9045a0c724dac77d0efe297a4d8d27700d926862c1851d134126b62c18fda93433e14582497d8b22148c8de4915922a2a1c53c49759fc6247636b8ad2922b245448e81d712e924766c98a4f0892018c48a891d11d22c345988975a2f2282a4acc58b020124763a9853b0b92327a48ac44900c629dc83888e9149e225c6c989f31386262c27b891508b229b448e8b0d0dae1b643a9894f260614fa48ec0430396075c7c88a0a922b293c6c988e913e6270c4c5863d0c22))) (q (q (ReplayFast.packedGroup 6 0x2c1c25f874705a60aa455e86c704dd195e3f487bf0cae38fc511465793f61fa46cc8d2718f21a3c34e8d75148a291c52187871a96195c8ce8ad295630b6c4134a7f88363ec462949fb8fd236646938c790d361a3c34e87bf146e28cc5108787220e353a3f4c7e90f7e27ec2988a7f1a4e1efc557c78f17263332237d1c908dd29fe3f485310caf1efc628878d0cae349c63c869d1f920b4c66684bf0e8e1c3c57e90a9105127ee3288337074e0c640ce91188fd331e434d8d27155e28dc520877f0d1e28e430889d30d3a27ec4b589a31b32199c3df872d0b962ac41a08a7f141e30ec0eb8a35128207dc30e83f707fa0b0c27c906b11b623646c98be715923562161c323115622b43e487e90586011c112883716c22f6456490b8956328e430889fb12d628846a78f13196e251c4a58a3517ce345c4128d61214e0b8c1708ab0955f36646938c790d1e1efc5578113178a29745328d151bd232dc62e8a50978b31e434787bf155e32dc089869b178a14c42e58c8d259a22ba557c7bf187614c46cc8d2718f21a6c347869d0cce33fc5578a1f141629b403181d7064618446204cff94a2280452e8a1507f6075c7758e2311c92abe63c868f1b321a6c34e86670f7e1e342e483fb0a7622bc45a8b5f15ba22643da8d5b053e33fc5298aaf142533fe3bf83fb0a7622bc43f8f7f16be2d548108df11c96061467f4d999a4e35d479d818c9b1b294c8db8a549aeb1efc71f4d6794b6144c5324d5b93f627fc6298a029a9f283c51089fb1c4228e26a5ca2313fa291c7108a109a4f31e434787bf18f6081a5cec7bf173a1e3a691ced50c262dcc5154d1d93f20b6c4fb4d15872e289a062c0c5010534463d8819f0f5d2bf600885c70e222bf2687ca3105b6287a579d10914561e1c52f42198432293a54fc5870d2a10d454f84e515e534261c2903502d30dac05d816900812aee2168aba9a03380c6f84cff8d1a35b2417c029105d244e4758913192933862a28f129167386c70a88b3002133660148a1e95ff3eec2d2468b8d162bfa666c78d1ca21e3a654c0db1949329e0698ca5865e0c1a64fc0290bd132563459032990f03945984c7f89ca171a63ec69706c531c600d83eb2149317e270819d0021316e1998c4f840a1a4c6ca8b951b7e03c48944759803618943ac47078e0a1c1c0084c418c762b74496853112821d9c53c8207158930e64b282f9001e0bf416f837d1f85305633787ef1d7a3f0a297c32303ae19bc3088bd517b218ec4b282f909660fdc3a887570a5d30362168a8c978b14c41038a650b960cdc5368a5b15aa29042c98dbd0ef2487c569ca4f040e29942e58a3114da004c52d8ad5149e081c53285cb0a1a199c19b8a410d36303453b8bc515a625546b192d480270cdc731809d182a004a5e2cb6111b222bc43f8b5f14ca172c2868e0f14da27cc4e1898b14b637e46e185db20d6208c676842109ea0b8c5e24727802e308c75884e30e4d30d63ad8c1d8d8a137c3644b278e2a2c9a60dc5290a4e020a607c1ed1a05303634a8ca897eb0e8c8134bed858e19fc10e4b9da1e61efc5ce4bd181164862449ca771b7a29045368893149e0b2e10382cb158b172c532489394b636f45208a6d083629dc33984f7067e27cc4e1898b0b221de430888931bba2f445328ac50a1236240d381a91ae6230437486e711322a6c36c84f30f91224e536841b07e2114c4498b5f0162370c5324bd194b637742a98a650b9235da281c59300921a848ec8db10032391c04584470a052d9e30883f707fa009c68b850d0efe2ffc372893b104a4cbc3cd81b5128a22147bf85a1016613343e588a30d9a12122b7c5971bd2323472988af1ec628b2119cd9315b1007e3de8113142a286c3bf856f11ae2d543cd879f1da60e448a7401d8f7a1724089801d0f7e1ee43c582331422286c50a8a1f0a1a007c2b7c8eb1b7a283a119c56f046600743dc87bf0b920cfc62c858b01d6407445249158dae0822452c7bd114a29dc520891511b623aa452c667114a25dc4ef89af14c228dc52e86e509ee0fec3088c6b0db21b5c4748d931a2e32ac58681af17fd22962af877f114a2eb4136925b07222e0c5b34bad94d22ba451c48a5928e364c4528b8b991a28f2452c50d0efe251444285a1129635844a38d1711d6268c4b58a390c2224ec7cd8825099a0f4c16f8e168adf1ef4522801d0f72293c3bf87bf149608cc2e4856f11ae2d543cd82590dca22922b7cc591cfd08ce3de818d003a1ee43df81130b920cfc1198a1b142a284c50f856f130a2ddc769882d872236522b7c94712962f9c6b0856711d6181c0728e73141d15564168a34846708cc19f87bd003a1ee43df85c91ba636f42b7855514962cae5c58a468aab2eb42aa8a6114ee28f45348833165636225d6c6ad14a2296c51a878324b620b65f68bac8aab155451c8a6d11d62fb467545559fa229042aa80e519ba0c640f68391012108ce3de818d003a1ee43c587bf0b92374c6de8bd10ade08cc3de801d0f7e29840dc8a568adf0cfc416423386822fd42b78a5114b628d43bf8bad17da08ca2b7c56f1fa228da2b7cfd1148215bc604c6e513092fd61a08a5d14a628e453688eb0ade2364442900c97a3292c5248b8b114b20ac5234495897612522b7c77f0c3a251c4a2894b1b262f9c4428d6119e22b246ab8f7f0b42) (ReplayFast.packedGroup 6 0x17f404145df932a23d4041456f8a161f6c3b242858a162ef20dcc50b1af21d92020c177131a177406c82850081058e445842682b70c6c0e2900a81fb031c7f540c38b9246aa01ec15b02c6181a00fc03d14d203ac51e80c31496081c530801f0b162bdc52b401f807a030c1038a61149603ac51e8a691a6629dc19b85cb0ef203f40dc856f14ae229400f40fd866e00f4061820714c2292c2e580eb147a29a4025805b14ae106c6c48bb117ce031c46d8fbf023d016e07c8337009603f402d91d88b2b03742ef855688c714842f2898d2306097c61a849a8187118c2c8859514ae14744cc87f9066e1de40758fb91a6a030c0254595a3a603ac01e846312fa164419b87790cce29dc534855f147a377453085130efe362462e91bb17ce0e5c4ce8947145a1d745c18521010514be06f90e288c700f4075814314ae164419b87790cce38fc51e8a690c221ee453b846301622982231ca690a261dfc62e8f5514fd050e07c89a0820b16443bc40f18b4a16840aa83d1155503ae0828a5701d6286c65b81130f72004a075c10514ae31641728df70f724bc46fb87b914ee041452b8c59140e0c8c1728593007a050c530877f01f20cdc07882c306320c6c8ec80eb072207b4021866703ae3092161c51d01f20cdc54684f108c603aa0a1c593040e3774623840521e504166fb803d020a286c0a1820714c2157c8ea8a4b14d21ee453b877f03ee18742e58593089200f453489eb1376260c19b8db90ef2281c33381d70c224b441fe83f7058613e483588d911ae14bc5aa8aec820b164c01e85951196081c08245958b262f8a0a1c2e50b2600f429883371c7e36e43bc87b9140e199c53b92bf01e2165423081430a2629822cac7b913521652078c01701e2402a2cac99d01061d741348c350d8a1ca487d8f048287075c53b844914d226ec4c1822d14de49648da925b1a7a07bc4a382df11d2345c775893909660024994403d807a15142c888b7028622bc5af83371286012c27880e501e216544e28c4a807b22dc462814316c22364457887f16be2d5453b8a5713d626ec52591d51d563cc451e8f13204228b401e8a610efe172c7bf868d1bf2392c6b644139e2628b20a1c14312f21dac45b84131226475452588c5143632fc51e8a7714ae0fec3918cf10a7e29842eb803d08c228b43108781072e3c4c4fa8947081e2f9c32e86611d563b7438a80cf1b2e20140be8e2a92f322dc209891323aa292c50d8cbf147a0cf480e804b07f614fc0638fd312830e341834913943622dc52b8a85020b04145304413918a29dc45b8a570826292c2c88545066e250c02584f101ca03c4894875d0a42244c28f8a6092271dfc6f88b3117ce1b744a389790f3e082c6c544f18632047408d921b01ba06aa209c41307f63cc451e4413916e295c285853105ca231453b89bb130614ec29f80cb0b96298401e8a2d257e1e0416d91cd072e3c4c6de89f5128e251451e841317ce3e744338eab0f9e0d540c28e48828722dc52b8143020a1fd45304143866e08a45038a1b03ae38445928777147a38fc52583fb116e295c8ea88c514ee27ac4dd898306464afc4898a610b96395c391894109e222e43aa814310c233d2462c7b90f1e22dc0148a6114ae0cdc71f8e2d199a04145c9821f074e194c3d840f381e644a245bc33701f222dc5da8c1a916f0cdc2c587f9151a23144ca88b6918b162c546843d0ff2067c6f048b7a2b215d467c479187e23baa295c435116e308c60d852a8c9b06a430541e98d2e0cd40f445458b222d62295ca9f17e507a67c88c01051207a2230c791040e14ac40084610716331465381e1118911862958c130b9209bc3c88029007a08b4326914908c239642a2928288c345243668a2d23aa286c789861308c114b627b8ce08a572e743c88c130c9a0cdc1378207005200f43ad852b0a5a020c105831b062e03d45e8843f007e26f25cec791040e00a401e91af0eba0cdc0148623138a03c418c8b9d0635193619b8207005200f4292858b18fa03e4546801301d6012c8ec864d1e45304e3c88f31040d2e768508c1296b30cd480e4ac5840a198a4e2c6230c4a020a462c0830a56479a282c505138a022c462430382ea0a34181838e8f23177428f85910aa60cdc8c6422d8f2200a48ff87bd0b2208b2449cf5918d508b63c8802923fe08b408987bd0a3e09bc2a98f4507e2031c562807d067e4074449877d14de295453392f51b7228ea562c9fb0ea21d349068a6f140a075c33f863b06462d624fdca190efa287a489cc7b0f791e4613789fb178a2bcc57e87b9173a30ec13789fb0f06044c50c87b10dba1d4474d8a3b045228145628913122217240eb885b0f220dbc85e4c3b95e60e9c57e4bc58d9a297a5cecafd15e609bc3dc80be96d343bc3c640bf874e19443d884e525161c9485a82b31f3e0db41c480bf02952bf64da8a730f062992562ca3b192a2812482c269186914a660d83370a522f5c02545298b161474294833712092af64428d808fd71d6c3f549fb94c21e0c537492b8bea3fa23f4cc1b13aa43d23dfc7190e36004234dd1c9087a335232bcac5149d0ac623f90e4805b18841588f09005a24aa154c62116d233bc0cf8cb90b8d09be3df8c3b0fd236646938c790d361a3c34e86670f7e195c3c68b9d1466291c5218611083635cc36e8ccd00d6)) (q (ReplayFast.packedGroup 6 0x4ac025491781aa046a476c5f5171d23962898a9891c72d7c6e1448d99aa02d418a86230cc9117e3498ac4855b081486686911b2a2e540cd801113ba0ab4167845f09191f8e2f785eb002115de03c804481e71f8c2bd857701ee03cc59d47e38eb62a3c60d40e181be164407047238d22360a36fcb5716ed16562ca8195002d165695d8195003115863028607095e2642154cdbf062d014e34c805284630fec340875320e6075c0ec81d11d321f8c63a84af263904a637c8b48808b08c47988231116e28841378a2d0252288c0228a2511d6236c6c98cf2831f2fdc1544129831e08c42a283371c7e22dc0948951141a28847a58a2d13f2011411883230f7228c427b92bd0c0a188446d88dd107235fc36f8d2b03da1b747b58664831f08c408fc33112a215142c880df0096038608d80e1031e3522022ca8708ba28c402284b5023d01160228a230462173c513851f089b2b3c230411f823e2884118804514460cdc4a8411f808a288c27b8561023e11347478967139e267c458444d846201145118545023e27e416385610b92259c4e7899f11c61f7c45887930736069c1b783c6823f0114511856109ee1cb44b389cf133e244448b88e91072216c5f38d611d1e37142248045144608c42a2859113f2012c7a58337116e289430581a31a92047c08e8a0d242e031c0728323044a4144226856a8ac3112439686eb0b2a3d2c695890d0462158445b8a248b2b1514118404592ce273c4cf85310b9617542eb8a2704de00a45168a310b2a288427b804511ca23b45ea88e91ac2243c33e8723144a3a3c45886eb12b234aa458c67d18ca1bb44e247238cfa13dc2b08c6b0c161bb40d389c48b2b3cc411843d79aca25f202dc58b00b50cee6a88d8884671ee48b84231846638fc3dc826f146208cc5148611145a19a41188a270a3e11842ee833b144a01f42c18f8d16724b8c1f89217093218ec94b88e5081e2c444d6433b945208cc28f84610bfa4bd4510858d1bba3d1420080d4846328b45148a310efe1b943cd89471a2e25246bf894b1ac20cec2e789ad081e19a436b8be70466259c4e7899f046227e416390a71ec234b436c8737144a3aa43f78df1127222c219dca291462259c4cf86070c0a06a40d3823113f21b648538ea88607172c28686691812251c6c98b670a7508ce18182330b1609bc118805b00261c8c5064303846628c45148207144637a45138967133e28941818a210b260cdc6dc877907ae27e43338a2d118a1b9416389471292252c68b8d7f1ac2429c39b89131c7238d2119c233040e2a7a119c23304de1ee419d910c846709bc5168a21040e289c5118a2908e628942c5823288e7172c7e8423384de08cc02d43038c2219b464486e5150d08ce1818a27067e28b411887b91b7a3f747738a21144a05ec5114231945228c41818a2704de25f44a38d17145a1b944d68bff081e07b41188c5900fa28841198a2284630cfc51482310092164c35084731f5602348974303840e2a14058c5910b2a0cfc62385dd1bba3d149718303071e02c4145824300923d7a542ca85040d1c8e1038af3146225f4391894695e70b9454fc7b9155d25f66f488c48e47288c2248a29145a19a43088967139e267c474883910b61b646de89f91d8a0c8c36b8a910c7630540668c3883bb07440ee8f9a8a972a7c57944298e9e19520d7c5dd23550116513854b008a28bc2e48967139e175c214891c808b259c4e7899f035e011474c85d712390116510867d07f6466436b86d90089152e2e48a270a9614c4396822f08121412214ca0d1442152c33e83fb12ce267c3c9822f06de10a431d87530eaa3f8c0658f3d05f510a629882070c42485c34b897d0e45011651089cf12ce13dc513802914621f243f28c750b92152c33e83fb0a621cb44cf81af0ec23a644968925001a22645aa8b5f08521164586822f0812141450681d70089141699d8bb900d2124428244298c2218543a68c7511163f8c7438bbb014a3aac21441af944219f430b8b0d039e27e40e88a0d0a621cb41fd8087125a2bac0d78bb514622ffc5ce8a28976b00a47f88a26973b288c5108f7b124e2f542a5868707f6259c4e7899f173a28948e79063233200342e480c70102072c0ef9073123a0ddc99d8fe3091e028a5cec621144628841fd8b9d17631884284875c973b0034063808103be306c3ae4b39a4421182592c39b0f3d2bde37690ce92db15d44b6879a95c741243034a9f805247fa0e6c327039a0bf41408fc2952b0c9c341863b234a399c1408ea28ee30ccc2c4877095230b7c06582f883bb1d3c3a9875703b92a1e1378a2c938b1fb448e40b98c46189405c49bd889614ea327c64f0416268606c875c933b184453f424b8f0a092a452d32f167103c601180f080b722dc02d40bf805202fa043c75f010d098e0cc82628a4f149c45249958a4a2a424bec525150d25e60a08d5c8b2b147c2ca44638296118a4a1cc1b1f79148e3898c808297423443940d98a42052a041c0d9010504ee09d80828283050404140d581aa020a069c0d30105051e0a38082817b02f4041414b8a46020a05dc0bb0105030606080828147028c04140198032052a00bc017029515f621885890af9244e2e58df8888b023404485c7088923d60248a94918b1e6c7899228914b37942bb47db95c626a404147239e46) (ReplayFast.packedGroup 6 0x13dc64686d91229310608b833f203a08be2c8822e983329946c48d51188108be08b8dbd1482045c2c5826f229229dc415822e882b10546014beb804a1f4c3f78633103e1f2c461851902652ece95d857e97531c1c3624b8f8c422e3a569c92f15573584252497598363afa427c09d2086398a417c761124e2d845648d7b129e3f0a041c9a9010518c623085dd0052045c41582068a9b0bac671437986f209521ffc4051dd106be1e88484827306bc3e08139220e293a1efc4271cba0ffa09cca7914ee19ec09c8a3107be383c53281af05ca262c4e187610b9614344938925125e35ec5b08d6107ee14f4203854d0eaa0b8c48f8805109d153653b8a79027228c41ef8e0f14ca172c33d8ff4880f185c170882287bf20bc0d7c13914621f0453c8a77143e487c92e8d0f0c62293c8a4878f1726101c0d78a790eca2494493892f1ac22f641b882f712ea383c53280c713e6262c4e18f4d0a9a296c2c085570ab217241ef898d0c0e0a1c0d188ef016a26022a6cb5f0a2615324bacb5f13e6262c4e185090a3e15247078f4d0a9b3b744ba8822880f04e45188a79143e29dc92e87c11a1e18c45278765124e2f6464181d103b20dc417b892f1ac224945af89f31316270c52084070a3e15245328f171dba3d3c7358aaa880f29043e08139143e29e492e8d0f0c62293c5188a770eca249c5ec91490f1e2e4c1b882f7018e101c2a6855b0b92347a203c5570ab20f7c203463194620dc453c8765124e2f6417b80cb146229e43b2892717b23a9c6418a7713e6262c4e186d903a20754618821996c23be209cca7914ee19ec73d8a730f8230c44f989c3261e2da452782190ec2249c5b08bb30a7a04e43a889e11752287a09cc7c1261e2da410c8a4f186229e453b867b0ec2249c5b0853d15a62ecc318813895a72da452780cd15a52ece5c6925c82734c3c5b48bb30432293c5c0867b0ec6249c4f9898b13862b4c5b086d902722b7e3ab82dd1f8614ea569cb8d143d00c60eb8689064e1b643f787e700611f6697087d8950f280450a8bc1144d266606a855891df006c3148c248f8721cc0a385c5195a1f0a45cd0a70df60e6482c446d99e20fc4302846d1e6d050e439875c822f09bc0a18a870b1a26645368a0b1172287c0eb914915a6045c4778eeb07e22b7c0228a9f90c21e4c2a98ffb0eb603641348a9f0d8921862f3898d070e218256fc8b900f1218613089a9182a2fac1b58c350c5202ec2ac4117941622e450f899914da2a1c0a1858d229229dc1638ad3064619bc0eb883f10c2089449f8043008a2da44d48adf0bce26343c582611b9630545f5836b074a30d431492bb022d2b7e2c6879306de43cc17e8405018e1572569c1d70bba37741f88eeb15be23bc70f8044950f2664103865714ca293c5368611141619bc45c8a1f03ae050c22489f3131609bc53b91490646487c19b8b9d14b64b4430e83fd058e075c36c891d0f92203c3f28047044a20dc41a883d16c22d7c6b08ac91be237e407449999e62050a45cc143197e050c2c9833102861ddc3bc88cb02262b4a204c11300250b2e5c78a6c845f0b2c52741439332293c0a18a4104de29dc11782cb859629b2117c99904de452445c85c90cae1ef411784090a0a487a45cc99904de45245058a410286296c19b862114ee13dc52780631cae33c453288b511721ef46bf889910c2011464a8e87127e1b742078a1f0d8a33547848c1913a22a1c4aa90a301a5266613781050d4e452402581050b220cdc0a18acf01b2148432784f1062e03d48a08cd5087e414c5808bd08287012c2c58c47149e147445b81431a6a1fe44cc8fb8988f14c402d4c41984e29da61dc0d50aad30e614386c687df103c24783ee984b1b1436484df093530561b283a507460042609c40f04552fde04680890b8e37f25f1c7cd227508ae1158f368eeb2d641028c130216337212cc6dd17ee2f8c12c8d5f081a1ee41d6819f0eea004418784e10cc5304e7c88205066a300418b8289208d302631286230106040a12cc25922912f8e12c801f17c62fdc3dc8e2c84b3007c5fb8259020b0cdc082425988c23054370925904b2304c52a8f31181234fa609c8b724b12fde5fb8c2517ee496434b8c1308c2305434a804b0b2222dc52a83370c9e13c418b80e50722231a612c6e1003d305653086e114bd1af65ea8b610d7a18ea609cbf724b222dc00f8bf704b2496434a84610dc2297c52a8a3b1813396472b4b8b8b962e2a0b7c5ad1479045e2c8816f01aa045a5fbc6dd22921ee46af84611f8e23b46fb801f1c7e2f147b68bf38b5a13dc72b8da494ff28f45348a6114fe295a070c33d01c12f8e7f98a6c9773056467b4a7f8a2629fa5dac5dd15bf248428f875d0bfa2b7c0a38bf50b8a3a4c00890a11a5d2e7607c8e632016056c13490fb0afa451426e86ca971f1c043624b7987ee18ea570cdb70cd62aa453647c38f8627042e085c509ba00423e1c14515c116ce2d987c318a52d5e34c8c009677302468c8bfe967312142d04b118d322ff2579c665063e1c742dd4ac596f20bf2275c5cd09d618121d4c7af0f620ea44764a9f997630d43944a998dd23512547c2b924912a1e7cb8cc5050e31224e2c6210eba068406c8c8b04d2414c87d8011232233e24d6c62301690f961f28cc09323191c151864292fb0cbc7da495981c2)))) (q (q (q (ReplayFast.packedGroup 6 0x4de31e8207026e04120a5c035007215aa09bc037006a00e43339095180502e68c789968133172c521402d97a20ec415c802c812b081489d832d17e236fc05c830681271d34322407187560d9c6d581411b9a06548be862700e101ce1348261028204dc247806c80e30c7c18c833305e501be530826f14c5017638a90d50d8501460358c48809f01340108033157101360a589ef0132025455b826f13d601bc038804f00e6013402883c119ee01744e384a511ba024c885867313a5026604a83e113b601bc038804f00e6013402883c119ee052c4f7805d138e02644f987b90ee6274c19d84a4813302540a589ef04de27ac1f089db00de01c40278073009a01441e08cf700ba271c594910b13a502564eb83e113b6052c4f780991396044c1e0820713be09bc4f5806f00e2013c039804d00a233dc02e89c7012a172c23983d713a627cc3dc90168133052c4f783c1040e277c4eb826f13d601bc038804f00e601340288cf707c2276c02e89c701320b9419f906b08e6236c4e98be71e72140a1f0c14b13de01744e38335029627bc02e89c700fa0f040a589ef13ae081c4ef845b07c2274a22dc14b13de017468d89c687c30fec0378071009e01cc0268051078233dc336805d0132172c1048c8c87830f841e089d687c301744e3814b0a8a27ba1e0c05d138e0f0404a809907c2276c30588db17ce1f1475543e180ba271c0a58c7d13dd0f0602e89c702960cd44f740158eb6005209dc13b00d90a7e361878f03372c1c879414b95a61d9419289cb00ba271c0cd89eb053e27cc0a589e3040a44ec5f886930f9a027481487590c464a6214fc19b13d60c944e5807300e201bc0288095009a0264027860b11ae2d5414f814b19ed0a7e02e89c700e601c40378051009a013c89d8aa90722471481b414b812a02640a5860a8337066c04a80990c16237433d809283372b4c19289cb00ba271c039807100de014404a804d0132013c55b829f13b6182c46d8be71be203945f8819a853f2b4c19289cb00ba271c039807100de0144026804f013a08140cdca8319ed024e6bf8899012639020a5c92911b5024e36e805d138e024c04c86e10dca279c4f182050c4219945fe840f0d32115c4e9409b8136077c06c405d833627bc194806f00e2013c039804d00a2017467b819b13de19e458d819b13de0a7c4e5806f00e2013c039804d00a2017467b8679029601bc038804f00e60134028805d19ee066c4f786791d6e072c1f0429f80de01c40278073009a014402e8cf7033627bc33c821105ca0a7c4968ba508b50a7e0cd8f2513dd066e0378071009e01cc026805100ba33dc108826f13d60f044e9819b13ae081c4ef847300b6276a0cdc29f03362ada070c04b01c10a7e1e089d300de01c40278073009a014402e8cf704de27ac33a849513b623c414f44958782274c0378071009e01cc026805100ba33dc13789eb0cea024c04c84951e42115a24ac0950132226446e860a8783066c4f983458f7237da0cdc06f00e2013c039804d00a2017467b826f13d61b9433a8e41121a2d544888d17107208445ff81ed0336272c191845a8337044c7cb89cf07221e043ce40978802154a02ec05d13de066c0e586830652025a185c7610b96143461f42239ba2236a0cdc19b139601744f7832703ae1a0c04b405d809e01cc0288071009a01bc02e903704de088a0cdc19b13de01741858aa113d50c2e027807300a201c4026806f0d9a40da111c6cd13d5066e1948ca112621f7c1f0836f0689052e1b78bd30689025e3b18b431d6d01760a586210422088c4f7805d06420c8c3bc89cb0b26274c025875d132a0f0202ec22313de066c4f5867f061601741a2836f092901760a58621012e024c43c887b107235fc02e44958226273c04a80990f261e3c2e487b902020e5c3048f510b690c2e0a5819b13d619fc31082111396116c41b8ba510722f6443d8911127e0d1472089cf06de1b7484387930cba1b0c40084948447066c4f5867f0296188404b809306522a244968d7f174a0176720805d0445066e13789ef0d060ca40a5809701261d8c4968ba5044607b44ab414b8336052c4f7419b8652066a0a5c62104221a3c34a89d300960c2c4e581130eba0f04490851f029639f428243c18132277c07088b713ae395c4ed430b8646066e333821103360c2c22d419b8cce025c049819b03da088c185caab1079066e18589ef0d2a274c34789eb0cce18840498099033620f441c8b2d1222115c20786650dba39020cdc30b13de199c75b86670d2a274c0e580970126025404c8cc51f2e0cc458a836f0722066c318840f08ae22743ef83c08617199c108809701263c944968ba51132116c1118eb703da072c57089eb1372195c18549b986de26e2570c6670c42024c04c87010d22199477f89d293732a245e483448caf031c33386390ece249c5b080df13ae32cc2a146318c4219948a0831a845f2b8433d8a7683df19dc3b041179ec207bc60184d10849040608b822f16b2195c536810104de452453b822f022e084430886691b7a290460c86310a3e37747af85bf0b8a4b8c4dc813f160243ac0a34c1994b6106c53b84f7138627cc5328d67183236246b981a711821ba43738dc88caf040403e8116820309bc53b822f022e0844527810114ca195c6208a6d0cd236f45208063122b) (ReplayFast.packedGroup 6 0x82452e8c7d18224612104c6d909ee19f41fd86d7041214ec3a78e5293d736f451b875f00de08a47ee8a5d1fa22942050c40f01411ece3288c611c2a1ebc4f587b2954b45fc6294aa1920a306a4a0c08d0112171a153cd630bf905de0bb8940836f06d40db82a6953743642fd4a99911e17ea041c5fd010527ae4f587190b752a5605a900a93e70e5c08049ef987242724f5d2b50761279e5ae858d04de232c88642bb8d9a0aea158c393056108de0d481a7046d278e2fa8f2693bf14747a349db83be0202186c3390619275e3c9828f1319274e00a875c8e77495c39d411b81be0ce42c78049154a431408d495d8bca101499e467f93a619fc4ae49d3940e19bc534401581b214741058014939f03643acc1ff0eb10c4e18980c48b770eb42dd49cb94163c4c4fc49c7a6aa287a4e1c1a7107d15762c7855c83d709640f549bb93760042377c98b12f61bbc4bf49bf811226ee1d28d40937329e48c08a6c83d707ac538404d86360c640f6804c936f03e416690b683b709a40ed41e183c2078c1979299201526ce67682b0935f16a42d387cf0b9e10ca4d5c1a9034e376c1f0448f891e1b0a4d3c68f103d268e1be91f6933f284c2898a14933709bc3088a68932f1844523404d87220132494c66107c124862da83e0882b1844587404da0b233ea019c033009a105248fc033009a2faa417c033009a20ba10cc04d0066086248ec04d00662b7a018c04d006108c6019804d04611586019804d0ac1062e019804d03152436019804d15310ac60268033056122c6019804d116124260268a94839b013401981cc81e300cc02680f091f7013448e47e1809a1f8247cc033009a2bb22a7c04d0066153a300c033009a1802478c033009a3f0a125c04d0066092a477c04d1c7904260198108846f00cc02682368ae700cc0268572805f013401748dd8066013463248a5809a229244ec04d1ccd221e0198d7c83a701340e9486d809a00cc443448780660134243483f806601346e248018066247a3fdc04d00663f9a3f9c04d006632aa3f8c033009a37ea3f7c0331fc51fb6019804d2031048e0268033024502de019804d016d1f66019804d12111f56026886c8fa7013401990b88fa301340198f3e82af00cc02681568f9f00cc74841d5806601340ea4065809a00cc03247cb809a350a3e4c0331d851ed60198e988f3b0134750477b806601347054773809a00cc7304749809a00cc721474780663aa2399c04d00663c3a395c0330fa1002601980088d1f00cc3e746798066324233ac04d00663952331c0330f9519860198ab28caf00cc0268a9a8bf700cc02687fa8b6b013401987ec8a0b00cc02687d48a0700cc02687f080f700cc026807a894b01343e94495809a1fca02cc04d00b110ce02687ee885f01343e443e1809a31d21e0c0331ab10cee0268d24844300cc0268c368297346489040b9991612ec47740398e8e318c1694037945e28942b78a22806b27844da4033806a26fc05c8997065200e401a89bf006e00cc7928683125a2e947838221133604de0e5852e817302e44d9833b006a26fc09b89a30d0200d44df80f913561d844928b5f029504de05c89b3040a1a6409b8433085e0f0419987d9253218946df43c181720cec4d94137817226cc34c82050cc2308c33186210c4626dc09b833b86662e5209bc0b9136603bc4ee86cd137500e619d8039132e269c05c89b3125a249444c8b5f0f6a03cc4d18035026e26fa19dc039132e269c01a89bf017226cc19d89bb1ef6268c079867b0e550cee01a89bf067631544d1433b8072265c01a89bf0eca02e44d98693006a26fc192899b040a2fc45a390cd259d00e601a89bf0d06269c01a89bf0e5600d44df8329006a26fc3b1892d174a00e4783899a807300e44e1833b1eca267a19dc92d174a24945aa80391386238405c89b3006e00cc1c883a3074a0044681843d1376277466a848d183615fc2f5879f0efe26ba01cc039132e00d44df83e11e4a00dc01a89bf0072265c019833b13560f8405c89b30782268c341892d174a12543488d031375125605c89b308ab10d46118974878300e44cb83c107c300d419489be8783269c1e08039132e00a44d7850d006a26fc6618cfc81e71a6421a858901e500e619d89ab017226cc4b089a7078200a44d7850d006a26fc019803913460fec29d88b511321a0422a43c18052172c4d7433b8abe269c01a89bf0f6a22044978765134e0c8401a89bf017226cc1948325132e266c19d913b1346449c3a4846e8677157c01a89bf0f6a230444c8137806600e43408ec8806b00d44d180b91e6226ca01ac039026e26ac01a856b118222641e084490cfa386209bc0b9116e26ca05cc33b07c204dc4d580b90cda19bc4d18e2f132d02e6308803700664cbc47d883f092a02e499788f9165a0cec1f0813713560cd43bd89a3026e26ac19d83e1006600e45cb8ec9134d125619d899b07c204dc65b89aa88b73f24476444186662f5a1f0c33b026e26ac01b803300721ee44e183e104de26ec3348bff11f223ec596883f231e265c03e8335134e346c74389a287c3266c1e087b9138600dc3728bff15d6044c4a487a1133d0f5e2708733088104de1eb81370cd20f021ebc1370cd626fa1e0c26f137504de09b89af0a2600dc01a80390c223eca09bc137067726fc01b80390bf5)) (q (ReplayFast.packedGroup 6 0x16ec1a984c5049e00ba5aec06f14c61b743848a5d0cd60ef2585c3a716160e9c8328875874e1c3c63f86bb033221d25adc2c107412d66037876514c52cfe29f8a448c3f187c3c44b178a7e46640674acb862a36fa26fc6c90d8a4ad426f8d9681af03642a98557080a035c03643a180f60e82371c6e30cad24ae3088c0313222a6a43dc7470c1519d636b87f08563441c43c8a2f0052298c1b785c9131a09cc145887b174229ac5658a710c32119c7e49065002242dc0be8a590a26287416d8787130e2ac441288830cea33b415885a090f7263414585bb08cf119c5784879a1da331a0cdc19b0d8521d632d8f5b063d21765e38ab28edf24ac6cf801111da1dba398cd850e122e8422f84e10b7515461c28cc8895b2c5c3e7445d8e6224340c1c3c303060f2a0fcca1111c2290a010c021004a08920e6c771147105760ae81f914d5057610882e51ffe05745ec855082bb08447ff84b502ba1cb40eb83230b9225ec7928927124a2f545aa8b5f08ba291c54881d70bae242429c81cc88bb331c3c98a6d06de0bd47d082fd0ea21d5c16f863b018e2c941f890110ab629742a48c670ace1d2c14ec68d005d07e6137815d842229a433f815d053a29ac108832303ae12b43b1892717b224c43ef86d9125a2e945f68f5703f10a76534821103ae0c8c2e4860308ba29b4397879306de0a7443c887510b62d5482f82f482bb29a416382110cfe075c19185c910f62cfc42e8bd91afe2e94493873715123acc25a86d914d61e343c98c6d0f720dbc536829d0dd60e6c0ae8cf6967f21ec53482110cfe075c19182110b9212d436c8b3f122220e45f6879306de07e614a81f8967f0b1c0eb83230422172439b84b50db22d645358763125a2e945f68eb319b607e64bd829d05fa40f40ac81f9167e10ca5acc78d0f2631b43dc836f054a29b414e82fd0dd60e6c5dc487b94d20b1c108867f03ae0c8c2e4887910f621d441c885b179635fc5aa8bed044a2a2439b82a314d612d436c878d0f261ee41b78a6d05ea0bf4375875102c22c9402743458052297452385cb068a2eb25a1c71b11d909061208b470021174623d85d10b411dc63b88b2d8882306a571c92f1ac224945aa8ae2963730a437a8a66960f0b7c0984aed890a2b8633188a28207189431180d3020500b6016814304163e5a56fc6270d892b4e5e3813092d7009c01185408ffb31a44b5469b8ffa23b2246c69b091a1eda34dc71d0e3e059e0b38010891b16ec21ec69b087a306c246857e95731c4c567917d0d36306a55bc6f9153d1a163428cde9567029c0aa813091f322f45f38b61128e33c429e83f711f12aae4a28885128e364c2e9853d02aa169254fcb250d1a195a056c50d19e222bc5aa8b5f10fe2c943468df10b4a02b40174a8783fa076a4f5c7ed07c1254e5ed85b522e90856546840f042a1e6a4a8c66111f5164e2c98f2e922f19e479a49018d760c62465c1bd041d0eae04483ab1a8122e60b585948d430e441a9469d8196033449445aba48e081a2a3c4f7147113ee1b781d105e90c9e7078de9146109763aa82dd05be18ec0049328829f17944c685dd21e6053c12e4289864e0a22278c33309ab4a6418d4487872e2c3a0b9c0dd02e6373a235c8130bf50cfe8a6876285131a0c0eb8b7084830124199833f00da1354200823f03fa4a6448b423f847e0a24120433f880a13ec23b42099bc61aec2e38193023905a680288fa80df09bc5308bc500de1ee471f806f0f723334583852304de082405ecdf70d4e38b2050c307060a27440b4406f8202082405e8a4500de08b46f480a11352044c1378591020a0cdc3538a9f080a11ac87984f10f264a642a385fc814337a44e2822c80df1d7c050806e82131bac32b40a1817a291419f810902262854080872d017a29141048591020a0cdc1618a51090e012c35386cd09e2193c52f80e501ea0c5c31883910141121e1048a0103ae29144bb844912a22974372886d1a090cfe1048a0106462854070c5911c7e232c070410982023454022820914020b1c4a98977067e297437288b90f4225244a68d7f0fbe1cdc36c8108867f040468a804504122804163833f17c2285219fc0bd023e2912155c5b511f502f605e8409017a0aac51b875f00de040410488b7066e2a1c3668b9d14bd0aae29882090892016a05ec53102020824500875f12ee29440c6833f146e012c1fd868500de4bd427b86cd14ba297c31080bd142a2a1c0eb875d1ac60c8c30e82ab018e032c47d84870fde1b7431d88e918d5121e19b875d0d8a1b0c1f59299022a0c640c8835d035605cc3c940bd94a21d7c03792f514ba18841048a0102260cc43ae8ba3008a255434580bd0dba2d6a19fca5102023cc452e875f00de1b941378209140219bc4bb833f142a044c1988de9118a2404026433f8dca1874243888683d31fac8d781e884131d7c03786cd14be20ac1048dbd146d08263af806f041229744f587b902024bd41b18a5084131d7c0378a5d0cd20cfc5228209042225dc3508a3707f613dc2eb85d513d61ee408086e50db231ac21988970fce4c7219fc07f0d3a29842a28a5d067e16ac119810125ea01f452849eb986208261048a4522e209bc1048a4514c201f43dc8a5102020cfc2a285ab25ea29722d5c75f146e16ac6d1420984221d7c0378dbd146e0fec4f587b90202) (ReplayFast.packedGroup 6 0x1b046b482c5157e060c37486e707411b0602c88d30bb2347a344c2df0cc511660ce8a5c84330fec308866b1ef613dc5b58927125a075c0ec81d11132086422c879d10e119962c7809681c7038c06c46338c52189c36084dd09b62ecc1b5456b8c4e1b0a272c0730d8509b64928b55125a2bac372826d11761e6c1c880e50e9a321418e44d180de134453144d59f3e2b4413388ec857b297c4da87ed0f3509960378a630a9214240718a5f057a299426a892504c913565aa8b5f106647142b38a5d0722118e0728cf8857b0af4071915a829f179c0a742bd88c61eec3c788790579118e0378a63056e38745bd8a14856f01bc15b8a6281c701bc53185fd01c609963b28b7b09aa2852071c9310fbe099407184e508c62852272c26501c60e4470e8a6100de298c04d8a01226e0dbc4be44d580de298c194809b1401118e0558a2704d230d48f742ff8e321b12132c26516d209a4071862900de0e945d487c084cb135452e806f14c6239c071839114ca0c9c3cf40e381c601bc53184d50ad5038e13280e314ca01bc53184d514ba19ac314892d124a2bac5aa86c51e261b745138cfb05662b02132c0e300de298c26a8a5d0cd609a40df8a2714ca02ac50a8ca300de407c53140e385fe099450a80e3225a20a44ea42ff84ca285426a8a5d00de298c3148cc1125a2bac071866b0bfa1edc23186dd19f607b40e482ff062d099626a8a5d04ca1eec53087970c2201bc531866b0c521ab40d6897701560c948608a27125a24944988b851b562bac3ef805f0dba1efc1b78c0714a205f43ae8ac308461f2c284850305be1e24411426596d2441c31940e381c636ac931819902d6005a071c0e309aa289c33284e50f4e0992272c4e5256a17fa332c7030bf2193e28e85fc84cb441c55d40e38c522d3c31486c50386099426a8a5d13e2038a26ac19d09aa0e440378a6314ca18a43278765124a2d545af875d0a1215242b187a3081e1b7466a464f80de298c190820b0eba0c6c6df85090a9203943338c4289ab18a467c820b01ca0c5c190806f14c61d742848f770a910c3e0cc83aa833b0c3c34d894109aa193c3448a27063e067462f912518e633543328d410c464aea344c64f09aa02ac7008a148c9f193c1978205140207b426a806f14c61c7c50a8b7b125a2e945ef8a610d120b1c3d5c1d70439193e10584d500de298c38f830f0d36250452887ab142a2dec0558925144e2d7c18c80e5033a317c7bc8567224a2914284864f159e269495d8d408f57082c10284d500de298c38f830f0d36294418c80e51ef2291406c8c090eb9135618783a70f5600e40c7915a887310e426a471f861e1c7c5008205117216ec3d684e108723354278471f80de0ca4531430f80de298c46f820514020ca446f8205140207b45938a2700de298c6c28a6101561a241638a1516b224b4498871f174a1f7c3db821d07220c3c0e58c9d226d237e46f8d8514c1237e5938a270e3e1edc2dd8bc518e6136c29144398c4645ac21c86648e3f02ac50a871d0e3e16ec46f4b2795a21c2453083a722fa2f1258cc621159e306c1058269164e3052589c1891d552aee0558a1487b70f6c00644b199ae259429f84b107ee0f8433182df1d49247e07f857e917f1b5436983e081af054c41f409781b2025c06b465f8eb6036429081ff0cbe19948708b18917301bc5318329064a280489d8a1490f7075c5f6427d84fa3052319ca150156289a2b5ccc114b90ae628b88c282770ae40cf84e50021049695d831e80e7099c13080730022122c092813a89a319ac52e43518a122aec0c642c184d628dc1568a5c8483163c34f8240856f09ac3b042b386ca09f61b683890b29056615982b717ea0d9445c831e815709f41608393072a01bc531832505b60dc45ae892717b20bdc641892f1ac2219c2b5897703a207641a8815911f61b5c319884111861b3412a80ab123d0d464bb84c084fb0b045ae892707260e540378a6317b2320c19282db06e20bdc49887df125e35842b5872d12ee22fc1a8827d09833d3443d435185820eec0378a63064a0b6c1b88b5d124e2f6417b815907260e54641892f1ac224b444c8d7f0ad60d4451b84c116ba249c0d1874f00de298c19282db06e22f6417b80c7124a2d7c19987711b6a41b4528435180de298c4bb84f704fe1cdc47584b507c212942da88d109a2423c2ec42c180de298c5ae892717b2320c19282db06e20bdc49887df10ce15ac1e283c316260b043c2815906e20b6c4bb8b7104ee0d440bf80a70266206447d4b7192ee210447d4b1386e201bc531832516ba24c43ef83c505b6249c5ec82f702b215ac13c8c8310ce0d4c77e81b1014e1b34589456b94c20d042b54b5d80de2dec53148bf80de09ac531456b80de298c1928765057b289c4928b551e26299401cca270f7601bc5318fc915e223b4528803917421ec452e87030e1e31fc52f854b0d76064c30c8829142a0b6c192837116f64344493856b148a2f6420d82f7146e031c4c084c0807301bc53187bb1f922bc44768a510b761eb426b82bd142a38746288a450f1a17243a080390cce1a7c45f9062857b16ec1c8806f14c61eec513832506e22dec49887df07860af42334af1a0ca2bc42dd456b924e2f640378a63064a0b6c1b882f712621f7c740892516be219c52887bb1dba15ac5ae87b10722))) (q (q (ReplayFast.packedGroup 6 0x490461485fb10262d7c3cf879b0c82116476f8a5088b307b41c88cb487bb0af452e80e3014228545ae892516aa20cc52f42bd81c6116452883dd073201bc53180a1142a2d744928b55164a249c5ec8b61064a25dc15e8f790b5e0a147cd85b50bf612c440980cb01d10af6071806f14c6028450a8b5d124a2d5422c879b14a20f741cc8b25125e35845af892717b225dc52282650eba2b3c312862314be0af40518ceb0dea22a44678657001e14dc02b80550e6514de27c86050c9a1762007c3251e9e19e436a800f1e9a1cca22cc3dd0722028450a8b5d125e35844968ba5124e2f645ea806f14c60c944bb80f9217633e418f8a0112ea306c0f68a3703ae2fb422c8a4518562b1a22cc1d71c723a5c1fd890888771d7456786250c4625e405a9131063d0f7607180a1142a2efc5ae431381f21fe42bf843b17ca398c18f8cf902220c4c0a08b2e81430f7419782c1144e0e1405043dd865e0b045138385060e25f40638a45183e172404a892716c2150c1ee83fb0ee228da04ac06f012a298a160c0e300de298c22c8321065228047b2806f14c61d840378a631982315416040958ec23304333809514b914ce6578ca9136111660378a631ece038a1ffc20b12aa306c5cf80d287eb12d41f041518ea618d40064117865e0e9c6548ae70b2a0c62071ca6500de298c071866b08b1038e53280e3142a045c25086d714c232bc664411794ca0fd4522811700de298c3b0892712621f7c0a883ff031a14443ab886701c628544bb845d078a35a44d58355144e0e9c470445d872223821ffc15107ea01bc5318a450ec224c43ef892516be249c5b0811701c6285414c8a6486a310cc4788809162d0a660378a631c1225dc0ce832f14ba0d44528809d11c207b41c885bb23020f141e18d69098a069c0d4829912410d460ce8a5d00de298c704897716420a041a883911e720c621a8c3c31ad240041f085b5052a0a648c04281834e2c4c1e240398aa200e20a8c3f500de298c5228761125e3584492892d15d6249c5b0811701c62854532897706420ca4500819d14ba184414083510a7a230c0a880a9070a289c12488051ce2033a1a8c509031a027407c81ed0402363c549857e850329940378a63033a297430880e3142a0c841fa8a450ec2249c4338bd5124a25dc2e485d7183e331c5138a6111f6206412485330f6a33a431d42498d7a101c140411780de298c1fa8a4501c62854532836f022e0ca4500819d234e46a452e81cb03be031c3088cc116d6034c4938a3706a22d84124411786de32cc08b428187ee200208bc3f500de298c3b2836f14ca0a0408b86d719922982140c92f1ac238e4522411787ea29140378a630eca249449380e3142a0dbc532897707fe0fec1fb82810faa10cc1f0888f022e14dc20388010c22116208bca37148a01bc5318765125a2bac4938b6112ee14f466b83dd0a121ed40d6835101a602d48d48ebb140229747ff811687ff2d8429d85430a22033c405828109490efe75a8607008e0efc11243f587ea099613280d887eb1adc0378a6314ca038c50a8e1d04d60fd41948a0107fe2bbc15b43f580de298c53280e3142a38741358a611512249c5ea875d07ea0ffe29780df0396078c31d898d19610fd629780df065e4b4a1d4c19d1c3a0e147cf8ae70fba274481a8e9d00e2098a071ca6501c61162177c79306de3ba2071ca6501c61ab474580ab144e1eec3b783a70ca221d43d842c58f2608661b282611319038e52f80ab144e299410c8a370d8202ac51383a70a9a01bc5318325151624c43ef892d15d619c452f89770f120bbc36e87bf02fa038c3aa82dd05be2b0c322864303da1f2c1fa8a5081c701bc53180ab144e43cc2508387124e2f6452f832512ee0bd41628a4501c626341ff42c584fe249c5ec89251d4a0f8430881d105890bbe0558a2714be15343c48b8508ba1edc2a6806f14c60c94545892717b20bd413f8671132602ac51390f3094224bc6b0892516be297c4bb83a914a20bbc76e8f4d0866074433143a980de298c0558a2721e60c944bb88ed0752099c3c586c70d8a3e3c1f6860f148a028c4118e390a1e23ec0ee866088bb01bc53180ab144e43cc1928a8b12621f7c4978d61124a2d7c4968aeb1afe249c5b0867112ee1d543ab82dd05be2b0c56887b10f161e9c47685f51f1e099c522827d129e0b3447786d92072280422e891d0c063e8a3d3c97714a2158c81c81a70f951e260378a63064a2a2c49887df125e35844968aeb0ce202ac51389770f2617243c4836504c2263452288530f4e1d5416e8ac309aa29442b78df90f951e9e0378a630156289c1b28267064a1e9a3c4c0ab10e2289a2a6ca5f0156289c1b787890a9a21c603887be8a9b0dbc0378a630156289c3c985c9064a2a2c4938b6106ca099c130898d148a15343d3c7a70d86183c86887b711da29423d3c0ab144e36ac0398ae68f1302ac1d38a26858b1ed4411421980de298c1928a650eca24bc6b0821906de332465988eb14c108660378a63064a1d944978d6114be299416282190e3f12d473442c580de298c192876512621f7c4978d61134606a41c88acd184e298210cc06f14c6297c0558a2714ca25dc16282190d8329841d0c7030f76354a162c06f14c60c943b289310fbe24b46bf86770156289c5328977148a2da43dd8a6109ee) (ReplayFast.packedGroup 6 0x20ac45b8205229e2e5410f839101ca0404463800114850bfe6498a9e85df09bc8d1800d04de0b04177801e85f7162c10a42ef86060402000cf3100010b4634a852a800322dc137825902260d043af800d0a1a1dfc8d08b31130a00044a389451556364c5f388850b9633c464685a50b420fdc6948a0e8583299c1378906857b19a460242b7834e0e6c1e2425781ae05fc12b879303860d7457a417f803614844d083e30b22154a06bc461017e09bc116875f02c22da492d894b1ac225246bf8945110a251c47485f90e42003412c85c90f1617940a789a10c560fa41f682b7138226ec26284e709d2141c224810501d6199c39b8f6d0a26182436b85a50ffa05fc06b42b7801a04842d28513234102fe13787b9017d0a6606882fa84d709bc00f426587e2130a12bc62b134106760228a2e82c3040453c40b785c61b543c38375068e02da061c48108f624a205bc927110a02ae0558663090216a2055c6d30865025e3b2892516aa009439681d903a2075c4e58c5b124a2d5404b88230c2229b49558b76812f24c43ef892516aa249c5ec850d0f9e146428d88510cf21a3c405809714620dc414b82f70352034204bcb770f362adc955406f84c20b42019c98d012d00360378a630066003450a8b5d124e2f6404a80ab144e1d443a7897703c602dc3e0826b02c2030c5b48a4481870744061882e82c301bc53180950f8200cc3a8800d142a2d744938bd9064a34c205bc06f14c600cc3a8800d142a2d744938bd903c602dc51b809515fa2d840558a270e9e06742508e0921e629143c9898d04c205842c7800d142a00cc3a8806f14c60c94132809515fa1d3419f8b8f09a10586019809515fa003450a80ab144e09840e581d702c1078e1928ff6833b1cb40378a630066003450a832516ba249c5ec892f1ac2025453281370efa25dc44e41378ea20df47a682f6816f00cc04a8a650efa003450a8b5d12621f7c4978d61125a22644938b6100de298c0558a27064a1d444bb80b7148a09945b487c10e5a04dc1f883f905de2634139807a82c30b445004137812a01bc019897714c6003450a8b5d124e2f545b0892d113229943be80b7148a02ac5138b690f821cb434089310fbe24bc6b083250e9a18ec0ec871f00f7227436d89a30352240c1cd83991db201ea05bc6810e9e1d344a78e0907f62dac56d827f03ae1e7444e87e509ee4c7204ac00d142a02ac513809514c21eec3b783a116150256366806f14c61e5c0068a1516ba24c43ef892f1ac2249c5ec8325015600cc3a88977109623ec1be81a905ee0f2c0b087350c11020e785860707c205841be82f68103075c14482f502be23ea030c6050c9a0fd201ac36f21e60f2c25081a907c100360378a63010228040308035148a0ca43b289310fbe24945af892716c20034019874f065e0c1c1b7829881030184006806f14c600d452280330ea21d344bb819d01020cb452e81cb060e19ac1c28cc120e60ff4513854b124e24b449883f713c22bac3dd8a610db2020c1c8834d072a0c6418b80e503da33ec0dd80b71219020e0378a6300c2067452e8035148a003466080330e9a02040e5832d060e0e142a589e10f76298436c89310fbe24bc6b0892516be24b4575866b20e60fc45b58a3707fa32bc1b781e313b625dc3b88a5101062f0c1e340838346069c0d48db5085e039494c890d1aaa189c63883ee80c300cc193800d00730e14652400d80de298c01a8a4500661d3c063800d064e0e1460f85c9170214f41948b611402249c04a400d833a29740378a63006a291401c832f14c22a0c4928b5f001a01843ae815b01ca03e47558a5080c300d4019803914c201bc531819d14ba2914541892516be0cbc3ad806114a2358c79c900a80c30cbc470809d109e0e9c2dd81c305fe152a006c00d0eba2cb4019800d0eba01bc531819d14ba00d4522803914c22a0c4928b5f065e29446b180d307d63ce41668319074e11bc2a58719222100360378a630066067452e8035148a00e45308a83124a2d7c063874f0ce2003419783fb146e1dc4528856701ca2dbc18c81fd074e034c313854a806b00cc132803500c20ea40414061806a095c4c68033064e2bf402082611a1100d612b898d04e6179465785e70b920994019874f0e9a01bc5318977026e29941938afd006a40d41c1838104c21f0418381cb03c6065c00c8c250642280438386211e4a1a0c3638a5d125a2494497849b174a2bac5af8d610c6601840508a50826f095c2e48e1d056e24bc6b08a6104ca04dc1f885590b1e3c0209bce1d00de298c019826b0e9a04dc839425780de298c12b8f1114a1095e132803304ae307c041c0830a95095e0378a6304ca00cc2ad83f1183e4cec193854b080a12e470e8a370a46298415b826b168a2972071c42f16790286302856309921582019c06f14c6028450a83250582289c0718b5d124e24945ec8b55164a0af452e8c292482195c421861107ba1ab422c91810dba2e1401982dd03a21ffc7fb82568067038c0378a63014228545ae892508b225dc4938b55164a0af452e92410c220c9444d82b914a2103c1ee866b1852195c4968aeb16c22f541ea882305be19e401983cd079e28dc05a863b163a0bb459f43d592ee0f543e48679148a26a405142b98f960b7c15c4459857a297407180a1142a2d744928b55164a)) (q (ReplayFast.packedGroup 6 0x358401f4191805a04ac103800d003e03843dc8345196e2cac2398f6c828703842d6801e82570cf44ac411f80520252070c0e10f720cf465b802d04de4434000812b023e103441487be82571ee43d9411f9282067c3d6801109ba48cc29940eb8352270a070c0e1005a2a140068dbd0002004c095818d04de040400080450f02007c462894717ce3df42e58303175903860168001081216ac0709221054e1d6c1798b5124ca3e5a016c8b7005903064d785cd0b4d00fe2308da50b5a00342e588ea805b09bc3af803f02c21ee40c7802d234100fe016803f0182244444b8cbf0002047c521826f13fe28d452b804523423a1c2078acf03b6335436e868a818309bc65f811f01821b7412c86210d8a2b3c4e881db198a2e8c8c98cae807f32fc016811f0d2e09bc3ac91a10c4203ac0a1800c805b00fc08f8cbf04de007c016800d000201143af81e70322235c5aa8f1317e6063c0b041e7807e09bc00f8cbf023e00b40068001008a068c5f981e7031e27ca0bdc17b0b59079e01f8229023e32fc137801f067a00b40068001008a1e340c785c90202338478988c725de251c0728d93103612220c8c60b0c0e172c977403f8f7209bc0f38acf020232fc19e8001008a00b4006878704b22614598894701ca2f9c58a8ba717e2370c105820d17a20ec4025840f007e486c0c8876b022a269406941e78f72040408f855f197e0cf41378001008a00b400687870eb6358c3f5804b03b609644c28b31128e03945f38b15174e370c1068bd10762103c90d876b0b79076e3f5875b067a00044aa80d307d631c46b8838b198900b62af800100520cc465f84610fea1134310882b132a00b4025876b243620a20cdc69b091905fe000857681af04643dc80d6823300a4089c7b90217000455740d784de1a9c74440bd837e2162000c001017a2ed423080bd817a00043dc8b68817b02f400089a101ae188c08580d90b2230ea085c0010bce1724085826f01ae271412c80bd1342188c00681010efe46842898985128a22142d28121137e06ac19b929901aa164408c410b800202f44d080d70c46271406c8583016a2c142bd865b1e31041640c83e081af00042c88001017a268406c810500fa042c31580d722dd042e00080bd0216268406c89a9187617946858860820b02f4085800104de1a9c082410b80022684089826f221616340f38033021618ac0bf82c301ad042e1c38261051e1cec16b40c193fe28d464a8a56817b02f4000814f04de003406089c50c4a46bc12c851d0336007c085878c833700040608625138a02f413786950e4e41a41d18d8704fa40fa085cf6d02021dfc4e9876d190e0c6a060c0bd000209bc00681010efe030403e910b066a0c5c0ac90fb003e251c68b810b120a17f2085c26f04b20aea060c0bd022609bc0608ffb03b6066c085823a83370e241af8595063d05665c1925a821702f4089810b0c522d347fd81fa8217044c137800d02021dfc92d894d0fbe03041b7810b06da0e4483d83231cca007a085c001038e017c12b40c1800202fe0a78792817b09bc00681ed041607140e181fd09be02e605c826f02021dfc8da8b3b23d902e6137867e80bb14744d49294803b139c0084001803a09bc8d1801d04d61ef40068001017e040418182c08003007405c87bd00ba00043dc83a70f6202f41878c7e8003000408040bd8f72194202ec7bd174500763de80b9017a0174153859304de00743de800d01820e441d3810101d6231c072810a81832bd400e87bd041e0234133827d1c49017605c8acf00ba1ef46b1833701820c62075ca57148602645748a3480bb188405e83a500ba09c205ec0b9017a2b3c31080eb066e05641d283a300221c5414f41598c420c5c3c78653033503ae00e869500961ef46b1876d0ed6030418c83a51de9030631080c107d603d48a086c2817b007407586290c4e02f43b6929902b502f6137801d017903ae00e87bd01721d746b180eb02170cdc80540eb8f7a02e46b180eb066e042a075c26f003a03ac05e410b803a1ef4159831704ce083a075c7bd001a1ee4080877f01720394137801d0d4e112408983910f3e251c07588e917ce31a4085810da5ca291a085c30313fa284452181d710d902e62af826f003a1ef4006810b08920b4405c822d04b21fdc05f8101021a06b48d185cb058214343cd8947128a364c68b8825110a25ac7bf85a1016619fc60384cd07a6245a086c10b05a202e42c38c1b12861d7432d862b08562a3205cc10b0b0e0b443de80b90eba17f43138943016a4a5c218810d01120e940a08c2e821b04342ff87b91c2902e61378aa1183609a45c290fb0172056464c87288217016c00ecdbd003a087c64c87bd05de1e341a3876b064e0404089826f1ba60cd41a6810b225e0c546e582d521050d1e00e821f19320c9c3de82ef020209bc19a87791b72199c1a3834d01ca09bc00685cb175a0d8c1c8831703da0e0c4cd8a7e8707172c3bf8e530dca2cc451a43638b961dfc3cf88c70aa90d36006833519ba0c640f683910b96007c0488bac868f044c294875d0bfa189c05a92c3252d0c9e10f8a4704de292c00e83350f7a0034080877f0dca1e343cd89471a2e0c9c3bc8db90cce28cc026912101f2290a193c76b06c609bc5258a470dca00343bf879b128e2f9c0c68dbd1ef9087e19a87bd001a) (ReplayFast.packedGroup 6 0x8fc1678a9c827702545078ded064204ec50b86990f9a365209dc0fd0052267c04a8a0f1426024c190863d0172286c541892516be46e42b3409581fa284c049809481fb37b43b88a0f027603f485d413b9bda04ec50790bb1bda07b419080f908822e5464786770722080420781ef125a24945758b550c8e183c16892eb143e28641d3874285a32ddc01642019bda080419080f90882306c5ca8c8f0afe363c3f181ef24ba1b7c006413b858637b207ec391064237b407c844118362e5464786770dba04ec2bf840f09c607bc5a985bb124a1d345bf925c812b0c8404a8a1701fa249462a40fd8abe37b41908b5516be03f43e2856681fb37b4190874f133e00a492e882d0f3d02562af81ef19a624940728b5516be0c7462983910e9e267c3cf8cd8812737b40f68205191e024c507867708361d84496892515d63e02049cded040a323c0f680b914362a045418095125a49745758ed30126351a04ac029012a37b410280b91436012464783211506249c492892f16c22d7c6b08df101ca0c641d78ef50b1e28442e58cd701fa181a104c0f50642457418e8209191e0c941d289c7128e2f2c1688c8f064a02e45418a1a841303d46f683211729042e33b81ef083624945af83bd1dbe1be437d846a81730c846f68c8f01720b5c92e80490d3e1dc4509820905aa33044938925125e2d845aa8b5f1ac220cc50c82ef14220bcc085847701161c142008ef5170a4a62179c4e909fe18148798cb285df14c43e88f3708da003420785c919ce37ba16bc69f00921dc41048af0817337b4024869f0b12163c5098a110172287c01480950b960f9205cc0b9011e286205cc5891426163c508850b1bda1a7c5a3832105ae330433587d1124e24940068b6116be3aac07282ef0c52189c0a380b90f850bbe9808011074a0c6216bc79705ab239c4e3423f840a2d5c11f90471b290b460f78a0e858703e4199831a8583081c0ed8efb04050af6312820d0c460aca15dc6710c890ace05a831e8003000476d42b180020ac20a4c00102910a9e00089b880a70004029429f800226da01bc001006d0a6e0008f1c851f0004249413d800204f2145c0011dc509f60008e1284e30004912426f800246c2135c001244d0966000919e84af00048d5423b800227b2119c001182d08b60008a08845300044c3421f80021f0210ac00114e1081e0008a748407000451f41fb800229620f4c0011499079e0008a1c83b70004535419180021aaa0c7c0010d49063600086a882ff000453e417b913628a20a1cbcf0d850506592868d0b6904e66f88513015e392c41388830b4904ce6b4889c820b0414098412b81d210843478814825310c42dd831e823333243dd878d02320e84381802902f20e3c145828708ce1b143138b910d8d04663dd83a10e0631443c7878d195e1ec425d909c82271a04668410b8d3e0a6a080c2df0185038627286c481af141448540b98b92418c66b83f1018e21cc2b1840f127a0312058c77f0b5101fe0008987145e29c40978127018501f628e85851cf234b407c875d09c20fa403e80d5018a3d140a085fe80fb071487d831e80b71d940b04045800204e2021c66d133900b669d800c803f01dc09940138db217c2000c01300020114016801f0b0e36e403c80430a6201f410380130225007e0218531005a016c01680130a52010c298807d040e00342e58001008a1e1c137858b003e02e40808bad0dca0852021c02d008601fc45b8a4680fb22dc01640438162010c03e802c8087010c3dc8013008600a408540b9866a03e42c58a8d0ff20f5c3bb4043816200b40098043089214a41378001008a040403e878114961b9417d40b18026000402280790086112431e802d0026035a021c04300ff00b403e80b8808700b413780130002292c51985871b7248ec3dc88b31b4900b60098001008a01fc05882db005a081c006818d0f0e010c52180e1146636f46a540e1948e00040228207001a1e1c20d8997089d010e03f802d040e00342e5826f003e004c000804500860d14080807919c236f42a3404380fe00b4103800d04de007c009875f0606044c0b0402d80fe00b41378a4b00861ee4366818f1491010e03f802d14863cc4519896f04de292c10180b100260004022810116e63c4c4a389491296225c6bf8d6103d23c5c74780430cfa1b5c77b88b0805b3cc413780e1005a1a5c3ba40e184de007c01480950f72063c0bd91a0816301fc00981190026284c03f8a11000201140808f1300f2251c5f38eab01ca2e6450b8dbd16f901fe13780130172442c2a280e100fe284c50d8a0f0ce613dc11981011da6224a03fc26f003e000402282db01c202e42a2910b002601fc33391d3020202c40068f13128e25244748be71a2e35fc15e81291b124b2420a41298dca28d46ff862d02521b5c09681271161038605c854504de29a405c910b0026000402291710a8a25ec5298a3909ee1ee408083971e2633840588949129600346bf8d61010a17342e78e8f082e22c205cce3f0f7200b201fc7f1018100b60bf801384de00b401f89e7005a00fc6de910d01c2007c1168001040e003409587b90202004c05c925b03da251c58a8be701ca3aac7b6412b81c2369400f403f81c2007c016812b040e003401f85cb1b4900fe00f814301c204ac12c8001008a064408087a11296))))) (q (q (q (ReplayFast.packedGroup 6 0x4c42a482e1007e10746e1404f83ce258c08f8a170cd6014c08c8a1b034a2a24493892d110a2bac02787510156283c06486e70dae1b648c08c07036a096c266841f007e28320c4c4ab034e180c32b85a1114206ba064c0c9009e014c08c8a1b03ce069454489310fbe24b45758d7f124e221450b866b197a258c08f86d70db206240d4842f092a21bc0d381a90eae1d4432b890d15861cdc1bf860321010626029811914361b6436b804f03ce069454489310fbe249c5b08963023e0f241e5839106860dbc50687d51b96173c0af879319c6263450840c980a6046450d89630dae1cd407580530232286c0f381a50dfe2a22055c0530232286c0f381a5151224bc6b0892d113235fc50b866b12c6047c20c86e70dd20dca027c0530232286c0f381a5151224945af892716c2285c08f80ab15b236245088a1300ba014c08c8a1b03ce0694544892516be047c50b80ab1b12284c4938b6115b228444b1866b125a22646bf892f1ac2106437486e709ee2b1c20784f308ae13dc613864d034e1b6402740ab815603240728189023e1e1c50681e7034a285c24bd18103da23da0c4c0530232286c0f381a5151224c43ef892f1ac2285c4b184930302062462244938dd21b9c2da86d90e5e0182064ca0f023e02ac3c38a0d0e9e014c08c8a1b03ce0694544892f1ac224945af892d15d6249c44286ad142e19ac65e87971be2284c0648c0713221b9c22d8a11222e172c6bd83f707fa244c4868503178e2284559861e8193047c3c38a0d141e096c3a781a500a6046450d8a1703ce258c50980c908b62842064ca89125e35844968aeb0cd6445c2e58d7b07ee244c21284971116032447d425b80a6046450d81e7034a2a244978d61142e047c26284231736284c12d8a110b963f8212dc2d7092502ae02981191436079c0d28a89124e285c65e811f1186186c28685131422284c055825b081e12645634497892e109224cc51301f2284a24bc88d112219e40f9850488b7278c16b849684b7047c2898a130a1a284428d80530232286c0f381a5151224bc6b0892d15d624c450b866b197a258c60389910dce0dcc50789e305ae096c22d8ab5141a125e5cd8493a1e60b1222dc0530232286c50b81e70cd60694544892d15d6301c37386dd1806258c19d892b035a04a212dcc070dce096a1b9cc2704b7069c0d482aa8253047c4f182d70b0216ec01987b711da379c12d8adf08d502ae08f8cbd03ce014c08c8a1b034a2a2449388c30a26284c2868a110a36285c4978d61125a2bac33580e5158e103c6038c0313221b9c0f680ab0252309c50740ab834e00ba029c11f20f6014c289837280a702ac0f38a170cd606943b1892f1ac2249c442907b1432014c37886f30cae047c3c189630da61b54358842f08b6283409385a888b7258c21790f114221e74738405383ce285c33581a50ec6249c50c811f123624bc6b0892d15d641ec3dd872d00a6258c8c08c07036a1b4c36a845b141a1dbc8788a13142238e4835842301c5116e4968aeb124e22140f38a170cd6258c08f82e304ea284c6768939125102ae0f38a170cd606943b1892f1ac2047c83d80ab21e2244c50841a58126079a029c1e700a6079c50b866b20f61d8c4928b5f034a0dce50982758f76116c57841a5942e362408f40ab941a0e5408f812d14321e0c0f38a170cd6258c3b18927124a24c443388850fbe06941b9837501561d5c28d835b04a2030c06040ab941a0dd41b98885023e28643c18a1712c6246c20382e3015506961ca812d0f060d5c1aa83c3078a09d4128875705c6069405544538c320a548c543d78a260f5a20cc4f70e6e114c20c849088a713dc55f8fa308ae114c25990d3184d124627b860b1cd603aa077c0ef00210c463b281e6855b1a44246831b062e0c4431182ad25611236312820b05510ad604e82b511c102b63bf80ac80070b74001447b8a964a0a070cb8501c111de3dd8730877b1e0c1de431186222b2a239c5970bfd11be2cb85e8802f165c00b40198b2e0062236c5971ac511ae2cb849a88cf165c24f414d8b2e0532230c5970bf100362e2800c88b317040064147828e0032227c5e3001904fe09f800c828b0514006444d8b6e0032220c5b1001910c62ee800c8857178400644158bde0032206c497001910262f5800c87f3126400643f5892200321f7c87300190fb6292800c87cb147c00643e38cd22d9a125c2db04950f7e372888683a7144c47c40218042074a001c0030fc10f763bf8a9e83171df40c543d7889216ca1eac54b241505ee0bd819c85ff1dfc17f43cf8a1a2aaa08bc7bb08cd00a60148116877b14342e843a98d362ae21d0c0230d390e0e1e783de870303644cc4363865e213a1a6c77f16490d1e01388f0868b01ac1c0433da3d6058219bc32f0a650cd628e865e866314744e743278d322f8a18ac62322950c3e385872285f70cb426942f38d321f32177c69f168d04ee199813a80e709a403942d78bca3e3a117c22f02c10b5649181e885a32a8c0f342cfa4ba0582136cdb702c108fe49b8228840337ac11641ef840a01240f7413b81f22e5207ec0490d3208fa05cc5bf001902562e1800c81270c94029cded064203f45098093041202545078049027649740f78c8f0172286c5408ed31506351c6d6826d0f0203940298a0d1ea60c720f7c699172a) (q (ReplayFast.packedGroup 6 0x4408f85cb0a2608543c186d50c2608a445e88d90272088c31b8cf123be22bc43f85a11efe048403f83ab035a38e4061407f833a0b8403f42238e12076c47987110e1e004436e86130c8a07b48b040a1823e172c47986d5213e236445e811f0a2608a40504183823e172c3dd8d8517be1c244a0819f00220c3c26b82030e821a14349822c82f3047c28987bb0daa1b4c366861304520b9470e878d0f1e07a42e48385033a026445e88d9124e181471c817900a609620bccad51646038a04cc783110a059424085a080171fdc08f8797001625cc5298a550cd61e0c36986d51c3a33244f28a4301320e146608d7b03062892005c7f7001605e20c1c92707ee05920bcc11f0a26387466385510b92152c0bc896f1492288c36a8761200e249c17082e3110a168467680c282f3331c6648af102f23ee43dd85c91f92047c28981170ec1059e21083f70455059644288c31efe0b843f84117865e249c4928b6116be335c2b380c701ca438c18d8115044e232a005c6670cd61a047ff863714720cdc0248e1d0f76331c00584bf148e17246098470816f014c055803d016e3db40b1817f065e1d843fb811f124e24945af8df101ca086c18c85bb074e13142a58b5f1b8637c444285130d9a1b6436b88c314ce28ac0578421080e33b44c7803e816f00f40b180ab00a605fc08f8a6f1306295c53487830a261b4c36a8cc1124e24b4492832f110a2bac5af8dc31be21084072831b063207b41d391d7145a1ac4203803e815700f415a80aa811b0eb48958089011a047c38d929f0fd21d7431380b5152a0c7c15790130d8e11ac03484bb029a1e4c18080c4815709d4029803d11da017c055872509c6058c47080f91cf215f43d4857f234605bc3c685090b92044a055c05f02c623b408f87b70b7603e473c857d234605bc043892716c22b6202fc8b300be1efc3d4882880bf23b43db8ad10b76017c3ad8c3518361b0c4ad825f091601b491f933a80bf1edc2dd8ad10bfa1d7431380b50afe136c4f7891906c6034c186405380a600f408f805f072216ec1d683a7098a152c08b816502ce060c537898314ae28b428986130daa1b4c0e78a3d05e605245038761200e0ca4492893105c60b8405b8b5f0fbe02aa0e7c6130a2631543408927124a401c4428b5f080e0b8c6768f4f018600fa0c1c05f007a014c36683a7145616ec38e897f02ca059c31e811f0cf61b6436b8f6d0ec2144c493892d124a22145d28b5f19da37c46e1842f01ca103c3f28bf119aa281419480c9008e0cbc607843882cf16ec38e869b087905962dd83ad02c6045e23b87bb022e3144169405f80a62f7c02f8163842a1b34103405f807a017c1058e0080bf00f4029805f01b2040e033875c80bf2f7c02f913b02c646bc8d1879713ca040c08f41638f2e279489d811f08da2f7c8d181038b96468c0a48761124e2d8429e80c7065e2552033c6250c460cbc94c8b950205017e34d8f950f6e42440b34053807a01463898621009e0e9c0708bb6809f188438986c50a46047c3ae83eb009e16ec23580511c01013e31087130d8a148c26e912d0916414c84d933b0fb6019c64f403d809e18f40f38963023e024c029805f141e088c33386910d321d8c50d89f7124e24b4492892f12620b1c6bf8ba516be35843ef82371426144c6f88dc3081e096c50c86210e2631cc0f6896917da073c01e80070c2a230c3c38a0d01c20e9c1b3836f006a060c715403d9b86144c01e864d1f4623ec3a58162807b370c6f884ef09ea109c4468679085e029472581a90b9e00f40b2425b8f060d6211bc04f00be283c11182bf03cd088e0f3809316ea013c02f8a0f00a6079c08f822314323b543c188c30a26284c4b084368447013c02f8a0f03ce024c08f86210e2645ec188865d1426249420788e2835f13242898427111a2244450881701d2392c2d285a30f06128c242405f83ce024c11181af143636bc30284e9009e06bc50d8709023e017c50c878300a6079c0498d850f762e843a08ed518c6199c47288ed142506be02f8fe4834b1b4436781a9046e10bc371405f8232079c0498a1b009e1884356863d12c6047c5f485cb1422032402f8a1281931a1c3b4892f1ac2309c0d38be90b9213dc326811f1cd624c43ef892516be24b46bf87971b86105c46e854f054a31b2029c0530eae079c049804f0c7a047c1888927125e2d840d28d610192283c0d78a11222e172c29d83f70152096c8bd82bf8d3210da12dc1e7222e284c2b78e39084e033c4068890835f013c0f38093062206943898621124a2d7c08f875d0a9203646e18169881e3352064c0c905a2013c0f380930622249c0d2862112621f7c4978d61124a2d7c4968d7f16c2286c0298963023e2b6427b8a110eba152406c8df1035a12447a78373015e19840b482a50e6d069683d80c98eae1d440f3809312c6047c08c8a190622249c492892f110a35840648a11222e172c05489130b42169471c80cf0902201440c8661080e04c2064c04f03ce024c18889310fbe24945af8053023e1eec8788ba10f1e283413a847707220dbc1718a1313ee02ae1e18a7b1be20afc0174053809e13140298a1b0f7616ec5d04053823e079c0498a89124e24945af88850e5a01dc3ab8751009e258c83d86d70db2188429184790b4216a42e785cb016623ec50888190eba) (ReplayFast.packedGroup 6 0xd6c02c84a5114e207c00f848284b305843be86131e0509363098229049909460b0839704a21acc0b0877d0daa1b4c3098122849f24fc09d822c824708a478187a50f6a251c1f08d9310b6175c60586390fe5013610a86130daa02840b080050da6026400081db009a079c114821502c2000412683410efa0f5403c8ccf072e0dc43168947128a252c288850f135609f44338d610ee20d4c101824f04a23b643318122809b0d040b0877d1a7a20cc284850b128e07ec5f3804c849b1df428685cb104a3c0c464839d073e26cc2d04099842a09340b0800105b6079c17082e3042a184c11487a10132251c4a58be71ac205841cb800103b60d0410a877d04b20fb4026c161065e022c47082b5009a0ec4584866d048e080a12cc22903f627d471c84211251022e07280f90115093616d81e702c2184c11480991e26251c5f3832f00ce1d741f683ef03f6082c93740998eae3c4c2e580991289022e75581fa800b07a40508163000a0f94218879301160904126855b0aae05cc05c800d033225c2126c3e5046e08ac2a9858502c207ec080858f04050906218879307ca088c11b822b0aa605d40ce80df021e044463780790d26300211bc0b924fa0032115c34b0f8e4b6c22c422382c210c43c9836f07ca08542ad855702e610c41f2800d024206741cb877d238a25143ae886700ce09c20b9c34b09723d7c9308459267611940b58c6e811710c43c983e502c243cc04581fb0162080c080814b0ab6155c7af8403017200342b88145028e277466a414b8eba189431180d4820308540ed8001029620ca058c58f1799022e21883e50b0a0b5c4ef85531ebe100c05c80d5081246bc6168d2c80ff05e41e2403f8eba10ec31282bd0c4610240a389ba800b07a410a80a102c61b54369803f00fe0014045816107321e8c4a28885020225343ef88fd128e08543be8291002206740f4821504520a2c11080f503ce02c419083231cc60c7411681fb03fa144c69c89ba811705841cc87a3128a22144a687df11fa251c68b819d03d21df4114808b0442079c0588321064608b462781db01e2080c2c78241071205cc3c940f1a24219b40fd8cfb03da0b0a058c85b0c26000c4d184a50866207c3e780f1016108861c2897c820305841cc87a3128a23f44428947033a08543be82290b92173c60f84a50866079c40f85cf0c2602c42cc8f9d01e3040441240b180ea1ae412687cf01822c1c412400580fe07a401f819d0142058410a877d0daa1b4c3098229016211fc3cd8947128a216c47e86b901e217242e78793183e129424a836f03ce202c4248253000a0b740d8829881e308543be879b128a221423f8077033a08a42d085a701e2146c0d4810481e3085423f877d0f36447c4a284ed110a23f410185a10b4e1ae42898121048a07ec16b90f306d502c603f81e9007e06740508161042a1b5436986cd045202c40ed8833129625346b087df01e215820bcc1a9034e2482078c2290b92173c3c98c1f092a10bc1b781e710aa195c1cd81a7056e0f1c19182c8816300fc0ce80a102c208543be81630daa1b4c11480b117de1582058c2290b92173c3c98c1f085e0dbc32b839b034e1e8c058887c80ff07a401f819d0142058410a877d02c61b5436982290dea000437b86b100fe03c40bc85a70b92173c3cf8793183e10bc4a6836f0162195c3ef82b682f322147ef40f18d62058437b86f50efa08a41cd87ed07c2173c2d3888511b2158203fc2150d6202840b086f700021bd40f4803f033a1df40b186d50da61b34114812100fe0e441cd8bb70fda17ec0f380b1109a0f842e781a906fa055407885a11192233442d87df1a0e0a5a078c2290a12144c3e7875d03f606b415e8d4080ff0584114879f128e25144a5894d10b622146b087df00fe307c2e4856080ff08a40f3807f0163079c1908323189e08b203fc003134610bc21986570f9e0adc7ab85a0807f02840b0934d014205841cb8341042a1df436a86d30c2608a44338885016200fc35a822b00fe17242ce879306de0d5a01fc0a102c20e5c11482150da61b5405887a3128e23f4442886706821df40b186130d72088c12782510b92173c01f80c10f2610bc1e6812d069e0d2432b80f102f21314657820308ce2572058c88510ce1df437a86f70d661ac411085cf085e195c09680b10eae0d6a03fc5a500fe3c0a115c7570b3e0d6a111c6b90b42094428c803e84431df437a86f70d62169c09681271241060e442886719da049c16c41798da61b54219842f0c260d4c1aa86b5049e094409687f10f9e195c1f98411104103c60b0819d072e1df436a86d30c2608a40f382db01e205e443383531dfa1acc2cd8f0282f305849a6819c81e30e5c3be80f111b225143d186f50dee1582078c2db10ce22141a98efd0442094428c87f08143058c3dd80a103d21e3c1588cc6814308540b180a101e205e2050c0a102f309d40fd40a1823e172c28687bb0daa1b4c30982290abe1ec43d78d111282004426b87410cce05e40f3818303b62b54101869f045a028404c83a7033903c608f85cb042a1e0c0b186d50da6184c11486dd0e221c2438781db002205f407888bd11e6088c6e18139164608b4210866f06761912078c11f0a2608543c1822916c22214461809919ae14ec7bf819d015203c409081ad0755088e0b187110e1e))) (q (q (ReplayFast.packedGroup 6 0x12a151c5e507ca0fd405c800d12820664383911a84570524193817e842317941f282210422155a110c3e50442155a111c00d06961162110c3e5046e08ac2a942179cd605e430341c196ee3c4c9348ceb14590236000910712fa0e14657878b011a06f606f81c0811b08a4101808d023e3874103828f09ee017c0fd8513009e076c0a6c6111aee106c0218aa50b9e35cc15181a70dce0aaa02fc3a900bd02360ce8161072e1e040a681fb0f3e251c5f3852f01be0cbc046850901b2159c0de91b8811b06743c0879f128e23a41018acf0ab6076c1f88f5f0cda0dda02fc08d00bd08461fa823683bf278c5b18b9b11da20ec97b414d8a3a45da08dc2e50155026e3c08fca8083046c2f283210a5e037c4be80410136077c2ad8403253203140b88115044e13c2020c11b0bca037c0e08041044214040a68e1d03ca0ca459a89f883cb0ca450541c1880a15720a6c52f01be0c844aa81c10eba046c190852f00d642244e8804107ca152418d831701ca0e4446380450b7630d405bc2e5016d046e657897c80830c8402080e50a5e25f4146811b21120c6a08dc0df12fa14bc146898d13be07ec1c68caf0442010407282e50422046c04d81df0656156c4318403101e028c06280e902fa053408f82228083010429780df12fa163c1468caf131a217a020c2030082047c70e828f040e0794116906f131a026c3ae80df1de2019c2ad81fb03b60fc428991f083cb3874103828f023e080c1908211032214bc06f897d051a079416c848d03f6076c289841b0c223ecc2b48217118213dc6e04041864201040fd851d0eba3bc460480f902b50b661908309060e0a344c689de808305841908223118e0e5c0ce8385060e0c1402087928447088c1f2843125fe3d7c60f823684470f94218855f02c2080c1908307212e156c1c28f5f001a02e43c68199043e31fc4a0911b0446040211ec21f220d02fe17282cf0c2605841f287830a121d8c49388c305be0b946878bd50daa24bc6b0892516be2f6406c81ad0a92262c0a780bf1416075c369863b0f260dbc17e8d571e9a24a205fc2e51a1e184c0b0854907ca14c44c580bf039618ec36686d314ee316c5368d571b12097205fc0d903fa0f940b085490eb6072405f835d047a0c7a05fc0bf01b10b4e172816113260bf46838d0f03962a1c50542d18c221b9c5a4407b94761e5c4bf821f0e5a01ea099c97f0e5a04ca164c06d131a257c2ab42bf8bee23b44f185811bce2d0c94f8032842b1b3410a42b18bb2129446842338c1e08cc362429f85322e140a3429d832e025214cc3f90ad50426376810885231b0c1fa806c84bf1e6c325860481cf144c2e58eab0a7a0394073425b8c22076a12cc6110dca3912129c3f5017106fe36e911a830f04fc006416d8a261dfc4c2868d20ee3f143a58a98824704841b541078b0234b4216838081e30a7c73c40bd84062bec0fd40a18b423cac30340999a5a4b0473c40898f1a1e3c21590f2809b1474737401f895e12d425992e70c0900663ab875103f60a742b340058eae1d4457f879a800300043ab801f033a001410a80a102c21df40b186d50da6184c114801901120b7416f91c5128e25144a68d9317ce345c47e87df01320bac17682e7019a0e8415b83c3078a129424a83e1068e1fb440a88491d8203a458186671d561ae40fd848108fa0f4c026817903b60a5432440998a7a175c1a3853e8113079c044832f03cd022600f819d183e085436986d501420014000801902c20e142e4877d1fda1e7a00cc19d02c208541c8809903ce307c1c2832f20262edc0b68305060e274405e81bf066e022405d8019085502663ab822905ba0b7c1cd8399013216d41f0894f16c2236471c40998efa1bd43cd8947128a364c47e894f092a0f84424866104a611f457c4001800a085405081610efa184c04c81db0002061c28581fb01e20e4407c90bb11c2398c18f822d03ce0c840f6866f03ae2ab467d40f1800a061c2878511042a184c0508161003e02640ed800102461df436a8229020e251c4a28d1711fa03c4116866f1ec233ec6038663108a228c7d28af9099a120a078c005030e142c0fd80a102c2026400081db0ee203c41014187814202640b082151a7a076a091c50d1a79026600f8005042a028404c850d02c21df43098f710b9614340b0877d0daa1b4c30982290a7a20944648f7f02aa129440f850d0efa209446489470b423dfc35880a70262061c3d24099800a085405081610efa1b543698613045202640fd850b104a236c4a38b251c7227ac3cd4099803e0674069809907220fb401f40d387da307c8d7875d089e10ac311806d028e034c1a24099800a02840b0821503ce02644a391c481330fb447486131d7e080c09d822d03ae3a52026c3ed062609441d1870d057a3c5200fc2150da61b540b180a1000a02641a08613009a007c0f3812304b244ec5f88693040a2f4407f8a8f175e0c5405a425986820932128c41508120042126c32f11c20ad404e80f916120ffa091c16103f6142c1cb877d104a251c794401f82c21df436a86d30c2608a4128801f0dea1bdc09181fb0a162094558886916da22044a78eab085e1d2432b818506b5048e1cb824f10ae2d54794401f84a205843be86d50da6184c1148397049a0964288850f02461e940e88947128a216c43388fd1816) (ReplayFast.packedGroup 6 0x3c2c158400f808202c400780190096287c0b082cf1a1e28c405ccb7b06e21e1c493809713b1012e00c800f016201043bf804b0172079c0fd819d05b60dc41cb8f13161e25146b78232817302c402580190efe003c0208093039e1d944938925125e2f645aa8b5f1ac248743cd8b7725920a9473580b9012e0bd417c836f02be1e4c2e4898d108e2b8c139892081731d5c9af82db159e49c2025c0190efe003c02081ab0126073c3b28927124a24bc5ec8b551ac248743cd8b7708f61a3437a92c90daa012c2e482168097003c02080190356024c3b2892516aa11ec3bf81cf124e2f545bb92c90c260704058804b0d02156c1f8863b03ae316c0ba404b801e006402081ab0126052c0e04019801e0104025854b0032287c0b0898b059e343c5188a731482296c5bd83710c261a0453d8927125e401c4c98bd910ce14546b08517190607443698f4d0495012e218800f016201043c6879306de2e4c0ac838f18de0a1c146804b0ab6154c063823707f2043c08880d50c521b1439c824300f2485c0ce8a0d01262b1200cc00f0162006410181fb0482040200cc00f086202c402080930eca249c4928bd516aa00642ad83f11ebe088c05c81990b8e31fc1ea84e108be01e469192170a0218ea00cc14b07a9003e0588041001e10c44c6801901de287c0b08a4114b62dec4928b5f1b1224cc53640ef931a10c43bf80bd040607ec2898acf1b96076c1c88c5c817b10c44c683870082024c5a08b770722086200cc00f131a09cc21885c90082006450f816113160b3c5398a4114b62dec30987830d02144c4728927125e0b7416f88851ac230f42d0860702a6030a00cc00f029e10c42e4877f017a080c0fd829b0a2604043ae86230146052c94c80c502421694464888517ce209446c8945204237e400c40bd801e10c43bf898d070e09cc2e480410a62024c3b28b41124e24bc3cd8b7717b222146b0839106ce04842d285a70eae146c2898519099e2cdc5098a3507ba39ac0018678801f02c4020800f0f260dbc879807b01de080c0b081e703f61dfc2898163018e156c1f88f5f251e076c6c48c5d0c2207dc02180bd117a0e6c1cc81b515360bb4234416383f6144c3bf804103ce080c56781db1b12317430881f7008602f445e839b073206d454d8bd90646341a077c07b08c2024c3b2892516be03bc5208a5b1b122b3c53640ef81261d944928b5500f61dfc3cd86dd170a03740b1855b1ebe12f48b9928f04ce0d8422180c509ce03ba0b1cb8501a90376313848e80f70fd4006801d853e0514383400f8002003c5398041143e024c3b2892714821b5452d898b125e35844928b5f17b202c4298879306de43cc250801d00063d3c7a68edd1251007617b8d070eae282c62d8c5314d9003e02080930eca24c43ef892f1ac224945aa892717aa1e3406e84610efe1e6c5bb86dd0722003c2ad83f11ebe1e4c1b790f30942100c25e801d0fee06f458d898902c61a0431d827f05da01ec472883314a500763ae862512f24a6418f820d0cb20072007c04101261d944928b5501ba1dfc3cd878d018e1e4c1b790f30942003c1f8814b1636058a007c0c701261d944928b5516ee0e442a991630222052c007410b8dea0f842e7856081bb02c406e879321e6042c2ab855b1ebe088c87584bd01720d7c0a281470ae2250463f8cd5103a0a0c0c6874482171e4c87984a106de1e3402080c702160fc47af8223017205144a08011098a052c0b1c6a30fee024c3b289310fbe24bc6b0892516be2d544938bd917aa05ac31d8d4d0d1a09fc4f4807b05ee20cc3ab82df14a641dc0b1410b818e024c3b289250aa6458c088814b24260e44007c31d03da1a8c3b2892f1ac224945af8b55124e2f645ea816b18ae36346a6868d16362c944c489e90216195c7748a6705be003a0b1c02f0acd037609f822301ba156a058c041008a087c10882570b9210c44c680b10f1e0a1c0f5877f01262d043cd86dd0d8a188446240b182c6024c0584211843e2da20f5c203040e14b40ce41cf941e283434083971d9907063b2892516aa0f520deca19141e284c50b85131a1906ae0b081e703f6067414d82db090d05d64ff8d1d11c903f619980fc82e70f940fd8207040605cc59481da82e70f9406c8173128e2f9c2848207002a082c0c883331b2a2e541d280e50ada103c318821482e71dfc4c28b8303d50456147811482d71d444fd8325132505660ba816b0ab63d7c006411587ca03642a480df017e2ddc3bf8df10722118c0ac40bf817e29ca06fca1f143233ac50d40b196820702046c0b121ed012e7af8d0b0d910106020808d12fa32bc1c5838d0bca037c0de804b1c3a0a3c3b4892717aa14bc19781cb022a03940b985490eba156c3078da882e70a3c3b4892516be37c408f411586320c6c1d790890356089c08a404b92fa32bc2f2808d1e2206f406f838b070a0dbc020832f0eca24944988b5516be1f7c0259107043e0a8c0e78b77078a290452d81a31b1237c453680e515521222025c041011a25f465785e5037a3c443b2892516be2d5419784a1070a012c0b981cf8722340452d8f13144905ce2a5892512622d543ef8b77131628c45208a5b14e635a40e7404b865e14bc4be8caf0bca023478881bd01be0e341c283e5047a08442ad8173044602e40b88ead12822c2408a831d044e)) (q (ReplayFast.packedGroup 6 0x24945af892f1ac224b46bf8885007a047c31e8bf7159e1d741d386250c46028c6a08121017646842898dc31be2006461e8f9b094e16a410d85c907a633942ad8661002a0fc41f08a6f03b2469200cc1a90b9e181a00acc270192105c0c081a4801f010400780150032287c0b082cf1a1e28c4022805b124e2f64641802b012e0f92015c0411a1e0b3c50f8a3106e2016c4938bd905ee031c0b08c83008a025c21889cc803300540078449008200641f2851d01b200ac0f3819d035607ec1cb82db00f22c3c30881db0d3207fc4ab80fc80570f943bf80d901261524025876500f224945aa8b5f0f3e37c41c881fd0055006600a800f008200640f3819d0f020e5c026879f128e216c49f877104590136020801903ce00540ce8371072e1e0416d800f03f601e4789894510ce09c4090804d03562c3c3088acf03b501362c784310442003422c840d0b8e1aec0c988f48033010400780150032013402e877f012614c40378947128a253442d8bcb10ce1f7c90e876300fa0b6c1cb837119063bf49b182f706a606c409782931ee620144208661199609da03ecf250cd627e40798a2880df010400780150032024c7898ebf07aa28a433585fd0ec6249c5ea8771020e272c90b879080bb024c5a089c6809b003c00c801508623d2420085810aae08842fe80d4803301040498015001e11243b28927124a2f645aa8b5f00321dfc4e38b770f364874152877f110a3c4c1a68a251b86144c3a58f9b0172027c0b640198082024c3b2892f1ac224945af8b55124e2f6400a800f0a6210c44e3921d009a1d3c3a88781144a1e4c2b3813703c60dbc072801917120bdc0d18ec5018e2602026c04101261d944938bd9002a24945aa8431138e48740078b5f009a24b4575879f0f361b7456792ab0cd6184414c879f0d1a3c4c1cd8a25232e17ec2c788131dbe155c15c81ad01a90136218858f04410056007844900820d0400a83e50a3a03640d6814f00ba287c0b0898b059e011452d8b7b124e2494497893117b22d7c6b087df1b860134539822f0f262e141b786dd0e021c1c16982a714da05f476e82950f95017600a80d907ca14243ad877f00ba2e0c1348945110a322c60e847921f616a4090926280bb0104007844906820054000804b87ca1dfc06c81ad0a12024c2a48765124e24944428b5516be2ef4346879f0f3641dc6e18df10cae17ec05c821b0cf2223c05784270c7e230a00ac07d00820054167805b125e35844928b5f124e011450f8341001e112452d804b0a2601345398b69045e2b3c536861100ba1d442c7808d1a423a0c4c6878b039601bc505405d80820b3c02d8101124d01366f88dc30a262214396898b0c261e0c7cd88c305be01345368b2308421b5433c86611156018436984f8809b1e0c4c5863d19ca16842d486d50b9a173c0c28104802b003c00a82d70b0243cc05882c904c2305402e8bf8802b013400781fb016200543bf8513017a2514080c885011a02fe5b485c9131a1e2c2d28261024502f65b480150efe1e7c5c18391058a372c3c5866481630134000408581d237c2026c04101262d04026800f010a0b5c8798b77072202c410c808c81630b5c87985810eba0d940e380b1181a18aa058c9ad16650216026877f0082024c00784490eca24945aa8b770f36021405e808c810b0a943b2892f1ac224945af8b55124e22145ec877f0682021405f897314aa41fc1a6818b0dea294c32b85fb0eba188c31280a301621d5c3e781e303a2020c1da82f4816322147cd80b102ad02fe1528b5f16aa22143bf85131b8641d45de85fb111e02e47e2863d0c7e1bbc7cd82b88173001c1e98156810b0a945098a1910661bd43bf851302da001c042409f8c220ae2042c48102ad0136007804b88620232021c13f06cd00562188b69043e1e4c03d90f2801f010400783e5002a010c50f8161059e343c51880b90089010e28e83e50a121dfc02182290406079c0fd819d072e01e41b88f13010a31744a289491296105c0ed8867030635fc6b083311dfa39ac349812d1162081a021c3e50efe036404985490eca24945aa8b5f0f362ddc6e186dd2592103c20d8cd525550056007851d01b214243ad8041002a287c0b080451482296c5bd8681124a02fc5af826918a60b2a00ac043001e14740fd820301b2053c1f2850902e61e34025894717ce370c629840f03b6005439c8cd480970f943bf80d917060002021c00f0a3a03641f2877f0082024c3b2892516aa2e0c5bb83910a922d7c6f880e51b86103c3cd86dd125e35842848115207e0c7c66a81ed03fa06f44c4818d255a0a0c021815d04bd003e020800f0096027c50f8161059e343c518804500b6249c5ec8c83009a025e3c38096813f012c0078041021e040410181e7033a04441908323045a04ec2c28a8d01f21fe40ed840f09c211cc789866d0c22067c4a3809f063904461018041033a0e5c0f382db0efe14c45e08f1300f2251c4a5894d0b0a2a3409d885b1a2e35843ef840f03b609e47358e810cda18443eb800312550406020804b012604047b38a208203003c020804b021e024c3b28925125e2d546b08f131cd6259c08581011455042e3bf868d0f36062c36a810a821f012c007804d8862277c0268f5f046d04063ae8acf0c4e0262077c1d9113902c62408678809701f400740198c0e) (ReplayFast.packedGroup 6 0x2f5436c8a290c22315c4978d61125a2bac46185090a26289402d81d103e60cfc2c0807c80b728a43088763124e230c28d861b17aa2f6462b89310fbe24bc6b0892d15d6002433c8661112220c404080b900b607d205cc513145205ec8c086e7121a10940d38c2681630464516811f05ba0b7c4d4804b00662884026c4190dd20132025ca251b86006402540a3807a152c3fb8765124e2f6490e80a3003700f41b88e0d05b6047c2988bd91186078c64182f70a3614640e887cf0d1e202c00d876510a20dc449789311ac21f7c7408297078a0e4c26040a38fee152c08f8a290cd61d8c49380a31186144c51282752409028e515866b0ec6249c36a89310fbe24bc6b0892516be24b457588850a96047c3ab82dd05be48143dd82750f1e28941b78dc31be2006422980c309520ae203ec04d144100ce28e811f05ae16044f1864f08d600cc15f8de70af203ec008404d89ee1b5c168805c803706a46c84017801e005c0208093002a2ec40cd86ad007a047c3b28927124a2f644338b5f243a013436c801b0f0e0b6c1b8840711860bdc01580a51be21524567402b8c2a1e1c39588490055006e512801b01b22b3a026c119023e28b452b893f1b86281c207820518e500ae33a8254802f003c0cd80410126003c3b2892516be005c312875d0a92006e312811f1b8637c420780e5192e013200bc0d90082024c3b2892717b20054007803d023e005c3dd8af108ee2e842dd84d711aa1d7435b86230146006c90a8a248037024c3b2892717b248744978d61124a2d7c2a585131f36230c16d8a21145600647a78e6b0daa24a200bc04101261d944928015001e00f408f91a10a26006c33d8016803701040498015001e00f43b28925023e144c00b854b0d9a28ac16d86b7200d005e516849d14dd005600b80150056036428e875b001e01f4134801b21e20e9c5c28f9f24c61efc38c90f3032a111c2028c8b063e12dc0fe818f076d01f61348b4a802f0004015851d0082024c3b2892516be1524007811f21e203646f880e50eb601f408f83a7063e070c6d9836d0712098c00b407d81261d944928b5f023e370c2078df101ca2fdc026c20b15e5005601580d90a3a1d6c00790f1023e0a3c0268015045207ec103820300fa076c38980b11ed22c0200ac02b01b2013400790f1051e14243ad8041023e024c2a48763124a2d7c05c8dc3081e02c43b1892516be047c6f8821b01ca43c400a8a39012e125a05cc11f1b86103c8d680b198e61c4c0ff81910cb90136015851d001e43c4147811f0162013411481fb040e080c03e81da809b02c43fb802b001e43c41478041007a047c04985490ec6249c4928bd516be315c6e191ad009a00543c18a3a816300040208093001e43c41478763124a2d7c015854901b2047c6f880e5074e33e202ec1790c1500ae007802b00ba116c16b90f30b0243c40ef82c880bb0174015875d01320fa4696405d801e066c015c00f00560174058800080bb00ac00790f100ba4684058c3a70bfa372c4c68664811b19ec3b289310fbe24bc6b0907305d240e2037c6070c0a3f8427a817880bb003c046804101261d9408f892516be37c4072806f00b9025e3b2892516be24c43ef892f1ac2124c83a81a718890176007808d0082024c3b28097023e1e0c4928b5f1be2039453383a70eba0c7c18c81ed038a460436e8ad112820172046c00f023e025c3c187510e9a023402080930eca24945af803d005637c40728927159e19ec1d38c77140a163c7414097801e025c02080930eca249c046802b023e144c44280b1074e17f405f8dcb0cc902c6007811f0a26010401e80930eca249c7cd90f102fe2f5462b892516be37c4072892f1ac21fdc46182df074e1d7418f81c50c560f34330809f803223ea04bc04101261d944928b5f001e047c2898563007a00ac6f880e5124e22142248bf7159e086c04b86b71f31025e31e811f0eba0e9c67c86231a82028c0908ce50b51023602080930eca24945af800f023e144c2b1840f007a00ac6f880e5125e358449390f10032025c3a687510f0629bc5b48acf02fe163c0468e831a4217244c6878b140e072c303860504c201240d184e913ae047411a8474812f43c44c1811f1be20394289856317aa11241a085311f36025c0bf8a690c22108480382df078219842e683e103b2097204bd0f11f3622142248bf7159e025c0a483a718ed025e31e8983023e29bc309900705be1d746728625074e16a40908d4080b72b0c1be88fa8057003c878811f051e00ac114820303f6081c03e805b03b501f628984f70299016e8788207159e0852015c0410126003c878828f0ec6249c5ec802b0ea22cdc08f8783125e358449688991afe00f40f1805b146a295c52a8e6b1a3e309c2e781a7085e2b3c529890d0831016e3b1892717b2078c4978d61124a2d7c878811f1be20064072805b002a28ec567806f874e0c7c22283190bfa0176199820e80b728f4735889c8057010400790f101260a3c3b18927125e35844968aeb113235fc5ea803d023e00ac62b875d0c1e013451a8a5714a639ac61386d905a210643748178809b1d8c4978d61124a2d7c493811f0a26370c00c8f9b118646b416f80151472012e2108950802b047c3b1892f1ac224945af8df11b8624b46bf83d7002900ae020800f21e2024c1478763124e)))) (q (q (q (ReplayFast.packedGroup 6 0x4542e4850d005a2af44a2402d9e262e340ce40259d3e253a00fc007008a00cc356801f004a024c10f817f005a02e402e8763124e2f5462b892f1ac224945aa8bcb01f501760498763124a2d5402e40b982fe1d8c4938bd518ae24bc6b08bd91496286c6a68e390ea210a47fb889c805b001c022801f004a024c0bf8763124e2f5462b892516aa087c7778ed3005a1b94078877f0f020224514402d804a011400f80071dde024c0bf8763124a2d5410f8a690fa23c4c0448a2c804b007c0bf8033043e01140038115004a3bbc63340258f1a17244f08761124a24bc5aa8d61108e0412011d087020d007e019801f128e2f2c04387610eca052419080b8803f0094016801f043e011433d876118ce249c4978bcb022a2f545ec8d610126008c07dc7a318d638e41cd83990db21d1a013c39b07320aaa012c02d003e00cc310821f008a1b7437580d9020a024c3b0892f1ac2249c5ec8bd50dda1bac36c86d70e5e3a3c08480fb0047009c011802520a2258a083c291089e0e243ca41058ec2249c442878d13c204542e48b251e260c2c7bf885d07b903ee0bc879d0c1902f65d58972805b007c019821f008a001c16a802d00bb25bc3b082a1124e24bc5e5879b0f462f646b08c6b13c20e6436b84ef0126284432b86d9026e10ba016c00705aa007c02286ed0dd625bc3b0892f1ac21b6436b872f00b9007e0828007149600cc3108045003e03ec087892716c202f45c5802c817b188421a8889017a052438b871518ce094400883ed123d03ee0228a4b13061ab410f8a5723aa1e6c3a889e10126286c3b2861d124e2d845ec8e0901bf078c44e401f800e292c01986dd003e043c4938b61017a2e2c1f68ace817b02f41058974803f1b740038a4b130600cc31086ad043e011452b8f13145a03643b0892d124a24bc00f8ba516be35845c68f371c72024c207889d100609fc13d81ed040a087450340d98cce2ff40a440338002037c0bf8761124a2d5402280df24b21e840838033022228aa019c04501be041c06c9259125a2bac3fb86cd14ce0aec0f68033013a024a019c0fb0ea2011406f925902fe249c5ea8c57020e24945aa80330d9a1b645ec8bcb023a2864752901b07360e643a38c6a823b087c5c640fb808a037c0bf892717aa315c08380d9124a2d5401986cd262e117404980f11431036602280df020e05fc4938bd518ae24bc6b0892516aa2f2c07d80d9023a29545338e3907bd04764928b5519d5041e4928b5514de20cc53440df81be041a08ac78f0f1a10ac65741118dc21e84902410f8ec2021c3338454820f03ec082c94717961d84043810181fa052207dc04508f633ac20940f18cf61b645b08af7164a2eec0ee86570ef61f244a740df8682087c02280d901de1dfc286878d171a172404987651702249c492892f110a2d546b080df16ee214c066839b108e0f745698f7e81df087c04440d9843e01140038a49149633ac4a38bcb0eca2e3404940d781de18ea06ac50d0ba60bc2064c5b91455030e250889c817f1dfc26685a0817b10d440140bb899215ba05cc6210d32081415440b1a12e0a42052c32301fa08b2051c9fd23962fb204cd01322763b3a03ec3851631012e286886a8083035c37e4033800e3692015cb6b02dd00565ef85bb09fa2352007c2dd0d11001e0078007009a001c01581db0c220104007803d002a06741b882db023e1e1c114817f040e00cc191822d01e207ec28988c3104e2094479888310d233b404086d900960e4c4c881f304e2108433a404b8c22144c46188f300f900ce0038207005605fc020800f007a00540ce811f0096016c0198e791a5a02645a183e9028502063c3812d1841016e0ed861106e20b6c3c3822903f6144c461882710ee23cc4418e8100b633b436c807d8dae23ec21785b5121a108c603404b800e0002015c041001e00f40038015033a0dc408f863d00960c84191819b045a08ec0fd8513000200ac6398869081e2f9c3e285648097003c003804b009b0464000404b800e0104007803d002a0674025887711b220dc1b882070336013442b88650002188403e802b045a39345f6839103da45f487086bb063d00ae3108713033600f416d820517fa00ac6398699126a3da4365407d8c7a067416d81cb03ae08b411d802a809b06741b8820700b6066c740863d05b608a449f82f5045a08ec0ec804d00021c4c3108c7317fa1d7434c83e7087e018426285b480b70e4c7b7404d840e13dc07e8202809718f4020800f007a001c00a819d06e20b6c5ec8867127e0bd411681cb04760004015c11f0f0e1c4c310875d01b20cd40e4917d048a1a8200dc37105b61e1c5ec88670c36230c64182f71dfa0d4c28d812703621a3c4058d90802f0b6c3e787f1108a0de42194007802e01040498015001e00f408f80a30d5a04640bf8763124e24945ea8bd910ce2d7c62b80070f0e0b6c1b8801b03c60bdc30b861114d2450c015812f014a3bf46f88391066637fc8b485de800f0104007811f007a0054049801701461ab408c817f0ec6249c5ea8c57125e35844928b5f125a2bac44c8d7f110a2f643cb8531145228b436c80b100b601345108033000e1b5c00140338a3a17f42c08033025210b438d8526800f1d3c512804b00322c8c0038e4b1dba23ec4c986d7113e0dbc3c984a50b92187a02dc763124e) (ReplayFast.packedGroup 6 0x8c0038033005e1d943b08d370642199c7ff86a30cd600140038a670efa1dc419b804914a610ac27f82fb183e1e4c1f792ab07aa27d44a3840f17ce11c40868c330446039411b81711b6900be0038023006624bc6b08e39124e2f64002872d007e25fc533866b00aa1d44214805d000e008c019892516aa0f5401f8a670cd600bc1f6892d15d623841d18251004d0156017855f124a2d5401180070fee00cc01f8a67170e19ac4bf892f1ac238e47898931124e1e7c5928c2908ba140c2fd80931432207c40a81dd026a03b43bd902f03b2198c1fb9072805f24945aa8023000e001439687f7006600fc5338b8712fe24bc6b08e3916be249c5ec8b6114aa4c7c28585db1c1200bc3a8805500bb037c50c4055800e008c3fb8927124a2d544978d6100660f5401f8a67170e2d7c98f8a550a16176c5b08e09005e03943358e391e2624c43ef892d15d601543d18cfb072207b4197831c80ab0b94533879900aa0ca460f92ad08560cda02ac5db12fe35a481b80458faa0a02017cb25118602bc017403f925e358471c892516aa1df4419879b164a25ec01f40339492023c523402380461d943b083210126199c24683ef0205008e0198005124a2d54789804507da008c5158313082a09444ee820d07460c7c15e85751e11008e1f6877d238a0e4402a802304a2083415e896d063d01561f68102808b24bc6b08e39124a249c5ec8b610c7a001439680bd008a29542858e0900aa286402e80618ea2037a02ecb550f361a345928285008101564938b61008a29542858e09124a2d7c003931f01ca2d5423d892f1ac238e449887df000a2fc40168a0507220ca40994045924e2d8405e892f1ac238e44928b550efa1e6c592803f8fda22fa019c007149200cc01f89471796328409d89fc807f0fb40038a490efa3c4c3cf8a23072200fa019c007000a00cc62a8ca10eca28cc4fe8321003e024a019c00714861df40028925125e2d545af8d611e261e6c3468b250f3e288c37a85030722205401680330d0627f410292a080671fb437a86dd12de18f436a80611dbe103c22f91cb0e66469402a844b070500b61c28098804f027407c81ed0e7a15fa011c31302763afc064401f840a0ab2002c01f0046076c016800703d2081c11480330d5a0114013877f0b9614343cd8259128e251400280b31b26345c1f1888517fe24ec2a085a10dae1b640da80bf02aa0f4c4c74027804e007c01181db005a001c0f48207043e011408a80ef033a09ac1cb87a10122251c4a4894b11d2225c6bf8d610ee2084c10140438856094a013c01f0046076c308817f005a001c0f48207045200cc10f804503f6142c1818d73022a108421181e70c3a333c1ef819d1b262f9c75580e5008601744a4894b129a35fc6b087df004e081c00381e904520f7c68b8bff03da2f9c75580e503ce4bd4101830300fa0c84191831d045a0a2c024840d04721b2203ec3df0a16364c70486d91a2e184403e81a720fa3a3a03ec83f114a0f2439b8603159101761508b870555010e3ad86270c521e340a385f30189008e0198621000e007c0f48207043e01140788947112e010c3bf87810046067438b8ad700fa03dc02e407d87de1e342208c8a80bb011400f80f1128e2f9c0218033043e1884011800703f607a43bf8781033a3aac072807c808703c44a28885128e216c6c9801f00ba079c31e802d000e07a410380330d5a011402185cb0a1a2b642d080ad040611e4079822d127e06746458974808703c44a3885b003e017410f80430112029207bc25101ed02960f3824f0339010e078894b1ac2251c5f38945003e01740f3800703d200cc02281fb1c72142c7558f9d01ca010c052839700fa0672052c0e50a16219c0f3822900fa067477e81b31c963bb430a89a680fb2b5c38a8145051633e403e40438066188400f8045014a0e441cb804303390296019801f000e07a402e863d014a03c44a381e7040e03ec02240f781ee091c2bf8369040503c600f80330c4200b410f80450f461e841c8819d0f361dfc01187170e2a00440a2926300fb0d9c1b683ef21e61afc215800c80bb18f4016801f000e07a410380330d5a087c022878d13c204542e4805d128e364c56c8203015a01f4079824c815b07a42868945110a16847bf89471b262b644a58d6117ce252411481fb079e012c48986051b86181c29d8fe11c9620fc1ec818919ca20941cc81b680bb011410f8985022900b600f800703d2081c01980450dba1b9437586ed03b6188401680a501e2251c6c9805d07220e5c1cd819d170a010c0568ad918363afc101405d9b26011410f8033003e076c310802303ce001c0f4820701f6017456c80b90405017600f805d03cd03ee41c81db03f627d4207880303da21ec11d40a583ce076c3108207014a0c8c06c8203027a08b411d84f7100604ec20781fb17f63cda078c045043e00cc00f86dd040e1b940ed862101e2008e3bf878100460672078c033003e081c02286e503b6188437686eb0dba001c0f480f107220e5c1cd819d1706010c2e580ad18363afc5748202815b07a42e581fb03a618041fd80ac8087421c1488389008503c63cf8044817310d466a897480bb001c00f81e9040e08a410f808907da0674127885b1d7e15cc101402d8066007c10380450dca076c31086dd000e07a410f878d13c2)) (q (ReplayFast.packedGroup 6 0xfd414e8706806f001400f801d0d5a1cb40038067072e0e641cd8967144601f40498a0d0eca00dc4938a2916c22f64335802500aa1d4421480de80ab18443358765124a2d544938bd51852077402a85fb0ef6003c0ec8b7880fb00741cb8a23011228a433586111982249c496892515d62d7c03e8321065227e419b802708560fd48e791950d7a13fc132407d872e00740448a29198224bc6b0892516aa0e6c1cc83911c7201f43cc92872301025699d83f500d601a414c80b1223618a41598940812333044978d611c72172499f809880ff4cec04283f50e0e43a404a407d8cd60b9400e8c291a9a1b7414c809926760214034806b07ea02c488d86c70c52250415782b280cf001400f801d0d5a1cb403e809100fe024c660892516aa3ca466089310fbe24945aa8a0d12ce19ac6b489a300ce1e7a03fc09100fa001400f807f0652026c00e89f90cd6330419b892d124a01ac1fa808f15d62d5401387a3128206fa03fc01d0eca24945aa8f1300fd0266227842b00da09cc2da88050eca249c5b0823f0cd61dcc1f08c4d0ca901fe49887df125e35844928b5505ca259c3358d69177e10a45c387a31c721be43ea807e8123001400f801d000e02440498765124a2d549ab8037803a1c0403d8acf07da0fbc0b480368123001400f801d000e022451487811ece0c841948a03066e023c766879f0d46251c3b882ef17ce04345848e02811f0fd42158085012a1c1c0cb882881131c043108acf0d8611342208085a67601a4021875b016101f6002801f003a001c511807b0136291a03dc7010c422aa4361807907ea2b3c220933a803b007403e842b07ea01ec64583ee80fb2fd48798b4d06ce0dac1f783a504c20044036840d089e061a033c429113901760d4837507890156308866b0eca24945aa89271852077480387c90cad00fe6b0891280671754572402f8b961dfc5bb82ff069a2f1c01688d9124e181c1dc8764805b14345b0803e804714345bb85cb1a25007e0008005003e008c19e8cc1005d008e003801f149e29cc309898b000a249c4978b6117b222146b080230f0614342e58ad90096230c29e802d0126287c012804504da19ac017cc5b14d900b605485cb0a1a1e0c39682e51c72168402e8604804724bc6b08927000e007c5278a731316001471c802d0126287c0118a6d0cd61b5401780450066282c16181ed0d5e0a9a022c8bf0daa2d8430981dd00cd00be5278927131624bc6b08e390cd622fc40786d30daa10cc4928b5f17b2184c39689e514b63de42b78a970bb6108452080e3001e182c46181a702f200cc3798a0b01d201248c0869f0666326c5484023803e00b450f8093000e293c4978d611c72249c539800500aa0fb403e8023008a1a040174045949e249c4c58bd9008901f64978d611c7224b444c898b046200ba011ca4f004629ca02ac01f005a287c049800714e600140448a4f124e27944978d611c72262c5ec8023008b1d440f1803318b6282a011c6131f36230c16f8c5b04da008c505402d925a2bac003801f149e29cc3098063008a1d3c2a58785005a29b43358055004e296a02aca6d0cd6249c5b08e0905ca24bc6b08e3912621f7c4928b5f125a2bac4c585db00aa282c36a909f07c21f5414085b4805b001c00f8a730c26018c022874f0a9600b40024063924a2d7c4968aeb124e001c52780050642079462d833714da19ac01389e514b61af479b83f100c6103c34f80491e81011600f8a7300fa29b40428044804f0fb4013408587da19ac4968aeb004f009c032c2b504a101164938007149e29b433586d305ca24bc6b08e3916c22494309898b13ca296c4618f79015e01145188407010901165368007149e15bc2108f79015e24945af85db0da60b944978d611c7224c43ef892d15d62e944c5834100aa282c36a804500c901f60028007003e01f4044cc5b04d901f61728a4f125e358471c892710ce2d84539861313161b4c03e83ed01a646bc51889751482018c5b586d507c2129440c880b011214443da80cf19d23d5c2a1408996c2230c1718b1680fb249c5278a730da60b944978d611c722d84309898b13ca296c4618f79015e01f451882e1010b1b541a8407d8c2600b2033c7b511860b7c1a3853f05da469202ac385067246a460f830501b610ac39f4033924e2d843a78e090ea224bc6b0892d174a2f645ea80250512075c21991a517121f9c019402d949e00b42f683a5074629044ee869100ce0eca019c539077d00be75f8a4080471b540eb83472349007e0178023000a001c019805504de1f443b28c5514ce0c84049801f147501560178007000a008c3bf80330a1a1cb430985cb0eca31541928055128e25144a583cf1b2620944428d610a7a012c2d086050152017623f84f9019e203445640558b9614343bf879b0f3e0d3478986f507720f743038bc711b623646c9803f910a14f45598f7e8067328401989fd18aa28cc199820503de1d941568208805f24945aa8023069a00143968007005e292428685cb0fa21f62017c77f124a2d543cd8927110a0014396818b0dea22a401783bd125e35844938b610b962b6488a402f924a2d541a6877f0d1a1e6c37a8503102a20cc3098f130f3e0e4436e892f1ac22d7c493800712de291c511802d005e02e45198e6b021500be508877f1486144c82080848047) (ReplayFast.packedGroup 6 0x80c3088167001206743c3850d04520cb40128207045600043568337094200a471c86071fc2068c47d8027113e232459c40298f0e172c28682e511b6236446b8d9317ce2214124853d027233b471440279b262f9c0734025865a000c08f80070f762bc434f878d02ee11bc27f87410e1e16ec480401f800a007c0004023800a000200ec92f1ac224945af8927110a2d8452989130017172c29d8dc31be241ac6ab89bd035d0016001800b00be008c001811f0a1a00740058119000a249c4978d61124a0024222801f004e00942868787080e2d8429d83f7163e2d7c4428113122600a43088801013d0096286892f1ac20094512402994a6370c6f881af20d5009e4978d6114ae009630381a3022d008e00e80090006002c08c86ad05ca047c3cb800714960b545118761124e249449788851ac202ac7f08b5f0f0e25bc4f28a43080e370c61e86050b4204bc27a83d315d90076001811f0b96007200fc0510005007600182e50f2e001c00e80ab13c90076001811f0b9e0b940558009000e288c001800b02320b543b08925023e1e1c2038b5f124e292c4b78a431b86013c52389970842230c17189508017000c05b827505ca014c005400980060e140144005810e08ac3b04003800e001400f8009003a000c0f4850d02c21dfc0f382290d5a1cb40118025033a01e478982db1552251412d88c2804b172c3bf8341004a25144a5803f002100961a085cb0a1a1dfc1a6868d0f3e004443b88d9108e181c30281410776254c02b804b115e00ec1dc803480232d8456480108047172c286877f15b222bc45a8b6116aa2b7446c834d0d1a211c3038e6b0fb205e4308866d03b22c32001c01d0012001400f80070006024c3b2892716c2293c50f850d0b9614ec88b80cb01aa24bc6b0891313162f64356872d00961fec641806100232d84286853b07ee3e6c4d3802c8007001c00e8009000a000c00f400d81c22722001c0930eca24945aa877f0f361a345bb892f1ac2249c4428bd90d5a1cb41a68f13001a284400188470c0e0f7402081a9076a2f1c403866b0c2200443ab8d9105ed00462d28b07200d000e39686ad0eca24945aa8f13001a28444b7877f124e22145ec85cd00221d5c2cd859903c6000c06040118b9a173c3b2892516aa3c4c39686ad001a288c508896f069a1dfc3cd868d16ee249c5ec8011148e265c33582ff200e201c21782df01a22592008c3910eca24bc6b0892516aa24b45d286ad0e5a18f455481a1008227f48e584c5177a2f74341801114860eec07f8ac1043900760048007003a07a428681610efe172c172801f0d5a008c0ce8f1319c2251c4a283cf1b26221429e853b1c123dfc2d083f7014e131c24280cf101a229a011c009000e00740f4850d0b9605841c2803b115e14f40638ca4803b002400f8005000e0074527850d0b96008c0f28aa914da044c6608a4100921a7c3b8853514b5008e0048007003a293c2e5850d0eca249c5b0853b125e35844428925222e262c00f86ad1c120fdc0118a310f0e101c2d08f7f0c0a131c24280a715c1008e003801d0012293c88b80c70071007600e83290012007c35680050e5a001c012850d0efe172c01383971e2633847668023128a12ac22888850b420f442638485154e13e2013c5cb0a1a1dfc0138947128a252c6c988851ac200cc29e853b0b423dfc489860507a2102c55940278b9614343bf834d16ee1a343cd802f0772010426780a0801b172c286877f124a2b8c5aa800c804b00944fe8aa91982291a00ec009000a007c356872d000e1d944928b55069a0094286801c804b24945aa8927110a1dfc1728b771e260e445118c1f176e17240908c3d03f100762e587d91e2600ba006c02f0fb1002600f86ad000a1cb40038027045205840f4801d033a1e041cb800903ce0b6c0068323045a2aa40ed8f290c22251c4a5827d11d235843b88203027a3a5c3368e3901ad003600e819d06e20b6c0b083970f021ab400681db1e5218444a38945129a364c42d882510ce1f7c012827905ea1444815400d803a01ec0ce4009804e001400f801d033a058439680070112076c308805d064200dc03484a108560fd400483ed008600341288ead245e0c62004c3971e52252c6b0894703b61e040f4822903f609f428589f518ba07dc17182e10842002445684f91d1e015202ec027000a007c04481db0c22058400e819d072e001c794894d0fbe00dc215879306de0adc047806500ab3ca44a38be703b61e040f4822903f609f428589f50ace0b8c170812a806f009c0b08005003e022400e819d072e3ca44a38be7000e07a4657933b089e01b49a0808b065e056c18281e107f235c2013c005003e0074356872d000e00dc4c58a4f045e1d84493892d16c22f6444c80270126487c6878a1f03c63a9444e8e0913ca08c43b88a40804f00dc0038a4f003e08bc3b0892f1ac224b45758005003a28c403d8a6d05ca01740138391072a0e4c71c80550b92024404c86050996301a02ac05500c61b7494382a680c74cec1fa806b003a025488d82af0d8d015604280550dba07b4153405d806e001400f801d146201ec5368611045e018c3b04027822a293c117876112621f7c4968aeb124e2d84536801d146201746b480670b921e2c1978027060e206c52d406793161ab439680c32675015699d807f010a))) (q (q (ReplayFast.packedGroup 5 0x14049800b0eca24bc6b0892d15d6249c4338bd9000600f408f8797132e291c00a875713ca146c28c81e304ea292c3668a490036006400b401b92de047c0be81a701021efc0418a2309aa13ec3304017800e000c08f896f000a00f43cb89e504ea292c3668bd90eae078c28c874f0cd6219c00f8a231906006c1c981d1095a005c27585fa803f001c0018275149625bc36b842f004900560058007132e00140498765124a000c01e8015023209d45248b0b11fe288a00ac00501261d944978d610006047c00c80070006001401e809300161d94493892d15d624945af892f1ac2292c08f896f148e19ac36c80151486468c0118751003e1b5c217802502fa1efc5688b8509aa23b41b790f3171203748e580b5059900961d3890d19f607b465a4023924e24b4575892516be24bc6b08a4b023e25bc523866b0db2005452191a3132e24c43ef88851f36008c46190bf05be00940be807500ee069c3df808d1e1613541f0836f0cc20f141e88156804b249c7cd86d7125a2bac493888507c210bc40c8661121a04c460383d30b51005636c8a470cd625bc08f8df11b86006404b80e5084233ec36b81ed0866003c47b801e801700b40038003005e18f40028093007a047c00587bb023209d438484771aa6009400a85010ece249c5b08b1f01aa14043b3892717b2032402290b0801700bc049803d00561c4c31080d90d5a00f408f80930eca249c5b080d500962c7c4978d61124a2d7c442879700161b641f084a51032227c01487870b96445c489853b1fc22acc1fb861e80531d944938b6101aa2f540148f9b200e0b7c1a383da801718f408f8b8b12262c44005843714ad00ae017811f0eca249c5b080d500962c7c4978d61124a2d7c442863d006619ec36c83e10b96445c48988530a7620bc3fd800b0fde06b4366802b12ea2952019cb5f0c7a047c489819b0016295a016c007000600b4017c79703362792016c007000a024c3b28925000600f40168a4b0f7604643848d5314921274511402d8eca24945af892d174a047c6d2802d18e6103c6e183a9148500b60f68205014500a63aa8765124e2f645b0804b03c63e6c30a83a105f218bc0a840258f06172c4bf8a5502262e040dc88530eca03341fe83f703aa24bc2b78b891ac20dec835843301764022011c997148e292c85f8a22803f265c6b58a22800b000c08d800480130464103811f0b96080c09e828f12290016001811f000e00140f485cb03f614341148009033a1e1c00f81db02ce1844012822d0cde008c08c8207065e00a483584f50db21cbc037816503e23ea2012c005000e07a40fd8003023e172c00f81db15aa) (ReplayFast.packedGroup 4 0x244c11481fb00b618746f8906b033a039427a83a706320c7c41f833303da1eac116400f8006001c08f8005007a002c004820703b618440f485cb0a1a08a45b08bd90db203540258ac90a7610cc0ea83f7068e003c00082f5035a0dbc1b8819d074e2b9c7cf807100e609143df86c30376189c0f681248013000c003800b03d2001401e80110646080423b80fd00120002008c0030016001c002803d0022000c005804c8023047c0f485cb040e004441b887711b2066c0fd861d11d6005c0808202802f081c2e58fe1122608a4475906b0c0e080c27a80eb01fa08b40eb82250042087402385b5052a1f941bd842e802b03341be8b6480270fec34284f700250046103863d023e172c286822916c22f6406a804b15b22b2429d820303aa0fdc07e822d02920b1c3e987e5102222340cd804703f6089441a883d16be35844898fe109b1002e00a80050126002c3b2892516be249c001803d023e00440018005007a2d8408f80d5163e143408c82750fee2c2c2a588c305b60b7c9af8a290b962b640b383c080231d944938b610096035458f850d125e35844968aeb174a2f640bf85cb12262b64429853b03aa0fdc64180170022078c014874d113a3f8401888a51406073400e401196c2172c58f87510021005e5b080d5163e1e0c0224015800e)) (q (ReplayFast.packedGroup 3 0x1dc410184f700261832000c5cb1fc2244c0ed86d70c22143411481fb18a6059c30e86070406068c00080270d5a232436c8059094a229445381391c961e1c30f400d8016000c002803d001e0c84003811f0012081c0ed861103d2172c2868b610db20354564853b0a7a0d1c1738001035a230c3c3819d074e0c6407a92990f7e189c06e800c801f001c001811f000a00f40058009040e05fc0f485cb0a1a1e5c007883710ee22f446c890f12263f8400880170352268c1be801507960b6c5ad4017840e047c2e58fe11226076c36b8229107e1b64219842f0fce243446e82c1008e1dc411681d70449004608f85cb1fc2) (ReplayFast.packedGroup 1 0x16000c026800b0012076c3088003023e001c0f485cb0a1a001401e8797040e05fc36b800f06420c8c100800d112a22f446c88f30002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2108816 : (runProg 6 (evenMask 217) (s2108816,get4 s2108816 0) p2108816).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h44 h47 h48 h50 h54 h58 h59 h64 h76 h89 h91 h114 h122 h123 h125 h126
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2108816 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3390,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z929 91),Z4039,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1721,(R Z2433 u112 112)⟩,⟨⟨(R u71 Z303 71),Z3623,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u54 (R u6 Z1077 6) 54),Z1869,(R u50 Z2661 50)⟩,⟨⟨(R u76 Z555 76),Z3811,(R u76 Z555 76),(R u76 Z555 76)⟩,Z1307,(R Z2059 u112 112),Z2833⟩,⟨⟨(R u7 Z691 7),Z3930,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1512,Z2251,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3452,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z975,Z4078,Z975,Z975⟩,Z1760,(R u121 Z2525 121)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3663,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1127 7),Z1905,Z2693⟩,⟨⟨Z580,Z3841,Z580,Z580⟩,Z1375,(R u121 Z2098 121),Z2853⟩,⟨⟨Z735,Z3952,Z735,Z735⟩,(R Z1560 u27 27),(R Z2297 u47 47),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3517,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1002,Z4112,Z1002,Z1002⟩,Z1795,Z2613⟩,⟨⟨(R u65 Z409 65),Z3721,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u32 Z1172 32),(R u70 Z1949 70),Z2745⟩,⟨⟨Z618,Z3880,Z618,Z618⟩,Z1428,(R Z2142 u58 58),(R Z2906 u118 118)⟩,⟨⟨(R u65 Z828 65),Z3974,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 Z1608 32),(R Z2325 u125 125),(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3570,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1039,Z4136,Z1039,Z1039⟩,Z1833,(R Z2644 u123 123)⟩,⟨⟨Z466,Z3763,Z466,Z466⟩,(R u57 Z1234 57),(R u71 Z2002 71),Z2808⟩,⟨⟨(R u6 Z651 6),Z3906,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1462,Z2185,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z876,Z3998,Z876,Z876⟩,(R u65 Z1675 65),(R u126 Z2363 126),Z3341⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3415,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z937,Z4045,Z937,Z937⟩,(R Z1743 u114 114),(R (R u48 (R Z2459 u47 47) 48) u64 64)⟩,⟨⟨(R u71 Z311 71),Z3641,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1095 70),Z1880,Z2665⟩,⟨⟨(R u76 Z561 76),Z3824,(R u76 Z561 76),(R u76 Z561 76)⟩,(R (R Z1319 u89 89) u122 122),Z2064,Z2837⟩,⟨⟨(R u7 Z703 7),Z3934,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u126 Z1517 126),(R u76 Z2258 76),(R Z3129 u62 62)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3477,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z981,Z4084,Z981,Z981⟩,Z1772,(R u121 Z2532 121)⟩,⟨⟨(R u1 Z376 1),Z3689,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1139 71),(R u54 (R u6 Z1915 6) 54),(R Z2697 u114 114)⟩,⟨⟨Z592,Z3860,Z592,Z592⟩,(R u32 Z1393 32),(R u121 Z2106 121),Z2857⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3958,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1575,(R Z2302 u47 47),Z3246⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3524,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1006,Z4118,Z1006,Z1006⟩,Z1799,(R Z2620 u59 59)⟩,⟨⟨Z428,Z3737,Z428,Z428⟩,Z1186,(R u7 Z1965 7),(R (R Z2751 u118 118) u125 125)⟩,⟨⟨(R Z627 u69 69),Z3884,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1436,Z2150,Z2910⟩,⟨⟨(R Z840 u89 89),Z3982,(R Z840 u89 89),(R Z840 u89 89)⟩,(R (R u32 Z1612 32) u64 64),Z2329,Z3320⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3593,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1048,Z4154,Z1048,Z1048⟩,Z1839,(R u50 Z2648 50)⟩,⟨⟨(R (R Z495 u12 12) u27 27),Z3778,(R (R Z495 u12 12) u27 27),(R (R Z495 u12 12) u27 27)⟩,Z1274,Z2011,Z2813⟩,⟨⟨(R u70 Z664 70),Z3912,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1478 u125 125),(R (R Z2194 u44 44) u59 59),(R (R (R Z3077 u44 44) u59 59) u64 64)⟩,⟨⟨(R Z896 u114 114),Z4006,(R Z896 u114 114),(R Z896 u114 114)⟩,(R u65 Z1682 65),(R Z2377 u112 112),Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3424,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z951,Z4052,Z951,Z951⟩,Z1747,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z315,Z3651,Z315,Z315⟩,Z1110,Z1886,Z2679⟩,⟨⟨(R u76 Z569 76),Z3828,(R u76 Z569 76),(R u76 Z569 76)⟩,(R u91 Z1354 91),(R u57 Z2074 57),Z2841⟩,⟨⟨(R u71 Z720 71),Z3940,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1534,(R u76 Z2265 76),(R u126 (R (R Z3207 u122 122) u125 125) 126)⟩⟩,⟨⟨⟨Z88,Z3500,Z88,Z88⟩,⟨Z992,Z4089,Z992,Z992⟩,Z1777,(R u54 (R u50 Z2547 50) 54)⟩,⟨⟨(R u1 Z383 1),Z3708,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1150 71),(R u6 Z1923 6),(R u54 Z2703 54)⟩,⟨⟨(R Z601 u5 5),Z3864,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u91 Z1405 91),Z2117,(R u54 Z2863 54)⟩,⟨⟨(R u1 Z798 1),Z3962,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1584 u96 96),Z2307,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3547,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1022,Z4123,Z1022,Z1022⟩,Z1811,Z2626⟩,⟨⟨(R Z443 u12 12),Z3746,(R Z443 u12 12),(R Z443 u12 12)⟩,Z1202,(R u7 Z1977 7),(R u54 Z2757 54)⟩,⟨⟨Z633,Z3896,Z633,Z633⟩,Z1449,Z2161,(R u57 Z2925 57)⟩,⟨⟨(R u50 Z854 50),Z3988,(R u50 Z854 50),(R u50 Z854 50)⟩,(R u1 Z1647 1),Z2334,Z3325⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3611,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1055 u69 69),Z4159,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1848,Z2652⟩,⟨⟨(R u91 (R u76 Z503 76) 91),Z3784,(R u91 (R u76 Z503 76) 91),(R u91 (R u76 Z503 76) 91)⟩,Z1283,(R u48 Z2022 48),Z2818⟩,⟨⟨(R u70 Z673 70),Z3918,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1482 32),Z2201,Z3098⟩,⟨⟨Z905,Z4010,Z905,Z905⟩,Z1693,Z2422,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3441,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z964,Z4058,Z964,Z964⟩,Z1752,(R u57 Z2499 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3656,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1120 7),Z1895,Z2683⟩,⟨⟨(R u76 Z576 76),Z3833,(R u76 Z576 76),(R u76 Z576 76)⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R u57 Z2081 57),Z2846⟩,⟨⟨(R u71 Z727 71),Z3946,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1543 32),Z2281,Z3226⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3510,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z998,Z4107,Z998,Z998⟩,Z1784,(R u54 (R u50 Z2560 50) 54)⟩,⟨⟨(R u65 Z396 65),Z3715,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1156 71),(R u70 Z1938 70),Z2726⟩,⟨⟨Z610,Z3870,Z610,Z610⟩,(R u76 Z1415 76),Z2135,Z2890⟩,⟨⟨(R u1 Z811 1),Z3970,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1593 32),Z2315,(R u126 Z3291 126)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3564,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1032,Z4129,Z1032,Z1032⟩,(R Z1825 u44 44),Z2636⟩,⟨⟨Z457,Z3759,Z457,Z457⟩,(R Z1215 u96 96),(R u71 Z1994 71),(R u54 (R u50 Z2766 50) 54)⟩,⟨⟨(R u6 Z644 6),Z3900,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1453,(R Z2167 u122 122),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u50 Z863 50),Z3994,(R u50 Z863 50),(R u50 Z863 50)⟩,(R u1 Z1659 1),(R Z2354 u62 62),Z3333⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3616,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1069 6),Z4166,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1852,Z2656⟩,⟨⟨(R u91 (R u76 Z510 76) 91),Z3791,(R u91 (R u76 Z510 76) 91),(R u91 (R u76 Z510 76) 91)⟩,(R Z1293 u58 58),Z2034,Z2823⟩,⟨⟨(R u70 Z679 70),Z3922,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1487,(R Z2219 u123 123),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R Z924 u27 27),Z4034,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u50 Z1705 50),(R Z2429 u112 112),Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3410,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z931,Z4042,Z931,Z931⟩,Z1724,(R u48 Z2450 48)⟩,⟨⟨(R u71 Z308 71),Z3625,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1086 70),(R Z1874 u5 5),(R u50 Z2662 50)⟩,⟨⟨(R u76 Z556 76),Z3816,(R u76 Z556 76),(R u76 Z556 76)⟩,Z1312,(R Z2061 u112 112),Z2834⟩,⟨⟨(R u7 Z694 7),Z3931,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1513,Z2252,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3456,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z976,Z4079,Z976,Z976⟩,Z1763,(R u121 Z2528 121)⟩,⟨⟨Z368,Z3665,Z368,Z368⟩,(R u7 Z1129 7),(R u6 Z1909 6),(R Z2694 u114 114)⟩,⟨⟨Z583,Z3854,Z583,Z583⟩,(R u32 Z1386 32),(R u121 Z2100 121),Z2854⟩,⟨⟨Z739,Z3955,Z739,Z739⟩,(R u91 Z1571 91),(R Z2298 u47 47),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩⟩,⟨⟨⟨Z141,Z3519,Z141,Z141⟩,⟨Z1003,Z4113,Z1003,Z1003⟩,Z1796,(R Z2615 u59 59)⟩,⟨⟨(R u65 Z412 65),Z3722,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u32 Z1174 32),(R Z1952 u118 118),(R (R Z2747 u118 118) u125 125)⟩,⟨⟨Z619,Z3881,Z619,Z619⟩,Z1429,(R (R Z2143 u44 44) u58 58),(R Z2907 u118 118)⟩,⟨⟨(R u65 Z830 65),Z3977,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R u32 Z1609 32) u64 64),(R Z2326 u125 125),Z3317⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3581,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1041,Z4137,Z1041,Z1041⟩,Z1835,(R Z2645 u123 123)⟩,⟨⟨Z472,Z3764,Z472,Z472⟩,(R u57 Z1235 57),(R u71 Z2003 71),Z2810⟩,⟨⟨(R u6 Z653 6),Z3907,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1468,(R (R (R Z2191 u44 44) u47 47) u59 59),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z882,Z4003,Z882,Z882⟩,(R u65 Z1676 65),(R u126 Z2365 126),Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3417,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z939 91),Z4047,(R u91 Z939 91),(R u91 Z939 91)⟩,(R Z1744 u114 114),(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64)⟩,⟨⟨(R u71 Z312 71),Z3642,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1097 70),Z1881,Z2666⟩,⟨⟨(R u76 Z562 76),Z3825,(R u76 Z562 76),(R u76 Z562 76)⟩,(R (R Z1320 u89 89) u122 122),(R u57 Z2067 57),Z2838⟩,⟨⟨(R Z709 u47 47),Z3937,(R Z709 u47 47),(R Z709 u47 47)⟩,(R u126 Z1525 126),(R u76 Z2259 76),(R u126 Z3200 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3479,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z986,Z4085,Z986,Z986⟩,Z1773,(R Z2537 u114 114)⟩,⟨⟨(R u1 Z377 1),Z3690,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1142 71),(R u6 Z1918 6),(R Z2699 u114 114)⟩,⟨⟨Z593,Z3861,Z593,Z593⟩,(R (R Z1399 u12 12) u27 27),(R u121 Z2107 121),Z2858⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3959,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1576,Z2303,Z3247⟩⟩,⟨⟨⟨Z190,Z3540,Z190,Z190⟩,⟨Z1013,Z4119,Z1013,Z1013⟩,Z1800,Z2621⟩,⟨⟨Z431,Z3739,Z431,Z431⟩,Z1190,(R u7 Z1968 7),(R Z2752 u125 125)⟩,⟨⟨(R Z628 u69 69),Z3885,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1440,Z2152,(R Z2911 u118 118)⟩,⟨⟨Z845,Z3983,Z845,Z845⟩,(R (R u32 Z1613 32) u64 64),(R u48 Z2330 48),Z3321⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3596,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1051 u69 69),Z4155,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1841,(R u50 Z2649 50)⟩,⟨⟨(R (R Z498 u12 12) u27 27),Z3780,(R (R Z498 u12 12) u27 27),(R (R Z498 u12 12) u27 27)⟩,Z1275,(R u48 Z2013 48),Z2814⟩,⟨⟨(R u70 Z667 70),Z3915,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1479 u89 89) u125 125),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3095⟩,⟨⟨(R Z897 u114 114),Z4007,(R Z897 u114 114),(R Z897 u114 114)⟩,(R u65 Z1684 65),Z2419,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3425,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z952,Z4053,Z952,Z952⟩,Z1748,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3652,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1113 7),Z1889,Z2680⟩,⟨⟨(R u76 Z572 76),Z3829,(R u76 Z572 76),(R u76 Z572 76)⟩,(R u91 Z1356 91),(R u57 Z2076 57),Z2843⟩,⟨⟨(R u71 Z721 71),Z3941,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1536 32),(R u76 Z2269 76),(R u126 (R (R (R Z3209 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3501,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z993,Z4102,Z993,Z993⟩,Z1778,(R u54 (R u50 Z2548 50) 54)⟩,⟨⟨(R u1 Z385 1),Z3710,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1152 71),(R u54 (R u6 Z1924 6) 54),(R u54 Z2704 54)⟩,⟨⟨(R Z602 u5 5),Z3865,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u91 (R u76 Z1409 76) 91),Z2122,Z2869⟩,⟨⟨(R u1 Z804 1),Z3967,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1589 32),Z2309,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3548,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1025 u5 5),Z4126,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1820 u44 44),Z2627⟩,⟨⟨(R u76 Z450 76),Z3749,(R u76 Z450 76),(R u76 Z450 76)⟩,(R Z1210 u96 96),(R u71 Z1988 71),(R u54 (R u50 Z2759 50) 54)⟩,⟨⟨(R u6 Z635 6),Z3897,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1450,(R Z2164 u122 122),(R u57 Z2926 57)⟩,⟨⟨Z856,Z3991,Z856,Z856⟩,(R u1 Z1653 1),Z2336,Z3327⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3613,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1057,Z4161,Z1057,Z1057⟩,Z1849,Z2653⟩,⟨⟨(R u76 Z504 76),Z3786,(R u76 Z504 76),(R u76 Z504 76)⟩,Z1286,Z2023,Z2819⟩,⟨⟨(R u70 Z674 70),Z3919,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1483 32),Z2203,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z911,Z4013,Z911,Z911⟩,(R u50 Z1696 50),Z2424,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3443,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z972,Z4059,Z972,Z972⟩,Z1754,(R u57 Z2502 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3658,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1122 7),(R Z1900 u69 69),Z2690⟩,⟨⟨(R u76 Z577 76),Z3835,(R u76 Z577 76),(R u76 Z577 76)⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R u57 Z2083 57),Z2847⟩,⟨⟨(R u71 Z729 71),Z3947,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1544 32),Z2283,(R (R (R Z3232 u47 47) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3512,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z999,Z4108,Z999,Z999⟩,Z1786,(R (R u50 Z2565 50) u58 58)⟩,⟨⟨(R u65 Z399 65),Z3716,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1158,(R u70 Z1940 70),Z2738⟩,⟨⟨Z612,Z3871,Z612,Z612⟩,Z1416,(R (R Z2138 u44 44) u58 58),Z2891⟩,⟨⟨Z814,Z3971,Z814,Z814⟩,(R u32 Z1595 32),Z2317,(R u126 Z3292 126)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3566,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1034,Z4131,Z1034,Z1034⟩,Z1828,Z2639⟩,⟨⟨(R u76 Z459 76),Z3760,(R u76 Z459 76),(R u76 Z459 76)⟩,(R u57 Z1223 57),(R u71 Z1997 71),(R (R u54 Z2777 54) u62 62)⟩,⟨⟨(R u6 Z647 6),Z3901,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1454,(R Z2168 u122 122),(R u121 Z2942 121)⟩,⟨⟨Z866,Z3995,Z866,Z866⟩,Z1661,Z2360,Z3335⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3617,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u54 (R u6 Z1073 6) 54),Z1860,(R u50 Z2658 50)⟩,⟨⟨Z513,Z3792,Z513,Z513⟩,(R Z1294 u58 58),Z2038,Z2824⟩,⟨⟨Z682,Z3927,Z682,Z682⟩,(R u32 Z1492 32),(R Z2220 u123 123),(R Z3103 u123 123)⟩,⟨⟨Z925,Z4036,Z925,Z925⟩,(R u50 Z1707 50),(R Z2430 u112 112),Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3412,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z933 91),Z4043,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1730,(R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64)⟩,⟨⟨(R u71 Z309 71),Z3629,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1089 70),(R Z1875 u5 5),(R u50 Z2663 50)⟩,⟨⟨(R u76 Z557 76),Z3817,(R u76 Z557 76),(R u76 Z557 76)⟩,(R (R Z1317 u89 89) u122 122),(R Z2062 u112 112),Z2835⟩,⟨⟨(R u7 Z697 7),Z3932,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u126 Z1514 126),(R u76 Z2253 76),(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3465,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z977,Z4080,Z977,Z977⟩,Z1768,(R u121 Z2529 121)⟩,⟨⟨(R u1 Z370 1),Z3666,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1130 7),(R u6 Z1912 6),(R Z2695 u114 114)⟩,⟨⟨Z586,Z3858,Z586,Z586⟩,(R u32 Z1388 32),(R u121 Z2102 121),Z2855⟩,⟨⟨(R u32 Z742 32),Z3956,(R u32 Z742 32),(R u32 Z742 32)⟩,(R u91 Z1572 91),(R Z2299 u47 47),(R (R Z3237 u47 47) u59 59)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3521,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1004,Z4114,Z1004,Z1004⟩,Z1797,(R Z2616 u59 59)⟩,⟨⟨(R Z417 u89 89),Z3733,(R Z417 u89 89),(R Z417 u89 89)⟩,(R u32 Z1178 32),Z1958,(R (R Z2748 u118 118) u125 125)⟩,⟨⟨Z622,Z3882,Z622,Z622⟩,Z1433,Z2147,(R Z2908 u118 118)⟩,⟨⟨(R u65 Z834 65),Z3978,(R u65 Z834 65),(R u65 Z834 65)⟩,(R (R u32 Z1610 32) u64 64),(R Z2327 u125 125),Z3318⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3589,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1043,Z4139,Z1043,Z1043⟩,Z1836,(R Z2646 u123 123)⟩,⟨⟨Z474,Z3775,Z474,Z474⟩,Z1269,(R u71 Z2004 71),Z2811⟩,⟨⟨Z656,Z3908,Z656,Z656⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2192 u44 44) u47 47),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z894 u114 114),Z4004,(R Z894 u114 114),(R Z894 u114 114)⟩,(R u65 Z1679 65),(R u126 Z2372 126),Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3420,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z942 91),Z4049,(R u91 Z942 91),(R u91 Z942 91)⟩,(R Z1745 u114 114),(R (R u48 (R Z2461 u44 44) 48) u64 64)⟩,⟨⟨(R u71 Z313 71),Z3644,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1100 70),Z1883,Z2667⟩,⟨⟨(R u76 Z563 76),Z3826,(R u76 Z563 76),(R u76 Z563 76)⟩,(R Z1321 u122 122),(R u57 Z2070 57),Z2839⟩,⟨⟨(R u71 Z714 71),Z3938,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u126 Z1526 126),Z2263,(R u126 (R (R (R Z3205 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3488,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z987,Z4086,Z987,Z987⟩,Z1774,(R u50 Z2544 50)⟩,⟨⟨(R u1 Z379 1),Z3696,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1144 71),(R u6 Z1920 6),Z2700⟩,⟨⟨Z596,Z3862,Z596,Z596⟩,(R u91 Z1403 91),(R u121 Z2109 121),Z2859⟩,⟨⟨Z792,Z3960,Z792,Z792⟩,(R u91 Z1578 91),Z2304,Z3257⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3545,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1017,Z4120,Z1017,Z1017⟩,Z1803,Z2623⟩,⟨⟨Z440,Z3741,Z440,Z440⟩,Z1193,(R u7 Z1971 7),(R u54 (R u50 Z2754 50) 54)⟩,⟨⟨(R Z630 u69 69),Z3886,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1443,Z2154,(R u57 Z2923 57)⟩,⟨⟨Z847,Z3984,Z847,Z847⟩,Z1640,(R u48 Z2331 48),Z3322⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3602,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1053 u69 69),Z4157,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1846,(R u50 Z2650 50)⟩,⟨⟨(R (R Z499 u12 12) u27 27),Z3782,(R (R Z499 u12 12) u27 27),(R (R Z499 u12 12) u27 27)⟩,Z1277,(R u48 Z2016 48),Z2815⟩,⟨⟨(R u70 Z668 70),Z3916,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2196 u47 47) u59 59),Z3096⟩,⟨⟨Z898,Z4008,Z898,Z898⟩,(R u65 Z1685 65),Z2420,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3427,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z953,Z4054,Z953,Z953⟩,Z1749,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3653,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1116 7),Z1890,Z2681⟩,⟨⟨(R u76 Z574 76),Z3830,(R u76 Z574 76),(R u76 Z574 76)⟩,(R u91 Z1365 91),(R u57 Z2078 57),Z2844⟩,⟨⟨(R u71 Z723 71),Z3942,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1537 32),(R Z2270 u112 112),(R u126 (R (R Z3210 u118 118) u122 122) 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3508,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z995,Z4103,Z995,Z995⟩,Z1780,(R u50 Z2551 50)⟩,⟨⟨(R u1 Z386 1),Z3712,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1153 71),(R u54 (R u6 Z1925 6) 54),(R u54 Z2710 54)⟩,⟨⟨(R Z604 u5 5),Z3866,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u91 Z1410 91),Z2124,(R u54 Z2875 54)⟩,⟨⟨(R u1 Z806 1),Z3968,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1590 32),Z2311,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3550,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1027 u5 5),Z4127,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1823 u44 44),Z2630⟩,⟨⟨(R u76 Z451 76),Z3756,(R u76 Z451 76),(R u76 Z451 76)⟩,(R Z1213 u96 96),(R u71 Z1991 71),(R u54 (R u50 Z2760 50) 54)⟩,⟨⟨(R u6 Z638 6),Z3898,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1451,Z2165,(R u57 Z2927 57)⟩,⟨⟨(R u50 Z858 50),Z3992,(R u50 Z858 50),(R u50 Z858 50)⟩,(R u1 Z1655 1),(R u48 Z2340 48),Z3328⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3614,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1060 6),Z4162,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1850,Z2654⟩,⟨⟨(R u91 (R u76 Z506 76) 91),Z3787,(R u91 (R u76 Z506 76) 91),(R u91 (R u76 Z506 76) 91)⟩,(R Z1291 u58 58),(R u48 Z2025 48),Z2820⟩,⟨⟨(R u70 Z676 70),Z3920,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1484 32),Z2214,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R Z919 u27 27),Z4014,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1698,Z2425,Z3380⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3445,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z973,Z4060,Z973,Z973⟩,Z1757,(R u57 Z2503 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3660,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1124 7),(R Z1901 u69 69),Z2691⟩,⟨⟨(R u76 Z578 76),Z3837,(R u76 Z578 76),(R u76 Z578 76)⟩,(R (R u91 Z1373 91) u123 123),(R u121 Z2093 121),Z2849⟩,⟨⟨(R u71 Z730 71),Z3948,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1549,Z2285,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3514,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1000,Z4109,Z1000,Z1000⟩,Z1789,Z2594⟩,⟨⟨(R u65 Z403 65),Z3718,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1163,(R u70 Z1944 70),Z2739⟩,⟨⟨Z613,Z3872,Z613,Z613⟩,(R u76 Z1417 76),(R (R Z2140 u44 44) u58 58),Z2902⟩,⟨⟨(R u65 Z821 65),Z3972,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1599 32),Z2320,Z3295⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3568,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1035,Z4134,Z1035,Z1035⟩,Z1829,(R Z2641 u123 123)⟩,⟨⟨(R u76 Z460 76),Z3761,(R u76 Z460 76),(R u76 Z460 76)⟩,(R u57 Z1225 57),(R u71 Z1999 71),Z2806⟩,⟨⟨(R u6 Z648 6),Z3902,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1456,(R Z2169 u122 122),(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z872,Z3996,Z872,Z872⟩,(R u65 Z1670 65),(R u126 Z2361 126),Z3337⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3619,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1074 6),Z1864,(R u50 Z2659 50)⟩,⟨⟨(R u91 Z516 91),Z3803,(R u91 Z516 91),(R u91 Z516 91)⟩,(R Z1295 u58 58),Z2043,Z2829⟩,⟨⟨Z686,Z3928,Z686,Z686⟩,(R u32 Z1493 32),(R Z2221 u123 123),(R u57 Z3116 57)⟩,⟨⟨(R u91 Z926 91),Z4037,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u50 Z1710 50),(R Z2431 u112 112),Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3413,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z935 91),Z4044,(R u91 Z935 91),(R u91 Z935 91)⟩,(R Z1742 u114 114),(R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64)⟩,⟨⟨(R u71 Z310 71),Z3632,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1091 70),(R Z1876 u5 5),Z2664⟩,⟨⟨(R u76 Z560 76),Z3823,(R u76 Z560 76),(R u76 Z560 76)⟩,(R (R Z1318 u89 89) u122 122),(R Z2063 u112 112),Z2836⟩,⟨⟨(R u7 Z700 7),Z3933,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u126 Z1516 126),Z2257,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3467,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z980,Z4081,Z980,Z980⟩,Z1769,(R u121 Z2531 121)⟩,⟨⟨(R u1 Z373 1),Z3670,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1132,(R u6 Z1914 6),(R Z2696 u114 114)⟩,⟨⟨Z590,Z3859,Z590,Z590⟩,Z1390,(R u121 Z2104 121),Z2856⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3957,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u91 Z1573 91),(R Z2300 u47 47),Z3245⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3522,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1005,Z4117,Z1005,Z1005⟩,Z1798,(R Z2618 u59 59)⟩,⟨⟨Z421,Z3735,Z421,Z421⟩,(R u32 Z1181 32),(R u7 Z1962 7),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨Z625,Z3883,Z625,Z625⟩,Z1434,Z2148,(R Z2909 u118 118)⟩,⟨⟨(R u65 Z837 65),Z3981,(R u65 Z837 65),(R u65 Z837 65)⟩,(R (R u32 Z1611 32) u64 64),(R Z2328 u125 125),Z3319⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3591,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1045,Z4153,Z1045,Z1045⟩,Z1837,Z2647⟩,⟨⟨Z487,Z3776,Z487,Z487⟩,Z1272,Z2005,Z2812⟩,⟨⟨(R u70 Z661 70),Z3911,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1477 u89 89) u125 125),(R (R (R Z2193 u44 44) u47 47) u59 59),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨(R Z895 u114 114),Z4005,(R Z895 u114 114),(R Z895 u114 114)⟩,(R u65 Z1681 65),(R u126 Z2374 126),Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3422,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z947,Z4051,Z947,Z947⟩,Z1746,Z2488⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3645,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1105 u118 118),Z1884,Z2678⟩,⟨⟨(R u76 Z568 76),Z3827,(R u76 Z568 76),(R u76 Z568 76)⟩,(R u91 Z1353 91),(R u57 Z2072 57),Z2840⟩,⟨⟨(R u71 Z717 71),Z3939,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1528 u96 96),(R u76 Z2264 76),(R u126 (R (R (R Z3206 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3491,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z990,Z4087,Z990,Z990⟩,Z1775,(R u50 Z2545 50)⟩,⟨⟨(R u1 Z382 1),Z3707,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1148 71),(R u54 (R u6 Z1921 6) 54),(R u54 Z2702 54)⟩,⟨⟨Z599,Z3863,Z599,Z599⟩,(R u91 (R u76 Z1404 76) 91),Z2112,(R u54 Z2862 54)⟩,⟨⟨(R u1 Z795 1),Z3961,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u91 Z1579 91),Z2306,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3546,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1019,Z4122,Z1019,Z1019⟩,Z1805,Z2624⟩,⟨⟨(R Z442 u12 12),Z3742,(R Z442 u12 12),(R Z442 u12 12)⟩,Z1196,(R u7 Z1974 7),(R u54 Z2756 54)⟩,⟨⟨(R Z631 u69 69),Z3895,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1445,Z2156,(R u57 Z2924 57)⟩,⟨⟨(R u50 Z849 50),Z3987,(R u50 Z849 50),(R u50 Z849 50)⟩,(R u1 Z1644 1),(R u48 Z2333 48),Z3323⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3603,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1054 u69 69),Z4158,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1847,(R u50 Z2651 50)⟩,⟨⟨(R u76 Z501 76),Z3783,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1280,(R u48 Z2019 48),Z2817⟩,⟨⟨(R u70 Z670 70),Z3917,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1481,Z2200,Z3097⟩,⟨⟨Z902,Z4009,Z902,Z902⟩,Z1687,Z2421,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3430,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z959,Z4057,Z959,Z959⟩,Z1751,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3654,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1118 7),Z1892,Z2682⟩,⟨⟨(R u76 Z575 76),Z3831,(R u76 Z575 76),(R u76 Z575 76)⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R u57 Z2080 57),Z2845⟩,⟨⟨(R u71 Z726 71),Z3945,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1538 32),Z2276,Z3211⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3509,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z996,Z4104,Z996,Z996⟩,Z1783,(R u54 (R u50 Z2553 50) 54)⟩,⟨⟨Z391,Z3713,Z391,Z391⟩,(R u71 Z1155 71),(R u70 Z1935 70),Z2712⟩,⟨⟨Z609,Z3868,Z609,Z609⟩,(R u91 (R u76 Z1411 76) 91),Z2126,(R Z2884 u64 64)⟩,⟨⟨(R u1 Z809 1),Z3969,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1592 32),Z2313,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3563,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1028 u5 5),Z4128,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R Z1824 u44 44),Z2632⟩,⟨⟨Z454,Z3758,Z454,Z454⟩,(R Z1214 u96 96),(R u71 Z1993 71),(R u54 (R u50 Z2765 50) 54)⟩,⟨⟨(R u6 Z642 6),Z3899,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1452,(R Z2166 u122 122),(R u57 Z2928 57)⟩,⟨⟨(R u50 Z860 50),Z3993,(R u50 Z860 50),(R u50 Z860 50)⟩,(R u1 Z1656 1),(R u48 Z2342 48),Z3331⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3615,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1063 6),Z4164,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1851,Z2655⟩,⟨⟨(R u76 Z507 76),Z3789,(R u76 Z507 76),(R u76 Z507 76)⟩,(R Z1292 u58 58),(R u48 Z2028 48),Z2821⟩,⟨⟨(R u70 Z677 70),Z3921,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1486,(R Z2217 u123 123),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R Z923 u27 27),Z4032,(R Z923 u27 27),(R Z923 u27 27)⟩,(R u50 Z1701 50),Z2427,Z3382⟩⟩⟩,⟨⟨⟨⟨Z35,Z3446,Z35,Z35⟩,⟨Z974,Z4062,Z974,Z974⟩,Z1758,(R u57 Z2505 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3661,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1126 7),(R Z1904 u69 69),Z2692⟩,⟨⟨(R u76 Z579 76),Z3840,(R u76 Z579 76),(R u76 Z579 76)⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R u121 Z2096 121),Z2850⟩,⟨⟨(R u71 Z732 71),Z3951,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1550,Z2294,(R (R (R Z3234 u47 47) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3515,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1001,Z4110,Z1001,Z1001⟩,Z1794,Z2606⟩,⟨⟨(R u65 Z405 65),Z3719,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u32 Z1168 32),(R u70 Z1946 70),Z2742⟩,⟨⟨Z616,Z3875,Z616,Z616⟩,(R u76 Z1421 76),(R (R Z2141 u44 44) u58 58),Z2903⟩,⟨⟨(R u65 Z824 65),Z3973,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1601 32),(R Z2323 u125 125),(R u126 Z3301 126)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3569,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1037,Z4135,Z1037,Z1037⟩,Z1832,(R Z2642 u123 123)⟩,⟨⟨(R u76 Z463 76),Z3762,(R u76 Z463 76),(R u76 Z463 76)⟩,(R u57 Z1226 57),(R u71 Z2000 71),Z2807⟩,⟨⟨(R u6 Z650 6),Z3905,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1457,Z2170,Z3052⟩,⟨⟨Z873,Z3997,Z873,Z873⟩,(R u65 Z1673 65),Z2362,Z3339⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3620,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u54 (R u6 Z1076 6) 54),Z1866,(R u50 Z2660 50)⟩,⟨⟨(R u91 Z519 91),Z3810,(R u91 Z519 91),(R u91 Z519 91)⟩,Z1306,Z2049,Z2832⟩,⟨⟨(R u7 Z688 7),Z3929,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1506 u62 62),(R Z2222 u123 123),(R u57 Z3117 57)⟩,⟨⟨Z928,Z4038,Z928,Z928⟩,Z1715,(R Z2432 u112 112),Z3388⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2108816 ok2108816)
