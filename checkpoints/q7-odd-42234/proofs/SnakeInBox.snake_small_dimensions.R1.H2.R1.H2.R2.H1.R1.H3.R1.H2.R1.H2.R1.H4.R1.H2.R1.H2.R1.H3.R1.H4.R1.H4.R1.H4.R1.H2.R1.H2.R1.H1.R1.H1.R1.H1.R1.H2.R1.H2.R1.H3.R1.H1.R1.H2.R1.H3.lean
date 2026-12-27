import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2307197 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 3195139) (lf 286727) (lf 286727)) (lf 1384489) (lf 140200551866551) (lf 51133398294605)) (node (node (lf 270353) (lf 3277119) (lf 270353) (lf 270353)) (lf 3288719399) (lf 117111747289283) (lf 55531981545509)) (node (node (lf 252219172996694024) (lf 14227767303) (lf 252219172996694024) (lf 252219172996694024)) (lf 32989107224596) (lf 120410416439491) (lf 110016382146554406048989228)) (node (node (lf 6375596055) (lf 116560447045686) (lf 6375596055) (lf 6375596055)) (lf 104466222637210) (lf 6107603027) (lf 132507192074417))) (node (node (node (lf 73735) (lf 3260685) (lf 73735) (lf 73735)) (lf 101716705222793) (lf 292766964886405152) (lf 139103053766861)) (node (node (lf 5570256915) (lf 3342673) (lf 5570256915) (lf 5570256915)) (lf 16040452267) (lf 598087) (lf 60479716769830)) (node (node (lf 32437539397651) (lf 11275477032) (lf 32437539397651) (lf 32437539397651)) (lf 101167352037526) (lf 14027432139) (lf 139104396091565)) (node (node (lf 35736342732825) (lf 109964048269376) (lf 35736342732825) (lf 35736342732825)) (lf 68723839311917) (lf 50583239688212) (lf 679987))) (node (node (node (lf 7379454313395251101828) (lf 3277079) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 10994736881380318609451) (lf 9445602264933595480224) (lf 6376087631)) (node (node (lf 10182981046451145187346) (lf 3219847) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 132503030849709) (lf 43985364615176) (lf 59930565173291)) (node (node (lf 837756402579759250) (lf 15704662122) (lf 837756402579759250) (lf 837756402579759250)) (lf 3825541145) (lf 6375989323) (lf 8523735147)) (node (node (lf 3422871587) (lf 125358553464916) (lf 3422871587) (lf 3422871587)) (lf 1135012671898615964) (lf 6308904982) (lf 141304224653533))) (node (node (node (lf 385055) (lf 3309863) (lf 385055) (lf 385055)) (lf 4094009381) (lf 46734143692867) (lf 6308986912)) (node (node (lf 3691241495) (lf 16912523388) (lf 3691241495) (lf 3691241495)) (lf 3691405347) (lf 8560262138234951729288) (lf 62129722712165)) (node (node (lf 14832345243) (lf 138548666662936) (lf 14832345243) (lf 14832345243)) (lf 34638710399027) (lf 1712209) (lf 1144046262788374702)) (node (node (lf 94569275629700) (lf 139653681234026) (lf 94569275629700) (lf 94569275629700)) (lf 69823216672815) (lf 414381199000682522) (lf 140754603065566)))) (node (node (node (node (lf 1161964990027153414) (lf 3260675) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 252224121671548936) (lf 140200551833759) (lf 68725718605853)) (node (node (lf 1319057) (lf 3195205) (lf 1319057) (lf 1319057)) (lf 4228243499) (lf 125907840344261) (lf 55531914428452)) (node (node (lf 88520954929289) (lf 15301640199) (lf 88520954929289) (lf 88520954929289)) (lf 30239992635415) (lf 981897982156300482) (lf 139104396091627)) (node (node (lf 12819112095) (lf 131953610063926) (lf 12819112095) (lf 12819112095)) (lf 1548349) (lf 680003) (lf 141303419347153))) (node (node (node (lf 1122439) (lf 3211535) (lf 1122439) (lf 1122439)) (lf 8560081976655523119240) (lf 141300197744825) (lf 1135028616763637916)) (node (node (lf 10403111059) (lf 3178861) (lf 10403111059) (lf 10403111059)) (lf 8781505959783715651750) (lf 113812943986883) (lf 132506789388457)) (node (node (lf 10404224882845128286226) (lf 12483436602) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4362543159) (lf 14027432133) (lf 9298226494919463764140)) (node (node (lf 87045020344130017658339344) (lf 128655746220096) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 95509714830349899919622172) (lf 14564368581) (lf 1876181))) (node (node (node (lf 1207006484530167824) (lf 3277083) (lf 1207006484530167824) (lf 1207006484530167824)) (lf 129205167055019) (lf 4765294659) (lf 69825364451359)) (node (node (lf 117108525703317) (lf 1187973) (lf 117108525703317) (lf 117108525703317)) (lf 106114751766697) (lf 128107132035271) (lf 495455339819909162)) (node (node (lf 1946378261) (lf 16912621692) (lf 1946378261) (lf 1946378261)) (lf 4362543145) (lf 7449862223) (lf 69826438324271)) (node (node (lf 1351717) (lf 139652204838996) (lf 1351717) (lf 1351717)) (lf 35738356244511) (lf 119311307448473) (lf 16980353213))) (node (node (node (lf 1302673) (lf 3244331) (lf 1302673) (lf 1302673)) (lf 11879686315) (lf 55531042021443) (lf 827491)) (node (node (lf 100615985488019) (lf 1187975) (lf 100615985488019) (lf 100615985488019)) (lf 3825623077) (lf 58829040083011) (lf 68726792478821)) (node (node (lf 14832345237) (lf 105564391079976) (lf 14832345237) (lf 14832345237)) (lf 33539064487963) (lf 5436448841) (lf 1974385)) (node (lf 30239321546787) (lf 96114251522628260181950494) (lf 121510733373595) (lf 1153061708313116862)))) (node (node (node (node (lf 1597575) (lf 3178761) (lf 1597575) (lf 1597575)) (lf 128104447402149) (lf 9371806279240076607646) (lf 8389369933)) (node (node (lf 1543675923) (lf 3162443) (lf 1543675923) (lf 1543675923)) (lf 7449600047) (lf 8412670170696942895236) (lf 15638241477)) (node (node (lf 119309428007063) (lf 16107044871) (lf 119309428007063) (lf 119309428007063)) (lf 252231819058266134) (lf 6241755211) (lf 130307900350669)) (node (node (lf 14966579355) (lf 109963645616186) (lf 14966579355) (lf 14966579355)) (lf 4094124077) (lf 1744981) (lf 9445818464107210014928))) (node (node (node (lf 1122313) (lf 3326223) (lf 1122313) (lf 1122313)) (lf 1400875) (lf 141300197728441) (lf 6376087631)) (node (node (lf 46730922074131) (lf 3342701) (lf 46730922074131) (lf 46730922074131)) (lf 35737416605737) (lf 1646665) (lf 131957033566376)) (node (node (lf 120407194837147) (lf 13422960712) (lf 120407194837147) (lf 120407194837147)) (lf 35737953558569) (lf 15906611405) (lf 69826572574827)) (node (node (lf 864779649745649808) (lf 116561655005256) (lf 864779649745649808) (lf 864779649745649808)) (lf 139100906021037) (lf 14832803989) (lf 8389492828))) (node (node (node (lf 1286277) (lf 3277089) (lf 1286277) (lf 1286277)) (lf 128655344124075) (lf 5033746499) (lf 140202699612319)) (node (node (lf 30238247673875) (lf 12483338298) (lf 30238247673875) (lf 30238247673875)) (lf 7084346957107568115856) (lf 114912455598217) (lf 130307900137643)) (node (node (lf 4093911069) (lf 100065759117336) (lf 4093911069) (lf 4093911069)) (lf 106115288719513) (lf 16040730831) (lf 140203907735787)) (node (node (lf 55528357404707) (lf 138553095848026) (lf 55528357404707) (lf 55528357404707)) (lf 69823350956087) (lf 119311240331416) (lf 8523726942))) (node (node (node (lf 1433735) (lf 3211569) (lf 1433735) (lf 1433735)) (lf 11879686309) (lf 55531042086981) (lf 876643)) (node (node (lf 819742003734659206) (lf 12214255623) (lf 819742003734659206) (lf 819742003734659206)) (lf 3422855189) (lf 12175328513094859710530) (lf 68726792478765)) (node (node (lf 2214846491) (lf 125355600674856) (lf 2214846491) (lf 2214846491)) (lf 279256166205636634) (lf 114912858317001) (lf 62129722499121)) (node (lf 3154436131) (lf 140200686117051) (lf 999920078253801626) (lf 141304358904001)))) (node (node (node (node (lf 1220741) (lf 3326217) (lf 1220741) (lf 1220741)) (lf 128105521160359) (lf 292768064666533936) (lf 105181121517887267174711324)) (node (node (lf 1812127763) (lf 3293515) (lf 1812127763) (lf 1812127763)) (lf 12819243183) (lf 4899528771) (lf 6644359207)) (node (node (lf 7969822186296669536392) (lf 17046683655) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105015777091735) (lf 7315529805) (lf 139104396091621)) (node (node (lf 8191210140627843104918) (lf 128655343566906) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860061) (lf 51132995510293) (lf 9445818464106941382832))) (node (node (node (lf 9740205152083120300038) (lf 3277077) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 58827831894059) (lf 141300197630113) (lf 1040479)) (node (node (lf 1946361877) (lf 3309935) (lf 1946361877) (lf 1946361877)) (lf 91882494582086001678942224) (lf 44535120437257) (lf 1925227)) (node (node (lf 102815008776339) (lf 14630920282) (lf 102815008776339) (lf 102815008776339)) (lf 3825655833) (lf 5436465223) (lf 7584211023)) (node (node (lf 2885984291) (lf 131954818023496) (lf 2885984291) (lf 2885984291)) (lf 864795044787617948) (lf 6376022039) (lf 68726725247036))) (node (node (node (lf 1679517) (lf 3309861) (lf 1679517) (lf 1679517)) (lf 7315234859) (lf 13624713411) (lf 6376103969)) (node (node (lf 3691192343) (lf 14630821978) (lf 3691192343) (lf 3691192343)) (lf 483379) (lf 119311039013001) (lf 1071986469458493610)) (node (node (lf 6241624093) (lf 119856968712216) (lf 6241624093) (lf 6241624093)) (lf 105565532897432) (lf 14966972615) (lf 140203907735727)) (node (node (lf 6778331173) (lf 138553766936676) (lf 6778331173) (lf 6778331173)) (lf 34638576148511) (lf 423388948615282762) (lf 141304358887647))) (node (node (node (lf 1695919) (lf 3309885) (lf 1695919) (lf 1695919)) (lf 15906349229) (lf 11953940565911115726917) (lf 7181459491)) (node (node (lf 18143619768329) (lf 12885426183) (lf 18143619768329) (lf 18143619768329)) (lf 32989107339300) (lf 129206509478091) (lf 68727060930637)) (node (node (lf 2080595991) (lf 139649252048936) (lf 2080595991) (lf 2080595991)) (lf 105016045559963) (lf 1080978823360118928) (lf 62129655382064)) (node (lf 100617059377319) (lf 140200686117039) (lf 6241869909) (lf 141304291786944))))) (node (node (node (node (node (lf 286739) (lf 3219847) (lf 286739) (lf 286739)) (lf 26940786663461) (lf 140200551866543) (lf 68725718605909)) (node (node (lf 401425) (lf 3309887) (lf 401425) (lf 401425)) (lf 4228259887) (lf 125907840311491) (lf 59930162274341)) (node (node (lf 252219172996677640) (lf 14228185172) (lf 252219172996677640) (lf 252219172996677640)) (lf 1499191) (lf 129206509461699) (lf 110016824881924623630434348)) (node (node (lf 6375858207) (lf 119858981978166) (lf 6375858207) (lf 6375858207)) (lf 855787295844155546) (lf 5704933443) (lf 141303419363537))) (node (node (node (lf 188423) (lf 3293453) (lf 188423) (lf 188423)) (lf 128104984289417) (lf 106115691421881) (lf 139103053766813)) (node (node (lf 3025491222364862709779) (lf 3277149) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12819226791) (lf 5302181955) (lf 6577242150)) (node (node (lf 50031738724379) (lf 12214255633) (lf 50031738724379) (lf 50031738724379)) (lf 855785096552431766) (lf 13758980293) (lf 9298240007368016167116)) (node (node (lf 2214830105) (lf 116561118134336) (lf 2214830105) (lf 2214830105)) (lf 68723839311901) (lf 121510599237829) (lf 6577340466))) (node (node (node (lf 368669) (lf 3162395) (lf 368669) (lf 368669)) (lf 102816082665643) (lf 9445602264933327044768) (lf 8523604059)) (node (node (lf 86321931657363) (lf 1089543) (lf 86321931657363) (lf 86321931657363)) (lf 106114751783081) (lf 128106595147973) (lf 495455339820105802)) (node (node (lf 981871590655615122) (lf 16107044881) (lf 981871590655615122) (lf 981871590655615122)) (lf 466985) (lf 7449731147) (lf 7449960527)) (node (node (lf 6644097059) (lf 128657088397396) (lf 6644097059) (lf 6644097059)) (lf 1564735) (lf 5503500310) (lf 141304224522429))) (node (node (node (lf 647199) (lf 3326247) (lf 647199) (lf 647199)) (lf 7315234853) (lf 55530236715075) (lf 51683221176352)) (node (node (lf 84022336846697872777953286) (lf 17046741118) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3691405331) (lf 8560262142083443769480) (lf 68727060930667)) (node (node (lf 10805813397) (lf 139648178307096) (lf 10805813397) (lf 10805813397)) (lf 34638710399019) (lf 62127843434573) (lf 1080995317913600174)) (node (node (lf 125355601207428) (lf 138554572243056) (lf 125355601207428) (lf 125355601207428)) (lf 69823216672799) (lf 423388398255423514) (lf 140754603065534)))) (node (node (node (node (lf 1204357) (lf 3293443) (lf 1204357) (lf 1204357)) (lf 252227970163589128) (lf 7084410014100092207262) (lf 6241820749)) (node (node (lf 1450129) (lf 3227973) (lf 1450129) (lf 1450129)) (lf 7449468971) (lf 125908377215173) (lf 59380406452260)) (node (node (lf 101715631349911) (lf 15301927012) (lf 101715631349911) (lf 101715631349911)) (lf 34638307581975) (lf 1053955576194228418) (lf 132507057873101)) (node (node (lf 14966595743) (lf 138550679928886) (lf 14966595743) (lf 14966595743)) (lf 4362575931) (lf 679955) (lf 141303419347121))) (node (node (node (lf 1237127) (lf 3244303) (lf 1237127) (lf 1237127)) (lf 8560118005452542083208) (lf 106115691323553) (lf 1135028616360984732)) (node (node (lf 84672462880915) (lf 3195245) (lf 84672462880915) (lf 84672462880915)) (lf 1450033) (lf 109964519030918) (lf 128108474212521)) (node (node (lf 10404368998033204142098) (lf 12885426193) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3825655849) (lf 14832771277) (lf 9298240007367613317292)) (node (node (lf 106113677910169) (lf 131954281152576) (lf 106113677910169) (lf 106113677910169)) (lf 106115557187757) (lf 14564368533) (lf 16913301716))) (node (node (node (lf 1286289) (lf 3178785) (lf 1286289) (lf 1286289)) (lf 102266259734699) (lf 5033730115) (lf 8523604047)) (node (node (lf 702645114753925252) (lf 10201636888) (lf 702645114753925252) (lf 702645114753925252)) (lf 132503030833321) (lf 114912455614601) (lf 486447590205374506)) (node (node (lf 4093878299) (lf 17046683665) (lf 4093878299) (lf 4093878299)) (lf 4362543129) (lf 14027448523) (lf 8523735119)) (node (node (lf 2751766563) (lf 125358956118106) (lf 2751766563) (lf 2751766563)) (lf 69823350956091) (lf 14564360392) (lf 1153060608667254972))) (node (node (node (lf 1433745) (lf 3260715) (lf 1433745) (lf 1433745)) (lf 11611234469) (lf 46734412161093) (lf 7181475939)) (node (node (lf 711652314142883974) (lf 10201653272) (lf 711652314142883974) (lf 711652314142883974)) (lf 3825623061) (lf 58829979623499) (lf 59930565189709)) (node (node (lf 14832607389) (lf 109962437656616) (lf 14832607389) (lf 14832607389)) (lf 34638576115755) (lf 7583965261) (lf 62129856946257)) (node (lf 2751782947) (lf 106115691405495) (lf 122610245001371) (lf 140203706269886)))) (node (node (node (node (lf 1597587) (lf 3211529) (lf 1597587) (lf 1597587)) (lf 101716705222823) (lf 1581121) (lf 8389369885)) (node (node (lf 1812111379) (lf 3195211) (lf 1812111379) (lf 1812111379)) (lf 4058562945784431853606) (lf 8412670172895966150788) (lf 1062977070777794724)) (node (node (lf 6789122479188201341064) (lf 16107233392) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 279253966913847318) (lf 7315497035) (lf 130307900350637)) (node (node (lf 12819095703) (lf 116560715481146) (lf 12819095703) (lf 12819095703)) (lf 4094124061) (lf 51132995625029) (lf 9445818464107210014896))) (node (node (node (lf 40134926082057) (lf 3178773) (lf 40134926082057) (lf 40134926082057)) (lf 25841543503907) (lf 106115557105825) (lf 8523604059)) (node (node (lf 1946329107) (lf 3162479) (lf 1946329107) (lf 1946329107)) (lf 62126769446957) (lf 44535120453701) (lf 128108407095464)) (node (node (lf 102814874558611) (lf 14227767313) (lf 102814874558611) (lf 102814874558611)) (lf 35737953558553) (lf 8707854109071898132676) (lf 62129856929871)) (node (node (lf 864779649745617040) (lf 119860189937736) (lf 864779649745617040) (lf 864779649745617040)) (lf 139100906021021) (lf 14295802005) (lf 8389492796))) (node (node (node (lf 1417349) (lf 3178789) (lf 1417349) (lf 1417349)) (lf 1417261) (lf 6644359235) (lf 122610177917086)) (node (node (lf 1677910035) (lf 12885991488) (lf 1677910035) (lf 1677910035)) (lf 8855234388183685070992) (lf 128107668906181) (lf 131407411765419)) (node (node (lf 6241394717) (lf 102264782405656) (lf 6241394717) (lf 6241394717)) (lf 101717107875993) (lf 13893198023) (lf 132507192090831)) (node (node (lf 6778298403) (lf 139652607492186) (lf 6778298403) (lf 6778298403)) (lf 69823350956079) (lf 1794139) (lf 8523726910))) (node (node (node (lf 1695879) (lf 3309873) (lf 1695879) (lf 1695879)) (lf 12685025453) (lf 11953868503918762827842) (lf 811075)) (node (node (lf 1253401) (lf 12214919222) (lf 1253401) (lf 1253401)) (lf 4094107685) (lf 12175328519692063703115) (lf 68727060930661)) (node (node (lf 2214846487) (lf 128654135607336) (lf 2214846487) (lf 2214846487)) (lf 270248416591036442) (lf 132505178595529) (lf 62129789829200)) (node (lf 3691307043) (lf 106115691372719) (lf 120960977551514) (lf 141304224686273)))) (node (node (node (node (lf 1351813) (lf 3178765) (lf 1351813) (lf 1351813)) (lf 128104447402121) (lf 292768064666533920) (lf 121510733455565)) (node (node (lf 3422740499) (lf 3342667) (lf 3422740499) (lf 3422740499)) (lf 16040468655) (lf 4899528771) (lf 7449665575)) (node (node (lf 7969822190145161576584) (lf 17046757502) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015642742935) (lf 6241755205) (lf 132507057823949)) (node (node (lf 1318945) (lf 131953878499386) (lf 1318945) (lf 1318945)) (lf 4362575917) (lf 50583239802948) (lf 9445818463007429755056))) (node (node (node (lf 110512261243017) (lf 3162391) (lf 110512261243017) (lf 110512261243017)) (lf 58827831861283) (lf 7121298999747529801888) (lf 778271)) (node (node (lf 46731190542357) (lf 3342703) (lf 46731190542357) (lf 46731190542357)) (lf 91882494649641645491191824) (lf 43985364631620) (lf 61030211084387)) (node (node (lf 120407194820755) (lf 15301640209) (lf 120407194820755) (lf 120407194820755)) (lf 4362543145) (lf 6376005711) (lf 7584210991)) (node (node (lf 3422855203) (lf 138551887888456) (lf 3422855203) (lf 3422855203)) (lf 1135012671898730668) (lf 5570617367) (lf 17249050861))) (node (node (node (lf 1679533) (lf 3162407) (lf 1679533) (lf 1679533)) (lf 3288703013) (lf 13624729795) (lf 6376005665)) (node (node (lf 30238650327059) (lf 15301910628) (lf 30238650327059) (lf 30238650327059)) (lf 417827) (lf 8560262142083443769540) (lf 129758144315562)) (node (node (lf 10805813403) (lf 125354526933016) (lf 10805813403) (lf 10805813403)) (lf 101717040758936) (lf 16040714439) (lf 140203773485263)) (node (node (lf 6778363941) (lf 139653278580836) (lf 6778363941) (lf 6778363941)) (lf 69823216705591) (lf 3468402267056396386330) (lf 141304358887615))) (node (node (node (lf 927837191354318982) (lf 3162431) (lf 927837191354318982) (lf 927837191354318982)) (lf 8707709976289488486564) (lf 112713432342723) (lf 1876069)) (node (node (lf 18143619751945) (lf 12886007872) (lf 18143619751945) (lf 18143619751945)) (lf 32989107339284) (lf 120410282221763) (lf 68727060930605)) (node (node (lf 4228112411) (lf 102266795671606) (lf 4228112411) (lf 4228112411)) (lf 103916399583387) (lf 1080978823360086160) (lf 132507192107241)) (node (lf 95668787273862) (lf 140200686117023) (lf 6241869901) (lf 141304157569216))))) (node (node (node (node (node (lf 548883) (lf 3227907) (lf 548883) (lf 548883)) (lf 2066251531580122365960) (lf 140200551866527) (lf 51133398294557)) (node (node (lf 663569) (lf 3350935) (lf 663569) (lf 663569)) (lf 7449485359) (lf 125908377182403) (lf 59380406698052)) (node (node (lf 101715094462613) (lf 14630469639) (lf 101715094462613) (lf 101715094462613)) (lf 34638307680295) (lf 129207314800843) (lf 110016824868412175078228012)) (node (node (lf 10805829787) (lf 125356540198966) (lf 10805829787) (lf 10805829787)) (lf 103366643761306) (lf 5704933395) (lf 141303419363505))) (node (node (node (lf 319495) (lf 3326221) (lf 319495) (lf 319495)) (lf 6789194545579406164104) (lf 106115691421873) (lf 139103053717661)) (node (node (lf 10134659219) (lf 3342685) (lf 10134659219) (lf 10134659219)) (lf 16040452263) (lf 581699) (lf 7382548518)) (node (node (lf 50031738740763) (lf 12215001142) (lf 50031738740763) (lf 50031738740763)) (lf 104465886920854) (lf 14832738507) (lf 9298240007368016167084)) (node (node (lf 4362346525) (lf 119859653066816) (lf 4362346525) (lf 4362346525)) (lf 8389107757) (lf 14832836821) (lf 2072805))) (node (node (node (lf 630813) (lf 3195163) (lf 630813) (lf 630813)) (lf 129204361732267) (lf 9445602263833815416992) (lf 6376087583)) (node (node (lf 117108257235091) (lf 1106053) (lf 117108257235091) (lf 117108257235091)) (lf 132503030849705) (lf 110514274869385) (lf 495455339820105770)) (node (node (lf 1286173) (lf 16107315312) (lf 1286173) (lf 1286173)) (lf 466969) (lf 6375989319) (lf 7449960495)) (node (node (lf 6644129827) (lf 131955623329876) (lf 6644129827) (lf 6644129827)) (lf 35738356244535) (lf 6308806678) (lf 16980484317))) (node (node (node (lf 647215) (lf 3162411) (lf 647215) (lf 647215)) (lf 7315365933) (lf 46734412128323) (lf 6308888608)) (node (node (lf 100615582834835) (lf 1187847) (lf 100615582834835) (lf 100615582834835)) (lf 3959840803) (lf 8560262142083443753096) (lf 62129722712141)) (node (node (lf 12684894365) (lf 100066832859176) (lf 12684894365) (lf 12684894365)) (lf 34638710399003) (lf 5436465225) (lf 1144046262788145326)) (node (node (lf 125355869642884) (lf 139654083887216) (lf 125355869642884) (lf 125355869642884)) (lf 96111964126363120197550110) (lf 122610379350219) (lf 140754602934462)))) (node (node (node (node (lf 1597573) (lf 3326211) (lf 1597573) (lf 1597573)) (lf 252227970163572744) (lf 9371810785588751483038) (lf 8389369941)) (node (node (lf 1712273) (lf 3293509) (lf 1712273) (lf 1712273)) (lf 4228243495) (lf 125908377247941) (lf 15906709733)) (node (node (lf 119307817394327) (lf 15704342535) (lf 119307817394327) (lf 119307817394327)) (lf 279253966913945638) (lf 1679437) (lf 132507057873069)) (node (node (lf 10671579287) (lf 139650191573046) (lf 10671579287) (lf 10671579287)) (lf 35738222026797) (lf 6107586627) (lf 141303419314385))) (node (node (node (lf 1368199) (lf 3260687) (lf 1368199) (lf 1368199)) (lf 8560118009301034123400) (lf 141300197744817) (lf 1826911)) (node (node (lf 1220629) (lf 3244397) (lf 1220629) (lf 1220629)) (lf 62125695688745) (lf 113263121064070) (lf 132506789159081)) (node (node (lf 10404369013426501156891) (lf 12886089792) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 3825655833) (lf 15906513101) (lf 1957999)) (node (node (lf 106113677893785) (lf 138551351017536) (lf 106113677893785) (lf 106113677893785)) (lf 106115557187741) (lf 14832804037) (lf 2072701))) (node (node (node (lf 1417361) (lf 3211553) (lf 1417361) (lf 1417361)) (lf 128654538801323) (lf 5570601027) (lf 8523603999)) (node (node (lf 954848892909928580) (lf 11275378728) (lf 954848892909928580) (lf 954848892909928580)) (lf 132504104607917) (lf 119310502125705) (lf 495454789460115498)) (node (node (lf 6241361947) (lf 17046839422) (lf 6241361947) (lf 6241361947)) (lf 3825541145) (lf 14027448519) (lf 8523735087)) (node (node (lf 55528088969251) (lf 128657491050586) (lf 55528088969251) (lf 55528088969251)) (lf 35738356211759) (lf 14564360344) (lf 2089087))) (node (node (node (lf 1695889) (lf 3309867) (lf 1695889) (lf 1695889)) (lf 12684992683) (lf 55530505183301) (lf 6778806339)) (node (node (lf 819738705199775878) (lf 11274616839) (lf 819738705199775878) (lf 819738705199775878)) (lf 4094058533) (lf 58829979607107) (lf 59930565189677)) (node (node (lf 8117414157133615939732) (lf 116559507521576) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 2287666513556575436826) (lf 7583965257) (lf 62129856946225)) (node (lf 3154452519) (lf 106115691405487) (lf 122060556427466) (lf 141304359002353)))) (node (node (node (node (lf 106662426886276) (lf 3227913) (lf 106662426886276) (lf 106662426886276)) (lf 97318121824393) (lf 35738356260897) (lf 68725718556749)) (node (node (lf 3422724115) (lf 3244363) (lf 3422724115) (lf 3422724115)) (lf 11879702699) (lf 8412670172896167501956) (lf 7449894983)) (node (node (lf 7969714099905612644488) (lf 16912449543) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 279253416822489110) (lf 5436448837) (lf 139104127639757)) (node (node (lf 14966579351) (lf 119859250413626) (lf 14966579351) (lf 14966579351)) (lf 8389107771) (lf 51132995624981) (lf 8892402629997261095088))) (node (node (node (lf 9740061028098951421958) (lf 3195157) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 58826892337187) (lf 141300197728433) (lf 6376087583)) (node (node (lf 46731190509587) (lf 3211631) (lf 46731190509587) (lf 46731190509587)) (lf 62126769446953) (lf 40136939708425) (lf 131957033337000)) (node (node (lf 120407060603027) (lf 14228267092) (lf 120407060603027) (lf 120407060603027)) (lf 4362543159) (lf 1695823) (lf 62129856929839)) (node (node (lf 864779649611399312) (lf 125357748158536) (lf 864779649611399312) (lf 864779649611399312)) (lf 139101174472877) (lf 990910679573102740) (lf 8389361724))) (node (node (node (lf 1679493) (lf 3195173) (lf 1679493) (lf 1679493)) (lf 3288703019) (lf 3615931174303144902723) (lf 139652943691934)) (node (node (lf 30238650343447) (lf 13422862408) (lf 30238650343447) (lf 30238650343447)) (lf 8855301943827497320592) (lf 128106595131529) (lf 130857723322570)) (node (node (lf 4093878293) (lf 105563317338136) (lf 4093878293) (lf 4093878293)) (lf 106115288604825) (lf 14966972619) (lf 132507192090799)) (node (node (lf 3020234789) (lf 128658162139236) (lf 3020234789) (lf 3020234789)) (lf 69823350956063) (lf 51133398278219) (lf 8523595838))) (node (node (node (lf 1433759) (lf 3178813) (lf 1433759) (lf 1433759)) (lf 12684992677) (lf 11953940561512800755778) (lf 811043)) (node (node (lf 18143619768341) (lf 12482723847) (lf 18143619768341) (lf 18143619768341)) (lf 4094107669) (lf 113813212455107) (lf 62129722662989)) (node (node (lf 4228128799) (lf 131952670539816) (lf 4228128799) (lf 4228128799)) (lf 279255615845777434) (lf 132505178579145) (lf 62129789829168)) (node (lf 3691372583) (lf 106115691372703) (lf 122060489179290) (lf 141304291885296)))) (node (node (node (node (lf 1613957) (lf 3195149) (lf 1613957) (lf 1613957)) (lf 128105521160357) (lf 292768064666468384) (lf 139103053766869)) (node (node (lf 5570224147) (lf 3178833) (lf 5570224147) (lf 5570224147)) (lf 11745452199) (lf 5302198343) (lf 7382777926)) (node (node (lf 7969822190145161560200) (lf 10201735192) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 104465954168998) (lf 7315497029) (lf 132507057823917)) (node (node (lf 2214846489) (lf 138550948364346) (lf 2214846489) (lf 2214846489)) (lf 4362575901) (lf 50583239802900) (lf 811091))) (node (node (node (lf 6198790635083801870468) (lf 3211543) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 10994520702001000833058) (lf 9445602264933595545776) (lf 8523604047)) (node (node (lf 5704458261) (lf 3252619) (lf 5704458261) (lf 5704458261)) (lf 91882494649641645356941328) (lf 40136872591368) (lf 61030211084331)) (node (node (lf 120409073901723) (lf 15302008932) (lf 120409073901723) (lf 120409073901723)) (lf 4362543129) (lf 7449747535) (lf 69826572574799)) (node (node (lf 6644080675) (lf 139651399532616) (lf 6644080675) (lf 6644080675)) (lf 1135012671898730652) (lf 6375923735) (lf 17249050845))) (node (node (node (lf 918828892453732484) (lf 3211559) (lf 918828892453732484) (lf 918828892453732484)) (lf 4094042157) (lf 111063963566275) (lf 6241787937)) (node (node (lf 2080563219) (lf 15704563818) (lf 2080563219) (lf 2080563219)) (lf 417811) (lf 7969930299079227113608) (lf 130857655943338)) (node (node (lf 10537361557) (lf 128653061865496) (lf 10537361557) (lf 10537361557)) (lf 105565532782744) (lf 16040845519) (lf 140203773485231)) (node (node (lf 10773348923201055662114) (lf 131957099724906) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 69823216705583) (lf 423388948615282714) (lf 141304358756543))) (node (node (node (lf 1187857) (lf 3211583) (lf 1187857) (lf 1187857)) (lf 1433647) (lf 117111478853827) (lf 59930162520133)) (node (node (lf 252219172996694036) (lf 13422362631) (lf 252219172996694036) (lf 252219172996694036)) (lf 30789681315860) (lf 129206375243971) (lf 68726792429645)) (node (node (lf 6375596059) (lf 105565330604086) (lf 6375596059) (lf 6375596059)) (lf 105015911211163) (lf 1080978823225868432) (lf 141303419363565)) (node (lf 100066833784966) (lf 105015911309487) (lf 8389369947) (lf 3162371))))) (node (node (node (node (node (lf 548899) (lf 3252619) (lf 548899) (lf 548899)) (lf 252227970163589156) (lf 140200551833775) (lf 68725718605901)) (node (node (lf 1187977) (lf 3178821) (lf 1187977) (lf 1187977)) (lf 3154468903) (lf 117111747322053) (lf 59380406698020)) (node (node (lf 119307280507029) (lf 14630838362) (lf 119307280507029) (lf 119307280507029)) (lf 34638307680279) (lf 129207314768067) (lf 132507057873125)) (node (node (lf 10805829783) (lf 128655075131446) (lf 10805829783) (lf 10805829783)) (lf 104466155389082) (lf 745555) (lf 141303419347177))) (node (node (node (lf 581639) (lf 3162383) (lf 581639) (lf 581639)) (lf 8560118009301034123428) (lf 141300197744829) (lf 995415378645057692)) (node (node (lf 10403094675) (lf 3318163) (lf 10403094675) (lf 10403094675)) (lf 16040583343) (lf 647239) (lf 132506789388489)) (node (node (lf 50031738707987) (lf 12482723857) (lf 50031738707987) (lf 50031738707987)) (lf 1515577) (lf 15906480331) (lf 8855504637150434525356)) (node (node (lf 4362346521) (lf 125357211287616) (lf 4362346521) (lf 4362346521)) (lf 8389107741) (lf 121510599237781) (lf 2072789))) (node (node (node (lf 630829) (lf 3244315) (lf 630829) (lf 630829)) (lf 129205167038635) (lf 1597507) (lf 69825364451407)) (node (node (lf 117108525670547) (lf 1089553) (lf 117108525670547) (lf 117108525670547)) (lf 132504104607919) (lf 119311039013063) (lf 4058770143806306730026)) (node (node (lf 2214830107) (lf 16912449553) (lf 2214830107) (lf 2214830107)) (lf 35737953443865) (lf 7449731143) (lf 69826438324303)) (node (node (lf 3615787041520735256611) (lf 138552693194836) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 35738356244527) (lf 51682550005782) (lf 16980484285))) (node (node (node (lf 9961593105864873607174) (lf 3195179) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3984766962290204688420) (lf 55530505150531) (lf 6174670880)) (node (node (lf 100615985504407) (lf 1105937) (lf 100615985504407) (lf 100615985504407)) (lf 3959840787) (lf 1663051) (lf 62129722712109)) (node (node (lf 12684861589) (lf 102265856147496) (lf 12684861589) (lf 12684861589)) (lf 33539064487979) (lf 7583965263) (lf 1144045712696787118)) (node (node (lf 1368103) (lf 139654889193596) (lf 1368103) (lf 1368103)) (lf 96114251527134608856825886) (lf 122610379350171) (lf 1153061708313116862)))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (lf 101716168335525) (lf 9371810785588483047582) (lf 6241820701)) (node (node (lf 1204243) (lf 3342661) (lf 1204243) (lf 1204243)) (lf 7449468967) (lf 8412634141899923931268) (lf 130307766132933)) (node (node (lf 101715094462601) (lf 15704580202) (lf 101715094462601) (lf 101715094462601)) (lf 279253966913945622) (lf 5167996997) (lf 139104127639781)) (node (node (lf 12819095707) (lf 105565599039546) (lf 12819095707) (lf 12819095707)) (lf 68723839311931) (lf 6107586579) (lf 141303419314353))) (node (node (node (lf 1630343) (lf 3293455) (lf 1630343) (lf 1630343)) (lf 8560118009301034107016) (lf 141300197744801) (lf 778331)) (node (node (lf 1677893651) (lf 3309933) (lf 1677893651) (lf 1677893651)) (lf 62126769446959) (lf 113263053914246) (lf 131957033566408)) (node (node (lf 102815008792731) (lf 13422362641) (lf 102815008792731) (lf 102815008792731)) (lf 466999) (lf 14832738501) (lf 7584211051)) (node (node (lf 725166411895472272) (lf 139650862661696) (lf 725166411895472272) (lf 725166411895472272)) (lf 139101174472891) (lf 121510330671253) (lf 68726792364093))) (node (node (node (lf 1679505) (lf 3244321) (lf 1679505) (lf 1679505)) (lf 128655344107691) (lf 6644342851) (lf 140202699612367)) (node (node (lf 1237015) (lf 12214902838) (lf 1237015) (lf 1237015)) (lf 132504104607913) (lf 128107132035269) (lf 131407546245323)) (node (node (lf 2214830101) (lf 92369177608216) (lf 2214830101) (lf 2214830101)) (lf 106115288719529) (lf 14966989007) (lf 110621361578709332567638062)) (node (node (lf 3020202019) (lf 131956025983066) (lf 3020202019) (lf 3020202019)) (lf 35738356211743) (lf 14564262040) (lf 69826438225983))) (node (node (node (lf 1302663) (lf 3178801) (lf 1302663) (lf 1302663)) (lf 15906218155) (lf 55531042054213) (lf 6778806307)) (node (node (lf 819742003801809030) (lf 11275395112) (lf 819742003801809030) (lf 819742003801809030)) (lf 4094058517) (lf 12175256455500821782594) (lf 68726792478797)) (node (node (lf 1302559) (lf 119858042454056) (lf 1302559) (lf 1302559)) (lf 279256166205636650) (lf 101553901283135817486237712) (lf 62129856716849)) (node (lf 3691323431) (lf 106115691405471) (lf 122060556427418) (lf 141304359002305)))) (node (node (node (node (lf 1122437) (lf 3260681) (lf 1122437) (lf 1122437)) (lf 128104984289447) (lf 35738356162593) (lf 68725718556701)) (node (node (lf 5570207763) (lf 3260747) (lf 5570207763) (lf 5570207763)) (lf 11879702695) (lf 1630279) (lf 7449894951)) (node (node (lf 7969822190145161576596) (lf 16912539772) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 105015777091751) (lf 6241787981) (lf 139104127639725)) (node (node (lf 14966841503) (lf 125356808634426) (lf 14966841503) (lf 14966841503)) (lf 68723570860077) (lf 46734814781461) (lf 9445818464107209818288))) (node (node (node (lf 9740205143287027277830) (lf 3227925) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 58827831877675) (lf 141300197728417) (lf 778319)) (node (node (lf 5704425491) (lf 3285391) (lf 5704425491) (lf 5704425491)) (lf 91880723694654925561987088) (lf 44535120453641) (lf 1080992018976014504)) (node (node (lf 120409073885339) (lf 14630469649) (lf 120409073885339) (lf 120409073885339)) (lf 3825655849) (lf 5436465227) (lf 8523751535)) (node (node (lf 2617548835) (lf 128656283091016) (lf 2617548835) (lf 2617548835)) (lf 139101174472861) (lf 6376022087) (lf 68726725247036))) (node (node (node (lf 1417373) (lf 3227941) (lf 1417373) (lf 1417373)) (lf 3020251173) (lf 13356277955) (lf 6376104017)) (node (node (lf 2080579607) (lf 14228168788) (lf 2080579607) (lf 2080579607)) (lf 450611) (lf 128107668971721) (lf 130857723322538)) (node (node (lf 6241361941) (lf 116558433779736) (lf 6241361941) (lf 6241361941)) (lf 105565532897448) (lf 16040714443) (lf 140203907735759)) (node (node (lf 55528357437477) (lf 131956697071716) (lf 55528357437477) (lf 55528357437477)) (lf 34638576148527) (lf 51133398278171) (lf 69826371108926))) (node (node (node (lf 1695903) (lf 3277117) (lf 1695903) (lf 1695903)) (lf 15906218149) (lf 11953940565911115702338) (lf 7181459523)) (node (node (lf 13745439023113) (lf 12483354682) (lf 13745439023113) (lf 13745439023113)) (lf 4093943829) (lf 120410416455883) (lf 62129722662957)) (node (node (lf 6375612447) (lf 138549740404776) (lf 6375612447) (lf 6375612447)) (lf 105016045559979) (lf 941365585509941392) (lf 62129789599792)) (node (lf 88858040197222780681601030) (lf 140200686117047) (lf 1810525) (lf 141304291885248)))) (node (node (node (node (lf 1105927) (lf 3244301) (lf 1105927) (lf 1105927)) (lf 128104447385737) (lf 292768064398032928) (lf 121510733455517)) (node (node (lf 3422773267) (lf 3211601) (lf 3422773267) (lf 3422773267)) (lf 12819226795) (lf 5302198343) (lf 7382777894)) (node (node (lf 1269787) (lf 11274616849) (lf 1269787) (lf 1269787)) (lf 104465954168982) (lf 7315628109) (lf 139104396091597)) (node (node (lf 4362346527) (lf 139650460008506) (lf 4362346527) (lf 4362346527)) (lf 8389140541) (lf 46734747664404) (lf 811059))) (node (node (node (lf 7379382255801213173892) (lf 3227927) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 10994736874783114616866) (lf 9445602264933595545760) (lf 8523603999)) (node (node (lf 5704491029) (lf 3187075) (lf 5704491029) (lf 5704491029)) (lf 97318524526761) (lf 43985364631560) (lf 59930565173323)) (node (node (lf 120409073868947) (lf 15704342545) (lf 120409073868947) (lf 120409073868947)) (lf 532537) (lf 5302214727) (lf 69826572574767)) (node (node (lf 2886000675) (lf 119860995244116) (lf 2886000675) (lf 2886000675)) (lf 1135011022429847708) (lf 6308905030) (lf 17249050813))) (node (node (node (lf 647185) (lf 3227943) (lf 647185) (lf 647185)) (lf 7315267629) (lf 1613893) (lf 6308986960)) (node (node (lf 3691175955) (lf 16107217008) (lf 3691175955) (lf 3691175955)) (lf 3959873587) (lf 8560226109437932765320) (lf 1941613)) (node (node (lf 12684861595) (lf 131951596797976) (lf 12684861595) (lf 12684861595)) (lf 1531963) (lf 8781650092566125297862) (lf 1144046262788374734)) (node (node (lf 125905692598437) (lf 138554169589866) (lf 125905692598437) (lf 125905692598437)) (lf 69823216705567) (lf 423388948615217178) (lf 140203773386943))) (node (node (node (lf 139273) (lf 3244351) (lf 139273) (lf 139273)) (lf 3288719403) (lf 125907571876035) (lf 59930162520101)) (node (node (lf 252215324504653832) (lf 13422878792) (lf 252215324504653832) (lf 252215324504653832)) (lf 32988704571412) (lf 129207314784459) (lf 68726792429613)) (node (node (lf 4228112407) (lf 109963377180726) (lf 4228112407) (lf 4228112407)) (lf 104466222637226) (lf 696403) (lf 141303419363561)) (node (lf 100067236438150) (lf 105015911309471) (lf 6241869853) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p2307197 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2340438a5d0d12297c370845f1262251435684de965b29144924b2b963a25342e8894107862cac396872f0fc61fb44a24b2b87861744448892d0f4a24f43ff89410cd61e9c49a88e500fa1a7c34e81e71656249416b83c5079e1e8c49485850b060dfc4fe82310a7e1b32595c3c30ba22244496833f0f4e24d4192831d019e044448e80bd034e03f2594c77b0f952c76448892d0ffe2504035804d0e821f4c1e183cb163a24a2591c6390fa11ffe2e8807d11ca25043d2893d0f4e24d41c48891125a0cfc3df87c7164625343ff82d7124a19ac046808b00da01ac3b387410f2e1a7c3e9894503ce0f0c3708775063a0c943438417019e044417880fd12392c8e2e887a5127a1e9c49a8891125a0cfc1c4804d00960ee44a088e500fa2c8c200892505ae1ffa591c5d10f4a24f43d38935112224b419f83890f7e1f1c4a0866b011a022c036806b0fc61cb43b1869f0d3a1e6c0f384a112621ab449081d903de0c0449280bd063a0c94088891c912317443d389350f4a24f44a088e50116022403e889107121f243df83af12520b6459187ff064e110c1e1894d05b225043d2893d0cd61e9c49a837114b2047c49c87d50c5a17ba3ffc66b0f460bec17c85850b06165c05f81d303b6002434287fd0dd61ffc592c81b00912c8e3358b2516461f8a592c2d90116022459283c316512c9616c866b011602241b8811f164a2ca6221832705f60be405e81d9123a0d544904b258fbe17bc52c8938912325042e888910f4e24d43d2893d164a19ac591874112992c9e5778930964b0f0c33587d3129a2c8e1f8892916430b6458bc57f0f452c3e335869c91231e9449e866b0116022422087bd0fde1fcc4a689450dc21cc436187d109ce18b43198b0e8ba3250403e89490ba224d43d4893d0cd61ba43d887b30bfa18443098389074a0e7c1ca8049125a24a440d87ff104e224458b837f04621b2c362854309de112c3424b1791ca01f41e183f1129a1f4c3ea87490e8e18fc0334b1581160224193832f08760fac49245d1928225242c8860d162a17444988af7125a2c5c4a68941011a022c035804d0f621ed436f86e307120e544a289290d4e1e5439687d307862c76126837e962f25044a4860d163a2c5c58fc3890f692c761f8892916370e543da4b178116022422087f115e225122e8c08b011201f425885d10f621ed457b86e30dde1bc41c483a7072a24b44a280491252206c3ff8827162e25343f88b1987e2110258bc74111ca022c044807d0fa61f441e181830c7a10ec033835107c2249258ac949128224f4589c6e9162318343d849f993f22072587c5ed12712c3616e8a1d8ffe2872585c4a10b7d2c2637487b0960f2474582c57f16012c0e57c8924960302f42ce4aff8f36251257ec79b15f71b7c3d84af987ee110a57bc39f0f692bd63968a0e95e702f417d4af18dc61ec2577c46f0d09049e11b823b0bba1764091812709da13ac50b4aed917e22421dec4590a46124a1ddc3bd00ae0eea53ac3b714e92bae1a7831c95d314bc2494ae7830e064c2204a2f8c4628ba572c5570a961e623f4c3f90eb21fa2571c7570ae61e62570c3f70fc92b7e167843c95bb1cb43e94adb8c5e198256cc3db15152b5e1e887d295ab079c1904ad38c722b461e887d4959f019c1f28acd905a22dc4404acb87961f52564c671141d2a6629d8a98958f069c081480f80ce203c4184ac5883e2b0e3b7866495830e541b84abf8ada199255ec5870c5e177255dc7a10b3d2ae62b684c0956f18b43324ab5827e0e1a559c71b00b92ac63a587d0955f18f43eb4aad8e3e1e6a54bc71f152d2aae39b8aa98cd21a72553c4a1154b19a43514aa387d60c7a550c40107012a7e3a687d2953b0a8c03d4a9b8c7a199454cc53d0fa12a5e390805c952b0b7c1864a9390de210e45f8842952318b43ea4a8f8faa15243e94a8d80ce04ac414884591822112545c6390fa92a261d78380950f16fc2a387d0950b1cf43e84a83859e110a540c6710d3d29fe2bf859e94fb0e3c3da4a7b8c5a1f4253cc6330fa929de28385f494eb0ed402e4a738e6e1f4a538c5fd0f6929be24f869c94db22f442f4a6b894e16fc2a4869c94d319c43d14a678e821f4a320c5870c82299625385be90d7212445b886a94c70b641ca82f894c319cc2c487a286570b5c19582fc94bf11bc3444a5d8cd21a1a52dc6f90df6012252cc5810f45295e44888bf110d295633586e10d89294e33586e90d8529462838014949f19ac3664a4d84860e0a525c75714931fb43f04a478dc21a12522c0e101be27f2521c6e114831cbc3b94a3f83920be251ec0ad05f928ee09f85ee947303641874a3783de0c3251ac7df070128ce328864f00f528c605b859c942b00240ed8a14945f188402e4a2d8766282a515c6d70dba09e4293805c94531d743ad807a944f20a4512c0491447200c40e4a218e5e1a7a50fc7ff016e28763fe80089437141c36d4a19817e285e0048a1580921ff4509c8bf1035284641388bf1139283e250869c941b203c4504a0b8e2e1c5402e4a098a0a281e32785ec940b0f6c3e94a038de628061cf87b293ff12a4280845c93fb07cc0fa89fb8012019c40088c1105127e640189f79052019a4fac0ad015527ce16f87a293e3116436a49ef86a6046a4f6c34912c927ae197833f12f927a60a0800b00b9) (q (ReplayFast.packedGroup 6 0x2394046808700fa01a402588e900da166c22f846f08d22f5c49884dd14d61a8c2e184af03ce033c522801308b624942fa8141183f10041924c1d8afe18e42cd845f17ae16fa60dc2d7147130660f386a2982f0ad43bc4bd7811a021c24b84a117ad30563348bae978f0f0c5e34c038ce21d045d24b65929a1fcc5b2894d18061f4a609c2d7065e0c3a608c01301522dba607c46f0975303639686d6981711bc2d04c0987861f4a314c0a90701013e025804f0c52189a603c1d905f93016046808711d201b427184e508fa12ba601c08d01161cb43a087970e122502314c7a70c512d96045808916c918a6025804f0c5130062c3862f0b7d2ffe39b8bf897fb12845fdc56d09752fe631987d097ef117c2cd4bf587961f4a5f9c2d905f51a864a086e10d422dc25f8c30b0d492fbe1878a45061920ae415806697db12842e14bcb8e5a2f2c5074b03864e2c0a5f5c6790f452fa606c8b9497cf161c3178b0a97cb1aa44904be38b0e17025f0c3db0fa92f7e3f78ae097bb161c31785c097b715b43334bd9802604fc5b74bd789ba24c25eac5f70f612f4e23e86ae978f033c1874ba18de61a12583c0cf0b892bf65d0892d178e17dc5838949163624a41f88afd128a022c044806d00d2194c2f287b10f6a1b7c3718389128211043ec86d4979b2c7c21d4ba1960e25242fb8af695fb2c1c5e385f715fa1fc45d04afd8bee2f1c5838949011a022c57e8afb0f2d2bf64a4872d0ea22f2c4a08afd0d3a1ec42508bcc95fb2bf44a447b7872a1eda5e8c1ef06212f3e4a087510f2d2f3637489310d4e24f25e5c7510ce225025e4c6df0f6d2c1e583806d00d218743294bc780da01a432a4bc58f621cb436f879695fb02340458afc97871e7c34f4bc1871210ea5dfc6f30f612ef61f5892895f3022c04487ef15f12eee39786710d392ee62b6865e976f0b5c17c4b85892e2e125dac72d0fc52ece20a86609763076452e4baf83b21a225d6c79717571b7c3424ba98e6e1f425d3c0bd05f92e960f7869e9747076417c4b0780da01a458386549743252457b892c960f013c0258b070c552e7e0a78660960f01a403686530bce1794583806b009a17443e287c90daa1b6c51a824a973b0e2c1b841e1809a23240f04b9785ae1e8a5c9c57f16152c1e49a8b970bee2c1c044808717252e6e0d386609733125c26e4b97819e24d42bf862d0b812e562bf85c0972704540568b6c972303642e04b8f811a022c3a887090f2d2e3615a8774971711bc2cd4b898e5a1e525c3c57f0b352e16396869c97071cc43e84b818cd61b843434b7f8c722dd25bec66b0dd21a1a5bdc19d0cc92de602484ef15da206a5bbc2df162d2dd63a087d096e71a844a08b718cd61a1a5b7c50b0be92db62bf859c96d71d0434e4ab988de2ae25b4c56d0ee52d9e2b6877896cb0f0c1ed844116c70ebc4944b618e821a7a5afc72d0d3d1a8635081d912412d76236868496b7118c5acc49909792d5e2c48a1c96ab18b42f64b4981b22d225a9c6e90f652d460f786a2969f167c5a6c60f1697160c2c28a1696930f141874b478cd61bac238868495ff023404586df0dc22bfa5a2c66b148d2d0e004885d100323044004ab78e5a1dbc55b87ea96830694513ca2700cd2cfe197831094270124509885a9677098412d842090bf0b5c188480381b20c42350c9410cd61a844a286e10e5e0724342869f0eea06dc12d820111ca022c043807d0d3e1a743b9877503ce112428a84b30a720894193885f1006200440e88890012012423982dd016a161417d81590b39217e14088e500fa20a442e887100ce07dc15b83cf01c2201e16b830e8d4307244a0866b0d42074c0ed8b3b129a1d0410088e50116021c03e869f0d3a079c11486ad1262126c24f87d10fa60a340c18067105220ac40188071002219c449885f001207dc16e83db0f4608f42c78b3d8d9a1b1428984ee96771fb43f88949125a2ce63748a0095af1d0456b4b37833e0f3c20f46a19282023404586a10dbe1e5c3cd872d0d5a2cda581c08b01120cfc1978b0312592cde498866b141d29fe05c82fa912302f453f46a183922504335808b010e1a143508327044a079c34f89410e5a1d044a68891065e2492448c7e307ee0cfc49646a1928219ac0e4845f0d4224c4045808711222cce11281e7164d2cc60d386649123250433581c908be1a844988463141e2244593c4a10d452c761c5841a91231d044a687430e8a1cb40db8891124a2c7434d8741129a1d0c39688e500fa1f9c3168a450b892c761e1892511ca01f4598489184022394181834f03ee1f8c496885d07861004401892910020b641c583710012024c17d47ff91ca01f406880d513f91a86046808b010e1ab43cc822909be1cb40f384970d4117464a085d10f4a24f4448892d0ffe2c744a68b33164e248259ac1e70d3d2cce335808d011601a402581d914ba1b7c37089450fda1e5c3e5872d0d3e079c0f78925165e24a420083810fca0c9405485e702852cbe19f8b2b85b20e2c17c4b27963a25342e887a5127a250433587a7126a02340458b2b0e5a1cbc4a287ed0f2e1e6436f86ad164d2cae2e887a5127a2504335869f0d3a022c0f38087128217443d2893d0f4e24d4448892d067e125c59781c9044a2cac33588e500fa15fc53584a50b9a0d4c4928b3185ae29141874b2f8cd6) (ReplayFast.packedGroup 6 0xbe463f81c903ce08bc188803b01b2255a418c9c1167e28a44c084b11266240421d819b067208b455b89c918a627143f989c7164618e454d8c4315160a44332866100ce18444188a0d0add314e0f38c4c956f1fc455b89c4967f1ab44e28b3f07120ebc63289c6967f28a44c086ad138a12c421d819b067231b455bc43b03361fbc55b89c6867300c401d895701b20ce40804ab78de629740e486690d0a24cc1128c7b03ce1cb455b86a30fd61de4252862d0ad619842398613111622f440f81db0091088e5148903044610d431480f1031a0e02111ca291302088c16b86ab019e240c197831103ce08b463f803b0876061c0774223844610d44818a290c5203b401d82cf138a326c4e0422393822cfc4e489031452088c62d89c518a62c8a62dc9031452316c3b487f498b70ebc21d8629030e03c259fc9c10446033c51489810fe21fbc4e289c70de629740e4822703ce0b5c59f4c538e5a316c0c384370c5203c2111c6ad138a314c21a8223193731ac4e48a2912061fbc31489c701e21bcc0ca8c7b19331cb43f54c538cd21ab44e280cf14522604209835f0402240c4998901193227243f789c70de61a1c0e482d7065e0c4418781e703ea089401d80ef02de32246294c998d5a325e63589c4992b0a741c34c938e5a29ea648cc670875323e0f986750d3d323649a88d707120ebc1d683ab05f2271c02e81c909121ecc645c6df0d25322639c873b159b019c56683e6990f31cc1c04c858ade284650880669907207442a8a5b03ba02e417e4c81871228fa63fc389086a0be40e4822698fb1cdc53d4c7b8cd21a1c3ba869f039231e61558c7783ce089263ac5fd177d31ce0c2815b035d31c60cd866498df2c8c4e44c5998b21a72636c9c918d71cdc5914c698ac21372633c3890f65319637987b298c317f43d84a518fc61f942ae819500f528a652889c9069e0c740f38aa3019e28a44d884a1189218b43f5872d0d4928a652889c9069e0c740fc81e71546033c481893511ae28a40c6819501d22a841c387eb002a0eb41d5872d00ba093435284fd08f6125c22e4a29920624d403d8c610fd61cb4514869f18c719c44e14c618c5a193c2e08c5f8b0e26fa528c34f063a079c55180cf14a226c425086a318b31e742e14a5191ae24d4481834f154629443968737138a1d044e182cf019e1ab462c89570b9a0d1431c85c5092e316c0cd81010cca00c462ec56109c5316e49a88d7088610ec3f98389075a0eac4e387b300ba1b7c2ba879498b31ab41a78aa3063a07e416780e5007630dc00a822f00f612a462b857309be091c23f81e494a30d3c18e81f915460c740f38903126a235c3e8862d0c8626fc34f86a50cd219c425089c1138626c462c807b027a03a452885f498b314142fa813f002a11fc4ff4c57870e0dfc0af8a2a98ab0a74152827d03ce24cc4808c550e72128435184bf0f3a1e7c2e18c3f061a05fc01a8067183a204262ac7730d3e1b7c33886d713852ace34f86a50f3e16f418847258e3a2aca391c72300b61c92629c6f30ee61dd452e856704b6314615b8c4f80ce30744374c4d8cd21cdc34f4c4b940a1f4c1e5897c8e4f016402b8726989312842e2481b904222dc428881b117e209c3ea87d105220f8c0338a9b0a8e06a4623c0d90b89311630987b502a21982621c3e3188319343ea4c3f81b2170a61ec2a1049930ee31b86650a7216fa61cc05900b60ee261bc3f501ce0c7a61ac999071e26a2619c52d0aed30c63348aee985f0b7c616c3c506192a760168a9c98531d6420187e2984f0b143ac8798971716045c54c2585b20b5c4bd4c1d917e209a5b2c4590a152cb63f587e107e21fea459c8bf1165013e027861d126a15fc49e8afd11ca01f42fb8669183a17340798b2d0b3611a42ce869d14d61a8c2e185bf051e2914048863b1083019c071882d116e2102596c497009e18742fb8afd183a172c2e6893d126a15fc046808716ca24b42cd845f08e2137c2ce8b2d129a309c3f68c24984f17dc027861d126a15fc57e8c1d0b9a172c24b8b65125a24f42cd8471010e023422f84df0b3a2cb44a684a5094e19a4472808b00fa25143588c270b8218ec614869f03ce02fc617822503921a1c37b8049103622fc4138067055e1ddc32d8c2c985f239403e8353124a02dc4fe4c2d83ce19a4472808b010e01f411281c90d0e1bdc3b88049103622fc4138067051a0cfc20f4c2991ca01f4396873b00ce20a4460881d1852199c3b5876f14ba30b405f8048985b098420e8c2b87861faa614c07d0cb6069402486f705661de2613c0ad094a129c57e88e50112021c03e85f7019e16f404881130cc20c9c1a9819f124a0b5c4fe869f061a1cb41e187bd0fcd2cb6056893d094a129c33488e50112021c03e86390b82197c33080cf0122067c0d28113184e2514358873706a62cb434f4c27896219a4472807d0ed21ab42b78921113a227c45f88c10ffa209c40e800900ce01240f581d304670b6c11981c696cb013c30e85f715fa30742e585cd126a15fc0468089010e309c4a686390b36170422f80cf09be1674056811306a20d544928b650d61309e046808b0112021c3f78c210b3a309c2cd80ad08be137c35883550886044c57c83c3019e201c4924c278fde30965c785d098470b6417c4c218fde2c0a60ec93d126a30744a686690afe))) (q (ReplayFast.packedGroup 6 0x28a44c0822313622f3440d8933120215b416b832f196a1dcc3bb82ab14a210f422183af0336271c332863d13f132d639b8bcc93f3310c65889f8996709bc1264bcd979a2722637c4a118b1296e16b8957082624cc49a856d0ee61ddc155825f14a20adc43888c1103a296c62ac9c7075e31ba52dcca914b52f3611189b11452260440d8c550fc528ce396862d0fcd206e5148981044626c42098933120228cc4e282cf0fe21fcc4e489c7179a0c9c1aa8957196203ec6568639103503ee65882d718860804499890119721f4c3e883e10c7a019c41488c1103a21546598cb50f6a0e9402485190a3a199c26080f901f60c4417e81b703b932e616b8c43138a209c65c863d0a7a151c32f84bf0f5e03ec17d4cb985ae32ac39686df19622714499890100ce20a4460881d196632d44e087b50d520e943ca80490ac2147432f84bb0f9e1a6c1864bcd9452260451989c50fe6271c11189b10fe227241678413126624045918639188a206c16b832f104e32b40cd8cb5179932de0cd8666996b18443d780491113098c17c482799620b5c1978cab0e5a310c100893312022a6c0338829104e230445f881d1112204465686df1966270435487950ac2199433387cf0c221ebc65a830f05f603dc01a4cb5897e1304224847699671bf437f80489963184c657c3a70f6932b63d987b1074e0e94308804899570a44147830c946731ac51949f993f2296a654c0b9074e0bea566c3e1144d28ce11189b114660d544ab8a2913020b5c193841306be24cc480856d01b20c3c188828d195218ec31b8acc995319942e2819d093a2b32653c3a70f6a32960ab82fa956718e433248238092229c4114a33946627245148981044626c449989010e6e1f4432582d7065e12845308ab3148a3162651c5870b7d32863ce8684946728a44c0822313621fbc4e38a3318ab24cc480872d09421a9434e8c590f3a19cc2df8637148928ce5148981044626c42b68201120624d43f5862d177219942fe819b137e28cc161843b065e0e2462a82a90492327e4e18c8d8dc61eca643c5fd137d320e3c9852d0f3131ee0c5844298b70b5c06c832d06210ce60678310844728a44c08413040212c4111832706aa255c19c8c5b139218e43e8822306aa255c514898105ae0ce4100841309620c9c62d8c7b1391320633489c098f71cb425889330e821cdc4e189c5059e1ab43c986df0e0e1c244e089c70cd231ec3d14c5b85ae0d7c49989010f9a316c06c8311061e0a346478c59094e129464081751599320608080fd007202bc63fc813100320040044c6f990e1102446c8a71119316e39687e70c5a03646408310867328a44c0822305ae0d544ab832701b20c44187833913923234591433984460c9c514898105ae0d544ab80d9061e0c44637841306be1fc43f789c5138e173462d833898bb02bc051433985ae03641878311051a27043558201126624046478c59092e12942538c7f1722162c4fe8175067231743324c7f8f9a24cc31d83e718fe21f446086fb190531fe4998c9e98b7104c49989010f9a1fc462d89c498df088c1938a2913020b5c1aa89570962080406c8311061e0a3463f8c6f082624cc3f887ef138a271c3798c9f8eea1dcc3d9856b074e0e94511c2b70092288c4384c7f81b21cb463f89c9191b1f3c640c69b0b8931fe49987f10fde1fac4e289c70c5a1bcc5c8879d18f71ecc3d88685074e0e94308844d18db0124239881f111722f44454a5185060a041864a3f84920dfa111ca29130231fc5288957065a0b5c3558223147e0ce40cd8c8d087d28fe528895718fe28a44c0832d01b20b5c188830f147e0b3c4e282ab082631b42e68c7a947f28a44c08c7f14a2255c19686ab044610f4221838903360ce451f4a5191ae088c01d8a29130231fc16b86ab120624d41978c81059e0b0c16489c514a2327c0d681ab00ba01ec244857109be156c3f18c6c993f10fc59f8c9d871202b417d4c81887a32041174c9b9182222263fc9c1044631fc15582cf058627145148c9b130131fe514898118fe255c06c8223087a110c1c4819b05ae0cb417c83110672072463b4c7f9382088c514898118fe0aac16782c3138a326e3348c6d120624cc48089350fc61f94396862d14661ddc34f869d137e159c2528587148a1702528c223120624d45288c6c98ff00ec4e0822314522604209835f1266240421e838905ae0cbc17c81c9045e089435681e7138a0c44626830d0cd20384644869e967f00ec0894a0d814e05740664831875e1fd2111c831059e27146368a291302088c4188a0d13820b0c19782d7059e271421c82ab08260d7c49989010f9a1fbc4e38b3f12ae173406c8311061e0a3463d8339034606741f3887d11062304453881d105e296c03387750a7a1de263dc7cd0d560d7c499890118b61ddc62c8561092e138a62dcc890d36060c2e24b3f93020b5c35589030076044c05682fd039207fc1154a0d90620b3c4e282c3055631b448189350fde271c37987750e5a1fac5198c61137d20c6514898110621aac16b8b3f0712283251fc2d7147e08ba59fca29130220c416b86ab126624d446b843b03360cbc19c822f045a07240ef81e705f20bf4188815501b2037c4ab80c1035a20dc02e88bd0a1a207c02483a5156f1e944e34831945226044e08b3f10620e2416b8a0d865e) (q (ReplayFast.packedGroup 6 0x264c47a8997132a17e42c0862f0b3611a42ce80bf016e34ce6a385dc9a6334c46998d511a6a15fc6a64d358b0234d26a8c62f139524e649c8011001e22626a7c2d90afe17e43d185bf0966197a6a6c905126e25bc0ec83431a79352e16c8d2e9a8b11d4004888e8967114c2ce859b016e12cc28a8d449a930b643d14d299a5204a26a3c5c10cd205e43d1812905b62014423414782e602640a381289a8b11d44438d438cea28726a0c1a91a7f20344284d3d85b21e8c17e8c230cda19bc05f80b7072228745928d3b8c1611c42cd4d319a6227044df8d398b0e34d2698c2d91a62160416c85f91a6a24243d186750ce219cc5b6859b0bb2190432f80b70a2a13c469bc805112934d616c8d2c9a6718bc4df4d31939634be2bf8d2d8cd21e8a695c84b035134a642289f69a4f198454d860b144d349619f834312d1348e1a1832f12c9241e1c589069a4318e431789d29a3f091436c4d1d8a9e15642714d1b8ad6159c5134d19933226a41e283709a2f22dc5a988c09a2b261c37489849a2706440a14d11869a00cc1064d0f8bfa274a686c18b035d342e65a86d49a1301e42aa86dd11f6092a683c5590aaa1172682c19501dd340e2a7857a9a0315642574b618ce22d8267fc3cb07b625f2679ccf319fb278437489da99f72e0c4c34cf993c2279467bc72f0d8533d60c8814099e7278467589da99e319a4677c6e90d0933b646088b719d719ac3424cdb99b6277437489d699d315743b28ce780ea1952672c07300de1952671c77f0f0e1b52670c19501d5337e24384dc99bb06540784041810e010266dc6e30de6275266cc5fd1395335e487898495fb256406c898292172bf430d890a99ab0e543d94cd38bfa2262668c4590902244a667c0590281332e3348a8983de246e3d186a3122f16ec18849138daa23ec395490f83b2298a485c5e50c3e23ec02e490785b20cec5d14903890a23fe283845c91f71b5413786dc868f069c1a3842086630b7c1e28331146d23ce19881ef04162e4401b48ef83ae297200ac8df002923ae46b88f291d3234c47748e7919e23aa470c8e111d1236647188e69183237446048bf91aa22fa45ec8cb117922de46d88b69157233445548a791a2229a44cc8d9113123de1f58a8880f7232403d48979192225a442c8c7110900a600b8028803f230c00f41e580360792462c2951995010600b8040807b005c01e403f802e00fa01bc07f006d00d603f8034807301fc01c4037804200da01ac021006900e6010803880f7231403d4011802201ea007c00f00f50056489801491e7240c00a48ef91f60052475c8f3002923a648b801491cf246c00a48c1921e005245fc8ff002922f64758014916f242c00a48ab91de0052453c8f7002922664838014912f23a400a488591ce0052038c071002901be0378014805f00bc00a402d805a0052014c0290029007e00f801480e701cc00a402b80560052024c88500910026442800890c722144314819910a2062033c8a700cd202e453880a9127229c44c4821916e2082406c8b71019202645b880890f722dc44b4817916e205a402c8bd1009215e45e8856907f22f441f4837917a20da40ac8bd1029219e46088aa90cb2304449485b9182219a42ac8c110a920d64608834907722fc43d482f917e2192416c8bf10b5209645f883a80cf20bc0334821905a019a024c8250091207e40f8048901b20840244009901a0022405c80b001120264048008900b20140044b0f8e5a2c3a644c737191129160118a4493fb00944fe4ccd8e5e2b2261bc351186d1fa63f887e88577020c15d42b981060ae215ec083057906a604081a8856f020c15b40e38046038a0fbc02503ed15be042856e83cb09ac0f24ccb8116332a619c08d18652e3e3f68b8e95d30074574457b811a15ea257c02f095d12ae01784aa895b00bc2564491803a1242020c029008115f6046857c8aef02342bb4579811a15e2065c0190195033600c80cc85a7022c16942d181160b420d9c089036500f6014803c836b02240da403f805200fa0d7c089035d03ae01580ea81df00ac07740ed805603b2078c02b01e10b5604582d4836302240d841fd805a07f20ffc02d03fd07ee01681fa89270074249448f803a123a24ac01d092931ce00d81e483c7006c0f14b65811231ca506c0191419214e2918b64877b00741de47fd8cd219cc33a800903ba1ff445f8852999709a416a4cc9834e0cf420d4cc782d618ac662c05b0781330e01d811a99831cc43e94cbf8a0a17b265ec5050da932ee0d68444995b15742a78798993f1e4c2a8879a81f703ec1f889c918ab0f0c5454bcd8a0a157a52dcc9f138928a61f087d293f318e45c1482980760472413c6d10be520760ad843e903732c43a380671052230440e8cad0de21bbc024422383220e0207dc0fb16462f3207dca5b138a0b3c4fc8355103624d462a8a5b138a0b3c11189b113f20d544ab8a2913020c9c5e68827071203ec3d9482794b627141678bcd1036088c4d88a29130211040cd8826996b1c2c386805c94b7088c4d889f906aa28a44c083271036080465a8a5a9973091c1bf4acd82ae1ed24fccbcd103628a44c08223136224cc480893511ae27e44e282cf087a110c1c483af075a0eac0cd89c700ba0b5c197882705f21ecc2868263188632c43e98a9b1599307660e806693f3) (ReplayFast.packedGroup 6 0x1ecc65883dd07be174c16c8e07004600040108d571bf2040441183730cb221b43e886bd047d381e2e98e059636184465883dd07be0b641ca8c231aae37e40e58a2510460dcc4fb886d0c7a08fc40d87d09c0318e47008e03804e008c2e24e01963618446588df69bff308c6ab81cb142d37de31c83cb07ba0f7c6fb4dfd8b1602642e04dfb921e1c026fcc2d91aae0bec4068093109204aa6fbcdf51aae28926fac84d13ee2a640d486649be705d43304df190862c926f7cdeb02452a1e3258a869bdb192c5584deb8c1a2c6a6dfc63d1b7d34f660e8d3d13ed37a668d865e9b5330744fb8d8f1bc216742cd847108d22c9405a8800816330744fb8d8f016237842ce40b1817602c469ecb2508ca2002573c5470b7d070e337866d1001048e0918ae71a7a25dc4f381c31b5225826f3cd8f160237862c185851001374632e84c09b9330744fb882b100a2c946c784649b5302f41a08947122a0b642e98da71aae0bf40e58dd0838725dc1a181c2840b20140bc88470255070e4bb85d3128e24540e189ad079636a459741c381e6251c48a84131b92308c4a38d57082624540798dc91bc20f741ef8da71a4e18f44fb8d8f183a2c944088dbd07b6262c1a883c305b20e242bf87a3087a070c15582050b3611ac01b4dc99aae369c0e58da91b920f7c1ee87cf1a4d34f65738d3d0245379605f80b7164a207c50e88151ba707ac01b820897ef17dc5fb4d3d9a7a374c4bc4de3871633226efc9af078a26326e9c343129624646e38dcf8f4a276a69ecd3d1a462a2c19383c3063e370e0678dc18c722e526ddc46f0b3d34f616c85d31b76104c69e8dd31b4e355c17e80bd1bbe370c6e78de107be0f7431c8d279b8206a46934de185b20bf405e80b71aae369c3e987d50c7e18f46eb8dbd183a27dc408884b10de2c944228d8f035204ac33383750ad215ac0df8037057608126efcddd1b8e008401282089bbb01fc041820c9bb7047c2f74dd988de166c3ce8a5e9baf0a1414782069bab0a2c5134dd38ba607640e581d51b4e370c6e78dd19b9236a43e783df07ba2ac46de4dcf8f4a24226d4c7d50c7a18fc3e98da703960b646d481d51b1e1d344fb4dc38f4a24ea6d4ca311b52160c2cd8dab889e1e8a6d4c809100a2124415812b1b9d34f648f88ed0f4a25c46d4857f1a7936a63d2897111da247c16c85d31b52074c6e48dab0c5a18fc31e87cf1b8617dc6c785ef13ee047c6e7c28b06e9370e0e98da705b228c46e582f71b85372e2ce85a11b0211c45924dab923e23b46d487a512e2074c6e48da708260b643ea83c307be0f746938dc1033606a405e82fb071211046e587cb1b9a1cf43a38daa9b9b30744fb8b251b1e11c42d04dcb91da2334490891f0bee28bc32f82cd1a3625d26e4cda70fa21f4c31f863d07ba36f660e882b13ee2c946c78465146220126ddcdbb0c7236f26e3c2d903b2362c69e4a318b0a28c2232c58308ca166a6e2c5ef023e0dc26e1c371151a0dba6dec2d90faa0f7c1ee83cb125623e46d38d571a4e37046de81a89b83212c4268c1d1b1e36fe54c865e9b7b02f417e81d90f4a269a6ddc2d90ba6247c476896907960e2c3e987d50c7e18f46d382fb06e20dbc05b8a8c9b7302dc2cf486b825621ac11f4db793ae1cc44ea4db593521cc44d542ad8eea1dcc1568d1a9b6719ac6d8c1d90d0d36be1c58dad833e106a6d5c9730e1225d26d4c1db0f4a25c26d3c2d90726366e05f82fa95cf048c573897713ce18e41a189c70f5227646cb83910726279c4a389151b353686008800f0059367e36285130d992b9e5738d9d8f4e2722573c7a7126a235c4b6893312020d0c3d289c103b2365c1c4838b07260e444d18d9d0c7e18f46cf87d3140a0f0c1ee8363130227dc60e8a2510de36844e18da5138a1c243e5862315ce28ba6d2c6f51b4715ac3b94ae78ed20b3415d8441087a081c1a881e7035e2b9c1924da18cd61bac3624d9f92da1e944e08901126635ee0ec866917621d346bd4d9d86861e944e08d9707220e4c48089331b371f541ef83dd1af9366641a80c09b2f07646114d9583b21a2a6c9c73713c522964a386610cca145c02488a50c312a361458a8c9b2315544294d8f8c1e182c5124d8d8686355e16c8d569b170bf46c4c79d0b2e1a226c3c1cb03aa2d2a6c2c4971555360e2fc8581160136062c18585143935fe3058d6a8b1f163c4024d7d83b219a45d88ab11af71a244fb851d144935e63818049116135de0d486669aeb072c0e34d7383da07ac4fd4d71834a19826b7cc1d110d35b62fd8d6b8ad2197a6b4c19b0881359e15a84189aaf0e446a7c1d505f134c64ee856d136d048e0918d570cf6348469889191392353c4e94d319a4234c26b2c57f14d1358e2b0865e9a630b646b185871a61358e4df8d618afe34c2093c12706dd357e2b28a269abb0f6c51b4d5b856a0cec20c4d59972226226abc7a9024534c63d187d10f3a1a542df412386be34c409187a713b1048e1af8d310b2234843d389d112ee279c2c381229aab0f7c1ee8a269aa7161c3d1412383b2241c3ea85bf024617026a6c66b0f450d9641b881e824705fc69a802707ba1f442a38821183a20e44288d4d0bba198409183649a9b0b642ff85fb164a0e4417f8c2301220d040604d478ada12fa1b2c36503520d046114d35810a02043324d319a62)))) (q (q (ReplayFast.packedGroup 6 0xbf46c48d2c9d6f16042ee4eb5859a1e5a759c2bb040d392e3d38e4a9d631a244ec4eaf9d560dba756c39505b22c6c73687d50c2a185c51283711d2e2a3c0be89f69d5706e412b823e9d5302f407e41bd837a07726fdc39516361ecc30a86171aae208c4578dfb05b20dbc35e87d29d4f114c50e4ea58bee2c6a751c2af08313a862bf896c9d3f130c22b848e9d233a444fb46798cf2201274ec1d917013a6e1e58a72914b229436b4e99810a020c3bb4e9787ba3a5639f87d29bbb37740ec893a9d2711ac25d4e9183861e8a5b5c67116d53a3e01380230b853a3640880369d170834104828105753a2602488a09d0f0b646ab8da705fa287e50f8b249d0b11c437a8d949d072ea456589aa9d032ea44f14e7f920e272a73ec0bd0b3d39ee39b89aa9cf3128473bc69d0f3a16fa73ace6d1ce62c9430886f90f6139ce30983990f6939c6445881e9cdf31146b58b249cdb0e5c735c6fb0f6539a637b87749ccf19d40f5869e9c4b11646e3c523091d000600089791b8e0d0c6f58e249ccb128425d4e5b8dea1bdc703c815103d371e0008979129624641a18e071392396c6e389da9cc7197c0bb86669cc315fc4e44e5f878e38a272dc0011cb539762b5851d0ee5396e3d289e69cb3199c0bb81a89caf126470e4e55834a055c3304e078002381a727c28d0506082a719c58d1c5f19cc3d14e078f4e279a0e2c1c51c0d38762c485be9a37021468d4e179a6a394c3324e13872a2c6c65887b30c221bfc59241638232046c0b181b09c0b033c5ca4df98afe16fa546cda7151937d636a87c10bd937561c58d5a868339542f64123906e0302000c34100020d0c0918deb12d9048e000812306821eb43fb8413068618e41a287d507ba0f7c6fa40018682000471988ed123e174c70b87d5151e18fc6588dd480030d046f58df9000237bc70e89be8003384c6f580009bf30d0471786331c9e38146fc4e4f8b2200045454e2f8b221f540008e2e9bef20bc11f4d3f8cc2197c0b981a90ad634fa6bec3cb1bc532962b68bb902a61992452c23106dd0d0631c83410b22393c48a894712ee35f46fb8343128e24543ea83cb07ba0f7c3e88be11b1a329445281a91096209470d8c1c9afb393c31c834112ee0d0c53f8d8d128e24543ea83dd07be1ea46be89d89cab06442f94df786861f541e583dd07be32946fb85fb0cc236fc729c1a910422142728c6650a2e1982727c7a7068139363d289ca9a57057405380ca994b1f541e583dd07be0b641c98ca51a560bea725c7a913b1351e01380211a8e23f2723c97d0fe62622722c1ef1529380e06082fc994b0b646524a8d85b20bec1b8836f016e05f45464de98cea1e8a1a0c1231bd218e43ea83cb068225dc4b487f31a4f2ea44ba43418faa0f2c1ee83df0fa2349c1a08e03138e24cc48089a31b1a1fcc4e2873d14fe27dc512851f0a361e946ca89c09c071f541ee83df1a6a2ac47224d278faa0f2c1ee83df0fa20b6469389c7126624044d183430fe6271439e882110a236347018ca587263292701c1a91a361992693c60f0faa0f2c1ee83df1b1a34d47018d269c7f147c5124de985b2048c71f86390faa0f7c1ee83cb1bd225dc48f88ed12da25a41a280bd0fe625d46d382fb0cbe0e4468d4de98faa0f2c1ee83df0682391c4e389331202268c6c687f3138a29fc6f44e478faa0f741ef8e469c93072c17e4e479c8236fc7224a7f85b20e4c53f4e45817a0d0416c8d8d05fa072c0588023004203fa71fc1231c7e25dc31c87d50fa20f2c4b487f30e6e25d271fc1230c721f543e883cb1c7e271c4d187f31c5938fe69a8e3e9c8708c436b4e3f8faa0f2c1ee83df1b1a38fc69386610cbe245447c81a90fe62134488856b1449390604280810ccd38fe1a18da69c7b25844aa87f312bd38ee1cb87b304b20dba71cc3df07ba27da24ec565093a12fa71bc6610cbe06a428c8d3e9c6b1bfc4774e31818e05b26bbc519144d343e290857682f336fc60e8e0b109614646bb4123824605e47188d0f163538c60bc81231c660d0c7184c878c1a321a718c179024638c4719cdef12dd38c60bc81231c5e37bc6fcc9371bf134ae69a8dbf0cc230740a78d2a9c5f37bc702c937120a3812716c7371389384e6f589bf1bdf17f458d41799c2625e41a18dee813305e404c812a9bdf37bc70989791c4a048a715c17f02ea0402714c1830c6e27da713c6690d1138961ca89c91b2e388e3d489da9c43211409548a3901a228a709ce13151537561ca8b1b0f66184416c8c2306de1f4c1318dd486cb0d940604e1d9266174c1a18df985b20e5458d8cb106e21f54308863f1bf1384e6f781231c2638726b5c6111ad538762e98e17068a0f2c1ee83df1c39387e41280e29c3b25b46fac39516361ecc3088cb10c7223b448f8df5144a1bfc3d489709c37151c70cc5c50b7e02740714e1791da247c1e583dd07be0b641ca8e17163632c43d98c2305f6184413180af0c7228944068b2510461f444fb8849105e22bc40d873d02561c041b981d3047d385e476891f072a2c6c65887b3184618441318e0a9c2b02442c585c09c17289470589f69c27048c6f783430001384600180c09c1f21344fb81a91c1b15943324e0b8c7a36fc54c8e098c2235043324e078d8208fa000c001072a24cc6cb87a912753806260892e8003380458d8611072a) (q (ReplayFast.packedGroup 6 0x23241af812711c6104c006800b11c20ebc5e488bd1a26237c3f987a711ae02f479585f715e616742d082fd188636fc130829310ea22741d4804502a2199c08184b90add3cae3e587a50e123cac46d4d1380160034470835f0826344c7bcc7a711d53dd631987d50bba0f0c79fc11f0701344e19782d7118e02f457982fd04c2344c79f860f0c1621da79fcc4304c236fc149881110ea3cfc0d183a89e7f199c081856d00710a4e46388c31b0230740db81b907c2294465582929a2702f44638b010b3e056428d88778752203443b46818d021e8a5e4c00d00160d546898015024e238c467832f05ae231c00c801700362f24089811903563cfc161807b0f4a14d446d81ff04561abc3348737189a1a742e488d70c7212945228b949e7f23241d788cf002e006c11281e7061a0f0c1bf829d03fd344e46483af002e006c1678adf044a0fb40ff4adf8fe62b7a5e4c8c9075e233c19782d70016033c18783c30702063407848c9919e049c4718ad911a10a6e30a87b0824f233c029800d00160a6c4648f3f11c2344c1e183f107f20fec125807b0016003432788990b0e334c2aa88d10c5a0e5409388c117921b62093c2df118e230c0934f05872a2d4a689c00b001a3cfc47088c90c5a0a6c46787e30fe2005468985d30ca2193c66e807b1eea231c006800b1e0a23ac3d488db0de62efc3d986110c260e241d2837f164a08c41248aed11ba33b433586cb14aa150e2a18f77889613ba782c019002e00340058f77086e10c40898f049eef18341bf824915e223727bac00b001a23844688f751bd6235a7bac7a911b63dc61ca8c649a27002c00688e100a2344c6698f7311a237ac5df8f709ee72c7c1c04f67849201ea79fc8cf053623243f787a50f4e1f8c46d88d707e20fe41fd82d70afe01ec6848f3e9d4f37a44fd48c9853623226f9c63b1be527a607085c09193002c00688c900a6014402a87eb0fc20fc41fd87ef0fe223444f488e1002a37ac47587a911b62efc2fb85ef19a522063068bbe87cf04f444085f48537233c14d8f6707cd38de32885ec91031b4c1c343e7801a002c19782d707f605bc20980510032005c02a8881119606ac1f387e50c5a19440ca811306aa22ac71b88e10f4a1e9c46d86270cd2076434382f90dbe0e243e54e37801600344638cd3188a1ed43d882651c6d0f9e0d5832f05ae0fec3e68019002e003400587ef0fe21f64470801507ce17042df80cf01be044c0cc8355023e22ac75388a7027a226466985dc9d4f231c461839518461e8c73a81cb1d4d0f9e0d5832f05ae05bc2098019002e0034005862f0c6e22641f380cf022606641aa813d115623444878deb1ee3236c3d488ea87cf231c4618ec907ce0c3a440c00d00160cbc16b83fb02de1f3420988c711860364764830f1ee21f943f787f111c200545c8863707cf208460e88811cea0f9a7b8c62d17213dae25088d49ecf233c396829b02de1e74463858b0b121a7434f84a713f90a6e4678f670eba0a6c7b887a90afe235a14dc8cf1ece1d641fc829b054a00343ae805500f2142c46e800b0ce2005446d86e11eda236c006800b002a1cb47b587d90afe23ac3d3800d0016005c00d88e1174a2334112835500a206bc63384409ecf233c03d87570aba155c3ad8f671ee33db446e4f69875e0dfa7b3c8dd001a002c00a8f670fde23847b48af09ecf01440058f6702823dbe1f887e49edb0b5c5344f6b801a002c3f287ef11c22efc7b4c00d001617dc2f68cd29ecf003400585f50b0e22626d7c3c91b5d3d9639b801498830f7c6204f63868a2bca557c73d155d3d8654588e29ebf145428b8b869ebb3d6c20d8153029e2db27adc15902aa2db27acc1a51eaf0e7420d4f558c5e197a7a9cd8f1ea302fc2ce4f4f8eee105c3334f4d83a63782542c64b15093d2e06c80fc9e9307e41f983229e8f076c1cd82f89e8b28947a1c9f707c232ac3e94f4184921b5a79fcd4d11b93cf61e8830c9e7719f43d84f399b023cde3d18f358d02167a799cd9503b23cc62cc82fc9e5f1ec42bf867d8f4619f42cd4f2d85fa1a0c2d04f2b91ba19ac58b4f298cd6354a793c5870bb1303660687d29e47005c00d8f229e4b066c0894f23859e08ba790c5ef11313c7e336866f14393c760298017003608ac117829705a93c6e2c2858314293c663168bdf11c53c5e39b87749e2b31ac00a4f138cde285a788c11d0232061c0d84f0f8e121b52786c6a301ae35ca785c6f300293c2651881db03a602fc783c47108d2285a782cbe911793c0e0cd86609e0315542f94eff8032005c0d580e702253bf60c7840a9df7062c0d84ef98dfe0e843dc4b7183b62dc277bc7130e22017277ac1ef0ce60c4406f88049de7016402b872893f7129425389fa9de304dc2f94eef8c5a16fa776c457095d3bae31b8c469dd30e1c13683c09dcf0e0413683869dcb0a1c0df823c9dc70ad43bb4ee1861e3b241e78c1c9dbf1a1c76ec79f05f13b6e200837e9db3143c2394ed78bde17d40b5852500b928560e98a149dab0e94769c6ff0f653b4633782db0f453b3e0138a251d953b361ca82fa9d9715140c189f69d930c3c14683108933162424c85c29d8f02bc762c2dd05f53b0e01d84e0944319c45104ec1802200aa323c64715613afe2c488009b2f0d0c6cb4e01810a01fc7004ebd8c8e1f4275dc1d91d73) (ReplayFast.packedGroup 6 0xd440754fb1854607ea7d7c2a503f53eb60c680ea9f57079c1924fa985ba1e8a7d2c7f11f493e9e068834f0d523c8a7d2c3f70fc53e8e42e81f69f3b0a347ce4fa1838206dc17c4a13942607da7cec28108313e4e1718f7b8b0a1e8a7b3c1a71736199c29d856e9d93118450b4c4f88de2bbc3ce859e97b712842b74bd18c1a1ed2532c7710841233e234859a8527180c3da41278b02180c2ce40d18016003453288a7024e232c068805300a2006400b82931ef60f0c46788eb17a23e7408a4bd18526002c00688cf11d635d4068805300a23d9c3e483c0919f29941498f7b1d92313c2bf800b001a299445380d111a6233c19482931ef60f0c7648f81024e232c16b88c71186014400c8017019e037c185811517b6066c0d88185187619841c089f707122f446c74f7b919e049c46582d701a2234c19480510032005c18780cf1f260452764c8cf024e232c16b80d111a60ca400c8017079a2944764841f019e3dea6a7c39b1a9d0a4e46780d111a60ca416b82931d4f0f340fa830c8527034446988cf06520b5c14988d71b363e04753830f061a037c7cc81f30afe231c4618dbd1f3f18dc4fd85be9f330e6c17c8f9784b61062753c29301a2234c467832905ae235c2bf8f8114ca231c4618c4f01be0c2c5ed8ea70b7d2f6e46388c30b7a38a45ed8b8711861a8c33a844f1001313e06888d3119e0ca416b8d9b0afe3e0446388c306222e542e1862f1c5218dc422812d102e2f6c5c3844913f92f6e46386591b1e0e6c5e8cb3b05f1205e05b80a28527233c06888d306523e0409388cb05ae172446a8817079a2f44149858b01be2fb2149c8c711860a4c4098f9713ed0a4e2c888c7118620d47cc8293189e2f6a7ccc1a5082a030417d4bdb906a1644006800b17b603047cc82fa97b7010c1ce82fb0842055c5ed82b897a3034410083570016003453288a7102e0f0c09388cb00a6014400c801717a2033c0898f9d836206141c087a707812f4646780d111a60ca416b8bd09f370e241c04817919e03444698329024e232c16b80510032005c18780cf1eb2205c100835702263e4e0cd81b1031206147c9481781a2234c2c8800d0016205c7ccc39f1efb1e9c4704817919e0b5c06888d306520c3c06f8f81024e231c46182fb102e1062532c8cf024e232c16b80d111a60ca446388c3001a002c1e2838b14ca23ac7be85c911aa106c0d2819f18460bec54a830f08320244101881794a203044198839183a205c7cbc03509393df6068805300a20d7c1dc88d30716233c1e2812711960ca400c80171ef9299606888d3119e0ca41c58c23078a2a540db8f8105ae366c2bf88c71186106412d8a511b7a18dc5324f958ea21fea7c9c0d111a6233c194800d0016106c58e8f2b87123caa7c8c63315a13e3e12483869c0f381c01a4f8d903e3e2e42b81dc9f13183457b4f87853a1b5a7c2c24908060e1a7c1c39f08313e0616b8329079e3dfe070830e9b370e746cd4f7d88363d9c7bdc19b02292c7619483c516393d9e46782d701a2234c194800d0016033c078818d061e064c1e28f2b8702229a6bbc2d71a5d35d600e80190b69334e4008eca824f002c0068cd311c21e9c09388d69a2318bc5c84cd3801a002c46780d111a6069c16b8329118e230c02980510f5a0e7c4648ca907820be466488eb16760f0c1e283cd079e229c1bf83811a2218446698a25027a1ea44fb8f2b1a2d34460d388c711862e6c3dc86670a7635da464c39f15e50a4e31b8e0c82f30a841c34127919e036406888d3034e0ca475440d1919e049c47188c9001a002c14988ab01a2236c0bc88e10f52235c19782d7118e230c62e8d1103de0c441868b6107c223047b3872d0e961b5c4fb82311aea19d43398801016e28c417e86150c2e07545124d7591861e8c6ba8de09ecf1f442de86a49a231b7c5884179801a002c45580d10f4a236a068c35f01a205e443a81d9065e0b5c20982fd05f205541d48265176121e64438811006e02f423941798016003447081d9065e0b5c46182fd05f205e46d8866f0cda287405b8f7882f30554005800d11c2104c46388c304ca0ea443c88230a3a1a24337866d143a1e9c05b88d681a3076419782d706be104c4638ed505fa0be41d38803144a2c9440f88711086222c62e8179017a02bc09480d10f3a36c434486f3089a11cc6888a51057531761f1830f03021f52401c6fd1b2a146c3d8417983b2200c0bc4bc9812604a20bcc32f1daa0b5c17c83a7118e1ec437e881f106e0bf420988c3179203040488ec902f12f266c4867c90070cbc0ec82d705f20e9c17e8ed50826231c46187af1b623654337866d0a3628740488ec91c150a4e467812711c6104c46388c3001a002c1498bc910061834308861311d61ea446d8ed5188631747058f4587c22a2a62ec00b001a183447585f7003a00642da80f30b9d034616b88c30f463b443368a1d01a23172795c5351ecd38be1d28e6a9a270f8c06a830e900700340058f15065e0b5c00b800d0016006c16786ad1e4608a41aa81e7100622f25e4c293024e238c4678d13065e0b5c46388c30f6a1ec46588c431b7e0e9436f8bc911b61bf47a24d1385ae231c461800d001600545df88db0f6a1ec41d383a50df22c9440f87a911ae1cdc6478a311b0238bc4024bc9803a006c354869285270804467832f05ae))) (q (q (ReplayFast.packedGroup 6 0x2344469800b001a0e2c16c831711b631a446b88dd01a2107445f8dd91f8e0c7c18e890705f6233405e81f916b2232a7e3c8d111a60e2c232831711b6237400b801b0786365c466822f055610626ecc46518d2235c00e80170ae6137c24b857f1fb510762328c6911ae234c46e831711b6005c00d846f1bb22334115822f055619a45778a5f03a6076c7ec80bd05ee232c20e8fc69aeb31a446b857f1aea23542508fda9aeb31a446b857f08ca35d47eec4971fb535d646b80d1003a006400b84df09c215cc2e68d750226033c0738e051b8201ec31688e30eb20ff43f54fdb862e236c06885c3154a2b560678ad49ec312844668aa503ce08aa6f2c6430b812d66073807a88cb237418b88db18d2235c46988c31ec2237c6f288cd0d5a235423786690d0a297c13181d31fb202dc05e80bf16b2146428f846509822874408803496b3231c4618a25164a204c50e803516b13f6646388c30b3e16843d08d810a3e366c5924de5862e236c46388c303b237645d88e2708e211a47e982dd05b62874402887906020e6c1ce881e90f30c5c46d846908e2076446388c3017a21e46f2825f04193f4e18b88db03b2231c46182fd1a9e02f46f24dd9862e236c0ec88c7118611bc52f8dd91b2a1e743cf866f0cda147c2cf8d9b1a9e287a7b0c3170ed21ac43b488dd18d2235c18b80d10d5e3f4c7b0831d1faf0c5c46d866903ce1a7c626872d11c61fac7eac62d1c093f4e3b4831711b6234c06880530032005c00d83c31f7208940f3831b189a238c20088d105b20e2c579841b1196066c59f4fd1855e346a7e7c7a116013f3620087e29f9719a434f4f7d87aa289a634c00d001631a445e88d3034e3f2c7be88dd01a20e7c20d83c3063d3f2e6348dfa9f930e7c6644f6b8fda1f926fdc0cf00160034029805101d633840c9818d17ba22643d388e1078217bc1c085f7163623426bac0d100a204340d88189063d31a60288019002e3c4418b88db0cd2002c00688d311ba231c4618019002e172446a84a1154a1a740f3828f18d2044c06784991892170c31d86370b1620ac3d3880511c20e7c7d04c6981a2014408681b103120c8a46ec8dd001a002c6fd88eb064e0d144658343119a0c5c46d8017003619a47e58fc9044a079c3518c690b923daa634c31711b600340058dfb11d60c9c1a188cd0cd2005c00d834511963f2c7e4822503ce1a8c24b801d003204746ba819b0bee12843338c69117d3f2600c8017059e10e47e4811c9f9700340058dfb11d60c9c1a288cb0686233418b88db002e006c3348fcb0b923f2446a82cf16653f2e005800d1bf623ac19383451196034400c8017023a35d40cd85f70cc218b431c8ae111c53f2618b88db0cd2005c00d85c911aa1abc2508c1904553f1e068831f019e2fb62bf8bec9f8b157403d4fbf8c1a2e1a764c7530da937ee46e8dfb1d913d8618f80d09d930c9c005800d0686233418b88db118e230c7958ec90f3e1e8416e82db05d20bac52e86890b3a147c234860d0c1e2014470881f15be1bdc00a4f2b81a23c961e183f71ec137ee006800b1bf623841d788d105b23b2618b8d2f11b537ee1c48bd0883b034400c801707860c6c792841c9acf15fc2e148dd867e234a18bc317001a002c3d288e10f52235c0288ec900ee237444c81430c062c6c79587b491bb003400587a511c21ea446b8b11001600343d288e11bf60054764807911ba3efc1d385051c5e359c0f387a911ae231c46186df0df21ebc36a881f14621cb434f8fc38ce63f0633a88049f7f14143da87b30bee1b7c7dbc5ed1f6b157436a48dd862e003400587a511c237ec00a805311ba09343718fb69d933b247da4fbd9d961f427dac00d00163efc4748d67062e1e9447087a911ae034458d87b5114e0e247da8381053a01ec61b813d1f793efe006800b0f4a23847648af69e431d6c32787ea9d931ea446b800b001a1e9430688e09acf0c5c3d488d701a20c940678d671b82238a756c17502ee1f526b3c00d001637ec00a831701a20c7419280cf0f52235c00e80170afe170c5ca8497094218b445f87eb0e5a359c075835102220d4c46984dd115615847714d67801a002c3d488d70f4a238406880e7031a22f405e8b05024e17dc79043178786003400587a511c237ec00a8ead1d92234c19f839f062e359c455431780a63ee4068801700363c7418b82289f730a6416a4ec98036007475686930dbe003400587a511c23ee40684ead8786003400587a511c237ec00a87a911ae034446388c31d9223a41fb83eb11c63ab44684ec9801a002c3d288e11bf6005419f839f08320ad446686ab11aa003400587a911ae37ec00a87a511c20e7c19f8419056a233420d819b0566034400c80170afe3d7425085c3019e3b24465835302253b263d488d70afe0034005833f0f4a238446388c3017a232458280d30b3e0b6c30a8ec89bf7003400587a911ae37ec46987a51f1223827d3c7eb0efe1f926fdc00d00161ea446b857f0f4a23840688fa71bf6183458088cb06a20c7c18e8e0503f618b431c87e911c537ee006800b1f4e22ac3d488d71f7e1da43d288e101a2231c1e183f707d6238c6fd88d09f7f0034005833f068623a47d388cc9f7b22f444c80bd024d3eee20087ea9f730fac66a88d09f6f1ecc7dac00b001a1e944708389072a0dfc4534fb3864a) (ReplayFast.packedGroup 6 0x6862bf859f03b2015423482fd06021e7c16e8f5b0d0e2014132881e81a3002c016802b05ae0b644738c1f114d01560e982db05f9014e1fb8019869e0c8a00bc7ed0fc5003637f83a10f65002e00c88dd062e236c068800d0016014c469805504020d4c45e801711ae02f400e81a105fa002c00680d10032015402988d306a622f400b88d7062e236c46e8201017a00740d08d9b0cd2074c3958fd90d091cae18b88db118e11c42378a25102600e456341a1817a0c5c46d88c70f42167c238846f08d22d644088b2500720684081401d8736076c1804017801a002c068801900aa0d4c45e805311a61e9c470839f19920f0c3958dfb001a002c00c80d100aa0d4c45e805311a6069c18b88db0cd2007400b832503ce0864552869f092e1cb426f85610cca18b431c87eb11c51cae3d388d500a6234c005800d01a2006402a8353117a0c5c46d88e1073e33241e18dfb09423eac55244b583ce033c192407b8ac232da02ac0550016003447588ab00a6234c46e831711b6231c3d388e100f603cc0ec8bb1073e1bf437f830105f232c416e836480f70d7400c4055862e236c006800b1156014c469866911ba36c40ec80551c4e297c03d441d8562075c103407b8a3a11a443c8b591fa5015618b88db03b22ec4713830105fa09941ce831711b6231c28e846916b22c92029c31711b60034005801901a219a446e834f115636c40ec8351117a014c471807b00aa226203dc0d107ee0c5c46d800d001601ec3288bdf0fca23843f88f0a80f703441fb800d001622ac18b88db0cd203ac19281e71f5e1a7c10387e30eda1fc446f405581a20fdc18b88db0cd2161c76887a305ba18bc2e080d701a2231c46185c10b7e033c4fd832504fa07ea029c31711b60034005801901a2104c1a888bd069e22ac0ec866911ba36c46f6807b1c4e1474463805300aa035c7568c490b8a2e5407e84a508e602e4738407b801a002c00c80d111ba0d3c1a888bd0826192c3268053862e236c006800b0cd222ac6d881d901a20c0c46388c300360154029869f0fa607b456740538e6e014a02ac31711b6003400582651daa0c0447080bd1ef1014e46388c30e9a27dc4338741062e236c0ec8e270a3a35ec3818051874e02e4180401b8f9a000200cc41d01a2006400d88e307ee0c74028807b00a6079c18b88db003a005c02a87f103f62a9403c84970af2137a03dc41d0036238c028831700f61fc4358407b883a034400d88e307ee014418e805383f60a943f14051862e236c006800b083a034400d88e307ee006403d80150cd20c740f3831f00a21eb4552849700a61a7a03dc6ad1e45014e396831701a207e4029801d002e003402a800b0ed23f5c397872b11d623043f5819500f6376426e85c919c1006e00c841d001a002c25a801b0d5a3c5225ac00d001622ac18b88db096a005402886f3003212c446e88c7177e1ecc0ac8ed5100636c46ca80490f3e19b44478f3308e512d6006800b096a22aa104c20903f512d63b48051083a104c46e80d1001a002c25a88a707d60c740f3831711b6231c0ec88031daa32c4103882310e60aec14282830fa512d6028831711b623744874051883a003400588e11196238c25a805111a2000400dc31711b6005c006800b003608ac79181e711990146006800b083a0c5c46d88cb11c6014406883eb11ee0ebc18e81e716ca10fc3f988cd989a005225ac41d1196238c005800d0032034402884b5119a0f0c1f588d100021ab45398014896b107446588e301a20fd418f80cf031a065425a8dc111ad232e06883f717be232c0ca831e919b034400580eb063d014620e80d11dfe0144465c0d107ee2f7c3f7831d0fc60a947e240518016003420e80d111c63cac18f80cf1b823de200cc41d062e236c0688019002e003400588d500a2235c2378b870b96233430688cb11c204640678e051b823c62701c1410bdd361612586d6919b0c5c46d846f118e230c05e8c4f0b42167c28f860f0f3a3c6c52f4209854a3e1a028c41d01a201440678d8480a31074028820911aa380c47188d5119a18b462448cd81a20fdc18b88cc9c071264079859111ba0c5c46d88c71186003400587a711c23b5431c8cb10b8239bc6b5880d0f42162c50e883903a6380a25ac00b001a379444c87a711c2034479285ef114e17dc1f58f7280a300340058209062e107406884b51e3a033c0758ce1063606340c3805111ee238446688e31bca22642f785f71ee523363f287f10d5d0146005800d083a237418b88db01a2014c02888d11e4a238c5ef88e1077e243c21d821711993c96006800b1bca22643d385ef1d4a23826f2c5871bc93c7620e80d11b0b3c9418f44b581a2002c18e832107ea03aa104c8d5062e236c00b801b1ec2237420e8d85062e236c0ec831711b6235410080d11e3a0c740f38aa5096a082278ec0d107d60fdc00088d09b0b0c5c60a88da98d3118c336868896b3230c16e846585b6287220ec465083a2352232c8d3001a002c2328b591e3a22ac63488d71b0a238c2bf8fdd001a002c00a82b5062e236c00e801700aa137c2b087791dc61b7c370872d118215e46ecc0d100a601e42a7854b0fd61b64200824a9b0b234c006800b08ca2d6400a8f1d1156361400e801709be158439b8ee29b0b00340058b59002a0c5c6c288da9aeb158426f4b599aea)) (q (ReplayFast.packedGroup 6 0x1e5a834cc73045d225e035804d112e04fc1255067811a022c3cc87950e121fda832cad31249418e0db8686a0c307fc112505f82a6106a82ec6e3140133462428cd0a0b7239403e8acea0b318a407550578faa41560bf85c0a0a70e8c30b87b4a0a30e843d9825f084111ae30a846b0b35413e04480870096047408d80a501994136472807d1e470abc791504b8df60acc3ba504983f60c8a5ebc089010e2f5c5b685c3015a033c08a50478bb21ec427386df0da941162378b86a0873cec23a504187862b7281fc73f145140f61e7841aa0773e1c20d5039874239aa81bc0bd060140d606b864d0b812b9e2a48ae6953f0f4c54f503383821e8a818c38f0f6514ee29d85490ee540be28385eca05b00e4081502b86ba0c7a532ca650cc92bce1a28abb95e602f455d5029833a1982813c1f50161409605485eea047097c20c502194ba2334342501f864a086418f501d827e0e1280dc6fd0f61406630387b0a02f28746588b24a02b01f440f88e5202a07ac4024acd874e2b34180501591ca01f440f8b25100a20bc16d8241038d404e0a78e899d1215ba808c89f0add403e5d789209ffb18b43178ffca01b180c3d8500b8c1a2bc2804c13f0be52f3e046808b0dbe1ba45e750018ea225027ffc08b01122c627fdc44307e20efa5dec2d705b22ef44924e49873e0bea6e3c2db1c9131de1f0873f0fad301e08e811b014a03c2602c343180d2eb604680870c722eb45f28931180a24d42bf85bf092e138c3538ba912892f96472808d011601f42508b0b0b8a39dc3ce858b0b121cb439b87410e961f543518945128205fc3838d7317ca1e525d6c93d175a17dc0278ffb1291301660286a7091625145eb87371ced2eb631c893d0f9a01b403486550cd20224043807d1b8e24747ff8c77200202b45d680cf02360c9c02a9009094a12842538bd71262117c602868903b224841a98ff5148a24925d6c669011a022c2e287d117ae1cb439b845f175a2512800c8e50112021c03e81150b6a033c3d3845f0b82252434286890b16162462286ff0dfa074c50b4c778cd2400434481c90cd21f34045808703a607644909009094224c460286ad128a1fe4626835518ed4026472807d0b7e17143518e770b161624147874b15162014801c17f105540063e68089010e01f422f8e1d17ae17143518e770f4e033c3a587f7023629141a889249b8f03cc49e87cd00d601a403686551ffe371c800845f17ae16fc2c39002a00303cc334806b00d201b434490012007400c49c5007989240162b78664a00734ac2f750018cd2239403e858714f237945fc87a30b7e0a4406b80d3037627ea7ffc06b00d201b449a857f0b7e2f5c22f83bd0b3617e47fec5ed1271371e49e8669011a022c2da87a708be25243428689164631ac36f86e903b21cb44a287970f2a25044908ce30d5a371a7fdc63911ca01f462287b1164637b454586ff0dfa1d346f98a269ff33fe426e4eed89c63bb42724ff9895e116c36a4ff780ce21840fb4ff5954a12844988c4d0d5a2512241c71109063fce36a855b08b93fc616787929fdf0edc5054fed8dc21b0a48bc7a1122d371e4f88dc69fd725ec4cf8c0313313ec61908fb1063d22ee40788ba9fd3100c3ae87ea9d2b0a0c74a4fe78f621ed437c839916493c3673b85bf0b8a1d2c3ce85890b163c327f2c3ad026e05b27f1c53102d601722c7c58d0b1d3f860ad81429fbf0b943d14fdd8c662fe42cd847108de3adc3ea8dbf0cbe05ec1488c849a53178c2ec817b029a34a27edc6fd16b93f661ca83a507ca20ec5924fd79ad6197c330856502a2289a7e9c3f90fc53f1e492800f0022239a7e2c7b51f5f196420d4f878fa62a3c756828513ed3de67c982e110093dce02488b10e013d8633f8edc9e033c042f7487b89e221ec4244f33923a004400788bc9e570b5c194830c91a715ac30588d29e4b0694307866086ef0f0c0458087009a012c36f86e10f9625041c48b0306ee24a41dc82d91846108c1fb81c903b224944908c7706190dde1bc83770bde1f7c36b4f238566289a70ec4491c393bbe193820109623c6c48e83531aee249276bc57f1ddd002e0058ed69d83002c7604ef780163bda6d0c00b1b4101c6005807099cb002c6724d0b8016342a485c00b121501be005806e8057002c0154073801601ca016c00b005900be005802e8e4b002c3924c578016315a65ac00b19692a5e0058a9694eb002c53a4a2f801628ba02ec00b00b928ae0058a2a9417002c5054a2d801628b278ec57f172d3c6e472807d1e3302f40d38055003a040c6f3881300711a0630689490c16183c2bf8b0311ca01f4250859f08923c64581857f0b3e182c307807d05ba0bf417d82610092223c34084749e333c641c487cb0f4a1b7c49e88cd14b93c66472807d05f60c0416d88cd1a893c26500892c9dff3c245b64e718f461ec4658844d0c2218346364dfb82ce032a6eccccd118132de293850a96b319a43424ac78b92045250ac15f0281238e128827a91bf1bcc52e48dd84d6092a46dc32f176d235e56c88a691ab19341ea87d691a718e432f48d1873e1ee2466c47108d22852463ca6b094a13cc22a472b8cd21cac18b88c3118d232e2e185450b810c5e52e88ef062d231e6b989f7040e097c51248c383da375c34f487981ae17040bb80fc8e57075c18bc1cd142d) (ReplayFast.packedGroup 6 0x25140f4894d01fa1fb4334834515de11bc36f87cb07122aea07ec949126a183406a894503d2253403e8b110dfe1bf45e787f1125a414c512889f208a3d9a06ac66901fa2524379868511be1da4472807d11e62ec40ed87fb082632c45a780d51cba15ac28d873b0e72199c3bc819d18a123ce07e89490cd21bcc34288df1daa074c60588d10c22035423188f2981703f44a48cb10de62ec476a86690d0a07a44a6892d169e035428d8b1b0f721ffe49483891ffd035607e8949068a32c476a86690de61a1403e8049111e03543ff869d1783112423940d581fa25243798bb1068a32c403e8ed5144a204c01c8049111e2c9441688df03a619a434288e50e761ce460e8d7b033a11cc080844901aa07dc3514b4f8de619a403e8fdb0ada2d9c512877310e21cec15b48f391ca01f419e839f1d8e405a07ec1e9129a03f41a58c21125903f63d38935169e1cb43ff86df01f91ffe7e5866915de1dcc3ba8567050235ea07ec0bd00aa1cb47e581e71b4a07a44a6867b009e239403e86f71bce204c42e8bc107121f2c3ed87ef125a069c1ce80fd02062c9406787ff1b963604192856d0ee2195c49288f300711ffe05e81a701fa0154334869d1f961ddc1408ee30cca3c6c0fb854509361ffa5e0c0bd15e61a0c1804b4f926a19a4472807d017a01545e0893115de11bc60586f50dee2d3a5e0ce130cd203cc04680871e861a1422f8bc09e8719ec079808d010e1b7c37089410daa0ef45e04e13926a19ec0278ca09af702f402a88e500fa2ec452e81db1bce02c4409819d205932862bf849700d601a403684af0b7e116c7fe4bc18b9a13725decca10b352eb6337906296c71b843b94b43968607da25bc3f715d510761e184011bc624a20f4c7cd096e0004494892103b207a448e8345083a24b433d88e500fa19a45d888c30dbe2d8c5d68949009e0ebc3e587a70fe624d44a28b010e6e2aac37b8d8f1f7a1f4a5d6cb63096e24845d881d91c4e147433481e9123a239403e8cb11daa31ac76887a3164a012416e8a1d11421124634869d0e9635ec2b7819d0c7e19925b1c4b712422ec40ec8e270a3a07a448e83450cd2230c3e680010f42113417c82fd174e099405c80af126a40543d386e9129112de20e892d11ca01f425b8c411bda2d8c4928bad1292384c7078c1c975b0d3c04580890c721f543e883c30e6e110c3f9894496c712dc16c86690f4637b40f4891d068a29fc62088e500fa0f6c5f08a05061e2a543198cab0e821ffc4fb844d108a216c34480991d560dd225bc1e9123a107403e892916c625246588ed5096e018c032863d151e36fc3e886110a8e208c4418c4707c912de0f4891d068a2d8c4a48ed51962080420e892d11ca01f45d68bc10dfa01244118a25114221845de892516660e247b08e0f13ee067431f86650faa15bc71584b9096e1a2435181d303ed383e3a687d3051a3f2a5dec34511ca01f45de4bc199620d14472807d0f661ec41c48611166628944928bbd85ae344c7a14bad868a252476a8cb1083a24b43e688e50116022403e87690de62efc3fa87b30c220e245128b33088224945de8d13207e27da5b1c20103d224741a2841d125a022c04483af166624945b18bad08821fcc4a28bc1017a32725e0cbc1193b1e9c49a4bc78ace1cf43b94bc185ae07a448e834505fa076c02a8d13083a239403e8de710e22f0405882b70ace1cf43bb4bc185ae31dc39f8a510eea1ddc32b8f2c975b0b5c1a28d130cf6013c20e892d11ca022c043807d078610a418687cb03ce1e9c36f8935174e02f40e481db03a6313c11489310d5a2514557902696c70ebc599892505ae022c044843b078628e2599c08b01120d3c1f5843a83d307a449a841d0c7215fc5ca8a8b0fa22a1c697830702fe0a4416c905a83d319ec0458087009a2eb42e489310c7207a4193834312422f045b1866f18e62cca5e0c58b16152d8e0f48343064e2eb431c85c91262395c079841d125a239450e8801102200d424e8bc112922a2c472808b011201f41e18e3916c610ea5e0c07d1daa39ba0f4cbad0c7217244988e57193a07a45e38bc11249327631c88e500fa1e8416e82db15161f4454385c1100a0a448014bc1883a24b43e6867b011602247078c9d124200040ec892905f20fac5e04e0f809a31ca64ec08b010e08bc11281e71fe92f1e0f4841d125a022c044808705ae2f1c0e481d9124208940f3830d06220f0c067843b193a044a5e3c2d70116022404388db05fa0e24056843b178e044a0f4cbad0c7217244988e570b2203cc20e892d11ca01f41aa8351124224940ec82d711b60bf40aa8e15018220cc41a8a1d03d20c341f083e31c1d3b4e1cb8ed2911b22344394bdb81d63ec220ec7cd08262c8c396874112821cdc4a290670e9a1d2c832830311ca01f431c8bad20ee10743328bdb01e6173c258856f113a41c460e4bdb8c7241941818b230e961d3439b89450f9a104c39687411282419c5d69077083a199483888e500fa20ac407883f11422f6c70c441d91ca01f40d281a7033e20ac60e883f164a386434d84a112621ab44908349083941de472807d1ca2069c0cf891d105620fc70c84a11262172449a857f1a7541d612f8265084141ce28f85190ccd383631e8e0ca0e318fc837c3d50fa93aa60d3834b1d5141b62fe8b08a0d71bdc59247f78fee))))) (q (q (q (ReplayFast.packedGroup 6 0x3146604831c989f0b7c5344be5873e2ede1948bb6979707bc795408d811a24b4027893d112f1e943d4889712912d060cf8b4095733ab47eb408d811a252451ec04f0f4a24f2046c08d01161a0436f8a3d157225143f88bcb0f2d2ae655c845f17f92f5e17c8301179f0b740604b8f8c763072587c0af05f928f651e894c96071bbc5134ab989622ae220ec3f7083a2bfe200831c9573013c49e87a50f52252449a85cb0c1a15fc5828bd7123928f6027893d0c722f924a0c6390b89225e7c489349037004c0a046a18fde0ebc7ff468181aa2c4449a441d877e10ea1bbc2d914d107a625084bb0cae2c2a083c1a71e9503f677a881e81ab013c3d4893c80db1d2440d404f83d2253407e81070fda251420e8377124a1eec350804f00d6013418f87db08023612027c0fd03d2253408387ed128a035448e87a70d4224d43df8377124a19ec027806b00d2012c03680cf01ca2f745ca89390c5a17bc2f681410a0e225c76d46298cd23bfc34345d1819e2f721bbc1e9129a03f408387ef125a17441e2892907860ddc49083350606107406a891d0112021c03482d703b2236c17e8389015a044c31480f08ba30ddc49081e9129a03f408387ef125a0cd420e80d5123a022404382d703b217421bbc1e9129a03f408387ef125a1a040f38335083a035448e8089010e0b5c18880cf022602b41bb8c9c8d03107433d808b010e013463982248ba30c3c0678a3d022510760f4894d01fa041c3f7892d01aa24740458089010e0c9c20e89290d02249416f83c5061a0c3c0f380cf15722484597838b163a072417d81a5045202b408a8aff128217444984aff81fa07a44a681070fda035448e867b126a17243574ab984020d5a340c0d5123a0d4c4838920883b0c9c0f4894d01fa041c3f7892d0fda251406a891d11ca01f420e892506a6100449081d9056a081c0f38325019e1e9c49a8e850afe2e540d085c30c7602dc33488c303d627ea20ec41d0d0224d22e8c0fd03d2253408387ed128a035403e846f0ada13042e88e5b00691a0616b81e9129a03f408387ef125a0c9c6cd830306ae08043f6894501aa01f41bb86810dea1bdc5128813006a250455c8930928307a44a680fd020e1fbc777892c883b1e9c083c0fd01aa24744a481070ed21bcc3fd841d06aa2bfa20ec0fd020e1da43fd89490de607a44a6808b011210741f88c9091e70cbc18882fb0122030220ec10712921bcc66a8928820f25244a2841d020e07a44a680fd0fe224b419f839f11e6076449086ad12621a0c37e86ff01aa01f43da8cb1104628944398813181600d46e848f38dfa1bfc06a807d159a0be418087b5101a0b7430687ff9072030220ec10703d22534046808b0dbe1ba48008794820f1ecc0f4894d01fa1fc41cf892c81fb041c4a480fd1e1207a44a68b031292035448e87ff06aa107449047ff81160224026804b1ff6111220ec0fd03d2253448787ff0f65041e0f4894d0cf6239403e804f083a251447989311606041c49081d90f4e24d47428941161e249416b88db05fa0e2405b80bf0f963ffc36f89290d161a1c1c884691e252c3e06a891d03d225341a88af8928310744a281e9129a2c0c0ec892d12820ad44838925040e24a40f38401064a3f543f2410781aa2474083835506a6249464e894183d22534581841d128a0b5c496867b009e239403e8d9b12821f2c1c488db05f6076c0e986810dea19fc5928d810f45250616b8d9b0dbe0ddc340c8e500fa02dc3408bbd08e211a446688db0d0e0e6c7894681816e239403e860b0b321a2c34281db03a619b450b43779b36239403e8055003a0bf46e5860b1e722c92083c1e9129a2c0c33d804f06ee25043d381e9129a02b406a891d126a413c083832116da079c3408aa4928302b4035808b010e249416b82fd039241821bbc06d00d601a433d804f01aa24740448087167e047406785c9126a15fc4658b9517ba18b431d893906ee4094078437783d22534581841d128a19ec0278af90fc21f94496872d07860ddc6d287751eb24132479c41d128a15b433d804f01aa07a44a688e500fa1e9c49a846f160613042e886df0dee1f2c1c48f6114be07640e980351022204c6c08d8f0b35174623780d511ca2bbc6ca8c4f0cde19b401a80b718fd107620e89310f4e24d40f4894d171e2504335867b009e1744650808d010e138c26e86ad08be403a20ec1e9129a2e3c4a0866b0cf6013c06a891d11ca0234045807d0f4e174449a904f15de297c0ec8b0303b6074c36f89210f961e5c1aa835307121cb4587892d124a1a7c24f8f9d1b52067c81e40fd83d225343798bcf1289035633481e9129a03544a280fd129223cc62887f10d0e1b7c37489410ea21b54496834b129201ac034804d009601b41e0839f11b6249457b8a63083a17f449487eb127235ee2f5838098a325240f4894d179e1a1a610c4a71dd523ce07e894901aa25140f4894d00fa0d140ec81db196223cc37e8bcf144a1fc4438892d034e0e7c605c41b08420a0c15c48f391e625125b9c41b08422894141887105712d3e3a887f115770fc43f148f399aa1ecc4948389073e24b43f88ffe81fb1e9c33d80fd009e24d406a894503d2253407e8345171e23cc4988abb16e52bfe5d88920957707a44a68b8f12821fb436f8aff0f961ab41c4892103b240da479c93501aa) (q (ReplayFast.packedGroup 6 0xfa2867c14f112d43361c78b52a1970ef426f50c98bfa2bda863c7f10fc54316072835ca18706441c3822304da0932860c907116d42fe4218128a17b0d4419150bb8eb2005a85cc1a7073e280c60550b783f20c9285ac1d3143942ce2038409002142c60fc832281d310240748324a15f1b8c66a50ad873e106a855c35300820452854c3eb0701429e53a87caa14b17e458050a385321e5a850c1970aba0a9c84fc00f0022236284ec857103d426e2838ffca1331b8c3ba50978eae251284ac7fb0fc90b56116822b04e20b52849c75b0fd5424664387b4a11f26d44dd8b53136d42363fd87e0a1171d5416287949d273d7c749508986a22a8a843cc290fc61d5c6504bb38c7218343da8bb315153e0e3c7878704f53af62f785ed026e13fc02e4e3f873e3e0c20d8a0115ee097c7c381531c7d32e61d88cb88e7b1cf475e5085807a13726fbc3c51bed420e1c78c8ca1030f2c53c507f875a0eac02e507d87660ec402e507b88022bfc3f5832506a63382811c26520453e5e1308f96a0f31f8c3f282a10aba003a83bc7530eaa003a7f7c6d50db60a843a990168097012c7f74fe380963f8a005c04b00153b060258ec09def012c77b4d0b8096342a007c04b001d004602580108e4b012c3924c578096315a65ac04b19692a5e0258a9694eb012c53a4a2f809628ba01ec04b007900fe025803e80bb012c02e4a2b809628aa505c04b141528b60258a2ca0cf160c2c289fca0cb012c1bf8381048e04dc02e506385f20bf434481550a3a207a830c1db14ba099417c505b8096187c30d805ca0b30c740858324a09f09d4639504d9002289416d833aa07b1f8c4a283249bef0cd46fb50378c7215fc3068b23196219845808dbf0faa3ab41488896a05b197c72a8e88a04f012c50586d6a04b012c02e8a2f09f617b280bc04b002222aa80ac1611a11403e201837f05421faa111c1970445400e009849300b631ca800c61b0be53ffe1e887d69ffb1b6c36a82a1049539a61598e689ff7012c0078011114d3fd67ec86d89fdb0f147eec33517dd3f6614f824a9fab154c22d85089f9f140c1264fbd944a200405a812101453ec65fc85f90b021cdc7ee4d09831a34227d6c1971e913e7e1e18a909ef304dc1c24f6780961f145178f4b848e1b5a4a4c6ad12913d260c785ee9a6f08ec69b4df7871e0b7c53e90311cda2a541b8836f0a3e05343718b251f3a06fc6fb4bc9807617320bec5e10bb205f45e44f43818e02aa79cc7570fc13c6e118827a9e270b043cb4f0983ce3f2a777c19301550886025822100793b662a58d0e9d9706540cb831e9d0b07e4575409f813e04a272dcb25105e08f2729c4a11551384e292850a9ba3266c4cb893512cd372e4cb81d912cd335e66b896493db0ca44f64da18326102a6b9c5f50bda05840a04d4f89b6116c2574d3f80ae18aa699c99b0de6265a684c0a9028132a657b89a697f711bc5fd4ca18096003c76044c5898a132c2994c9d8b06074c50c4c9198fe17d42f681610a5618aa63fc54b0a4215e260dc3bd0bea17b40b0852f0c5530260fc831c96e3059c1e04b33880e2c563ae87e295f30a9c3b14a9d8096004400788e0947b13842718529092527ee14c822c929b00ec1174949807608b24a2c2a5127b012c6d044b38f3a12ca48ec39f123924d63798bb09263080400d492d865a306a3b0c6ed16e11d7e3af80790ec124a62c38d32924b34d469f49218f3e3de248ec3a71fb1239610080009193009c4fd44f5804a35ca241c4f50905225e0408e528d4319ac7f64681867a232219dc33b1a9d15362ae8d08883b009c765435b869e3d2219cc44b1db1071612c81c483c30a7412540d589c21534272408d8096003c00888e8811702a47d6408980962a72027c9c71b82279a025c04f127a225c02540878c7601f60bf8b94809b183c2ce404b809e24f4026892d009e24f4025892100fa1e944a4407d809e24f404689310d56022c04480870d02183436f807d01aa249416b81e1123a0d54117822d0392079c17e80ad06722cfa0f0c04f127a02f45d385a10392117c34940d5963624a458f8b3280fb183458d8929163e2c52025c04b147a252434086df01aa24d43068201009e24f40f0806b8d26117c5c340699f9e2e9a025c08d1262013c49e86a7128a31fc025808d12620d0c100892d11ca022c044808700fa01a4492835b03de0b5c188830d019e0f0c0bf806b12921fbc350844112520e246ab83d711b60bec0e580ad01222b1c49a80bf1b7a15fc7cf406b809e24f404689310d4e25141a1892d009601a449282d703de0c44186817f11ca01f434086fb083a1be46448e67174a32c407e4069809e24f404689310d4e25140358069040201f41fb8351123a28f44a486810df632c420e86f91252207c4a6843103f64164192494d868623947ff87e307121cb47638e67100a20c633984a50d391076027893d1bd601363d4893480970804496808b011201ac026804b03f620c44a6892515f210724a6c92d1062013c49e808d12621a9c4a2834311ca022c044808700fa013402581ef05ae0c4418680cf078605fc21d844307121fbc17d82f912920efc056809103aa072c340835f02261be4644891d174a32a43398a169063013c49e808d12621a9c4a28201129a000439b89291812022c044843b1062110a63fcc6b1299) (ReplayFast.packedGroup 6 0x1b542ae8011229946b68508fad114a41048d591a906f2117c3ef864f13e21b5471287a7116e19a454e91af116d46ae8208fad114a01e42018654a08342844528379205e28ec75e88b7048e46ac36b904111b146ae1bc88a5147640bc03880731f5a1e9c54e8ebd048e40bc334845f0dae1d445d08014a1430de41e183bd0bda1b543ef8add214145360078a90914b1a444524cbf997e003a452c379229a1e9c8d683791f5a22948d891ab0a9a003a8d8c411081a17b428280891ff6328484f8321069e006a8d5c62d06f245347d688a50786371423e91aa9b8b38942f9814100ae3ff2452d1ad06f23eb41e18a091ff600440078a9d01a20e546e287df114946be008800f0d121a1437980150d5a076445551ada2a20de25f9cbf3133d45361de914d1fea46b42a685eca35b0ef48bc4ff5854e347c7fa43798d220de2548ca9111b146ae3ea88d8a20b28ec88285eca353003c2aa9008a34f23ac5c988bea34b277c89489ba94b71ed43068a5aa15f267c85789e6a34719c45934feb9fd6259a8d0c7371335467e3e9899f215f278485789e48b8f44442e3519d972626f28cdc9990dc6266a8ccc9e10dc627928cbc9c3232b26c466689c4973b0b645ce519385b235928c8c115063204728c7c001133d45c616c838b1ec5449653389a88d0327244cf89af12c60b64340442580f2102a1bcc379084a435409f91050bda1e9c7d683c308be44948974b2783de2c9a892c403140e00448b8510590a61164039442586f21e9c21291252209463619782faa317262c4968960a3130cbc4c65125884a0f0c22f912f08be33cc88785ed224a1ab47125187933246164cb8dcb2205460e66a899aa2ef02a407551758e82277a212c45f21aa063c212864f0fbe1f74667917305321e5c8aec45f1c7a43cc8acccdb19a938f64cc8997168a266a667c4cf0a5215da212d0d5031e117c2f688530a46155c22c8079091e01cc128813500ba1f842119139081610b4213827b0392443c8ae8a4688471e3c35687f103c60eec13d4379884a0ef48ba91590f5a117c1bc9101199e104c1f58423085e17cc50690e11c7a045c26985ca999f17b48ac87dd0ff10de621283bd22ea17b48ac87dd0c5a1fcc3c79177088e17cc1be8379026e333c23d86ad00ba46060f1827a999f0f0c22f84950a1a1f544de8ccf189145fe4ed89e10cd6446a8bbc3bd0be604fc6725159a2b21f2a8bad17522ed45ee0078014a2ef45dc1e1845f225e45ea8bec8c1116e2d1400a517b877a17b28bbc3bd229a117c5039172a2eb10941de914d00f2100c32a85ec999f443c70087d50046276c4e489e1135e1a243b08f2503a62c946c08a1d0122167a40dc45f225d10961de914d22c2117c40d917522f610348bb8ccf0bda18b42ae842522ad108e21484230f9510963f990f7084a1f2a8bdc3bd229a281c8bccccf0be545d61de914d0786117c8ba912f0bd945de1de85f2a2eb0ef4503845f199e44c48b9c011001e45c654e916d918233c445b4ccf8022003c6678492a1ef1fcc3cb481b80ea0ef42f990f70bda206c8b5c0790ca9206e03a83f90fba1f2c61c815f1036124a87bc3bd0bda45ac87b862d22d945be0e48224a2db117c8abc3c322ad0576053815ca1ef0fe422f90f6a2d70a64153916108be1e5c1e187dd225d291e4ec89df148e278a8b4ccdb0f65459e4ce89ad22cb241c4bb5163892212540098ccea2c3133c2948494a2bf0e7c4d35135a26a279a8adccdb22b627628aeccdb0d161ecc1ca8996a2b7277c37089e2a2b30de42f951578faa45564ed89e1168a2792891c1c92245454e3ea87d30e6e44528a8c2a7053e1b5a8a7c979068625e451b898ca247443c344912313b545360cb818f0be1449600d899d12ce265c8928998a29700048a4c99f18d6266a0aec15d0281451e000899ca28b2c9c4de4baf93b22ebc4bb5143a25a265c560c2d9158145062bf89c4a27f1cbc89ec671174944ee4e2889112bd44e61fb908ca26f15fc4c9513594e6278a899c60d138144c632785f0a25f18b43ea8cf2a25b443c893512b93aa26d4894c4a116d5449e3448cf103b225ca7cfcf9f19e544963748db099e733cc4f35123a21e1f4c34491218e82275288fc9e7135e3494856510ba216279a88cd11913cd44763a08baf12e5446e4bc8baf13b51fde16887f697672ecc81b511992f2276c67e8db0a22f18e44f351158c722792889c6a5094226da888c4a11371443e334867113a9442e7df89c8a20b0f0c22f90f3220a442c31c8cf2a20b279431c9104a21b27744ba8db313ad442e5d48cf2a21318342cd510793c6277c5c089d89c7b224471e51058faa2792881c66b0d1144064e089c3168a271287fce9d12d938f671e895d168a256a87ec9e3137633344ef50fb9356268466689a8979726b44c58bcb12ed43e616b8a36a1ef43cc66d90f594021ec430689a2a1e7278c4ef8b4513b143c63d390ef8d22124a876c3b300b943ae193832f06423f1a874c011001e2c6c45350e793fa0c32872c05d21c713fc68550e1831a02a407850df87ae0f644fb50dd83da1d1434f4eb383d63aca86dc6f30d0d43662378b47193b297c51885a1193a166a86bca2f076a188c47b83eb027a10f42208351035d435678088530be5434e3cb8791052a09a435482d09c0f06940d38e06a1a321bc15b43e99106))) (q (q (ReplayFast.packedGroup 6 0x1e9c24983bd00b217b42f983410daa41dc67a5205931e37161e8897a802f1d4400b490f88be243c905890f0846117c6e29205068137164878423241e1d5483b87531ff637143568000a41f243c211845f0daa481627f9204a41b267c8f389e6a41714bc902d1dd240946f690485ef032a46f2904c13b00dd4316192831d218a00aa903c2c1055148160009204a3f7480c54e51bb80ba092c0638070a0b317b48fd85f2921f108c3a8890f0a5e2ba482d848f099e46ec211890f0a5e3a7c24784cf179a0c643a88ae920b6477482c8baf240e19442f28d1f2405481e18c8fa6a407003c80b8ffb116e48061ca8d96a0b31d447d386510bca347c8da490f88461d4418c90c720b20c64211920109a61ab426a875108be2ebc36a8fa7077a19442f585b306ae243c6038d050156480c474490f86ae06cc08c80cf184a348c4879205932e372c713490f99ae0c3c1e289a7121e25a282cc319084648043568a090ea23e947d387e30ca2338c36b83bd0bd616cc1dd905921ca09141048ec1801e3b04192505980ae05b40f090590365480e45588b7114e0e3c6cb520188461d4471286d4a3ff2c2c4dd51fd83e646ce50e8e6e884746cc21186ad08be00048c351fb832205728fcc4a50b7d46ce8d987a7092147de2f687a7077947d648b86a2a36b003c760893d064946ce8d98423236a18b422f848f19e614348878e010faa1f4489086890d0a098c8ba8cf1121a26646f68c451aa947ce4ce83db131547c64ce89df13161d045024d15930a261c68a8ceaa3df265c1e589a6a3db04ec00751b3a3da1ab421191b2a3db3894247852f0bd945e6684901e9c6f26741e589ac88470c642118cef0f4e3e9c85d83bd0ca2193c8bc4cef8c3a2ba2211ce37099e108c356831908be33bc3f88fa7235e1d648f5c2c70f2d46be327865122e545ae007814099df2ebc88791af08be435408f916b19dd46be2fb8410975f26744bb898b135a0cdc1e28e4488470c647d386510c9e38dc356845f084642ec00790171182474c45b44239c6e1ab4887845f175e0c647d3864f0ca2117c8d783191c6e1eac2d690d5090e1d643f18071015204d4192805d053a108a8f4c2d923cf0e541b951e5932e2e744d351e3938244cc5c3515797a2270a71bc319221e117c712848f09221acc02c805b0a5214bc8008a071c6e047c0a0800f049e1d6416282a90f2e079c0fc87ed0fe22a9e8ef8cef184a2a9c1ca91571a32261a553c997154e26428efc9d9154e26ea677cac1132e33bc4cc51d383b2440a8b5cc2522d646164c38c351a3145ae8c29157872a33545a98d1522470f144d34411a3721ed45848c34881f1cdc3a089dc86331a4418c4379853e0a6413d43198632474c20883790bee117c20791230c3a455a208c4590db645444f8837d0bea065c208512386f2103c2fb845f214544065a289c2a1472e1c8804f9f8806193c008440fa2d6103a5edc32f1309103e8e9845906320de47cf8a2f081e115e12386da881f3e7c18c8379145e0ec4311852f092a1ab426a84d322c2474c22b845908be229420783ed236200442ae81e30bea0df4851440f8762477c891840f00260ffc0d880cd23220d745ed512387860a7c14c912304f53e7e7cf8c1aa3c32e1c4e450a39f0609ec85187810abe00427cfc31923a6116422b916123be117c0cb8f9f22a227c43a98010a3bf100c20280110c9e1d5c2af4ba193b627945d089e6a3bb1aa4356848ea37f46fc54e48a5832e22928edc97321f2261a8a7c98d05ae453a8c0c2472301474e1bc85ad23a5476657b88e8979b193c3ad8bcca3af091c8eac7510dad474e1bc869115d147468a882470dae1b6c2828764a39f261c3718988a39b3fec58d8a9ca3972e1c47551c9866e28da8d5c0130a0e46aa8e3cb87232d471687e919b9636466c3d851b78afe271a8d6c993003627228a5c9c314ce272289fc30f01b2254a18cc69106313396000854d932644dc2cd440d92da44fc4c0431986f210348d681970bca3fd418c89f1082315740084319881a0de48d685e51fea065c8e2905b0c3a168c2d7861f0bce14bc2fb848f09aa133c2a691b70caa1044672855d0db202ac46e826906320c6c112914aa36f1f7c485454d832e1ab48db854d0ca946de0cb87dd0fbe193c75a91b708154716574854d0021470e4ce898b15b2279a8e0cd330f6146b61bc85ad235946fe45b8bbf00293f267e49041933a26b46f189609f9341044c78fc912a541061ca9040a37b02ac03751bb8fe23ad2722c99d131639144bb51b9932e29f44d351b78786102420381b1153a003c7fd9017011a464445e838f06923f145cd50a3854e428a8dac6ad236700044cc8997133a372c5be51af8022003c8b6440d881a45ae2d68378a2af443c54850418f6a26b46648960914b01dc0c788530be910361bc845f077a45845748013114a41042fa91af032e18b4517916b002210342ae915723630b3487b516b832e45aa8d7c197145e17dc3278011053e0a6488787c904f60724344912f970e2702820c37915d245841de83c308be41048978379235b2ba41de8013235722942fa50a1970e271a820c013114a17dc2fa81970fba1f7c32780110532443c3cb8a91a2b61ec452348a582c2063c0a043798d2246b48508fad114a41048d591a906f20f0c8d7847d152146be7d683c31c4a) (ReplayFast.packedGroup 6 0x108c18c845f257a48b460a52d1a5ca17ac3168387048e092402e816725a24b8c8d452e79af64a8a95ec62d1af64af2972c5f306f61b6a971c195015548b6328813f1f0a46a2878c4910846117c51d85ed0bde43c42918505027a1a4497191dd24594b8e348842308be28ec60ac8b7182a22aa970c7510fd54b7e6f68c1ca5af069460552bfa2fe447688787d1223a4ac28f5c74112e537ce8878e0122561f443428cf105221bfc3d7890d1be626da8beccf3234a1ecc700912b0dd21bfc48689b71892395c5858e6f013a28725f4c7590fe247aa248c423220a18b46c8900911824b5c2118691063244146c8900922fa17cc09b807300e200a401583410c5a117c8d787ed0f961e9c81e83af092223ac06688e717d206c426992bea2fb44146c8900922f94b76316910ba51e442a96dc2d71ec54b6609b805ca5af2dd446c52d5805600b4193832f0646239a878c5ed0a4643c2969c62d213e3f1c568808ca5a300545d488d8a57b402495e86d4a59f27dc75fc58b1d7d4b368818ceb0dd24b0a965c9d512e6261c0ec88daa2fb117c8be52c99d3a25928e9c8b71156474c46052c784220aa2962d10f0d3d4b0e0ec89769b6727644bb8db313bd4b0694f89c4a57f045445e52bd8e5a4aee3e888d8a573036462452b78c5a2dd28d2d1a513cd4ad645f8dd99bb20052959c60d13854ac689087d0a55f1a248f1d1e313b14ab60388073255701bc91152a99c1e289a953c72d0fa2427a952c75121c94a8e36a8ba10ec9339e03c8ce6a33b46744e452a1a0b24354429807702b9496692c899ca53f18344f14ce588be33927ebc73b183937ce6f98fd6a53b2e1c4d1529b93762b244ef5263872a498a94cd2510f6944a64cc9129132107a64e48e6103d22e1a606c23118194a5e73d87d0a52b13d435151a393c225e44de91a3131935764cc89731aba261a949c00113322644894899e820b0c740828324a52326441e589a0a51f1f443a0928d93be3efc4e15157a2ae277a945cc8d13114a26500898ea50f006c4cd5285803626626efcddf133d4a0e4f0867122894a064ce860d132549ae9358998a4ff103c591527d9332402c4cd527ba1a61b5a92dd25b137937166e287d29f6f14147db4d5d85be0cdc6ae4ae995d21f4293cc02b005a00627dac5051f6949de054802aa4eb0cfc4d75273867e38fa938c273077d49be36a8ce90bd949b64d18fbf1359108e3488422a4d72644666899aa4d30dcc933c36f24cb05ec095526397fa2642930c6731bfd497e3bb825f0ee508fe1b98371051208fa92ec9e317fa26ea92dc4a10d4949667df8992a4af48242f75255801e04d4929d22900b949461ca839f131d493e4bf8989199a261a926c7510fcd39964bf856d1cc9492e73c88bea49341344fb52479a4a0e543d987b506de147c1e288f912d2268472b8dfe903b057c40e5245842e10ea921c7d90881490680b8fc7117e468c460523f86ae044a732ce6512fd48f607088c8a4772c2c4d852399502277a91bc6d7246b48cc02e922922d548ce02b813500e2092a918c8eb1bd6229a90ec43d08820d545b2521390a6456432787e6a007400c4c051f78b3e055c2cd51c3a21e33be61287a289871d8c3f54423898633bc21180770682214c27f90f0a277037c4644ffd8fa22fca211c42309861e9c7fe40a5814a00aa7fec493077a016c7fe5003878a268a62ccc25162d108e2618cef23ee18b4211831908be1abc35884d309aa1e9c24983bd00b217cc82c920f1a1205043d3845f0c9e45ac90d9003184a443c89d87ef05861f8c152822506aa316289dcc25221e06c4880c11518b344ec58b910113812e8636a82a10db5291e197834512a1130e52384230632117c62c84c3174201dc03a818b0eca48748e187f50c5a1b5c13682690882484a90ec0751b09484e2679213159634cc5004ba18846291c62c84c319d232f432a4ae98e6e26245f0899a899f276c3348ba0898731642118a47243a1abc26784c309aa0c6422f8bcd0ca22ba491885b3244648a43ae86d50dae1f8c0388c730bd6078414a87fb0156089457583551a0948c624983bd00b217cc36a875d22d548be3ae8d1ea31b46344c25223801e488a916c07124472a7445b9221802a1bcc5ac521f938e22444b04c598846291c90e86af1836121c9118ae90bda17bc2829209245a316402e51c393c631ac4f34c598632486c62c91c2a3cb2b1c08c83550361316618c8423148e487c15f811f0fea1abc26a845f18b20724827821d087a479262cd21f048a1b5c15282bf18b209ec112835507753166129811f04021ae490d921f0282309413e82bf048a023c36b827b0e5a0e2491087b3004a34cc1b98371037e08fc4368869101629b40fb830b094a3162916c131026a01c490f51e59c4e276c8f791e4a447306c2d69222a4572c6c4cd52298eba489e12286d6a44b2c6c4cb5223948e108c35784c3099e2f3418c85ef0fd61d74904921ea4433f2c484898512b6236c34f832f1d8e1ff290fccbf153a3fec45b8f710029487621186b0a43745dc8da521999aa26628bbc1f9063a0c941a9917695d316b457452178fd645642f65109a2b6117c85190f322661a14675879d2212270a90ad20b19e5484e63589aaa42318b4907d1552417103c3e851598aae214a523c42322b9243e71e9159148d108e4878cef0846)) (q (ReplayFast.packedGroup 6 0x324e64986d6a23f064c0b480aa8d6f15347a08ec90d4e1ea435b813d0bde17d427f911f138e15fc88b91fea23f17dc3da838918aa419235bc011001e1ada7a0c7551e8128fe8a88a3e9d93141476450bd87d642f288ec62d1cc22c2a248c3ed092143be1d287b495731f543e882910bee416c3da866104a62ae22a6c7a90a990aee60e886f0575153635386a90a9a469474f89c923464a0c4de8e610c1a0fac0f384a10b862c0406790bd12c53a7e5bf863922f934fe0e58ce585b607ac0e34c1b8a0201ca4f8c50100211d7e02d8d3e8a9b1a9c354854c8d6f18e48d3454da34a1534348c691139115362a68b230f9e1ada348cf89135d14be692852e8abf3ad402e454d9a4a14bc8a5894b123227844bc9283137a279c73089af223e414c3388a6b03da28042358b0b02ee30748118b248a5f4494533893f121a38fc4ef449384ea0f0222cc8e71156108e19b90f88633004409e85f4822b442c4ef40cda1de1a441de84590a5e124c2118c1b0bea28bc12986230026125426a84d30bee0c6422f855f0ebe34240a0818519ca1ac485189f1143609a413587e50fde1cb4908912f019a04542a6929d1d323694334869d1f96079c1128327170e255c1c58b9b199229fc7ce8ece99cb1254249845f22c61ab491f475f88ae3e9c851455fa1de1a441de84590a5e124c2118c1b0bea188c00985f708be157c0a080770ebe4a8c851475fa1de1a4422c852f0abe17dc24a86ad19c9157e8778691077a116429784930846306c2fa8a2f22c23a7c18c83b108ae04f488e86b10ebe157c00882bf1be544768778691077a11642978c1b145e115c24a845f0d5a447291fd10f247e44ba88ed17f0c72447291fc689170e483a60dd0ef0d22108c60d4f139e2607ea67fccff1bbd4856020923ea42327148a0859aa3c325b40f78980a38f2e1c4e151139502444a8cec2730551458e3a889f0a2172bdc4d45109848e078c166907f04f5440683f8382999f26445c98992986b482c4f2442388b243bc6678c350bee117c8518ccf08b243bc61a84230bee117c23f91c69e270a7490a4a4d87622932667cccf08b243bc61a852f2211333e22c9101145e108c32786510fda333c00887591e254426316845f0d224b72880d0ef186a11642fb845f220235ee8508d7b15e24a32880c45921de30d4211862d0bee44043278651199e00445f4845f21422bdc94e510188be442a877c5ad08b1420e5cd8960986b108c22c85e513e23ed45d0872d0022194461a862d0bee117c3e891e0986b108c22c85e517423ed40088651031627c43968a1b0c5a17dc18c905b0c3a091c136826921061fd461a5083884611642f28ba11f6a0044328861d1436416c134826d048e062c4f8872d0c5a17dc18c8ce3186b110494c87d113cd108e22c8319084614bc8778bd38bce3b9c82d45c7a282171a553c60d130123ce1bf829508791246163844088b3124422c82190bd9206e1a7924515d50866248845900260c6422f88f3043217cc1a08c1520b233d450a815b0f961e9c348916309a6135440d8aa70c9e443c358921b21c230948804aa788be0d042f991631036117c908481b8c5a1fb495f46b78e8245f210cc8f30922116418c8c1510362a9c10c8bd308be11fc2428d7b24da4a3492c908324b9086622c83410c9e004400985f319ea015c127815b142a086461a910908fa1ada61ac47f0d69086610c82c324852a9e40d864f199e124422c83410022305447980130be633d402b824f028a111c18c845f17d21a44553847d0d5a443c95791e3186a267448a8947138e25dc85081d7039a182c8abcb25143a0b9c58b4c3599e230d48ab4aa78eb2047c22f86b3058a443c15481e703f22a9a891d123132d0866161843b04320aa2479c49108b217cc09b88f30d220d0418c919d0c9e004485d86af0d6211ec02e83b1057e1f2c3ec8df2a41f07644b6519d892211643488c150c5a117c907849108b23054971847b090218b48be8b7523394b8e248845911e61a4460a862d08be1e9c96ec495257f1ab495f48f38922116460a869111e62f4e5e9910891e7124422c85f3026e305440d83410c9e004466783190d2223cc3d551df938e15fc8ff48f38d222fa43ac845f0b2211f424086b300ba0afc12982431be60aa41c481e703f227ac8ef8d151c020b5c17d885f05ae1ecc3da851f02ae207c41b80d911e5485614b827a9af727149608b869037206c2488459182a18b422f92150922116460a8d7a9037124422c8c1510354af64d38ad113094aee0fc82a8a55b26d48eecb931381206e6bd91dd0d5a206a953cb7522fb26dc5c989c29be7090c963827a9037443c316845f19e6206c8d28df322fa44ac947c1d30d1147766bd910f0c5a117c359911908fa4a3a8dec54f0aba1e5a878c7d10e8226a456889869af7117c24292dc982b0d047db8ba1002112462488423063243c43488c151af6117c972852320fa4b4491692ac9af71a4460a8423092243c422f8fb71af6402495186d50fb21f2c9564d7b8632108c6bd90f0982b108c24890f10c5a4a9c60a91dd0a4640242f9837b0db21cb43a892ba982b4a9c18c8423092243c4348845f25ca148c97285eb070e091c124805d02ce30548de91a8a54f43c4316849108464af48ee805900b6148c804834100e201cc95292a721c94af634890f10922) (ReplayFast.packedGroup 6 0x2b3a2c9d10f0b2624fc48689d512e6270c1a18db103b21bfc37e912708d22c5c16d82dd159a285a672c60d196228c4411881f10da20141208ce48b27443c857912716fa2c245a9920f0b260bb43d150af8e8224ec4b889c1162e15fc3e882dd150e19345b08b6b094a13d2698d10f0e821f443168ad517eb25c45d289848a5f153488785d30a5e2fd44a389d913be38dc4d6897716ea45d45b08b6b25860d7c1e987611b621514527c41d0d121bac42d886508923b942778a4e97eb15342978d2516fe24fc48689d5135225cc8858e0f07aa3b54401839f03b20c040ab8a251bda27da56acb092296294a546c741133128165fa89a28d03277469887728b8f266c50289888a9b1e942e392850d5647c44f3854d133e2a344f28919129642bc16c8e6d19aa2c6c36f86f90d022b54396873b0e721b5c118920d257e05ec0a68a2695ab26f492d8ad518dd1a061a783530f521a026edcddb15814a162e3854d231d47c654685c713ca279c2a6899f23e208044c682df123246241ca82fb11b639b458d87a9139202dc2ca87fd0f4547c62a685c7133e263416f8a8d13ce279448c894b12f20cdc51b83d907ae47c439c8c1d1ce9498630b8615164947c60f78337133e0b7c1888a3707ae0f644a58c8f22761a9289ec5f502c23bda7fbc0d3119100ae072802a9b27473c19b89750dc625ca478c967133244f44bd45c78a9a2a342e386ab103731ac94345c790362a342a6868f0d6a23c47fb87a90d1a3c5435a8d930786407c06791f10f9e1cdc2e351f184020c0c8f88d9307861f443168b1b0bee3edc2f79209243547c648a8947137647c44f14d9385b2364a8cfc1610be93fde100899113361cdc49388f506061f4c3e881830942283c32586a50cea0a347fb48f1951a1ad4100881b0a9a30948cf8d9307b623c4491898912fe47c65d487370c964b426c9c7d31b260e5466a86df1819467e2a68a8d1322266c4bd873717e21f4a6aec2b70eed2fc62508bf118dd206e2a68a8d1aba1aac8cf926b0d56103c3e8862d0fa62fd41e1901f21fa43ec58d85f70bde3424054818d142a056c40d519fa4d6103c8f88395140a4a2c4c35037865e25fa7f5c32f130135768a38d5d0606006c94292870dc6103c49389670ce21dcc3e8919f0306323457890dd0a2e2472546c54d151a279c4cf86a7137a1aa44bc891912960b641ca83430f52272417d8da7016e39843d1846b24c13036606836e951b15347f587070d4e1aa481b8a8d0606174c47288ed123e25dc4b5839516360b646f692d10e5a1b5c11892bf06e61f3c71c814d1892211404c52d189421f4c50786a507ba0f7c33a8ff6a57f0e54957c2d906dd2a362e987a9255e348c3a588e511da247c4bb896512da0e541ed8a8d17c140de47a8927133a26444b3834309424afc18192d10f52264c89b85bf0f9e38fc81b52d1868637b42508a0f18de1f4c3e886a50f3e19cc0c081ed09ea019c048888305f60e7c1f252bf9bda12841a1892711ea30944bd8a3718ba2d441f0882b252719d477a468f8d1e03327f5c54d0d521a9c9494d5d9fd635743a092af940a23944b25283a0fe42a2936d07f0be61b442839101203a0f0c22c525984de0dfa298c5310bd9491620787d28a9b1a342a65243a0b617ba908ca01135d447e88f89baa29f128458586a30afe478287cc4050802100c007842299f3142c8044bcb8d4e1aa42a68bcb0f5243e42018401080a3fcc67c50f9819a3e9c908864f095a1944921914f0fe230a48d4801121f1453e1c4862d078204dc1c3824d053a491419280cf229e1712922c62d2347468c8f0914f1bf1490e1bf8381049a04fc920c5eb247f117403852118c9e12b4773813f0bd6117487c51a3a2fa458633886a3229f27fc3da84a1223f18344d850f9918223ac0688d649fe746a451d4cf99836004492044238786100c20284229837306c50344239f8e108c80b4bcb8d5215342fb87a90ebe33e43f88cc718fa0f0c2008bcb13d62bdc4b490f912f933e66148cf9198e0fc47d385e7049a0e1a67ccc7d078610042028cf89e73193c79c4cf99852093480e838508b2179c79c801098fb0e042f38fa693ff12844dd454d8f4a03342a689ff18fa3c5446c8ff31f6a447c8a88197213d31f64ff854d19f23ed495185e50a0e447c8a88197235231f400a511f9f6a4a8c28385e509fe4b449734cf9819a153467c89fe9fe704fc3158a3b0bea47448a884ff0a0a017488f800e99f333e44f187370fa60f0c31588e11e2b141c22e86d50ab64a8a67cccf9027e18ac51d85f5078645442fb85050fa6003c57b83ef1cf533e667c85051fe601ca67cd2a30a0e3c524ffc54d13fe279c1af89e113ca1cbc338919912962bc46468e2f19f21b140ac8511104621b47728a20a29b277c5dd89e2a29717dc892c4e70bd918ae09f8a3b1dce0e042fa905b02d614943154c938c5a482a3fbcee70fed29ee88b87d093ff153493f47f780160e0235bc9ff00e5153635486a70a9a1adc4de87f70c5a2c2c3d48e608fef3b247a0909f027a1fdc1f385ef07023b9c0b590e48fef0f0c1ff914e8d6f1adc2a686a70d5218b47a08c93048e07ec3d48a7b0446477c1c48f411d921ed43e885f70e5a4b9487284ff075a15dc3fb4a7b9d923d0464982470022328453d872d229a1b5487283c30bd60e0419283ad25a5)))) (q (q (ReplayFast.packedGroup 6 0x12451288a1068d0e8e3a584a70d390d1e4fb856f16f5075e4fb856f033e198a02fc54d0d66017c0eb931707460d1c36f87090e1a32d44ec905b140233544d38803132d0d1e1d1854d0d66017c0eb9317068e18749759312868f15341d18971121224ec0eb859100be1ae4359876913b200041a18997196244243e892ed15621f543a689a707aa27dc500839f15ee20d443386110e020754158833b06020d1c5e751098a9a0e8c02f81d70002265c359931722124c2a98ad05b1d794c2e2a683a312e20d0c000899713b2242449d89a72616280457b83d30cb2184483a92f68747075c3d383a2a4db36c44b34803826e0eb4854926c874715343b486b300be075c98b86390746200c000896725db1f541e1931490071534359805f03ae18e43b49317074612c497687d507864c548a392f50cd24bbc4015315a62e4c0683f9064900738d480d8ab126010e8e1d188ed123e25dc4b48d250fa21d2c3a68e3f20360f540069314874719a42c884b1000234943e8874b0e9a4bb497783a3135a32c44018ed525b90e8e3ea83c30cd21ae41ea89f7106a219c1d1899d258636c4713930d0a3a0b7483287030712010c158801d26330d1c06043a3a03638d451283a30f6a07640ab8300a62f1c2c27f8575090e186c2995181860a1e8a884d07f0c5a442475e82cd23014426884905aa62b27dc987ccb11449107e0408083083d4c2e02f81d70c5a1f4c3968c51205e28ec71f88e098a33d2c82d41d78c72153402f86b318a21c2406692d103ae4c3a975d07d0e121f2c8328ce3147e4bac7d68507235222da983c5f70b36197c28a930b260d4c3e3ea83c3261e29d483293138002265a987c3c321da47ba0ebc709019a4b44258876903ae4c3c4b65311801e405a987c91f11da19a43e88ab10faa1d341e1928b0c16183c96e800104a6259c02e83b320c9075e38480cd03ad4c363348db106920be419d8e27073a14746bc530b8e964c2629c869ca60f17dc517859d0cc2197c129901283af4b4438481d7260e268c3f98a750f9600045178993048e115c2f48384a60f2b2c4c987d5078643b20ebd2d1096234d433487d10e9a4bbc0eb52d18e1213fc2ba86210a65075e55886690e121da494585f70c16183c96e88ef03ae0994713859925a24c0e3f990a6a5a33494180528b8cc2197c7568c1d113a15bc23885190d0943b68328cb921d9314631c854d0d6612c43b48c51127624244e089d92266311458887b50fa22ac432f82650e9a146496e4c518c7231444bb896d0cd24a2c48f88ed0fa21d2c3a692d0a51725b448f88ed0fa21d2c3a6800d25161f52628c6391a6a18e42a686b318a24c0c4e35305956235543ea530389621da448087d10e96406c71a874d260332c496e52ff9ce63552969c89d0add314662886690c721f443a5874d25de4b42628c6690c72153402f86b309621da497792f51a6a31444e3800d20362ac43ea83d513ee307444e92d28abf32d42af52d1a5a21f52628c66925de1ae43b492ff1c6a314297fc76925ea19a497786b915621f54628928ba0364a2a97ec3c30796264c65c92e8a5f7069c83986670a2a2d626ebcdd70fa60a0c1468206a5f315bc33352f78c7a18fc4fb8a250c260e8c3da52f583da1d347e550a1938e11c485092f38a3e1a12978c24700b9417e1d1905f0f694bbe01380250d454bb61a18ddca5d71c2497482470762286c80e88b6a5d328bc75e52e789fe14ca971c51d0f61406e308901aa5bb012451288a113ee15bc75686649757117c5d580cca5a728942b78613034a198a968cb95162e15fc0bf809b0b7e0c1c03388c911060b941f2528ba0a63df28bad02311dd452e31f8da88c2f185c7ad87b4a06711c437e868495af15047bb452f8e823f2c5b58a6715ae15141e9818300ce21840fb85b72065017e2a6910f0ed2017c3d6852f127e24344ea89731b62076436f86890f4e14744e1846918a226a43f98b0d04a6363451789991eaf0ebc3e54b0d86861c0c45488af104602fc6e38b0d05f931460ec83430d1211a46d8851d118631443a5914b07aa3d5a8a5c343183a22a4381804320c20b743954f57a0461c0c45488af183a208c7568f5698a307641a1868908d2230c733869d0d3e1f443e985450306107427a8de11f51164e05f839d060114be2a6805f221e14bc20987a70b25293e17388c88b27293c2e9859312da247c476874116c2079c62890afa15e1f42628c32718a2348a857cb6b0a8a2d843b08b4714ce060c1468ecf00ce27dc6d380bf110601541f28de1172d164e3a083430fa23f2c5b5859314cd293e3a0893b121225c43e88b6b21ba300c8a5452f80be15343d38b6114ce1d043e88b6b1a4a443c2e9852f051a060c2a280250ec2164c48f896912da307403383d1168e2c9443080bf00aa07da2c9c761051a15146ee88e51b620764527452fa21e42ba02fc54d0a5e104c02f8915128e27644ef897722ea1f447e581ed03de452c5b5405f8a5e104c2a6910f0d6612c42c9859100be24fc4ea89731b621bfc37e91270c7232c4942c0491c3a47c644784729a63326c239405f9a620c0c2c8910f0962174c3a091f1224e2df45848b5314a6146c13081590672221c4478aed0092017c7bb525b8dd21d848938b7d16a648361768e70a3e31d0449d890912e21f445b590dd2297299c2a2818311ca) (q (ReplayFast.packedGroup 6 0x252c76a8c9d137a1ab44bc911b03b211a44618ce480bf00642a689db0cd238445bd83b1133e0e2493a82d91b2e25e483087a7133e26bc59786ad137a24644a589c91a16182c02f43b19c222dec1d983b1204a006451788d896f7384400c854d13b62dec3d389c903d2463a7a6cb25144a307444f819f25f1342e4e4899f135e24644a59275231e0e2c16c8a31120e2cbc6d386ad1ec623340e989bd1e9a342c5a54b7b9c2200644d7854d21c649d43d389db13c21d844a589c9168e075c307881f0b2607a635689bd08de07a22c9c9db123225e48bf81d908d216646e382fd05ba20120ebc9e113b62d1c3b086691232252c3b48a3121b226f4356897922fe076486e846916f6164c512872b113e18ec0eb4b7b8e861a742a28b7aa1c71c248729001145d414e30687b891b328ec46c4e118032279c4d7854d13b6252c8719109133e0e3c8188b530dfa1bfc82985910bde047c7398b25103e2894417883710e249d46cb82d905f642e4708823ea0a7153400c89db13ce26bc4cf90310dfe1bf41c78b5312962724829910b164946c600182e5037246961b78373079204aa885caed139219a448c85d31cc22c5c53582e705ca13cc50e8469094a1152884c01921c643942a6801913ce33f490850e5947640bc46c50e3935e17dc57b89e6a14f33f43d85001848e4c2c80e88d89f6b3de409b8f7d853e0e02778c24306fd362e3848ec91b161f2c2f9834125ca2e841db916a9b171c2427f90a69a3f15fc4c04b4d996a1d5468f48a99b161e8a02fc2d903a632745a687a28033006402f86ad115218e43d392a69c03216c4328ee51679342e2b48ce790264c92454c6390032017c356854d1152339c4da87a723b9339e3d386ad1c02339c3e8872d1a1601648714d0b8e12342c4c98acb2606268a685c7091f6a1f443a6872d1a6a2ac43ea866925de342c2bb816f13ee3bc494882cf21ed38063e887d50e5a0f0c8768cb900b243926bfd07d0f95339e51785e50fa21cb447d48a98c72006402f86ad0a9a1e9c95686ad0f4e38043ea83c3115240bc38485ef0bda13fc28292091a16264c97e8be119cd342e2bb87d507861f443a6872d156234d433492ef1afe2b2c5f08e391de2342c4d04d7f93223fec5778a5f058a098c87b8d7e915319a44544e018cd24bbc4548d35145e094c2fb87d10faa2ac4396874d20024a446bf8acb1c7238044d14d7f9a6a264c4c78d7f1e4a3df2800ca2f0c421c248004f4d8f463d343445001a3623b242bb4f4387160cfc20c4ef18cd2297c57782631b1e3802673c9a319ce2602700c66925de11bc52f8f4d0b3535562db869c9a1725fc673ca75069e2b7a454c70926164ba41d882cb048e442480e88ea803315343b4805f0d5a18e445491a5003244aa618c58b0f450066887820118622ac42508c49019e008c80d8ab900fe383c5b58aa50faa395c52281e7078605fc4c383230032019c4fb8327135221cc512910b073e054c6054c3196ea26da55cc6ff0d0e09843d948a98c72153402f86ad0ba630c449d8909136a276462287d5156235ac45489971c72355442283970f6609645858c490f4202648f348a98a9a30c44ec863900be1ab44da88a90faa0f0c3e8874d0e5a242449d8ab91562342c7008b0b134e3bc43d0839f067e22245004c3199ce30c431c805f1a6a1f541e190011e8638da800cab10cd24bbc3ea901b25fe3b54624817f26393d0e8f984a118922a9406781e70031339e454863900be40043348bab25161f443ea872d0786238409f862b1dce0e04673905b1fe638040ca8f4307814a2e2838b85026e187c2f95001986218e43e887d51a6a0a4433492ef15623b547784e01859e38049804ef19cde3074769c17f1891380638584ff200214cc36c837b0f1a487203fc08500fe128425f4d0b819a38947788cb49863017c35689bb0c721da480d8ed5196224bc47e8ab10fa21d3496e48ad87d64c02454c6390a9a017c35682010ed222a495686b90cd222b448a89bb138e30c44ce932714bd22b635c88ad1562342c480893313260b641ca901b16363b4c3ea8e391aaa216c0ab814d05fe074c11f4d0b8cd211bc52f901b15de3804977932e915b23f449789911362406c7698617260922a635692ad0d721ab410087690cd24a2c48a89471376271c618846f14be076c0e988ad0a3e1c0c45488af1b02342a945c6690d5a1da480d8e0f25de2ac43ea8d3525164cc407d89a3188a3b547be5331a03619a42378a5f265e2bba945d28b13614cbe131861703a62c946c087a3265b0bc42cf52ff9da64bfa945d11f251532762378c9c969716842cd80bf16954cae039850aa6531ec466a9280a64f098c9935233a136416c92185ed09fe017409a88bf246619a457a86d69a1747dc4114b858a0e11745c28d0aa5db40bc02b92eca63b23d4493931ca64f22b428f82d903a61c0c3d18d8111514bb60378e02915b24544dd89c70cd211bc52f859b03a616142c188051b022ef445688110b421c0c05e92eca64b00d426053238a0e23ea822c9bb208a271a990c99114fa268298fc9d9186326ec61889c6a63b32c4954531b8c1a23aa989c1d31b513bbe3158eef001d4c2e2838ec91e820c62976c0350a321302975caf71345442613d901d0392297c45f4bcf945e0b3486b4b7b9e4a219e32f8a250a72200e44f81d6868f) (ReplayFast.packedGroup 6 0x19a43d38f15009631ac502404b9f6e29d483283ef0095087610e821189fe0844973421d8ff21f2c3d38389043a41f439b83b1117a18e43e348bd85b222f2502c9431222257c4e2899b068a02f416c87a311520bec2c1858503a6076c1c98805119a207c30585a0809729d43e59065147e10a404491d11fe600a402547c792a6264c3b280bd1ff9134e334800b099e153400c86b10bee18743108a2f0f8e29d41648c6b09a501a61238a1b00d11f1e30e85f70b8e1f1c1d848bd9ec628123e3cb05134635f44c940698592091c07d84d704f622f40e4834500d1134e4e28a3109a51d961a2895289af091c80e44d3928624444af89c5068a02f458087a1115216840e488cd04f629fc123899a8773297446680df1b8109d63508b8309ce2d52005cc6b0015012e6398225058610b43b290ed1b09002e00c854d0d621abc267800b009604764ee911516e9012e08e8a750096188427f80cd0a6608462b892a2823b047488a87d0823b24444a1866909621d2c3a6811d09ae172426989c5222a45049838d3b1b8235244cd82110dbe282c3438b59028a076c4668a2501ba27da108d2e71e2a3edc8328a3f07de45ea08ec74d0e961cb448889430cd20d5401d84b1042209d436f8a0b028a06b408e80ad0192271434381db1b9a2d6431f847125b909d6066926f1f6e31fc7fc42119222250c25885f70c3a27146e18119023602b40cd85a10cc2199c238863f1909002e00c927f099e312c3e3800b0dbe28b42a680190d5e1ac4606873700761dd46268f0918f1002e00c87c7189608442a686af0d6200ec2678fb724de13fc83e8f0918a609d41dc816502be059c0058b3f032a195213ac27504e60892784c73706a623126e2ca4518251f1e6258211099e00643e3821d8f4e49bc10e84ff20f9312e10884cf00321fe43e587a70dbe282c0a28827043a153400c86b1040219a439b868716b23a643ba877325de3134555825b050214545d6853908922c94512882d143a307443881f701ba0adc1e88c12981b072452e421d935608741c5899a904f04dc4138f78918b312c6e2898e843b250c48889ab138a266c334833f07960b6445487a303a6378481d8f428423084400c84cf145e1c5c12986230c3a153435786b10076171c10e8737118a3c2411283531d32312c47a898f132625ec7e583d1191e3ffc0fa9118918b1c5c46282bf204e1b6c2ab8764843b26ac10e899a8b8f28bc38b862123a243b210ec3cb07160b6460642118032133c517871704a6188c30e854d0d620794108821d04ea409c36d872d0aae17a43b2838504fa454418e85c718963a6447a898f12f6264c1e88c8f1ffe4466557914aa2174494350510989ee13ec257452f881e250c48889ab13ba14bc3e850e58af2137274dc52f16e9133e74d854d0032276c4f289e70cd21abc379894b0962133c871c8df03b641da86bc5c3094a27f418850a791f64c5283bd20d0f6540964f386f324213a6e00c854d1d36400663589d69abb019c68d88731ab93a6e00c854d0d5e12c463589431222278c88a86692036311455c83a31c1e4b72708c7a31a170bc43444b0d9f2627f253dc6110f6123664f1873714f5164e4f189ad1d3626721d8c95312aa3a6c4af41d792a6255453e896080bf0ebc1f6921d070100661d887a70032075c35689bd223a017a0ebc3b10f5a153400c89db0cd224644a5876912f2075c3d387f311b227220ebc3b10f4e00648c78019135e153402f83b10d6625e41a4862d13923c944ed866917561eb448c894b0ed2446c0ec8db10a3a11a40eb86b91a162c341e1917483af276c4bc86691b62446c28e8349129627840eb87610b26207a685d2d121d90ec602f862d0a9a00644ed86691232252c2e989e707621ab44de8d0b1c22267c62282d91daa1e8c7378843228a312472b858b013228740df91e69d0f0b641ca8a6305f6074c7558097047e499495f4e1193b619a44f389bd0c5a24644a591451616312472b858b03ce033c76a8e6f143a07cc4c6834f07d60c8a6abc2fb012e0302685c0190a9a276c02f862d07621ab44de89e70cd226bc48c894b24ea0e7c76a91451616395c7d0858b236533ce3cb8d0f0db133963a18a44876300648c7854d0d6612c400c897913ce017c31689db0cd2252c1d8859103b20d0c6d886fd0dfe1a2470e83b3959a31b21d8c35f0a9a00644e4860d06860ec20f4cb9b034e18443098665144a227c2b7853d2611017e2a6801913b60ecc3d389c903d2017a64ec7f30f9611140d68a9680bf00641d9805f0f4e27243f987ad0a9a276c334891912961da44bc88d983b20d0c5d886890dbe11c423488d9193a267c6ab8e87161a08ec69f4c9d875e0fac3e5837f145e09a486b48d993b625e40ec8669131a0b5c45443b38a9a00644ed89e70766267c46c8c9d0d5a335458d86df19fa17dc91992ed0bda17bc282813b213e41dc9134c9d80320ecc8c74b7b85be332a46cc0190766267c4f38deb13910ece00c854d13b619a41d990e522321ab42f684e7137a276c4f389e10ec233f41af8669129633cc236868703a62b5465886cb0e8a396a1d9c01913ce017c2a685f70766272482d90a707561c3480043b38bee00644f38b1f0bee00641af89e700be15344ed866917562c244f083b123120fac8548161027e2e1496a43b193b62c2433490331232))) (q (q (ReplayFast.packedGroup 6 0x1e5c13687ab97e6193c2bb426d80b2016c9524017802e286c356800b0ea21eac5aa8f390fc630543e586d704da3f6260aca2f0c420b2c2bb879696ab002c3a887ab002e286c356882d17e618b43278651178e4a642fb8a0501fe003c162879719e615dc1228b5497e71d443f047ab802e286c356800b0fda20b43d58fa70c5a34d472b8c4900462fcc50280ff011e2f1c94c928122660e543d986ff0c1a268c19f8a63216a39ba5e3cb93138d28162838c148f57002c3ee80170fda1eac8a88a048f571d443af8bc6802f286c356800b0f56005c3f687510806171a63cc00f23b2238250dc00b0d66286c51587510fe20ec463c909b1f4a3ce43f183c307f2218263cc7510fe20ec475a85731f4a1f8c1e18c4b87f23036008886094572d3c0054a1b80161d4450d8a2b0f562f1c00b4bf38bca338a5e3cfd90dad2aae94c8bae9457286c35980cd001628ac3f692d1145e35fa515ca1b00161d4455592a5026e28ac3278bc7001628ac91686510c9e34943a88bf307121b5c1248011202e22dc5d1c0d117452fce0058a2b0c9e194491687dd06fe09240088a9d011a4c6c57b4aab80161d446638aab1e722f1e87c87e29557002c5558b5580b24a92555c00b00ba04dc51587dd20c928ae0058fa721f214142fa4a1b80161d4402b88bd14361fb479c87e10fc6194455585e50f9609b45154aab9fea0044046800f1ff643047f74a1b801622f43a881e30776286c79c87e10fc619441bc8011145b003c07f4a1b80161d7c45e83bb03c63e0c1228a050c9e194454e8011240528168178fa701fe3d2465f48bda3ae002a430c00f08b1087610e88e0905b26ec88f93208b8f10143f08f390c5a3e7c2a6c00f234d133e3d88bae87630fec32887e6843b229c53e88e881ff238445388e9263629f2034c4050073004400788ea80334c844dd400b8032002c2a684cf0d6208041d88413007236744f289e10e5e276c370891912962e0402191550eea2884234825b056e06dc4378871143a363c5184039801615344ed89191296133c01c86df141605146ce86690439010e39d8fcb05021dd201cc4cf0f4e033400583b1003227942a689db1232252c26786af09621ac410089c90b8e258c05e834500aa01a4021899f17e60b6453f83911bce204c01c80ff0f8e034c02547c78dea2184592406992c60d144e480bd00aa24644a585f70c4228bc58085a114ea094c0348d8108e2267c53f8b248b8f03341d8854d0016133c00c86b1105a010c41685c723123edc61b909f22a23a122e3c99f05b227244ed86691232252c6d390610b8e1a1c5ac81d308e211a48ab45c79392267c16c89db20c2369c4f2891912961bd459288611cc227944e480b705b2276c830894b1b4e2c9457686b90cd224642e987c70b8e16640e983b890c3015417e8d810d06167a416c9e5145e094c4e485f7146203cc20989db0cd224644a58e610b36167423480bf14d6209c69d804b144a2c9431d8819143a27dc0f88fca904f24945ca48198e761dac73189f68f8f272451889db1232252c6d3804b0dea171c0e986831695171e16c89c91d72276a1d8c00b0a9a276c334801913ca24644a584cf0d5e12c43588201135e1fe41d889e10dc21cbc93a8b450d0e3f2c3b981c903a6076c0f3856b0ace1dd45dd82ab055e11242e3847304eb09d444345c79232252c25882011b523c644b1803b044a0d4c7c0898c876326bc4ed86691232252c93a83b10dbe282c022868716b205144cf838b17e63674297c0b711990ec66ce89e50d72276c33489191296174c1d887cb071249bc27f907d133e2fcc16c8da7165e02dc83088cd0096074c37a8b4b164a165457683b9918e28721d8c9e51232252c2fb8a2f0b8e28c4129899f1b4e2cbc466804b03a60a1e37a8b4a84eb20b460e8f8103ed0876025821185ba3dea0d1d1410f45010e78a804324dd002e2a680190016400208ecf770207224c43940b18f42366a025c669204101165058623050d010e27f804a8017153400c86b10d5e12c4267800b0162087436f82010762103c08e80430b220ee413a804512ba2d645558345034602e4224810308e600e440c888e8087103c33482010772010c3b982110c1e195c269cb7513850ec62a680190d621abc25884cf01621b7c1008a0b028a0ec41dcc7370cd229745ac8e990eea39749778aab189a074c0ed82810092208c224888f10c211cc1dc81f6876300642a686b1099e002c0588669043a1e9c5058a05050f28b4413421d8dbe17dc30e8a2f04a61c5c8878211881e0804269821d050e255c4808933138603ec1a28993168a2f1c5398e391cba29fc51240b18016133c2a680190422443c1d8811d0f4e103c13a8c4d25de103c4ae89c3068a0a1c05e8055081e3a645d49245150a195c31f828d24be02c2269c40f0a5e271420984d287630064108854d221e002c26786af09621ac42fb861d081e0ec45028287120224cc4e189930dc20b645a28a6914e61dcc5e3844d1c72145469843b1881e080410e841301f6134c143ce9925de2aac62683b112ba1b845a28a5516ea299c5188bad08d20a1c66944d3928624444af89dd068a42ba10ec40f0a5e3a649778aab043a0ec44d18e9b13850ec658085b7175108764aa8e9b12b90846066854d00321abc26982110a9a006435786b1099e002c06684d3043a) (ReplayFast.packedGroup 6 0x443c4cb88f51332263c4c99137117a259c8c38f25168e29ac37690dd034216647a6472185b21c823c0c90712d91c8658b89c112da241c4d1455f8016157c10e8a4b040a005c6718a2f04a61ab43d3910f0fc23e9c39687590f020f0c6be8d2511ea249c4cc898f1ff6264c89b89671eba05bc53590dd1cce36f2102c00b0abe08743d38017221e174c3598d310c5a193c328917d1b121c84667861923ba1f8c6678619040a23f230ccb211361081669a87ad1cae312410286df152e1a1457781450a3618643b088a2840b008c1e187cb07120b641b783710f4608ec050814d040923f66678d35182a23f44d889a1170e30e677f8b2e982b333c69a8e571892008c60a86df152e1a1c3428aef028a11b491d876103a6162c50b4c1587861f2c61c876121b215dc4d1879705563d0a390ca2f0e4230526c4c72d0eb2003c00888bf1ca622da698c00b0abe1acc10e87a7002e443c67185f7145e094c1658d7d1a61361650789b49aff394c4d84d7d99c628bc39087a71e721f847d387590c4618845178b6f081227ac61287a304a21f2413d81c9165e0bf44d18d89134d2dbe8b5801116dd34c64cb88f5124e26644c890d91325338e79c87e11f4e1dec3ac87cb187217b47d689f10a15321679c8c8499a7047c79c87e11f4e1d641e1818f15823fea5aac4070fc5087610e89d9135a26745aa86ad22c932163f08fa70eb231462048a9c96ab005c887821d13be26744d68947122a26ec2508a0f0d461d0c3a28b2b85b20cfc1c58daf0f463e84967421d843a18b400b8b2a843b002c00b84110bee08722afc00b16aa18b400b87ed221e31444ef899d135a27644a3891505b20cfc1c58907165e1d843d182fb12ee074c2c4858b1caa1ab4402855f0dd6207a628c00b16aa18b400b87ed165710448878b2b09621ab46928c51127624244b889a7132e36341c58b2f1962184416c8c7985f6072c59287a31c2a2d5a628d12718a233541ca868318453146493925b13312cae20884cf0f5e147c69a908f165624244d3899713aa0cfc6d78cb11cf21bc451287430e8a27da595c6e90dfe24344d4899916162cbc7378e5716552e8e4d4895d020e261a5aac00b0fda1e1c3c78017221e2d5410e4b8588224a048998cd50dd237ac4e1421d8bde047c5c289ad133a08745ce4b858bde047c7d383c31582265c4cc8b39131d2d561dd85f7082224544a389d9135a26744ef838b120e2cbc16c876112ee0724356801921b2271c82d827b04620dbc10ec3c31f4d005e0058751002e1e1c384821d169e002c1d886df0fc2193c7e988e895271f8c0054a2b86aa110a474cffb19aa2a7210ec00b002e1e1c10e8cb5026e3e143a887090dbe23a43f0864f0ca228ac9168011011a2a7498d88d09457194432785f7198e0e042018f9f18f123a600b8cb5043a04dc005870d0e121b7c30f9315141217cc328922d0a0e01c41bcca9d1402023210ec21d002e32d40a2800b0ea21e1c38486df14121f8431686510abe1ab445e8cd506f22eba45ec9970cd249b22afcd35099e24544ec89ad133a26ec8ff86690d0e2d6419f82d920c216242c581d308da285a267ccd5251108760058751002e1e1c65a87090dbe17dc30f8f390fc2194410e86ad2532133c1bccb331539087694c931e802f0874515800b0ea208743f883b1002e1e9c1368379140a28242af86ad23f621863f88fd28abf002c3f887510d661eac167879686f3002c3f8826d0ea20ec43d385f70c3e416c2af87ab0d5a15cc1bc85e5245e47321bcc3b115c21f9c1e183f92356218210ec01700161d4410e87a706f222f43568a93140a1f84316922d117e23a44428ba295271d4482d861b0f560b2c3cb43798016005c10e8a9316aa2814328864f0c5a09b43a880cd170a1ab48fd81e307762814038837919c64a921bcc3bb0ea20de43f14b858d6615dc3cb82c5153a34d45c24b558ea2242a549c00b17e6087600b80cd00161d443f6878d16aa0eec62886b3043a18b432786510fba34d45498a0525ce32145c28a9c990b01c4642805d026a031c2da816d0b9e04340554c858f1e334c12292c6970b003c7fd808d117e007c45b833f14c6395c5858ed51cde2cae0e9858b14392a4e328864f0bee416c2f2922f19e508765aa878d019a002c3a8821d205e28242f792e7190908765aa8c5100161acc10087ed0776005c06687690ba617dc30f905b04a62cac6988d7d13b226b44ce866907160cfc16c8b2f170a072410e8f83011e08c47d3816f0786102420c841b06da262c52881a502562a4c15c4d7d96aa17dc94c4d319d9233ce007801104392cae00b905b0bee2d5400587ed0776334c0e492e1080e27ac94c89ad16562672628c00b0fda2d541dd8017019a1d443568c510c9e19440f1890b140a47ec98b807119a60174671c135018e16d40b685c90365334e1228f8298a3005c98b8b5500161d44628902f141217bc642d209246d31460058fa7002e416c00587ed16aa0eec35681e31f0609142fb91ab043a3b24007840915552d5600587ed002e1d4445e86ad16aa18b469a8c51245a281445f88e91747007c45b88e109422c2c19f839f01a23b543348e570d46162c17c81b723652d563a88a1b9e964c5245ec0170016349445e905b1d7a48b450288e9116e22ac470839f1745005e005875114361ab400b87f1059e)) (q (ReplayFast.packedGroup 6 0x193c6248a9d019e29141ad898a8ddb2b843f3898b07863712365c00b022a1fc43d386ad00c61ba42e3864f0ca223a46c483f91525171e3658ad480c7005c00587a713be27542c8910f0ed21f3403186b3096225cc71a893f224e0d0c0ec8db1159a230c37e8a25009222d44478473089a1124535874f0d39018e00581150fe21e9c00b910f13aa277c3b486ad136e12847298fdb0d461cb455d89df121a24fc4cc8cb1051e1cb425087cd0ba60b6476a87a3144a20344118b250b12162c3f0883d116a21244368a1d0c5a1d3c74381f300c60d1470c407f80fe24ba1d9c6a3122e29a42e082e105c648f210ec401210e40f2102c5bd0d4504560058115040a005c8878769043a0ecc316864f0ca234d42e384b10d5a1bb439089711382269c86e857f172a29ac2df84a50f1a17dc61491a91007004445b478d93823c94484912f1462198432f81730a2a4922390c769221e18b43768d250ca2193c39085f7185246a4008901703b223ac0688f3123a51c8669a92ef0e422d1c2bf8b6d170e38542348ed10ec22862390c9a3241e198432f87611c4e069428a92848ddb349469a910f13aa24344d489c312e62a240ec8f250afe1eb49868e27118629ac69d82dd08d2068482685991005171e0058115043a0ecc328864f040a362461485c70fc511e62008fa68767081408a83b30d5a002c7d383c3080610042028f3918190ece0058115040a3e9c2028f391b121f82145c9d5138626dc8be84a108de303c32b91c6843b002c14586510c9e04543d38205043a0de66148a9c843b005c00581150f4e0874356859109620a2c31683b3040a3ac449d89a715ee18443098a010de2207c4458479185246ba145c21d0d5a002c3d38205002e2d043ab90f91f4d0876359800b022a1e9c1028017221e0874316864f0ca234d46c4828b06f23afc2008e9a86f318b469a92ef06f226d44d38e5709422c2c1cf833f14021a8c2c586f11f4246ca1bcc6510c9e1ba46148378851726dc62480cf1d72100481e421d801604543d3820506be005c887821d051624544a389d9135a26ec7298761067e1cb43a287430fce3eec1e18ebf1a6222f47ac863b0a22289a145c00b022a081400b910f051626d450786cb8e5a1f82145c00b161233c456a851b0e5a0a2c7dd89ea843b27544ef89a9136e394c19f872d1daa1f9c7dd83c31d7218dc10e45438dda23ba0f4cb0919e22d4c3748b7d0a360e240ac826106fe2c941188aed0d8a150c36541158016045431687ed002e443c3b481e91a6a1e3425886ad1a4a2a24390891513b226b44e390a112ee4b342bf81a10ec229ac2cc902c8e43396c89987209513277c4d4878f89d22bda3c6d17d182a447c8ee8e5b178d07a600581150fba1944327862d0fda1e1c066878f0efe1e341028017221e1da42c88df309621ab469283b303d22a241d98d251cc63ac68878b7d24b6076448f41e99a4a12c42c8862d1d6224ec484897113b2269c1cf8a0115ee311437886ef0bee207c0f4895b0b9216d405681051b8e0bec0f382dd0d4612944024eb19a4a18b47848947135a25dc96187611b623ac43758e1d08e6223c024839d1caa0c02784c6510c9e2d4c5be8b09071207242fb83811db617ac09b853300ba3c4c1218ec08767349488789d513be24fc4d48973224e38d450081d91c3a1bf41d94df3a21e002c3598d351d363ae46f989b5130a283c2508e5718921d0c52286a29be734d475f89eb019a0d7c45e8d310bee139c29985f31be64b6275fc9ad1376262c8ff8e7909423e0472b858b0e863af64fe86a29be71acc5a986e9071237cc1bc4eb99a6a443c4ea89df121a26dc4c384a11daa395c58586a30b1647f274dd21b203e3b9c1c083871942416c1e0829d0be6016483d80130a150a2e58485f716a62df4130815907121ba41af8ad50bda139c365823103720a2c11e837f10da0f0c411841f1255045608a86ad001608143bf87ed002e2d0272dc6e921e92d067dd8e5b1a4a0d7c8878b41151325c44c282d715112d0674d8d251cc617dc2f684e7221e2d0274dcd250e422c24731c98b12ee0b5c6654e5b93be379e4d4839f259535f635183090f4513a695989de822b002c3f682050efe3eec4f5811506be005c88785ed09ce13a4698893b121226d44ec89a7130a283c7c08af7140232c43a28743183a18443788b249a6322f45a08915128e26b44dd898b1ca6128416b8f8119561d0c35187a313ee07cc75f4b418ec233c45a986e914a62df428d83a7073e1b2c3a281d31256396a274c6b304021fb488787690f9a27544ef893f135226dc1cf833f1fb63b5427486131ca612845928a250d4622cc438828f18161d3c703849c822b002c3f68017221e17dc5a0811499c71d1460e4ca99612411260ad10f022b1c8408a8b09122a251c4e389bb263e1bb486c4b418bee002c102801720b6094c27448fd935a262c0838960917b2c244a389ad1376262c72988a389420b5c7c087430d461e8c2c4858b13f913a63bf87ed221e3eec7d389eb0786100c202811509d21c8665489d889d32c2448a8947135a26ec54e898b09423d6429a82d71f023cac0fa8bef183a118c2c4845509d22c922afcb091951087688789d513be24fc48689a9136e261c8568fdb1e5607d45a04205843a005c10284b10d5a157c31687a7221e1da43908d251a6a) (ReplayFast.packedGroup 6 0x125c55489968a9b0d3c21d8187830e0c7a298c011001e22dc00a86f311d110b6817925688531fec1fc83fb085a10a4008800f127a22dc01480150cd245bc86d442790c6226a133c03b1731087e10f801704ce456c88786b1001614c421387eb0aae17d4503816122f114c6887915b0fb644e4213d329084726744e38b771315087e00b82670e4603348ad910f0a6a01e403b86af0d62002c3fd84230fd61cb42a8855b0aae17b42fa85f70c3e416c08f8d0902822a44164901f011e16941288c2509ba087c13d83890f461ec42268947133a277c4c58a8106e20f644fe442380ee1fec88785350fb610b42139139085210bc1e1915b09624bbc21185ef02ba4384612890f167e1e8c523844d08f2251c5f7898a88f31ecc66a83a5124e39c2211d15b0e4617dc82d87b113c627644ef8b810e5e072478d86c484cf005c005875b0a0a099c298891284cf1414005875b0da903fe58289c6802f005c35486a7001603fc3d282670c5a193c32887a908f2108c8be8bcb0e4a04dc10e854d08060e041c491a28a9b0044007882d117d11e635386cb00221532211c7a50f55099e00b80ff04ce002c23c86a70d521c7445a87ab17961c6c3bd8bd908461f9a45ac00b002e1aa435380ff08f2099c38e8f390f571e1c5e5471d8e0e3fa49858ec90d76003c7e38885003e22fc45588eb094207bc19b857f1ace2c2c0c08b510d4a1e7c33a8ef51956152441546bb880a09b6315806e84cf1e94005826d04ce2f2a136c71d0e4a04dc92142678ea21c1c50d40ff802e1e940058267002e1a9c328864f0c5a1aa407f87a923be09b435d917d116a230c7d2882d223d09b63a8870704da1eac36b927b15133ad45f4824a91871ed43d8865f0e421b7c2b08be8916b1cb43ac800f0022492a3bfc3c307ee312a07fc00b04ce005c35386510c9e18b435487870fe21dfc3ee80ff151222d435d482d8ce2453a35dc82d1892008c667807f22fa133c1ca88c30d7645845c987450e862cac4d14a89922a251c4ce89df13762a744d6867104fa128473b86a30e862caa07fc6510c9e18b436b86d50462082428387a901fe023c0078245105a01fc66792a5178e051494c90c5184a491c5534267802e1e9400582671f4d230e5648a8884cf005c354800b04ce2fcc461899d13be25dc6428671117a262a549c6711179246e48d8d651431230e0058267118528ce29285f49433264c8f08a951301246e1bc8973130e1e7c51b48c39e721f843ac875119a617bc2fa85f70a4a142c94c83fb13e11c861ca8ffa84cf0f0c00b86a70d52002c3c387f10efe22d441688c30e4224544a389ad133a277c4e38977175e19c41a490dd0812101c54e8535178e12847ae863b1d2627dc51282b1046e408c7cb838d04cd23be1a48b2f1b1a36bc6d381cb1b791c8645a83c30e4217dc6ed928091870f0c76491510dae08c44618c51175d230e94c92bf250122d63d480168e43002c3f892988d973d0465a81371f0904562828115233e2822359c505214d150e384915087671fb45f9428b8b1618ec4fe4115996a3b22031c38f20620dbc36f8e42802f002c00b910f022a018c14589c113aa15fc1d987f11a92265c1f8854286f3270c4cc8b77130d0a2e00581150fe20de41f8828b0a870ebc63e8b290fc50a2e08a800b06f20fc40318017221e174c14586b31f4e18b432786511a6a07a448a89c712ee2a742bf8b950a8643743ac8a6b1f4a262c19b80e119960b846d446b387e21fc435680fb1952447c5c98a3315910a2e3f8910f0ed224fc4e189df09d24a3414590330afe167423786ad14d625cc71a86b30c5a1984809865e8d672b843f3878d130d0de6031800b022a1fc400b910f06f23ce435986ad0d9619443908ffb001e004416c8b1711d51c861fc90ba8d972f7c3f48fa71a460fec7fd8fc7001e2dec80b46b38fe23ce435986511b123e943f18c2507f21e8c00780110afe23aa359c7f11f4e1f841fd8d8886f3018c00b910f06f21acc4ce8b21138d1ace5848b53072a4a021bcc93f121a270c4ef84e9251a2664819857f0f6211a47398f3b0dfe0b948ab40638016045400b910f0f4e018c1bc83b393b224ec3f886b3132e0fc436589b50d5a25c4390862d0c9e19441d9821d13090ece86e833703de0eca390cae10fce1cb45fa46cb92761fc456484a10e5a1d0c35187e71f4a18b439089848d67242449d87f11ce61acc4da86ad12e21b2c31688b4917b0cdc0f782df123522d61a18cd5072a0b646c68a630dde31e2365c97115c226145fa833703de1cb454a83c30fcd1ace49d8ac909421cb43a186a30b8e3e944c245c785be1e8c2c4858b148a27f431d8c4886f3045400585c707e21b2c03187f10f4e005c88786b312ee22d4327865106f122d657087e713161e363968ba48d67002c1f887f116fa2c242fb86b30c9e19443c691a903b2405a359cad50e5a1f9a2e3c0170f4e1b2c35984b100c6164488785c7133a25dc2a18977128e4b3496183431b620b6483186eb0f46222c2c484728b8f002c08a87f10f4e018c37485c70c9e1944474878d80161fc43ac8fd28d97018c00581150fe21e9c00b910f0ba61ab403f86cb07e207a44dd8bb515911c866248e5714891b2e00b800b022a1fc43d386ad00fe018c88786cb133a26ec56484a105b21cb43a186a30f460ec42c486ed0c5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30943469209011a1ad45ce457d8afa25140078ca1142a0c943ed87ca8afb3eb40c6901e8a9b02cc3d3800b0eba1d6c00b85f7145e1ef43e287c904a61f941e191ab0a9a15f448d49518e3a0dc248dc72d132e23d44cd8927132619a47fd897b02de3f2c0f981f50d3a36a42b385450cbd21ae20c841b04fe05c4435454d8fca1024007808d0a9a3fea478c98116022542461c7ef0fc11dfe059800b0fc21fac3de87bb1bea17bc8178a091f5a1b5c27f92348ebf146c979471d8d1a400c38e8d2f22451c7669789848d6b02341e28fc68d1b265c69789928afb15f44d38d4b134515f616c8b2f07163d0c0e4836f05563c6a2a6cb2f239622dc442801f1dfe23aa206c38b13550dd62ad855708ba01ca125c07700ea1d8a07ec75b197902ce059801701fa1ea4125919b0bee4b0427485ed0dc60dd21b0c0a9182217d429285ee849726744e3919313bd085e2fb91c481fb092c39680b30d1e005c005875b0eba085c35588c3192215f4257868d01fa24544a3899d153a271c4bb816f0d6a15fc1a18c25131639140f78ba507ae0c4406f840c81fb1d743ad872d06c21ad42a68d23184a48ac3da87b11d32099437c8b1b11ea259c4c9897b1cce2c5c7ad80fc8d6b102461b90948d1b1734842457da05e1d7c3464361802215f210bc24b00161d743ad872d0166005c35a82010f52085c1b08a9d1376262c63784090efd085e059868f0496002c3ad875d002e1ad43d484ad11fe1cb42be871d042e15362fb9256842f01fc3da922b0712351c10b9263163630944c88993199e25ec2308637065e2fc45f7421787f612dc10b854c8eff033c80f471d8ff64a643f285f71e911a36283902f227a426a1bac4e71059092e05987a90496002c00b842713160dd44bb833703de267416f8947122a271c51b83d907ae15fc18880df0f46103633986751002232471485be86eb092c0058017084e262c05982010d561ea41b0c9bb0942278c2b68947122a271c6b380e101b2037c92e84bf178e118401a863713fa20446a186a28497002c00b84270166230c12586ab06ea1a342068a5b1ce635ec3d8877f072e14746c991cf06c21c74578893f121a25cc1bc9293103d103696084e90c1a10323bfc68d0f62364c8e782df12351a36478899b0e5e26621bac0b304961aac461800b002e109c1ba87e10fd61fec1fd877e86eb141436e86d504621b7c61587b10bee4a0455385f105be047c1ba424b9186005c125919b2582447c66684e88497230c059868f002e002c12584ad11fe1a343f087eb22a21fec1fd857c91d34954038457d801e48c2125c0790a0a14c412586dc895715f42558bcc91871ea4059482d8ce233da38ec9dd13122a4c4ba45318a0a23ea213d1390fd5040e1fd80cd9ff600440078fc711d622dc16f8d2e8167033400b86b10402002c08189e3122a251c4ec899d0cd202cc4e385310e5a36947e5869d084e22d44c582df191e07d42bf84a7094a29145ca863b0e3a27da213c9d90cd21cb47e589e30ba614d43ad915b13be43cc2118043175a1b0c18181f7084e3dda298c6690fce44e421140b382062764334899d002e278c06686b104021abc00585310e5a20b445a898b0b2227643348947122a12c46d28fcb0d3a129c252877b148a07d405983d9182502ce4ec8947122a02cc60e86f7110e11cc5ac48b58fca0a9c628482d8e5a26744ec891513c6174c03b85350eb6155c8ad89df0bea17b40b081410bee023c54886c30d8a36947bb844b1a6d14c606687e10015040e0058017019a1f943f082a7105a14c41fd818f020617ba431c4a5148920b63ad855722b62f542f647ab9a9226723bdc2df1fd90e6649d89d7132e269c6fb8984843f06240c9811a82433fec04684792061040e2fb91b90f621ed469986f3071e26aa066c0cd002e1ac410085d30ff6104c090910f22b60e644f189d9133a277c4e3872f008643cc5a386c30d8a1dcc3ba85371eee08dc08182b68243005c3fd80cd043e1ac400581210e5a1d743ed839913c624544a389d9133a271c54e86691f9636940b7869d03ce2bac4c582df191e07d42bf84a7094a27dc522871d9f7a1c6e37b868704b61dd2369c66908450e6600b86af019a002c09087db0e5a1fec35886d307324b047b89132873312c41cc87b48da74a048e0439987320e5c3d886d31276275c8f186f9103e222c23a844f08921a72369c6690de63f2c21481e715d511e60078f0b116d048600b87fb043e002c09086d2885345044f98988819b005c066910f0d5e10a44f189d913be1cbc88589df13b2278c8ad85910962174c2fb8a910d861dcc6d285370672295c7bb4429802e1fec066915b221e087c35784b10d62048457c8763054a2bac6128479121d048600b821f0d62002c21487ea819b087c00b86b10402002c3fd8413019a278c4ec899d0d9604842f785ed09fe1fac396875d1f962a740f3816f02622bac02e898b04a602ca090c6cb13b226744f184130402416c12986d30e5a1d747e58a9d03ce05bc0598aeb131502ce4ec86690d3a12942538fcb128e245416f81f5148a27f46ae858b024202cc05146d38fd61b2e1fc83fb1539033600580170d62087c3fd84290fd61d74298842d0fd61d7429885f715f617dc3da838920b60b2406686cb0da609ec0e4922b11be4892365c72d0bea04ec037845d1636) (q (ReplayFast.packedGroup 6 0x101404643198a0e0c625e0c75d049201c428386dc86fb0df436c42758cd21a7434f88d5094e09d2034c40300d123563348a0f0d3a36945e048d38afe16fc25388d3181e235460e8e6916493c2e1bc82f89e1306c40b28fb49deb038489d4c97992e2722777c0df143a39d214bc22f04560a5c0ff4ebf948a288275cc6a1168e13ba75acf811e5616fc0f988c89d630d4c85845438a8642ea754c03d1dd93a0674089e698671e646198792962b0fe458a4ba58e5e2e9274dc00f002222fa749c70722a13a1e518804a9ce314b42bc4e6390be1a642e14e5b8592077c4a64e59908e21a404c823e9c8b0f245ce4aad8aea2ab2026c0bf009938f669d8e351ea6289271ac6f703b62972703ce6d1fcd371601d8dc49c071f348a94df58102381a6c9c1971b25161616e858492a31da44a84b2b861e038406f90e6804b009459547c78dee1f1a19ec33d1e310d1e69a83469be70cf485c4df19bc23ef2156ce990559376e00892229b8f04fc7774dc58b924792041c0831f0d12ce01384b280bf0b0c02f49f3805227ca6d6c67b22590aee04182ba91e70fb44794da980ea45da6c9c075218530e633a8c3888f3004423c41158c9e04526c5c3f515d535ee2d792a09aeb19c486e4d5da156045a6acc5f91ea9205e19f8f588b0b161440b4b4d80ae2d326a5c7f31b1534fe33a8d3e9a8f100c85d4d43a35640ba69bc1971f3d34c61a18dc699ff0d7c67f4ad78a1e2b5a697c0791f9d33de2878f7699a706147f04ccf84f23f8a665ca25164a27dc61c8a1c929b0d544a64cbd8afe2c0472c865e99532c946de8a1d0c7647e2648ce5d08e9321612d82631676196c3bc4c7d879236b263cc0bf0c1e2db2637c08101061082549c33f0716240449989c318c62eec51084a71525314631d8c4b833e198261cc73b03e21a7a60ac73b1f3a1a7a608c73913ed14be22a85bf0c6e13ca1dcc0b70afe34ec83081d30a5e0124592889b0771303e1e9874d0fad30363388d3b20c229ac5928c1d17eb1d140fa8a8097e7162c597838b05b20cfc6cb906103a62d5c419886f25ae03025f7d0611af2012a5e6c093047d2f2e24b8d74978f45044af91151ab12ed64d18957066626025d2c6e116d12e663cd8c9f0aed2d5e2c58b5696932e8446e86da8a4b04d4055433385be0ccc5a44251801e00446b9825100b214947014b7b802609442fa4b519b82270a5a1c3c3125922d63f0875b11690a8e15181fe9683278c39b89e69653275c39b89da81ff03fc4b04a5193922c144b14a1580de01cc0388b6e93e700bc03990e492a3103c39789e0923711bc4de4803937611bc92e47c9801e200a3bfd12113b51c764e1874113911b1e16f8d2c8c531024046459784960ec22a6c5ed202a17d21dac7ef0fc90de605f852e854f45041bb89dc84f72cbc4d442518aae142a08eca3912b902ce05987a5002e1ac42a680b300161b1c2cb87ef023a17b42ab8af90fc904763f787a717be104c10085f7145e428c1da82c904a61cb488785d3142a047436f87e5054e094413d81c906f235244a88b810afe270208ed10f0c52254436186c50eea1dcc28785370472047415b462993aa24fc48686291385165e00b854d0166165c38e85ed09ce1e9c3e4471d8b2e005c2a680b30bee1874851871d1429165e00b854d0d8e092c35885970bde17b42ab8af922ee1d8a2cbc3030d8e1cb400b86b10402153405985f70c3a428c887877f1236254474c910f05b235244f9833f07160bec2cb89c1120229447e58bbb0a7e2a4e7ce8b2a92a345046a4491b93aa24fc48689c3187226a23edc9c513563aa44af46c7802e1534059800b0f4e1f843f587ef0f7a0f0c2f785ed023e139c54989510d8e10341c5891b0fb52a4e00580b30fc21ef42f684e70fd60f0c3f787a7002e1ac4100854d221e0c0c59487db1a922a4c8a047db85b2443c4ea89dd127e24344e189a90fb615fc19f8b2f1f3229ac1578daf26252ca64cb899b124e264c4cc877f0dc21d845c08a211b1e010c0e98fa2959b26ac5c089a69577265c5c0899a943726a419a89868f931b1c88783790852294458b82df0f922612363d10f132e266c4cc86e1168a2e043978a1b04ae1b1a083c98f12f6041c4a94a938afe29463e489c0946f264c89b859c9437443c4cb88f51336249c4c9899912f644dc37084690e5e323c0218a2114d636a4522863b0b8125464f58c2512a2264c71e8a370b320bea4a8cc2512a11c76612871d214627ac4f98f4314360abc528898894370e2c50d442580ee109250dc41b083e443c59782fb029e286c6a4842906de0dc404b823b02e223245dd4a91880e1faa1bcd10f06f128de4cb88f51336249c4c98999131e1b845188d9b009527ce4d589a711f224ac4d189f31351286e4ea890d0a5e270a50ac99711ea266c4938993133227ce77f8b808a0301dc0098501028217d248dc7c9134d1f6e7a189a88f931cbc350477f932e23d44cd899313321cbc3708b8100862ef40e98fcb146211a45a1454d8166005c2a687a50d611b3e0468b2f1ff5153605987a50166002c3bf872d0eb61d742a687ef0f4e2f7c61287e507860fec4a2800f002232847fd8fc721d6221445b88eb003e3f2c2bf8c8f03ea304c33490611b4e03845358dbc8afb37c404c454d80161dfc3ae875b01661e9c2a685ef205e17b408f86cf0afa) (ReplayFast.packedGroup 6 0x128446088850ce239dc351872d0e86171c7d28fc68b9f1ea42e74825826a01c23ecc9471376277c4ce89ad094219c435ece77091e1a8a2e7c21d086a1e9c3b486510c9e18b42e7827d20c6003c7fd8a9d011a1f2486688c08b9f173c22f90d5023e443c3ec86bd127e26dc4cc89d5135212845528e77004a14f425d46bd985226d44cb84a119aa39dc35e91e88b9f443c2c887d916720c0c67180ad0b6a173c0798825121a26644ea89a917e63522412cc29127626d44d3899722be312419f809119aa31f407186f1104a39ba671cd371852266467189a89a6f269c4cb8ce385b20cfc7244c298dd2133a59cd10f0b22309426787a3253234d428f87af164e02b40ab80970b6a173c07980c11072203437f86f113a92c9e4f582fa8fb3443c4a389bb13be27644ce89ad09422a9473b848f8e860092242c7590fe20b1c619421d886a1944327862d043a1fc41f88c290fc6120674d872d1cf108763d386510c9e18b45938d9121aa402409b821d090a1234442805d00e2230445f801f11c2094c60f84a11892038473b8e6f0e86338a10ec137086a005c3d386510c9e123c1818401043a486c60f87d9090215dc69b805c8903117c24091d2891f117c21a80170f4e1944327862d1b1234d459c8fe70aee0174247906305821e5436f8b591402269a7f3c45f090245b2593c7a9086a005c3d3864f095a19445938303043a307c3ec8d170aee3e0c02b8d37858234da68bc05b17b23392593c435002e1e9c32784ad0ca218b469a8b391b122c9c2da85cf1a2e15dc7c180571a6e3bec16082cb194248527c1c64f00ba1ca409b87950f2217cc3ee850b070e0a548314d178ca2193c02d8bd919ca418c0078d17011933962018f7d027e3f9a593c64f0ca210d46c480170f4e174c67285771f0601745938d3705960d5a7c1c64f026e059c2f98f7d20c6142a593c5770c5a34d459c805d164e01041658d370eb2411269bcc330f2a1f747c1925899cb18b421a87a71a6a2ce400b864f095a19442e9805900b62f646728b2706b203147f38d371a2e39a27f3c38106fe17ac91f824c99cb00fc82280c524823df259cd10f1376277c4ec898b094231245078e5719ca2a92593cb2712fa261c59c8984964f3f9c02e8fe70aee34d48878d89164e439e165822f04ee1e527f3cd35221e016c7d18b27a1f23f9c0f489b7164e25ca21ac7a9086a1e9c6ecd15b24d6335487e44359bb210d4327876305421e9c8ad90fd0f660e241bf4dd98ca2193c69b8403001e376474d4435a21e1f8c21a845f0f4e456c34289d7136a33344ea44358ca2193c316843520c6003c74d84a1118200543978e76886b1e9c3fd915b0d5e443c32784ad21ce43ac7be8387071210d4218829d03ca089c885c7b321b143ae09f8070a1cf11742f584fb21cb41fc1c050dd933a378c4d650d993b236c44bb50c582762e92861c9e312ee2e344d650c1935a0ccc4c550b98f5e2b044cb8b53133142be3f083f90ff5357e4f189df0d422762340d15b0d021b0c33589d716d226d22b4c019082234d448a89ad0cc2197c62881a50ad2357a855c41122ce276255dccd51332372c55d50a793c62ee44dd50a3899e42864ce8b9d13592f4e2018bd2a1372d5c737504d988a4132121d05b0c3618742f3824322021fea6f3cb091bcd294e3e48a531539423e4ec915f231933e682d861b0bce090c160857719f20e0a842ca9d1a2f0e7c68b4cd799ae25ea684c54d0a162e9402c8d08a0f7069c4ad46bb8a2a12e423945a7802604fc35d80ef1476169c05540ed880a04f407650638c9e1944008504d96ae2c92359c64f0eb61aca822c00f002200a281dcb25205b074c5ab50218d6a3fea4fdcc25227e25ea15fc425081602244fd4245848a0afc1544a179c3a285a280c5f50bda05842804cf9999e1e52663cbd9198e33e280bc269049940568a085bea02717ac22e4f539ea60e1a496c985125a256a800c2470e1a1b5a6dbcdb713b528ce09f8a331475331666385ee97b301646624a3394662f62709c97d13162a9c7094dc79efa371a0dac7310d4103b607681b503313ff603c807713e217b27fcc2d713093dde310907d145e188c50582471eed3fce4e089db0c7237e21bac5570bea04fc1ba4fef8aa6136a7f6cf8306fd3fa635b847f00e53f9e4da8985164e25c27f1c27718e53bc6778805c84df09bc7c1838484db09b418cc07500ee0c627f0c90d127e289a7e9c9091276289a7e7c98b05ae262c4b08fbd865a2e9a7d6c2c503f208b27d3c9a91612269a7becf7d07093e8e63982969f3f22842b745838b0616847c3c049111e11d2709caf7131514a627184e10a5215e25d2c5f51c2617ba4b5c6e1174a2e344b54c0987fa3022403c329100d3e164c289870dc226227c1c27907811f0e3e1907d09fe40227bbcf7708ad2ca64ed8b2916453dee28285f299d333a436a4bc397860c327bcc2e310093dde2f48382983f24f46508c1f1f8d3d5669a865f0a7a22ee45d874e98df0e7c39d8c6f11a21db43b586fb0df2106432f8a251d1e38a27a9cee704993d26582889101a63d227a5c811164a00dc0ea820c9e93182c6a24f418ca210143f24da38df2368a79cc19f0cc92fee2508bfa8203069c01881009e630abc3ba4f1b9e2a1f245e0cbc1027e3e1278cc403080a1f2278ac0750ca20c6435d4e698806))) (q (q (ReplayFast.packedGroup 6 0x20bc2f791b1023e08fa242c0f71146085c4818485253224be2fb842c890b03dc45187a70ff6085c45f872d135a267445a898b05b239e41e28484920715dc45187a7042e22fc3ad8011166922fe45187a70ff615dc07b84270fce30941e1840b031e17bc2fb80192532121485348a381ee085c98a805b11460fc41d590649147085c3d3857711461cb43ad8f150022307c007808d01a2007c74d807f1cf220c45f886371fb9228e07b87a7165915de07b82170eba15dc3a2c3f90fd515de07b82170eba11da242c07f135a245492e898b0c6e1ea47ee846313b111de3d3908c824339b466a881f0de6222c23b40f7842e03dc328864f02421d4400b87f11f4a12146198fc71d360b3c250931103de2a942b2c7a90f91048607b86510c9e18b410b81210f4e15dc8318ffb001e3a6c54e8d6b1ce6221400f801518922c2c72b85651cf115de10b875d04fa03dc09087a7082618b42e9807f0abe15dc4dc89911cea39cc1ca82d91636335442185f70dbe281445f808f0dae08c4934465da4ca0dca2bbc62d01ee104c10b81210f4e09f42af807f07f215dc3a28ea50cb91d1622f807f0942312458588a3019e1e743a28fab0d45197610b864f095a23fc31680f7024201fc20987a704fa157c2bb875d1a06194462480cf19aa1b7c973807124521b5c47491bb015515de47a899b1ad612846248e771616395c65285658ada1ce43ce858b0cca38bc0b98cca8abf24544dd89e31cf212846248ca50ada1ce425f866502e603e444b412188261944327862d1782418c0078e9b183e007c00a84a1189203642b680e11cee1ce439d8ca51c2d03de57d845f042e193c0908751002e15dc3d38769095a1944316855f120603dc2b28ffb001e3a6c0468721110a007c2508c49067e0b643d982fb012231146798b2f0976395c6b582630cba37fc5b945658d72174c13e8565125e26844c8833f07160b642678c7d188a006459782fb0c22098c70a8823101a21b44248eab025647a22b2c75100fe15942508c491616228c067879d12fa1a8c2038faa8acb133c36f84a10976158494c879521161ebc32e82ab1a4a108207bc947122a26ec4d68a9d133a228c2508c4904fa0cfc1c582d905f631f404884bb097a159407b88409207281448186df099e2d644ec455f8ca2193c3168bc120c6157a57dc2170c9e04843a887a7095a194431688ff0abe2bea2bbc61f20b6186c2f28cb50aee2dee36c82690f292bee00b8afb13763a6c26786df16f52bee00b87a900fe12b447f86b90ba62bec26786df16f63fec00787c90d9e39cc6b5801f16163b5481d4b7b97421b5c68782950f292bee48a89ad23fe26747258c491cae1e842c58b2f067e0e2c0ed81d305f6201472a8e588abf2f040078e9b011a2a740688885003e128419f839f05f22c2c3ce87b30d46098c0db909a82432dec3d382170c9e19443fd855f171218b422f8afb24ba2ccc83187a902412dee3d382170c9e19443fd855f171212b431688ff166a1ea43f183c316f52e264dc89bb125e26844c88e9b1bee2ccc4bf4b7b96f6133c09086df22a12dee03f8915135a278c853899d24ba33e4652833f1e86146c6d787391e452cd63d4872d0eba048467c455f8ca2193c3168bc120c6003c74d808d153a221400f80150942312419f80d11c9215b45dc809102ae184473b85bf1cae1ce4332879d033e157a57dc07f0e8a228e2508c491cae2c2c25d8e77013a03843ce853d1d791d1673289888ddb09441fd8d368b9f0f3c4fe455fa072332a2a5c1f316ad10d62008c28843b15845c44217886a18742a5821d0166186c82d85f7042e123c3f882cd15c230942af8afb1731157e3f889471376277c250867115ea30cc3d185350b121bb4351448fa532251c4dd89df135a267433884a115921a8c3a2848e842f10d430e82170a97087421a855f19c618742fb87a90b9d09ce09f8a3316f617d42a5879504d209cc80e455f886a18742fb8b3508021ea42af88a315ee3e9a59ac21d166930a61818fbb1dce1d643ab813d183d2cd63d487eb0e5a157a451d10f128e26ec4ef89ad1146262a2afd29b0abe26dc72989d48b9f456c3d890fc886b173c21a8c29166a1fc410e85ef1a6e063c3f0875704a134de3f887e4966b2cd410e85ed0f52389259cc9ad131626741e290a0966b1e9c614821d0bde047c3d48b350786428485190b908212cd62e78c290f52443c3d38435043a17bc3f5872d0eae09440c68b39166a0c9259cd10f184a1e8c67c8d55167133e64dd8e531c952c9e6128baf2156133c3d78b269853173c10e8c2919c71fc47b74c298f521e9c10e85ed086a17bc09e89f11476306c340d0850119173e10e85ed0bde10d43d385cf0f5237622e7ca3b027a27c495a4435843a10d43d383f90fd217b427387a90fd61cb43404435886a1d6400b87a7043a17b403c8d0f0bde047c24087eb07860a642b4c7950dbe428a240c75908061faa21ac7a721f61ea48ad8a0121f9087621a80170c9e087482d86510c5a15a43f882cd090a12046194569886a005c327821d0c3615dc82d82530c3e17dc3d3862d185209f43ac82c10b9e1e54392856898531944327862d20c6003c74d8a9d011a1284460801f110a39dc73787430e8a314460e45cf8c9e1d642018cf8843b10d400b821d0ca2193c31685cf090a418c0078e9b1ff6) (ReplayFast.packedGroup 6 0x3b3447e42438f4e194432780a71782418c00780cb802a22140538bc1153a006425887a91e3611e46ed866921c5029e13387a70032029c245915c814f1ea4121861d0bee099c0658019096216442e980b3014e31fc2f480af09b60ce452140af8aa6116c5d240a78486187430f85f704ce032c00c84b10b22174c2fa854d095604ec05380af0673109c396910f086e243c4818ad714ae0ce2057c4b10b2212146e280ae8957099c06585f5095635ca521c4b10b221724057d19b015d12168ad84848487006406585ef0f4e17b427382670962164488784ab02ba16d42e489030e5a443c8ad8427015e33548b489990486266a255c24b095527ce1aa8cc28b4f1adc2d3805d265604c400845a780b213ec037814084cf1ea41334577802227ca236c0190b92169a133c0cb0032290c30d861d0b5a2cb413384010c561f943fd907f01de1adc3b142678032290c30e915b0bee12c42c8846d0032032c52185a50b5a1874596857704ce1d8a236c7b1015f456c4ef89e3128e24544ec896113161cbc5238fcb0ee62d140fa85670ad645342248473110e11b460e858b015e21e22bbc55b0aa215da133c019148617dc30d861d0b9201e42bc915b0f62443c8ad90d904ce4532521c0cb0bda28ec3d38b2d0aae1d8c57c900f0fca1fec83f84fb00e124be46d898a86c73f74397883081971ea40654243984a1cbc41686cd0dc625844c5899d148e0d8c51c40cb8ca2193c00c84b10b22174c065872d0f4e090c831800f0f9200544608b6314a646bc2b387df8672295c67b424381960a8400c87a70fbe1cb431684b10b22174c1218ab5125d090e00c824313eb11f40384243819600643d3872d0c5a12c42c885d3048624be8878437121e146c34e844908e6221c57689030a7f14fc67b4903a2b61b0c90c8d5e8487032c15087df070e17ac887872d0d3a125c91f40cb8196187432785f70ca218b400c8243001e2f4c4814243819618742fb86510c9e090c83191be8487032c30e8019048617dc31689038962164421bd15b0f62267416c8436890b1ec46d942438806090c3f140cb8ca2193c316801909621644065848520c6003c7fd87c9002a230400f86e10cd62e043428e1d0e4611cc44388bf8cd640b46a4470d88b63402242c0cb0c5a006425885910f4e1c3404788bf08be43544818485080e36a2242cc25221e1212481d15b157643ca45fc70d011e004c3d3915b019618b400c84b10b22064c8878d01090a1e8461284070fc61fec3d588a303f22aea451c019064a12dc045845918fe17ca3a2c9df0cd62762242c90f090a1c8e28d85150cbd1c363d380cb22ba1e9c8ad80cb0e1a33843918407064a07e48878abb21b11c8e06587a70c5a00642588591184a443c3d18437233618442c58484886f443c3d189df13c610dc2c5856b09091c36065864f003217242da905918fe1724386850b08b615da386cc7f0b9213ec2e3cd010aef136c26e803b0d6114064c291231259121648787a3089a34d42398887111611b48cd91690c260e9440f446da20e245485a89d888b31ac401e84de8197194432780cb20c6003c3e4801511821b845c08ced0ca2193c0079063118219ac442801909621d8483b87a7153910de4f18a4313b1032e22c8403019641fc077cfb51de1032e20187e308b21e9c328801900b6121c06585f309f644246728387071210c414e807103260c7407789f5148e0bec16b91691315064e06285c90b69032e201845900b631cc00c84870fc61e9c0c986510c5a17ac09f923f090e14cc2b0850d00b2125c26484c5098e16d40658437160e422221bcd3501e6104c887915b086e0dfc14e82950452443486c86650cbe17140a981731c5e350221bc431086e301a22cc7a70806085e3fd87e283271e9c39140f78e8a11da020ca9d1ff611e466a403f899e436200cc21700321d4407b87eb042e00643a8801708da00fc03b80f707660f0c6a183fb0312063c20481930bde12142fb804108b20d5c7e480c5022500fe10b8019022a085c07b8019007e11b43a887eb0fc20f0c6a187f10a02003c7fd808d01a2018a280d1510dbe133a074c659215900fe10b80f700320ecc4dd84a1007e1ea410b80f700320ecc00b875113b22a9407484ab831e1faa074c1e700ee085c07b83b30ea217d4242850712ee01bc0f780e9131512162fa92431a1e1c341658794807f085c07b8019076611b44ce80171c960ecc4dd84a1154a079c01f8115153900fe4dd8915128e1fa44d68b2f03924b0c1628229044e00c401f835316b612743bd898a88db085c07b81218ea2400498a407f827617d200cc8a30f4e00643968cf900fe26e44c88cd50de61ea44da407f80fe1cb42c8846d0f52048472989d6824339cc2b687730df212844188121097511b63968e530f52265a00cc8a3090a00643d380f70aee085c21384ab0a0211b42e3899088db11b42e3c92f163511b603f84ad0826266c250856d0976117c47f92570bee416c3d482530f6a37446998997074e08045b3804308da288a280c4ab00fe12b44dd89e3133a49744c584a108be23fc92b85f70f522ee44ec86370cd2171c55244ab9ff62a7466a87a908f1121607b821714121414280861b0955006607b88a30f4e085c45f872d0d72174c03f8485137226ec4d08991003239d4825838b165e39cc16c85f71086)) (q (ReplayFast.packedGroup 6 0x1e9c85580c701ef075c20880f6818f172476140a5808200b4240403f805a01043f4875900ea01e400c80170f4e17b42f787a90fd60f0c14c8407080605742da85c920820d6401f81fd057e050426c8013196e1e5201fc9eb2156443c01f91db0f5e1ba40638996805b00b42d680a4832700ec114402d8082193c328802d001e1d6443080410c9e1944016800f0032029486a81350f4e11e4054811f1b224164245845f0eb23bec0c981e304cd064e243805d0582122c5638dc509aa13443ca910f0dbe00fa052c7a9008200b405280130bee18b400c85a5002e34046b184da817300ec85540a58082193c328802d001e1d64430864f005a194400784790032064c0208759002602e420381e3011617cc285805b0aea005c680824f09be029401e41e3880e078a05cc64f005a194400780b908f3004c02087a7003204fc80484030702142c2ba852717d22f62016c6510c9e1e9c00c802d08be122c8b9801913ea00b2133cc25167210442808b5919e234543d78d18814f045c563803b06ad00b6328864f0c5a01043d38019005a418c54e88c10aca4114017866b0dd236c445586ad09be15843d983890e420e7c332808d03361fc41678b18805b1ea4020875910c20064020802d002e416c30f87a70ca2029c16085f70eb21da48558479098e338413344798bee42ac13e862d09621644249835908f2079c14b84cb88220f0c82044c786a600ec7d644938b923bec66e85b1058b37141ab8116814f2f4c016c0410eb221840208017014e02e402087a707761d6400c84070fc600b467081e384ce40aa016c5c90b6a416406481050e1a00b40fc84db03c613ec3c48f1300b902e6020801704fa1e9c3168769003212c42c88c2513d602e41ac8501020e02b42da847903ce0b145d790ab1b5a133c34187af05f10b163ac82c5045a0a5c26c87dd184d11e68878c250f46041c04b8d350a0227ac22c841125de2a9434f875f0a8e418419cc157101a0d1c3ff4297844e079415441fd858a015c779879509b23e8a05cc5c90b6a02b482c870d09c200ec59340a78082006405385b5002e172467084030eb21e9c31680b91efa3b9c1c3838917b2079414e8f83064a158426c8359052e4b2c0fe895b1662269a0fecb53067102e600c80a70b6a172467084030ca2193c05c921b205502e605385b500e200642e483590bd6443c020801708061d643d384b10b22174c223845d098e133423c81fd092614cc05c86df1c96457c8854493826e03bc02e837b240d11e68738fa2814f029c6958dfb1ef9029e20187a70192029c7748f7c814f029c0384339a58624ba053c5eb088e117424b910f0806029c60c8104814f125c2f580c90b5602b43288f09080601043ac87a7003212c42c885d3014e07f41ab8c07099611dc05c80ef00ba0dec8ce40b993d60ce4887850d0a661b7c05c90d888ef3fe484740b9a21e449c3438de708e6184c44580b88673377448f40b983d2207c0ea8972814f443c0208017019216ac20187a70c9e0064162803b1dda15d40778493183208a2052c2c52575010605280a700820ce42d680b9141247b42f743398082023c00c80a5090e122c053864f0ca215e40078bc10eba1e9c2d485b3122617ac055833901ca086c3588ea88673122c3d385a9090e15e43168591184a341407983391c96275c49d899717b60e5466a8c4505f61bec37c83648673117c3348bab067210de01d8eec872730941888cd713150ce65ac868903b225dc379897480830064052847d0916117c053804106721e9c05c92aa86731acc21b40c7984614040ec8965129e0ccc4b440418032029423e848b08be029c3d385ad067201043ae80c6867319443278bc11e36488454e40f7a1822672065caa913b1029605380a50196187430d905b00320ce42d28393002612ac05984770eb615e407b4477814e11dc3f5853107f6003a1c9c0cb0b4a029c052861b0c3a0ce41c980b3003210dc2bc84db092e1ea482d85f7095e4c8c396847889571acc78a800e88f31a7433489971636276222cc96118b6262a21bc0770a0a35ca1c9c0a700321acc78a8576867302e40534245a15e1faa121c359044d032e05285ef014e02e4065813b197d032e00c80a5014e17b463f902f1412032c05984af0052137a065c0a50bde029c3d3902f141204f406540f7895e136a05cc75d01ed02963d487a7014a090c05380410eba242a020c6510c9e0102052c2430f4e194432787a90082006405382430f5211e43d3864f0eba029406380131a0202e42038b3304361fec22c88a31ce2082205ccd050a4a02e210dc1f9166612dc3fd40b99a1a023c053875d0ca218b400c84b11a0a02ac2f588fb1742244c36e83bf0dbe143414f829520f21fec21d8327184a34d419c821b0172091466a899b132e19a476a88df20ee2d62122c9e3122a276471a8b5914ba074c50b421b85f60ce421b82fd04c2086c66a83a711ea265c5928b9100aa2d5a10dc91513b226745ac80550726285a063c21b00b2031c489421b99ea17cc063c50700e10296053875d0032090c3d484790f4e16ac82c850709fe31fc38684dd09b6116410d80a500e2099c063805d2452091436f83c307f24104242c9eb19aa27ea23cc5c90b6a41642838c7f0b8d10de4c5842799aa25ea19cc96119aa254a133c407216d041e61289eb020e) (ReplayFast.packedGroup 6 0x1043f88b14807f00b4020803f00b2416c2f28b4c807f006401f847d0916117c3d386510c9e18b40078a9d0f92034400f88850cd22d6434486fd0dfe074c82687a280b301043d38063077600643168017005a4c5c3a88059014a022c06487e305320a7c3cc86dd0ac217ac05c408b808200b43a88019262e005c02c80a50f4e018c1dd803f08fa194404540a5996a0174160879280b301043d380630776006401f847d0ca200b498b80ed00b2022e0d9808a80b301040168019262e03b43a88059007e16cc3d38063077611f4328864f0c5a005c052879511d2158405ccc7102d90296020802d00324c5c07680570ea2016401f85b30fba1e9c03183bb0916005c05c8135014a02ac63985f3019e042408580e50da208bc4f582a903ce0e4a05cc9f50031022e052807080c7006401f847d0916117c328864f0c5a00b435c87a70ba62f042558f1b183e2a74046801f110a19a4068832f073e2d6417d88db0dfa1bfc72a8e1503a62c945768a1d16ae231a01fc6510c9e010400b802d0ea21e9c01f80630c3e416c3d485e5196a4c8c5a686d9127a2a7482288dd04d208a49014063807e01043d386510c9e00b43a880b90116418c0078a9d1ff6023406887e30786018a045c0b900821e9c01f8017005a1d440458b3301e20f0c14c90410f261b7c24240f18ea21f8a05cc03f00821e9c328864f005a1d443ee80b920c624f40078ca1153a3fec04680d100c60c9481040b9808200640169317017203b665a925281731944016808b036601043a880590fba1e9c01f83bb002e1ea405280eb03c60d641dd8107015a05b42f586dd17420a7436f8297099e2eba052c1351c61022e02080190b9216d40648cb524524a9202cc78b052a1b5a01fc6510c9e18b400c8041002e00b43d38bc10956418c0469045005e137c27085610b922cc4799402d805a006402080170f4e00fc245848700b21fa43f88ae1011602942f685f50bee187c82d82cd15c645ac0b788a507621cb409d40a58fe24564429857315c61e441668728811701043f887e90032122c22f87a707e21f9c90987570bea04f48b94059803200fc243847d005a010402c80a522b21d643ab85ed0c3e022c50a40af80762b1a052c059003200fc24587a7005a02942fb80af09961faa057c03f014a168c30f85f700b235ec00c847d091600b43d387eb114a06c405780b9232102be2128d0903f9029601f805900821e9c00c847d005a005c2f685ef10a6154c2b980a5242e02bc09a8072815f0f0c08f848700ba16a407b84e2814b0064016803f0bda214c02085730bde047c2a980590f4e122c22f80170b92138c01d92170786450c8504059803200fc23e848b005a01043d3805922b21d643ab85f5146604f43404059803200fc243848b08be01043d3802d002e3eec052861f20b616bc12780af03fa016400c824f08fa122c3d3862b00e201cc0a040af9f7601043d390e101e209bc13940a5805a441401f40598786443c4f5892d23163454678868917460bc408e403f805a00fc057805901da029209dd10f184a04ec3d887b50dbe0e243cd807b088104ee4a389d913163f2c0fa81f30f46162c46480ca81db01043ab86ec814b01043f887e080b31ea402c408ba18a2dba02cc08b00b2416c12985f7015e01043d38769003212c405281d70822251c48a89d9133a26b45cd8345078e4bec31b8a7f1e9902960eb841121b9022e3d480190b92016430d861f0bee02bc01f802d0082005c3d3808b014a2dbc20487eb0fca1e0c21b90aa814b15cc05c84e48117006402c85f7015e010400b87a701161d5c052408b803201642fb80af007e00b402080170f4e022c03b80a5a156031c02c87a70bee02bc01684af08b617d408f84111671022e20587ea80b302bc02087a7077600fc0168019002e17b42f780a5011603b402c875704a204ec0c787e5064a0c7c3be878506ba083c47185a680b303b401685ef0032010400b80af0bda029404587a9023e1e9c01f87eb078610244f8805922d615cc27b855300ba137c07bc03d059615a202cc05900ae3bcc28585730aa61e5426f822105a2085419040ed803200b42f78041002e02bc2f680a50f52047c01f87a71dfa1fac3968c251672140456a9184814b17242da80a502ba063c3f287eb0f06353a057c02d00821ea4671803f005a010400b87a7015e099c30f905b086a077c07b875701da050207bc0190082005c016826720b610d40ef80af007e1e9c12780f683bf01043d3801908da077a07bc35920b617dc00b81410ae60b1416587950dbe09dc11381e701ed0b1601e84df095200ba15fc24d1db5099e016803f0bde04f451d87a71836050207bc45911a23e9a057c02d0032010400b85c903be03dc09e8405049e17d43f280af0f06136a0efca33027e02942fa40f7805a010400c8017007e172407b905b086a187c2fb87a703bd093e20287ea83bf17240d881410ae6139401d81df06ae02b4078811683bf11dc6f392c312ee0cac4c5414180221a0207bc5ed0bde28ec09e89f1014a142c01790450aea337a052c5731fdd00fe02087a7005a006400b807900ea1d643f4803f0bee187c82d80a5152205040098361174a05740fe80f70e4a1a4c0ef8aaa83fb06c42e482c482831ea400c8041002e1d6401f8075005a02946b9861f028202bc54885f70fd2)))) (q (q (ReplayFast.packedGroup 6 0x9cc0b6827b8852266a0b6c02d0c5a09f413387a5172a033c1398d351bf215fc747910f02da27544c38a6b1a7606243078b9f16d905b601680cf04e609bc3d2910f02d909ce3f783f90ca2193c81e416d9a9212940b6426f8fde0fe41d7837f05421f8a133c4130032174c49989c318c627143978e77094e129412987a5138e1b8c6228af1191a1b0c84c861104ba2de2129c72f13821b845c08b450eea288446a825b0406223415b423582e603d444b41fd8c1a3c946288c1d07422c920a0c38f188a40c437886ef164a03bc3d185bf05ce0b940fe40ef90861e842c58b5704764692016c01901de050401687690c5a078c110c57f044226646f589de844319c43d5820f8c1a4a62077c019028200b43ac827d0c5a1fb4083857f16aa03bc49f89a91332261c5ca83c501be3ad2077c0190c5a00b40a081070afe03bc25887691a6a19c410a87a5041d08566a4898e841f37e4253857f1d1e09f479286711a92083c4cb41078ed224044e18c631346264c16c87a3020e07463d289c0820f0b6419f838b05f62cbc4838761117e2fcc437810682830064316802d0ed2351c0f1857f01de12c413e8df9172a3a3c69a81410c1a3efc32f86610e4614e42b78173142105060168d47003218b43b481e31bf215fc7478d35172a033c24b80ef096209f44ef89ad0ce23c9425384a5041e276410a81d11316037c0708a4502810746327840303a20c94038829d08fe404c1c34215894a129c16e82db11922874628819f113a182c802420f968e1d840248a25114227dc2b78f3883c724cc48089c318c6268c4e3839f067e1ecc37886ef188a20344118b25107221cc0f187a30b7e0b7416d81fd894a28720f1c7a10b162d5c17c82fb03960304083c1a7181503be00c827d0c5a03bc08381e30fb2183424741e3805a005c3ac864f0fda30cc14c90ba820f24cc4e18c631346264c4d884a10d7903be01680191a8e18b420181070806193c256862d0afe47fc3068fbf0f6a117c68b838901dd041e49989c318c6268c4d88c490942033c73b86a31616395c3a181e7031e041a0efc9c313822d4c4e341d7a26e16fa0e8c0130032100c09f90bb198e3df20d9c9a313261e044e041a194d6218c510418f8b161e8419a85cf1655062625280e101be332c46486f703a21a1a0b6c97b14d63afa0aecd35221e43ec956917d232a15fc6fc8b951e4a2d1c5359111094a1b843978a21171a1dd45d68a450566284a085c4a5094e15fc1948ee103e63e0444388c9192236e2016c02d0962006431685d301ee042c4e289dd135637e40b6815c8283050446489f7046a04ea0b6c9430032271413e82dd05b6232462887a5253d05763388019034505062538f251f02037c46489f7038e073c09dcd8f144a3d7c32f410b8216006408e857f0c5a37e47478d350c5a2e5413e813b1352266419f838b094e129416c917118fa0bec3bd80b7108104ee3168b95019e15fc3388a21094e12946a481e7148a25ec2038324823b268c54989928217006431685d3005a12c407b827d0216270c4d48c79067e1e944e1857f121a13a44ef865f18a231bc8258d1a821700642e9862d005a12c407b810b1a6a100c6fc8b95023a04860678a21094e12940f38a45064a25f208ec10b0c5a2e540678df91a6a100c328864f20ba288425384a5148a1e943fd903d1315042e00c89a320ba2ada083c325130103de13e803f014e03c6153899a814f34d488780a7138624344d489d5133209ec63c833f07160b6405cc3b905f5029e69a910f00b2029c5908996814f2e045a28e9d0ec2074c2bf8e8f172a3bfc0268d8f119a217406f81f7144100fe69a910f04fa100c05289c5122245044ee89ab13ae405463c8d3b0b8229ac19f876110ce0d1c0678b25007e257c60e89751d623e044c440a59a6a02944e1890d13aa31e42bf8df9172a38d42538d3b094a2c947f080dd1da22872052cd3500b201046fc8b951442129c25280cf148a079c192898480832e040e986e1168e1d845a2835f0afe3a3c6fc8b9506f231e44668b2501ba20bc5768dcd047a1ccc02040599202268c4e086e117622e045a2872f03a609d201fc1d903421664881402d803218b4016926b054e43ec8be833f07160b648ca803f05f62ee42ca8376807f19c430c402d8ca2193c3168019080600b44a29197007e381419240418d9214fc675403fa32e493c16b857f14d245f2016c4030fc61fec0168a2f0bce2932016c7fb005a1efc7be402d8ff6340c20180190c5a17ac3dd87a5005a14cc22f917d255a46545a28b93137100b683e80ee803301040168751002e02e430f905b196a00643f8808a803302e482d8041005a1d4499185f700b200fc00c87a7014a03c403787eb078606242048da11f92172406280a681e300b400c8041002e00fc02c80b9014a1e9c3a8905b0c3e32d407885f719e503c62b9850516f503b65128e5e817300b45048059007e01043a8842d0f4e2a742f7811f01723fec6158ac0817300b401f80a58242010202cc019008200b498b80590c3e03b2031cb1b12f5016600c8041007e17bc016902f262e2094076403f805a193c328803f00b2418c680806281170b343c94063808201643a880411f4a3f1c00c80170fe2018c22f848b0f9219a45ac86890dbe07647f8931080c7411400c84e10b923ccc5a187e280b3) (q (ReplayFast.packedGroup 6 0xec16587eb05323fd4114871718e50b2e63f90ca84eb09f400c80171782100c19487a504cf270c4e2872f120224cc4e08b810dc23a740e9827516b1041e00c827d020e268c1fc81cf2176099a083c2cb003209f400b8413020e27140e58a910eba0472083c01700320ecc08342cb803209f400b8bc108060ca4165826713450b2e00c801708060ca45e0827d0ba6104c3d282ca86571294253818f148a1702194c7590fda1f9a165c0a513890b067ae82c0827718dc31d857f066a3a3c7ae841f104227dc60e8849025604ec16f8a9504aa0b1c5924255871a106412a836c858f011c3058d3d036e2cba160c41f1e4628941c684188277266c4cb8d3b0386289464280258dee1a1a00bc6510c9e0094831800f003200e4316813b153a4c6c00b8c1f031337ac7fd4017803200e4007802f110a007c0148189052e005400b857f1726166c74d845f1ac6137a14bc57f1772166c70e872316da2e546fc8b911c2a198407084a7029e225c0b68c391a890626007802f110a007c2bf80290b3a3efc5ca8b931bf23854792865f18a2117c70e87231d36129c2b084df002e00540b68d4508ea30e46b7413b804a193c3289063001e221400f8ca1127a006401c862d03120c0c60f8ffb01c602341fb832481c70b64792833f071631f47b182fb172a37e405b84a71082038c1e3883d1f3204ea0c4c7ad0032193c328803920c6003c442801f0afe18b47e38189065e0b5c0268b9501be03843d287c91a7630345f741898032193c328803920c6003c442801f0afe18b45ca8df90f4a1f24026816d81be129c25280e113fa15fc3348d3b03121cec7e5402d80462102012c02502da104c13e862d046a18b40168025039e2f040b682970afe1d747d2841304fa278c4a38915133a157c2588df9172a125c067835b059625dc16c8d8d0f4615fc0268df9094a129c5ca86690cea3d24654860b12490a5e0b6802d178200940e7862d04f3104c13e821b046b18342bf8c4516da37e45ca8e8f0cbe198429c82348437251c4ce898b05be07ae2bf87a30cea37e477a8b9482db00b45e08019004a073c209827d0c5a174c4998901138e264c0b689c503a226046228e75108607ac2538c1d04f217045ab80191782264c4e3875d19aa1b7c36b8231043634fc4b64279813205fc56041eb920216fc2e2879d16ae033c351835b03d625b20b6c019005a00940e789c707f21d7431687f1058e005c0b641d185be31147368e7503a2129c60e80e107b217042a5831483a3171462380e1124a346c70441cf8fde2c52012c019005a2f0413e862d004a073c0e88279135a183447c8df9188a129c14b8b6c84f30064316827d005a2f0401281cf0ba607f418181d104f237e40138497094e2e5469a84070596033c181827d065245c46d7884084f34a045cd892711ea37e42538b6d172a314416041d18ba60064316802d178207f43b4827d126624044d189c71326074425384a114fa40c42fb86110dbe2814475808f071e0b6419f82fb14c6098c19c41d1880e18b42df879d03a107f635c82d104f21da413e832b1bf2009c25384a51a6a07f2195c8f5124e26749408df9094e12847df8c510cbe203c3918f9e85a3268c4e3899313020e3c801833505be417c71d836f06e22a540df8dfd10d5073e13e87fb1666072c6fc8027094e12940e78279931e37ac4d641cf9a6a073c0fec77b03af262c5538a7c839f266c4ce92811e4a3efc628865f0e46346c0fe8e6a839727141398992804b00b42a18025005a09f43168d3504f20c0c20381d705a223e42bf8df9172a129c16c8497019e0ca416581cb13ee21044648b01174e073c6c741cb972a033c63c8df9094e2e4c2bf88f904fa05cc06b8e5112aa3ac44b48d8d144a32a440981cb1ba50b4601682790c5a37e424b8027080e0c0c69a827d172a033c25382cb06520b4420682d91b5e3d8c4204329864e42c469242d19e4a0c0c13e8daf13ee21045cd81a70c16363c791838d08410b2e2bf808f1c2a01c42cf845f11fd075e0168019004a18b45e08d35226e23d44cd898f03ae170479284a50f4a265c3348e351a762c5c592809b08c909e600c862d005a2f0469a827d04f23b5c165897d0afe2e5416f80df01c237a446442cb9dae009c00c862d04fa00b45e08d35058b09e425384a50ef62e5461289eb07163d8c17d8daf058338544204279a26e25ec2df85c101be0384464867505c22c5a012c02d003200944e2403d8b9a00f451e41d18b8a12d43514025803218b413e8bc11326268c0128933067e0e2c16c8b2f05f636bc70a88c903a60742012c9330c5a39dc2df87390f3a0094351427393462404499898120060cd416f8a95061e07cc06f80e1119239dc2df87390b121dea0b6c7930f321b7c2b08272805b006401683f904fa18b40b690bb0eb21fc416380171f4a1e4c3cc86df0ac20b141604165887a110c83f827902ca0efa162c57f08262e547478df904e615fc4c584a70cbe19945c880e10c1e225a160c9c704e71ecc33283891ad105b600c802d07f209f4316826702da09cc4ee92c113c615fc154ca69053f2db417787b4852f2e5411a866084e7104c137890d09d22db45ca8df90cc203d42538173219d09be5ca8df91a6a0686067857f201619c45108fab0342262a0b6c62d04fa00b400c82670f4a443c5ca80cf04de) (ReplayFast.packedGroup 6 0x19649989011326268c4c0872f0652019431b827282db0acc373877482bb1fac0ae85f7170e117c1ba415d94763fa2020c7a50081042e74c87750ee63d7c79140a58ce23c72020c0190ed2005c133804102da25f41dc89a6808300644f582450ba600fc00b83bb0a6a01041e1872f1d3202944c28ff9199a2eec4188a21079a291408540a58ed21b843ba82af02ba0292020c41f008226147fc83628083107c16080610c7601021ddc7690ec6093c2bf8fc70f9204843b0872f18f20aa2133c769134626044e0826707731cbc1ccc1f51f950e4e20490b322f50d9e60e8a1d01be232a1aec6371bf10b1e16f8d4c85832e047cb8b47083e15fc7ae82a9144a1cd457389f685531b845b18fd10ee9091601380231acd068649989c71326270c4d18981071e0b7c19a905f0f661bbc37883710afa0c3a07bc99324fa267205ac3bd18fe0b2c5e484da807f006401f80170ba6068407b80b50eb21fa4548820f0489095653e89a9189e25f2122c57f04fa251c48a899d131626b416f8335078a30b418781211eba07cc06f88c91bf218dc60e8821058e212459280998132095205ac017007e02d43ae824484f3359c34d831084eb18dc33986751002037c5f68d670d2a03aa05ac019002e00fc0d080b50ba603dc33d827d00f209143968af904de09d43f287fb0826402c94689991ce608d472e8e6d055109be4ef89e3128e2454666826f0c6e20c407541fd93be19c421140f7926624044e3899301ee1d643f48a911346400c4c0838f066a3f141688671028103de480893304fa2714083875d1522260473a8df703a218dc5c740b5802e068400c803f04fa1f342e9835d04f21da43ac87e9152203dc35c81fd06ce15fc30691b9016a263c4be82df1e7502d67df846908e211bc3068b6d0afe3a3c31d863714fa3be4493897b1e9a203c4158335016a226c49082c121ad0d9e4a38915133a262c4d686370c7622ec194427986ba15fc00b81a1003200fc13e8e8f06ce1d74548838d0c1a0e4c4eb8997073224ec4c28e0704f2048431b8c1c872719a4440827a871b1b4c4ec43678afe443c8ad87a3071a45a43d8929f09d24a04899872f06ce29521c6c57f221e1eaa1aec0170342006401f85d3138e264c4e0835d0eb21fa454889a3170a2604801838f03fa0d8619a8fc486bb00640d08993007e271c10acf711389068600b8403042a0682199cb470ec231e451243099eb62c9413282610d0d068600c8017007e2f042018309066619ec13e835d034213a44ef89dd0f621ed411a86f90df63d6c154c63b0c6e3f820d0c57f0342278c94f82a8834315fc3388a6b0e5e33345dd883103410d7601f80170806104c84a41a18afe3a3c74c80eb03421702199c27d0666104c1ae89df13ba22044ea435d86ba278c58989d686bb1cbc510900b06562762199c40321290c2601f801708062f0400c85d3138e041c10ac7590fd5073e46485c306121a8a090c63b13d1041e4e18933138a1b8c3978af114b620b43ba877310621844309825d0a6e2de207bcb850e8a108a01fc7a50242005c199803f020e26ac4cd81cf01ed041e083857f0242005c1998e8f007e09f410a875d039e2a444c789a70cd229ac1ae42c18c7619a42bf85bd01be1a8c16089fc86bb25f416f892b0afe27ac71e89f721be3dfa10ad10f002e15fc10a8bdf19dd048600b8333007e041c2bf827d1782100c1ae892b11f226ac4d4816d0ce21cbc666867b14d62eec418812101d62e521aec403076905b6887857f1d1e29ac185893f13aa26a41ac8bdf18f217042df816d130d0c2e2bf8e8f0e5e333451088311d320cac4d380eb0b822f7c7fc8bdb130a0c2c595432b9d322e043708b470eea080c12d8c79144509d64cd80f780320a9a01fc7a5020e00fc2bf827d002e174c74780f70eba2a4413a89431336262419a82df185a04ec19585be84eb09f400c8107007e005c07b875d152209d209dc637078a1dec002813a86af15fc4cb897b0cd234ec3468f93058b0b8449088c9058311a429742a1858227da13ac275054202044918b1d124d0a8631b863b082627ac612857f1d1e1a344fb8da7165e38f464289851b7a07cc61642758afe3a3c2098d35058a16fa07bc019007e03c400c81070826174c13a89d517f615fc8878a6b1d1e09f41ac80f684eb041c00c803f0ba6104c3978e99199a15fc8878a6b1d1e09f407b863b101e27dc44d82751c7a265a075c63b101e27dc4478c91170e195c92f8d8e807f1e9408384031782104c2bf801904fa01d403c85d3221e3a3c1ab872d128a0a8455a803f14d61a7424b835902ba2bfc192838701d6486c088810f0d6214a4888896b1b090d662bf893f13ba275431d8e3d13ed057620989eb221e15fc747869f1062283c34e8a6b0c760d644a1898913ae20ac490815c86b318ec2bf8e8f1d3227dc41583591c7a26121acce990b7a20c42bf8e8f124238f4085435788060ce600b87ea82bb31e4606403f84fa0574258803e820f006413e810713460fe40e790bb0f4a270c12989c4820f005c08383338eb22922083c7a5020d0ca6418877a84eb1cbc5dd88310b6e2cf43d1823b149d041e00c82751326005c0598413020e18dc499827d120218ec415881500f22704133875d152226045da9003066a0cc4199877b05be30b450c8035088e2d6c0f384af1362))) (q (q (ReplayFast.packedGroup 6 0x3f1c008872d0ea2007c00a931b0ff6104c4188c8f014a19ec07440a5803200e454e88811e350166020803f002e016418184011e4232e48768c1f145e13fc09e85f080b31e9402080a50eb61cb402c803f01ee101408340f7802e00fc3f28107063203dc0374107906215fc7e3800f00221f241398121110a19a45868fca81ef4ba43e184d6814b1e9400b824f008201643f587e101ee141405240f78afe00fc78c8fc7014f19a45cb40a5940e4ba43e082470db1016601f8017003201643ad806907ce00e202cc017007e006412787eb0fc200e42828a070bea1f041be4041814a010401f801700b20fdc57087eb0fe21cb43b18557020e047400c801715c21fc407b85d3014e04b40a084e92335050680582a6825b19ec2e98019002e2b843f880a707ee1fac39689df247209bc0f38d7515d625da08ed2c503ce04462a68324820f029402c801715c21fc41fb87eb04960104315810703ce1cb496280170c5600fc3f5876303ce1cb47f49112820f0fdc7d98afe80b3016402080a50032174c083811103fa073c6f589988223005c0598019138e270c63189930222270400c89810fe23fac1ca8cd5117a1b7c4b68ff10f6a298c2fb81c90bda4564349411180323c144c94107814e07f4083811d03f901662e98019002e0104052811107e201640968d37020f041c4ee412d8032010405285d3002e044402c811d8c1a15fc5b6900b0c2e38bc3d882451c8202dc4c382d70df21e8c7e1881e80b30fc400b891513be016469b89e282230fc4631898101f6029c4b687f10f1a1f9a087c32f1311041e306857f0b3a402c3d882451c82262416b8a31017e1bbc3788b17103e19dc33c40ef82560dca076c2fb05fa0e447c640e998f228c45c38a1d109632f47af856d1a89029602080e9014a0882074c041014a00642e989331202271c4e189a31326318c53e86110c260cfc1c787b302821bc40768fc4814b02941818019008200fc00b8fbb08021f943fd8757183e04f466280e8814b006402085d3014a07f4077857f020e13a412a8998820f03bc0fe86711f1225f45bb898e81df264c80181a081d304f42028380814b00640208e1300320104077810701d2043c05289a8821f3e2405289de81d3005c08787570fd6006408785351386268c4e3898117ea0cd448089330786417c08880e903c504463da87b118a20e84581410f803200fc00b8069007204f43fb4107938a26ac4f1929f15ed03be00c80410ed2174c053824500b226a44ef80190f1d029e08389c680b3402c133898a8083006401f801700821fbc3d28bdf014e016407787e10fca0fec525825081df443c13d4059803200fc00b804117be1e9488787ef0ed2165c02c8535082603bc3f283c317be261c053899905be24fc3f787e10e5a20c41978b2a81df443c97787690e5e288407782671f0a2614021832a81df26045fa8252814f1fbc7b740599f8e00e4007801125de099c4604041808200fc00b8059014e03ba078c9ab1ed6292c31440ef93ba3dac52584092166038e00788c0814f010402c8019002e029c52580f100b2010400b80a714963eec396855b0aa2100400c8ac9150226e40f38aff064a033c3ed8353021e044427184dd0d1e1ac2053c6710032005c01f80a70afe038c0778f6b081235247fd40ef8726130a071cfbb08023dac3b140a7938a3dac52584090071016600b80590082006401f85d301de14d408e857f048a029c4d4892b131e19c43978ccd10621e8c17382e5100a002450e8895111e3ae459e8c91046e4a748fb860b1649029e00c804100b20c0c00b803f01de14d408e80a7133224fc122833f0716038c3d28769221e30541ac40a78ba60064122857f06ee31e43d2872f02da265c37082a9008618ec053411d8032016408e40ef8ed21d8c3f5840921663fec01c800f23262302032c4490b3d016600c803f008210043b480171f761d8c29a8059134626a487d815d061603bc4d340598032010401f8769002e3eec39688311d321d8c29a855700b2270c03287a518f215fc486910f13aa38d469d821119950166020803f08021da400b8fbb0e5a3a643b185350aae0d7c2e98a2103ce0c94067805900ca19c4977816d10623a6463c810b0dca332c59288430259016600c87a500b22704077c6e10085019662885f7140d0106020898705ae00644e187a5221e2c5a020c04101de01940e7c67118b103be020803f002e03bc4c487ed1e82292c7e340ef93d6005c0208065048a09cc2bf812117ea03bc49587a513ee0ccc4d340ef84e615fc09080ef150220c40e78f6b0786107c16b8b2a839f0d7c2e9894313ee29144fe8845025b31e4096858481df1cb4524857f024219c44a18d6505c60b840e74065802e00642e9890118c6268c4e28981066a0b5c0328993078a2a541988d490716205c7cc8f4303ea0ae4077886e80cb00647b58a4b00d1010600c80411386261c50d806504e7129c1ae40658032270c4d485d300ca323c418827303ea0f345e142738afe048449f890d13ee20ac4328801124209cc7c981eb0cf609d2032c019138615fc090893f121a1cec03289f684e715fc49f890d221e27543d18f931a760b12032c57f05ae38f458b827503d5010600c804100ca0914133919312f5099e3978e990afe19c453588311442333409081f5148a27dc5ca8e3d01d5) (ReplayFast.packedGroup 6 0x18346f58ffb146e02b405a8b0512a502d61a880e70356045c8248b3f0b9502964ce8a9d13c6029433a8e670d3e25dc0f38d8a814b15fc02682d902de24544a3867b014a182c61b8961243e0d1405e8f63174e117c07683910392322c15640a5986e03fa01cc933138e264c01c89c51ce639d4418884302de24042e982d9072a30dc4ab83451d8e298c50e812b03720dca04cc017007e010405a807f8032005c01f804100b201a403f803d0132029406683fb0311033600c804100b201a401e807f014a005c01f80990c1a2c6c078841312f6266c64c860d11ea19ec647883101d102e673692611c0d029600b803f0032026433d898b153a1b2c078832f017209cc4ce898b05be251c41880a5165502e64f1827302de26744c582df122a251c33d873b04f2086c4fb80cf01b216f413a89610d4606ac5228199088e4822052c9e3106209cc4c5899d122a251c1eb8bf101d6086a04cc9331202271c4c98981007205bc1fd80f1138a39d404c87391fad026616f8c8f10622d5c1b38a1d03ea0f5c06f831480ff010400c806900b21ae42e9807f041e26b44ce898b065e026201ec06900b2010400c803f002e029406683f701e21fac39680fd016615fc05c8deb153a276406588031f96125c0f381071b1630dc01e40fd938e264c10a89c0819b005c01f8041014a02d600c806900b202d46a18409145902d63f58f950fc9029600c806900b2010435c803f0ba60294081801900d2005c02085d3007e1ae402c80a501e202d41228273017203f4066860d1f7e1ed4739816f1c821ec41cb851d144a27dc08089d7130a206461c82df21be07d44188eef062904063348bbf085103f600c805900d20e3207bc73b073102e605c899c81e31fc492640b9932e22044cd40b5882600fc00c89331202271c4c989810072270416f816f0cd21e8c73980b50d461a7c2dd85b70e5a0c541d883d70fe207444e240b58b1616240fa81f313fa2d5c46486371dd6212c34e81a90a7a1992052c07f0afe02944be89a70d8e263a052c07f014a026419a81d6813315fc0eb824504e6048416f83c5185a107c7ae830f03ea07cc4fb80df108a02646e440a59f12267203fc9c705a2264c4c089a320060e3c1b04069808201a403f870f01f901fe00b804100b201a43ad88c30fd6109400c80b300fe00641228017007e1d6c46187eb084a14d41d9857f014a02d449580f1134e38f463c85050eb614d429880fd145e1b7c89880430096047c4fb80dd0b0902d600b875b11860ecc35c85d3016a250c4eb840d0cd20cfc16c8c7901722cba05ac5350eb61fac1e185d3067e0b6463c838b165e36bc7a18f99083e0bec15780b71b7a27dc0dc884502560db2052c57f048a249c4cd89971a7638d463c8b250d1a3b4416e8ca9143a1cec418407f9346264c1e181b300fe029419f82d907163d0c0e4835305f6106c1558227045e02b40cd831b0076172c6ae40a59346378c4ab40698f4a01a203fc993165e268a034c04100b201a403f872d002e00fc5ef83b3014a15fc12280b507860e4c2048e991ff602343e482731a760cfc6d78c79022902d6020801700d203dc05a87e481ef00fc8da40b58f7a10b2052c0190082005c01f806900b201fc39680b317be00e44e089a308123f2c3348d7f03ce1a7424b80a5064a0c7406780e7064e17344ab810114790296283811080ff005c01f80b3076600643f58d4307261024257800f1ae61e940078039208a22dc1658bfb1d3501a63d2804100d21cb400b8059007e03dc03f83b507860fec6a18fc71ff6003c1978c13152a22141398831148901fe0208017076601a401f801900b203dc12280b30e5a1ae42e980a512fa25ec7e3898504e6394c7e5866912fe1a7424b807f078e0a047a1407f802e01042bf8107130a34ec0b78989124609144fb8c1d061201fc1a4811c80ff00644b280b500fe01ba08ec2b5171a108437b81a51449041e8178bf711fd02962bf8121014a0b7c083892b1356269c1398c8f10623f2c0fa8a450cd234ec4fb871b1be1041e052857f02420cd408340a58afe0484493898f132e09cc4188fcb014a27f41718fdc81ef006439689331202264c4c08039138219a434e84a70652268c1fd83b480d3016402080170672350c03484af0f4a016400b80b30afe0104461803f08163bf42fa816f07860ecc00c824501ee25f4491898912f626141398bfb1a7625fc05a82cb13da259401882a1056a07b410540f78032010400b83b300b202cc461803f1dfa17d41e180f71356269c4c78bfb05be26848e480b512d103de2e9801900b2010400b88c3076600fc2058efd048a02cc2fa816f07861ae419a8f5d083e03dc2bf899b132e09cc5fd8d3b1e46264405a82cb12ce00c40f7820a822b3c8c7a14069802e010419c88c3007e01642058efd0bea139c0b78d4307860ecc00c89331202268c4c98981066a0b7c05984af185a0c3c50c81f503e6037c0e588c90c6e16e41948a450d2e11543d28068820f03dc1e2841e81ef0cd413980a5152a0ca40fa869b027637e2052c3c5079a27dc415886506ad01a64e080b508c626c202cc041007e005c02c806906061004790826d183d01a602c8041002e01a43ad8115165901a60528059007e101454e801900d20fc47c48e68814b016400b862b008209b400c803f1e421fac3f28039153a)) (q (ReplayFast.packedGroup 6 0x16dc94a400b8442003c0088587113216242c5909f002a4c446f6826b00b21e744428ba90faa02941508e9b262e002c6208c43114e22b4473400b8022003c11085871132002c84f8885002a4c443ce8ded0b1616243ea82a11d361f443a68413003e019c41584f51106201401485c91e660d348fa800107c900a6017802909c21ea422f88b7039a389a150c4a118921a8c0bf84f484d7088484f8b750b6e2daa110c0171272161c008800f044222dc33482ac8443004400782210f4a2382110c011001e1ea447580171272180c8748011001e1ea44758017127200549888293024e055430187b104ca22142c0859b0a3a208c4578b2515da210c40f888b0cf6007c1af8c1f02fa112c490847514d21c0411084f0839f1cec15040d183de0cdc34f879f06220c340bf86730d4a399c5f880d901be232450e8e8d1c9d005613582a9002a02340e7909f0022003c0688f99002e24e4100801f0b0e0b1460f88a70d9e0e2c5ce87a305f6024c3fe42c584d600540468f2b03e607d460981cf213e00440078017127222147c080df11923002154c015055109ae0e7909f0022003c00a808d04d6229c60f83cd079e073c84f8c1f0022003c0688015011a0cfc00b89390b0e221400f87a30ce619d432089f710020a9e06f8e6284d700541e18ca1127a0c9435a42298bc2144c3d841cf802a18e40468011001e328449e8ad10faa0a9c47341cb8c72427a00ac011001e0054197826b11cd005600a909f0022003c442801f058a22641358fc705ae073c6898ad9114e072c1d583af20fe0e2454e850d05f24b6c3d98cb111d61b7c1318b250452016403687d30fa20f8431e8c1c8453416c27f93150be618b41bd87d10e5a1b620e5c1cf045200540e54229802a427c114874100b108a600a909f04d63f1c16b8cab0e5a004400782c515b2229c44c8d13110a00a400f893d14720f0c16480a5059e08940058a9d0e9608a46588c1d03920be41d28b250a1a4192164c0150e6e427a112cf671a95073e1358fc705ae003c0088029194224f479981cf06aa0e2417c82fb039202b41128433022509ae00a909f0022003c62a9278839f0044007826b11c23ccc1aa82c5113200a449e87a50282073a135c015213e315400a909f0022003c93c8fc711ae3ccc1aa8011001e00a449e837f05960934164826b04490b2e008800f24f23f1c1628899002a427c209837f20ca143427f82470022003c165816d26290b2e16b8c5d1962221400f88eb26362c443da86df074a1b54705872d14510b1600a909f08260044007801f0c6629e43e883c3052249e47e382d718ba2f8445380fd1e660d5416288e1075e2b7c7b242c58c6617f4160ccb11b7e225c33040538bfa43ba00ac01505823a6c650893d00a63f1c00b8939058a328400b89390022003c01489f306aa044c2e480ad11d604b62fc8b6c802b328449e80531f8e005c49c82010022003c4428029003e0b44799835501a20cbc00a80ad05fa0bec0e4826102da08946008bdd0c8210ac21c84a501be29143f387fd16bd0056008800f05823a6c06881ad194224f40298fc7110a007c16588b71b8a04b447586ad007e03dc00a42d19f8e005c07e89388597328449e80531f8e005c49c86ab025a0b1607e8f32825b328449e80531f8e005c49c84130022003c442801f031206b46e282cf11d600542fc812c8583005c5f38938855b03443d142a9867e0232153c3c306490a8632f86611eaa27dc2b5884510ca051c27885da8537015c123902684f7272430689e6817702ec2ce4279802e260c4d289cf139a078e3a88fa483af24dc00b894a812b160414987b10b3609940aa851d164a012444788b104f2025417781d703c61e8a04ac005012a410a13cc5810b3611840ebc59b0a3a28c40eb8a1c84eb18e4317898d002e260a137c9e70c662742133caa7131509567308017044d094e6ef8cff2409094667e89e6849f272c4e886e9139908de4dd846f13b1089e2bf8c5e844307bc24f87390d49086e0fc84b6842b3b9c5b8838084231bd4835420f938217e44e541ff93ae250c4888fb1139d07f664389d10bf2271a0f1cf1f0cee1c020ebced105b62fac38041d1832a05b20e7c22d04560b2463941cb9646427a0d9c9c713a206862fc8ada827711ec00884a9027506261aa803b03fe08b20b6c653002e19520aec1ad1051050600b800a822b15fc08a859c827715c426f412d8c5e0a5a08ec5f9020f18bc0834115990e17e44e84111868a0b745874107970e300432f845f1795040e2c089d2820323342cf40ff88264a6207ec5871a2103b660e8db121a103a63358b9681c7038c00b89e5256e2772071c0e30c5a005c0748cfb131903a66498017123203a2075c17502e60c3a071c7a90c5a005c61a80e30c5a2ea400b8919131a03a64f082671391038e3168017186a324c2c8862d002e26344a889db1296246473b84a7094a45547e58c8f11aa29144438b570b8103360cf8ac3166d02d64e4891b13b502ce19f89ac814b00448bd40998eba2a4203fc4010fc901a68d881dc80b3004407140418df20a6a01fc57f065e418463c8d3b04e60484513403d835628aa01cc9c7138a2efc4e040199e16166a00bc04100b2005c3ad8f210a0a14c47ec86dc802f00640348059008200fc00b803d00fe02641fb80f10fd61cb401c80b3014a) (ReplayFast.packedGroup 6 0x1b4418983868157251c48a801713ce18b40a281690156262c1978c7703fe17dc305821907a20e6c7ff8aaf1b1e03344fb4219928e0d7c0a289ad0432098443b421993160cbc16b8fcf05fa02b41ac41ff85ae198432f80eb0ace346c1cd82610486225a055c1370c5a02aa0b4c62d026e07fc4c580ab84323dec2fb8169172a2e1c5dc80cf08be26ec05586b683ff251c48a801713ce051416b832f03fe3d8c4d6896105f631dc05683590bee198432f80eb0ace225a10cc137055a003c11183ff02d60e1c368813083ff0cfc1e882d7176e31dc7958aaf08363e640db819f1b79058677b813714ee1c4c387822502c201bc66781691b8d05861128505021b17d40b0813f00ba120c03741098afe2a1a054c7a10b39016e16c899b05ae26241ae87ef13ca0fac7b488f7075e1e943d387bd0f762a8c18e89c50152063414e800f00de07fc126805b00ae09a40a1843b1ffa2d94683810d0212125410c8d1c83ff28140ff435d87d63da447b83af11e610f421f881d04d2017455180a900de093466987151eee28121abc62f06ae445211ac07d04690d660d68fe482b305440ac866086af005c4e7434d863e046c08c821f019206c21a0cd8313890ce60d2866486671d6c3ae800e86630cc44e142a185422722198c95d1b06273218dc00f01ce0fd4824431985b2259a18ac9a507962652169c0ab00dd0a5616c899e8207040c4e441e98a8208f4436889300ce192456b40e59a4a348c193829501ca25bc0f4896700020fdc6f7897717be42ec18a41e981ca25bc6928d2307d618bc2c381e91ed225dc2fe87b50bba0e2408f838283d30c9c6918d2507d603944b781e91a4a348c1f580e5064e0b4a0f4c29d03d10b4e4b781fb03d30c8c57f80cf1bca25e2072c345129e34946918327002e00044b383eb03d2039455a82d3064507a600b89791a463494000896707d618e42e9829506360cc4854813703d20c644b9801716ea25e20f4c3eb123e2a5c65a872512ee25cc4b8866b03d10cc618d80171a4a00044b3838920fe0ebc4bb83310f660ccc27d806e86671b7c00b85ed0be60d0432a854f0aba0dec29986d9091a25cc374897086632f444b6431b802e348c692800112ce0a542fb831b12ee2c7c69280170002259c6918295063625dc4bc88ed0662186c5d9896c8663349469180170002259c1f590a9026e0a542fb8979064e18e402e82cd1e0610ea18dc7f3179d0c6650292d4852b0c9c6918d25068a253c14a801712f218e4693429592de18bc18c831b12ee0cac0008967075e0a52195c7ef17be30dc194c30b0fc50a5647b829519a6039418f431b8bfa19843da8b1b03360e2414a896685a70a740fd429588760a54134837e852b0b4c14a837e86330fdc1f589790036259a18acfa50eae07448244313832e05b2185c55d02d906562ac8195001d07b63a98755001d044605e83450dee04442cf8af30f4207b2088c0bd068a015434181110602056478343098e724c243b942d19002119c51241938d5a064a165c6d70aae1b6a164c5bf0b8618bc57e42c5869e2a8a156c3fd1f1d0a862fc89d28507314432f81290a6e21ea121c2d71f7908968178a3b00dd01ce3a683dd0fa5002e1fd83f9001501c61f7800e80df01bc0398071001d08863d889e6840f148436a4131826217ca102ca0113cd07b60ac87c6839b10fc221881d24e1064e0c982428397074c001805505f205541b240a5935e005c4d2406590023784032408d8d7e176203ec7d105221f5202cc355150500be204800e803f269473f896e802b1bbc3d8401185fa0be40aa826510ed003e49e8011001e0054473801f07863b02014c7230b35007e1108a8b213d005600a9311001602341a48221213e07bc1e883131e7a1e7c1028ad08017088484f800b005e1f42005c0290022003c00588e1039a229c110909f110a007c3968737014a08943d387a5127223ac7d888b6805f08840e540298022003c0e688a7002a4c44110909f00b2300c3a08d750fa201f4533400b8442427c0178221213e2a2c008800f001623ac00a93110442427c4428ca1127a00a43e8874d03da239c85e8f33068602f46988b950afe21e47fb8df883db088484f80290fa21d34008800f001623ac4428b95060e07aa014c011001e00549888221213e221400f87cf0052034403ec18306be104c008800f110a007c1f288830c96019a014c0152622088484f8e670052222c008800f001623ac00f8ca1127a4bd40f683e10d3e239c3ce8673217a20147998343016e28c4727859f0c2a00cc23a40298022003c00588eb002a4c44110909f0826221400f8ca1127a0d0c30b802f06be00a403e87d103060a840f683e105061a7c47382070f3a42f40ea8f33103e185458042a190fe20ac1f281ef055101f6110909f0022003c00588eb0052221400f874b0e9a1f3c03e882a805f00549888011001e00ba014c221213e00440078885003e1f4c3ea8a8f0e9a1934415400b80520b5c00a93110442427c0148337001600440078885003e1e8c8e483e105410aa6558874b0a8a1a92150cc5d252637b4415426b8f3e0b6c16e880509ea20ac3a6869e839b005498882211262427a014c011001e239c00a93110442427c650893d005200be49888a680530fac192400b8f3a00549888221213e004400788851bda162c2c4800b0c9a))))) (q (q (q (ReplayFast.packedGroup 6 0xd6e3a58a6e86b3265c33480ff85ae354a005c9930f52265c33482d113221e9c4ce892711ea03fc19782d71fb641846588b2506b2267c00b89950bfa41b463a8c61253226644cd86df00150d667078c5d25bd002e3f887510fc61f8436a855500150cae324906e85a312c407f830305a2267c00b89950b0e0cac3348cee85a303fc181863915a601f41ac899706b61e9c168899286b703fc49388f5133a406c7078c431bda27dc9878ed513390d6631c87a90f4a264c11a899c8657161c49388f5132e1ea43d28993133a180c78e859d170e02fc22782930f6202541d286f91f0d0c860bf87d486271554189427d84fa267218ecbe713210c260e981cf1da10b46493897b184a07aa14bc549050a307213ec5810bf216743da81550b361ec428e892704ca2c9442185dd012604a40b8866084df0fdc1a7843c84d318549718b868367406c954419d8dee0e6c0ed8ede826b1cfc1e987d2820331d44cd40ff8202249c47a813513261ea44cb80ff0bfa18443098995002e267c0d983451daa2894592881f111618e4545807d04d2067471590350cca16245ab86bb03a6389a134c87d13ee0f940ffc1a7153506ce09a8993020203fc2fe8995002e267c31c86130c221ea44cb892711ea06cc1cf87b30dfe49cc512807d0fa20f5441e8e1b13ed06ce4bd81351326040407f85fd132a005c4cf89530c72184c30887a9132e249c47a898f06a23b543ea807d164a0f0c705831d02fe079c417807d1daa17043ce87a116ae074c0e38b7d048103fe09a89930f52265c080897b124e23d407f8953036607fc4cf425f9d5a06a20ffcaf7203632c476a8e0f1c16078e31f8ead0cc106ce3d4899715ee2efc4c7899b186e0d441fb8fa5212e0c7207fc13513261ea44cb810112f6249c58487b101fe266469986fd131e1ed40ff81b303c6267a0d9ca790c6606cc03e891c83ff040409a89930f621ea44cb8b090de603fc4938ed50dfa32c451288f504f2267c6df81b313ee18e403e41b38c7e40a209ac101026a25ea04ac095024d04d62c89137026a254c30680ff131e07fc0d9899e83ff0d4400b83f7132a174418f41b391ea2eca080c97b133a1e9c3d28993132e04040ff89671b960d0c0e78d3b009a0d0c121892711ea09a4237826f017a097c343866f03663b7212fc46908de090c0e7892711ea097c7688f0684bf099412f82f908ca3d2a137c3431a620bf41808f070f3e09946d842698686365434491031af209947b041ff933626743d389930f4a265c0ff899f002e26542c085f90b3a02f44a98b8b132208c6356803b020d07fe4ce899b03fe1e944cb87a71326249c47a8fb1132a0d3c6e08b7f019e26641ad831f0e120fd4764800e83ff26743d3899304021e944cb892711ea263c0ff835312a60cf4237889083ff26743d389931b82033c62a831e820326743d381ff226e04020ffc97b0eca0cfc4c781ff133e0fdc19541ff864e1e9c4c987a5132e370c6298320820326743d389930f4a265c02681ff02020b7405b8f368203249c4ce87a713261e944cb804d1a7607fc0ed8b2511ea3c7c08082f10f4507fe4ce87a5132e1e9c4c9892711ea07fc3438689042211a412182311439090e16e80b705f908c64ce87a51da2265a0ffc7a50cd2265a0e7c79d0f4222a20d9cf1f1e0e09747a5418f83861a1c34281d305a1050e9778cca827f16240c741398f3e4a4a099c669061101be099806e822f04e403740c3818601ba062c0c500dd045609f806e811f023c03740138026050a055c5f9189500c638780ab006225844e88d830f52271a018c70f0e0e278c05589d11dee086408a81b3082606b408b8587128e30043208bdd23fe12940678a450061045e4a38915138e07f414b4031928e245406485c9091602bc56381170b6a25dc01883270bee0344105876f0cbd06ce08a870f0156086438389d10b0e278c4a389151dee051436f86b9135a3e44600864117ba0484252877b0f52274460084a50c82161c4a38915138e07f40e7810a822b1c3c05582190e0e03cc4e8858713c619ec4c581b3135a07fc4e381fd0b362ee43918e1d08ea04545ee8e1518a2387c44341ff8e0e1c3c0d987fb0dbe02ac10c81ff116a26b44e8858704861cb43f183c3080210244ce816d0aaa1b74118838b255d090e4f190c30ee639dc2b091ff092e172424586ab09b506ce387870701563bdc0a281ad0f5206ca04cc07900ea05b404c41b386a2104c10c80f313a224544e381fd214e04540ff864117ba06cc05683f7019e05cc44b8b3f04fa4122112c03b13dd086631789d083ff09bc74041cd939e31ac4e94169934a16044d14161935a069c4b041358c1a2c02055c0170e1e1c1c05587131dee1c4436f8161026a051436f81692652279c48a899d138e2d0474b8c410ee6258416c8f630722346a0b4c6df02d207344cf827b0f6d07360b487f50dbe133c53983c3039a0d5458891ac839b1b7c0b282ab1e2d05a63fa86df13ce2d048a387750b261f4c1558355078605920b0c0170fea416c09a8169002e451c4f38ba9226a18b41e18e3702c247ca0b4c01719aa267c39b87730fa2195c3d841618bde0d3c0ad81cc826b460c4f140cd826a01ba055c0ab02c23bdc36f87b3026e005c36f8f9b032e2f547bd865481571c3c38381611dee04dc38989e30156271c82d85f31e02) (q (ReplayFast.packedGroup 6 0xe5464687b5038a02e44e48931029b0ed40a691e906e206e47c58868876b335437983950f6a147c7178c8d050a0b644068823071a212442c886d0f4607741b880a1076902e60e28cd50de60e543da851f1c5e323414282d90c2e02e44118843105e21641b8829705f60d0c0ee8003076b06e493342978c2e0e543da8cd505b2165405b87a3025605ec14b41c5872a0e3c3da8cd50a3e38bc646828505b2308c17f834502ae2034411881f109220e443683650b2a02dc3d1829701de24647e140ef87ba0f7c0e280ee852f4afc560829703890e661ca838f0f6a335428f8e2f191a0a1416c82930c122724480880d1046207c41c886d12620e6461182ff07630d141b24399872a1ed43048cd50a3e0a1416c839907610ece75592be86e30e5416c837123d20a2475543b1871a1e8a1d5c6a91fe10e662eb858f037247a21c7c0170f5a0e543da81fd071e1ea466c438f802e0a141ca87ad05b20e3c9008cb119aa1ed476a8b530a3e18345128823103e21c4436883707321fc417b833f05f637cc1b24399802e0e3c33d8cd502321d4436f87e30786390c95f438f872a33543798a71139d0e36131909d03790a5e030812a850b0e543da85fd03ae09b60408085156506f633f81bc84b70e3c57b4177889a36aa0a8ca310b360134783412785de02a2086c5670c62197a076c10301da31e46ce40ed93ca1a1402284131296246408680470a3614546d287230cce1de429d8177050a03b2086c6850d0e040c4a5891903a6076c59287a7139223346c08fa8820727944f381030de60e644f280450206279c3798413129604344de856d02a219a486d8db11fb6096a086c0450206279c4f286f302a212c42c8894b021a0764093897882a30e9c30987b8824f252c3798591096204340ed8201082624643348685024e14546d287230ef218ec14b828521a1049e10084b10b22104c4a58919103e096c44584731c3a18ec0218d1a821b1a1c34587b10f6619b43098611074a31b2081c9db0f5205444f383b12332279402289db0206279c37d86f9139209ec4a584b1021a185c2098826821b02f42ce86170b05040e31689c904f6279c37d86e30df21b7c4a58617164a210c576838d163609b40818127001e14147db84570219049e1f68ba109fe4c02081c9c913ce274c08181270c6205f42cd844b09e109b631683ef04da34820a8c3b113ca01144ed89e70df61be41d589bd0ada279c209894b1772199c0bb87b502a2203442881a901e6388c52843b184420eac4ed439984f608821c7c5f70b69011602289af071e0e644ed43ab8f5209ea1ccc9e7073e1ea45e889c8871f011481289e4815718d405542a18cde3f7a143c56701471ccc5b14045808a49d414a8d9d133e26bc1c582fb016e028c6e7416784aa3522051c9af133e36bc6d38b2f071627944a58919033a074c46680a30c16363c5928a1d1e3e30541ad869d094636f2022c9af0ff227944a58919008a1e944ed87a7139249d40ce81670b36028c0e981ce82cf26bc93a816713ca276c0ce8a31129624641848f0682cf02fc0548d9a81470a1c5de404593ca17dc3d289db06be26bc4a589190f4e0a844e492750c1e059c3e5804513c245545c080a3071d059e4ed89e5129624641c4907d02ce27848aa8b81071f166476288cc82d7203440f8849100a112c0be416789fe1c5431092e4826305ac0b381310a0e0b4a1c6cb1b133d0cf64ea872f13ad0bde4d285fd1359038e4f1872f13bd02d623486888147005c23886b912960e6c1ce80a3164a139c417838c8147005c33d8591016a11c423786e10cd61ae43b484130712252c48c839b073a36c459289790d0e074c17b82ed119a36043fc833d1462258c2fb87cb0e4e17b42f98efb01c6047c50683530146033c59f438d8dc225447e58ee50d91096e3b9877904b60a1451143778c5e18e40524375802e26ba1b2c0c100062f321adc73b1821035e2c3864501ae1702147c603012905ce351828f0d390466887838d0f5a05cc08c835b0a921eb41c682510efe383c31f838e86b7443c1bb8a0f06c904661cc83770f5a0d94887825106b60ddc3d68365188a094408c910f25de0dd41bb836507433b4c3ea411993aa1bc449d910f071a0d6c8908b6116d62dd45338bf9051a126c767841d1ce63802062c0c502310dde1cc87ad04a212c4887838d19b61da431c8c45074601f45918d3506ee448475686ff1d1219921ccd10f071a1eb40b9c017049e056631785fd0f6a09942c385c102b2198472087a30bba05cc04d8b2506d242fa1cbc609195d0e4e1c48f3e871f32c41bb438d8dfa1bbc4ea43838f26327c3b3437d85c22faa1bbc37713aa1bfc7f043778de21ba47e943758dd21bfc49f81b286cf193482b4365936e1ba44da43619aa24ab21aec3f307ea003a168c63317c1004e93b818d0025002e49388f505a22644005835d06c21e944cb846f06c6166c73e859f016e0d941b382d11322002c1b087a5132e076c3348a5e86cf2c9478f8e1086cb011c28f8517031e3654673436388de1e743448aef03b2076c0e98d8110222c9428f85190b42130405e803486c30b444c8800b133a0d843da83a514620d7449388f50afe2db45c3846b05de118440f8fc1162d0d86005859125010d76005835d132e1e9430b899c86bb002c2c882d1132211bc05f91370b3d) (ReplayFast.packedGroup 6 0x13f6195807d077913ee54c83b925a513de32d842089eb216c1de44e9816e02fc13643fb87f600f206ecb5900861c8c23980dd110d13964ac8995068a29fa270c17f09450576064815c80131e7c16d82dd0d1200248f8447d8c4a2a5a161c6ad0aea13920aec35502b90a6641f83ba84b715cc271411b830a063408d4225873e0c0476e80ad0d12117c12d410580760d4c062800f03f208b41618299020a3c4206ac0e70449031601d835301aa11f401580c484e308ac138822c89bb34740e8816d0316046a189c7e306261b5226dc07900ea05b226cc3bb14da07da26bc049111d133626684f089ab2bb41b044d1873222bc38244cf8dc2269a266c8650779101e0338873057100be203802e8997067c23b40dd877203741df44c98e6e3a543ba44c5898a003a0eac1d5074a236a262c3ff1ea5130e197898687831bac0084131827a01d477383811ea604c41e044b78e763cc221ac6f10dde0d8219bc5e30bbe10d42ff839482731e7c19b80d1027232ac1dd44b59afa170a257c3cd077512b658589b287bb0f74424426d877e0d82122c3b906c1008e011826c8103008c122406181020182077c023010203ba1c6c081071912ae0408f7282a3008c0408150895302046a0416b804602040b54363804602041b1428f80460204147435b804602041ad418f8102008c0c744a38046020456741b38102008c0d940958046020404a41e9804602040f4406580460192088c02301020442108c0810421126601180811d0d072e04081ca81a3008c04080d084d70204011826a892b020401192728927008c0408f068023020400841eb810207aa247c023117d04fe040813e803302040118018807f008c040803e8217008c085448b81022caa016c0810059121e0118b56890b020471e41438102050a241c081144512060408d7888f7008c04088d288f302047a544778046020479143798102008c1bc446d8046020440c404b8102008c025446b810241da233c023010223ba15dc02305750d1e011834688cb020401192f688c702040118b4a88c302040118e3e88b3008c78f444f8102419a226c0231765111e04080231f6110e601180811a5110d6011858e886702040118f0c8107008c041442d80460204466442b8102008c39543178102008c18b4139804604e220ec081083910a604088c8884b008c6f044238046360220fc0811b1d070e01181c28823008c0408dbc881b008c0408e388817008c0408d868813008c0408e0a87fb008c44b43e78046346a1efc023010238a2004c02300110f76011880887b3008c40043cd804620121dfc02314390ef6011808113ed0eee011808110550ee6040802318390ed60118081101d0ece01180811041019e011808100cd0ec6040880c873302044114049810201221cac081103d0dc60408a2486c30204592432d804624a217fc08109e90b860118081191101b6040802300d90b060408a44856f02044fe429797ce26ea076c9db0cd203b2145cad913250a164fc89c484fb008c03e82c08297265413e8992804f02042fe8c610f6a17642ee82650a26052c7b94023850a008c013801712822462142c9050b0e3a3a136c2e11ef109160408b9501be04243ea807d060e3a42066c0cd05a5083e202837f048e0e04097805d04b2088c3f287bd022e04bc50586d50ea21cb400b80770f4a1e9c122853308ba15ec24b84c509921a7433489cb1382083c08342458a1a111c00b845f08f6089c1b08d7f0b3e47dc040824516b23f2c334868904c606dc50f4259848e045c09784fd00b9075e192831f06a608220e2c6ad1fe106f613a87d0804302040108a26810b0b3c1aa894880df01bc02e408181020214332826d0c5e075a0a6c1190f61036674a82b6817300ac16940a18006267a030c4a101b20cb442f8c3f09324ae4610828a80070e3c0008e73040202e4142839505b229c466a87b504c6147c406838d10921e8c0508061000606e432e40a1872a1ed405c92bf158206e42eb80618172335413183950f6a147c142882310da207c42b880d10920b640ee8b53047e0284095806102f60eca077c80d103e0e3442488050f46163409540b985b20e5417f8c2301720a1466a87b50a3e055c077867b029a07144068f73109220e41a287a30d820dbc1b9817b012606f409541c5872a1ed430682d9072a0bfc66a825906e6024c71d817b0f6a055c6118345018220cc4218a710255053616c839505fe1ed40ab8cd518460a142ca8097029a096471d837302f6175c0958847106e07120a6c0970b2a055c28f880d10720712077c2d9072a0bfc3da8157184603bc2ca8097029a07161a280c0829b0e543da8cd50a3e0e3c14282d9106620e4421880d1daa096471d89db06e60f7c2eb812a81df0e54611834505b21e8c66a81190d720e5417f87b502ae147c05c838f050a053448489db1ee6096471d8373012619d433988091016212441c886d01de06f614980c0829b0e543da815719aa147c14282d91daa3b444068823109220e44368365047e180c14b40b9850a0e5416c8cd50f6a3234717851f017216440a68609037a308c17f880d104620e443683b0837b05341ca838f191a38bc3da8cd50a3e0a14304882310da0dc42eb885905b21e8c47281bc829b0e3c47281c519aa1bcc1ca87b51c5e32340a640b987320e3c66a86f31c5e))) (q (q (ReplayFast.packedGroup 6 0x80e4e787f10826260c13c8fa500fe1ae42a1406984d2183414f85910f6a0e9403441cd874a1bec8294043808626fc3d681fd053e01047178069844e1e8c2ce86750ce613a2021c1cd0086081c3d940439c5e32c439c80430df21ebc1b8846c8087010c03441cd839a0804209821b1b4638bc65884830502080a10dc775040f1bcc03441cd839a25ba101cfcb00d1073649a80688087010c5ac41c981220f620dcca8b13a504fe09f87a2836f07f457b41ab88e22d620c9c42303171e8c0b8c2dd0926342c2cf415d9f563f2a0abcc49094219c472b8ac90d461d0c160414f803e2692095cd750ce20e8c6018a6716ea060c25140eb8fa60a24075406f8492091c12c800f09f234bc03740eb8d8a1b2433b85110a82135427740d58a5a081a038c3ed00e1025e37e8370810719a41d181b280f70c9c19f8343065e0d144b78959012e260c4d280eb0962172406a807b139e03bc35589cb01061bcc5ac90db020b076c23540ef8b92057406a810480f71724356807a81ab06ac06a40eb9366260c4d28003132a03ac4e780ef13a634845458ded189201f427040ef87d61fc45518c37210d03ae1f589b30ed22ff466681cd08be273410d8aa3186e003c0158d07212502be34382f30f65028e0018994812f26fc3d681fd0f6a0bd45b64043873e19a43438669074a0e9c021809716ce11aa04bcdb109063f6c23540838cd201a63d489ca803f0b641c5801f06be028c1e383c9067e0bec0348083012d01a61c5801f06be104c051831513a60f0c19f842100d218b432c865b0fd61cb47a74097882e0acc0754069812e028c1e383c9165e0cfc16c838b05f6007c210814f034e01a44b7833b07ce1ddc60b82d906760cfc1c582fb0e5e148439c883510b6119c1b240698842053c33d820100d2098c12b877506e602bc1ad406987ce1ddc3bc8521108a2154034409781460f1c1e4833f05b20e2c17d8b2f003e272c6cb81d303b603ac0a7841707ce1de410886f50cfe20bc3d186e1047e025c07740eb9caa14da051c38b067e106c16c82fb029e007c6ea84191f322cbc1b78b9d037205c4049827f10d604ac423884910ae0ec41d981dd0ac6028a00fc9cf06be007a060cb17137d020e316899507160cfc6908c7d0c6e007c4e7808307860f1c1ef87eb0e5a030421086590cb63d3a060c995078a260c1e3833f05b20e2c17d80ad003e273c63e8413056a0acc20b896f0182051463c815709ca26fc33383530ada26cc01d85c91e2103064e783e706e2199c28f877281070cfc16c838b05f62cbc7ac8f990832378c157808301262e72041c3b310920ee441982d9018204ac20881b906d9007e4ca800313a20e2c19f82d90ed2007c3168083071e260c1e280eb1d4e472431b8f99080e1062041c33f132a0b641c582fb0826274c18a864d0832106c5ce814f010602be0498e20803f2654057800313a22b2c00f89d2815f0e2c4c183c505be0cd42098769165e30bc7cc84190392079c0db82031f3a0aac4b782b9032621bc24384ac803f104c4ca87ed0ed20e3c24787e30ea21d5c18589cd03a2062c33882d9067e0e2c58b8239137e12842538b2f05f626cc0568e5509ae256405787a9003d135e0d38de3167639441e38346891f00bc1e187ed132a0b6419f838b102e2cbc7cc84190556135c36f87190e12272c4e6848f19d61c8c1b0438f9ed6292c017423986060cfc16c838b05f636bc1c78e150b8a15243f183c3005e33241b78535047200b22a4c72d1ced0e3e3f6838f13a1150e6c9830a8593272c63489b30cda1a2422486870b1217241648e1d0c5a34842a187a7049d150e2a189cf0de6151e3d389d08a871ae418187690ea209e47dd8b2f132913ae33a83cc861f272c00b89da81c3038418781831729030e1aa80c30225109e97589c687d3078c6df84a284fb078c13e40c98dbe1c943d88c61084e03240d685f71fca260a033c06707d102362fe85d909d6023229fd25f06e102362fe8c61011a056229ec5fd177114e63348aa502e6136229bc3e70cc914c6630898a8a5f318437e866902b1149e3ce904686530ca457044d7a37a292a189c7090ea20c4c3f043cf800a135a075c3cf01d6106a292c8db05f23b7416d8c1503ee1a7a290c76d06b610640ba842088fb412c34f8395036e3e2a091c33505ae0bec7cc8c1319920e540488122818b0cd41e88faf15a1022e033887280f70314263800e80b30d5465d401b80b2006c23e85f7081e1fcc396808b059e0d543cb807b0889022e20780590e5a11f404585f70f4e1f3438e91eb06861e943bf81d90a421d8418481cf02a1006e23e840f0e5a29d41d7852b151a43dc167801a80b3103c3f9872d0e82149c3e58a750a4a0b3c7f88797028215844e680590c6631c2293c741081e2a5c0d680588a4b103c3f9852680b3103c3f9872d0a4a47ac167835500b232741e18a751906050453c89cc8a4b103c3e687f304021494293c71f0f960ebc00d8a8c8a4b1fcc53a87cb0dbe1c643bf910f1b6111f620787cd0e322a5c23e877f0c461d04290c9c3088e2732045c7f30282022c517451ba0463e5c52e40158c22005228bc0bd12b914561e6889482fb13c40be44d789ae11d2259cdf909663562285c7e51d960ca20a4c6330faa01f46f685dd02f6128a094c093029204a208bc117070114062388601170d) (ReplayFast.packedGroup 6 0x3d4c009805702be0afa03dc64709f901a619f8f468087197c19c875f06c1007e1b89010801b010c4d2807b13a22bdc02189a5067e01ec4e880691396007c309861108c2003483883d306c2119455883b881830e7c19f8af70f66184c30886f108c20dc483883d3037101a603d806913a101ee02189a5067e030400f90711bda2a7c1de885b1c9a19a403d86b90266063c16d81d3038e4184120418f803e010c4d2813320e22a7c7268669154a060621482dd186104ce03d86b91c9a010c4d2801f20e22a7c6f683bb107e1eb40998ad10fa22ea434d818109b210cc70c41818cd20cfc16d805503a62eb48308e550d1205de28e8480829f19a419f90610a36076c16e87cf0d120f642248aa880f7393402189a5003e41c454f8ded077a216c06087cd139a2dd43b08b611dca01ea099c639003d036e8398a7a8183010c0a7409d87963ebc56540918f3a3cd203fc72308e5007e11289d113a6024435c8671013a007c4e786e11c99007e02189a5003e26543f680c105ae260c200813300fd027635c8043134a007c4ca80db05ba0b5c04e8983139e04fe20087ed1ed604ce2a187e281b719c4060c7a701810276338872f148215ac2b3882d0d8a2eec510845109de06fc28a4091844a274402189a5003e265419f89d3139a024411c89cf096e04cc1e18403080a10047ac8939130614d416b88071e563e640f9809d027e19cc34b83bf0ee615ac1b0409d813a036c3d183e70d2e1dca099c9d30086269411289d1139a08e44e78091096e06040ee839b073a09e438789cb0cd21a14343813305da1e8c0bb858b0cd21a1c0e98685031e0efc1de83610c761c8a0eec1dd0086269400f89950472273c19f84b7041e1e8416d82dd05ae260c7dd862d0b7e1704214819f02fe106a107c043134a0cfc17d820f0f4e26fc05b804b1c99083e02189a5003e26540a28a0b04d5077602189a5003e265410783328303274c02189a5003e265411289d1139a08e44e78091067e12dc1c4907d0a1a06043968333171a2da43b9877502de159c1598477077a0eec7ac8855193629b4033852505ae323c0ee8d9b0cd21a140bb84728303274c3df87e28123273411289d113a608fc02189a5003e265419f8181044e0f0c2018405080233247ac84190836408c49c8983055e1db40cf853505ae323c40383bd08220bec0488d98844f060402189a5067e27344e8826d04fe1cb4199816f044e1e7c16d82dd182a10a434e42278086269400f899513a241f4286833f05f2089c1318d9b06c2134433481d304b109fe4e889cd030209b413f87eb0302010c4d2833f05f2098c17d801f132a274483e850d0c5a298470a8e55072a13440e983cc84ff010c4d2801f132a0cfc3cf87a105b60b7416b8c1513063eec3168043134a16fc532819f085109b602189a50dbe09b20c0c043134a1b7c4e689d1003e26541c4818104d509e61c48043134a09b600f899504d70e041bf820f00de0ccc36a4181808626941ce839b067e274400f8995078610044c182d71e56201c75381f30302147c3d3836109a226fc334825988461e8a0c0c403080a24e429a84011306010c4d2825906e20ef40c0819f166e1dc433142598dea393211fc9cf04731fb418942278f4e26fa112c043134a0cfc4e9839f0472089457b87b30c2618441138e2f140615b41ca837114da14847718525071a11f2113c043134a08941cf87b315ee18443098227139a273c3a88043134a2bdc3088613073e1ecc00f89951f76260c5f28263072a01241b084ab113619a412c42278962010c4d2833f0c5a12b472b84a10f3a1e842c586a305f23e84131826c844b089c3d48043134a089c4d98cb115ee18444e58ed50092226c1cc8873072a222c1b0833f140219a411f8df312b21724112825983a61a0c24388c70f46093e16e83cc847f272c2c88043134a0cfc0ec8e27044a0b242394239808626941cf8b5300d2272a113c7ad008606dc4d241b9830a18f41de418580da1f42051cc79104d021e1f384a90cc901ee4e6867113a618f44e687410fa6367c3668b6b15020a3422884ef10ca1072021c1850086274405180870322348403d89bf07860fac03889830a6a0b5c1978df9094a122a0c2c04313a2028c0438191075e06141c0837f037207b40378f0e8373274c5bf89cc830b010c4e880a3075e0e040b7804313a2028c043819113a6348403d87f3137e0ebc0c28441087e0b3c19387a512de37e44e581d9094a129c334826b115106463f983af07e206447b54087939e028c02189d1010e06e410dc3af0fde0fc47b781918fc60c2c0c88a34810f01ec4df8273044e010c4e880a306be104c04382e10f4a272c7e58485051a0ef2103c66914be07642378207006a0d1473e8a7f06c5081e3348a5f03a6076c577846f098212f428c849b08c613a430783630b3d03de07b803e8147265416c8207139619a403d80a2840f010c3d289d08147089c3d1407b8a8e010e051804300f6274c6588ded00d2272c80d8ed503660dc431f8ead113e1f540bf900684070a3425141578daa3b643ca406980d21ea44df410580fa0fa203dc04300f6080c10381050b16162431b863b0b720adc42f4105840e1e74021820300d226fc10d89cd02ae27343d687a91396093c5be810516b1086e0218b4f139d081e021820305ae273c5348b4f1399)) (q (ReplayFast.packedGroup 6 0x3c494b8bdd014900be19f8d25068a25541bb803b064e00bc03b81630b92268c03a9297135e005c00681b9020d01d60178d250ae60cfc1a2895500760ddc193807702c617244d1857f1bf2125c26f845f170e167c2fb81b9015a0bac00681130f4606c40ad86711ef626a2017c0791a4a27ac0fc893d067e0ddc1938075063e27ac1e1802f07fe031c93a407593d60cfc1bb80750166000c06683ff131d03360598003131e04c400682f70b0e1ed41c985dc80f30cfc69289eb068a25541938079098e046c19180cd001e01d41ff80b30006263a066c32713d6349419f834512aa046c03c803b04e20ddc03b857302c617240a289a30afe16fc24b84df08be11fc2448b870b3e01740dc80ad019a00320a2c33f068a25541938d25007608ac1388c72823701e426380cf01ce3284078c57306ee2e5407885c9134501e601d8271045a0ddc16a8fb900f23ac40678b950b8a268c24b85c90a51034e2fa800c80eb27ac19f834512aa039c03b832700ea00bc18f407593d60cfc1a2895501ce0ddc0b780751a4a0c0c19392750266268408d85c9134615fc3d289a70cd2111c0068d49131e2dfc06989a88267128473b8e190e961d3414c411b8d5a131c01d84dd06ee03c42b085730cca003c0cd80e7043e046c0cc40f180761ab409984e300ee125c583816281a71c24764800f07fe0c7a063ce8323421f5a047c98b154e1ec2035c06b047203c404780c7002e07f4209800d0ed205144e382970462034a0a2c28f190205a44e040c7802e00340db89d90432271c0b089770156300432085011e4a37f41a484a50855023e0a2823901e201ac3a88017001a1ae404791630daa139c22d81590bfa005c209800d0ed20a5c0af80d30d5a031a0acc017001a2bdc10c8f26811f08e4078806b0ed205e400b800d0d7205641af808f032a2bdc4ec82192586198433485870bb2177434481a5031d065600b800d0d7219040f3815e82f3005c006806b047203c4209876902f2034c0ca864103cd05e600b800d00d608e407884130ed206ec2c3864103ce086414b8bdd02f200ec2e480cf06a60d320f3c017001a161c3e686b90c12181c66c8ed50cd23b441ca8361011e0f34459814a8377005c006823901e205143a881bb0076172436a86ad03ce148c16141e78a123f5412d41bb95ee0a5a0cac1950432420a0cac62f173614bc4ad414b894a052c418415f8c82161c4ec89770bfe17ec6008bdd0cd20d2425287a3013610ac18b817f204612020acc41302b226748b289d882b3005c006925114e1051600b800d00d608e436f814518c2267469c89d8828b32d40a286df047203c40358017001a056463089d90432262c5ac8587066a19a425a8a5d0f4612940dd82e3077e2f7439183070a360d820acc6df0ea2005c0068fbb0c5a328c630823901e2104c36f87511f7602640ac8fcd0f121e1c03589d916b219a44ff845f21b2137c01d80d282b310040ca8559064a0c7c00781fb06a6088c63380d281e308e40358017001a03c44d389ad05ee19a46a987b505da056452e40f182be01ac3a887691f4a0fc4078862d002e00342c3817982f2276466c8c61188a014c2ec85131616190400f865e82f319a43d182d7131605a663081598dfa05620afc15f0ea23e940358017001a05a41ac897a82d3005c00685870ea23e940358017001a05e4317816882f3262c36389d882d31d4400b800d0bfa17742938a7106d21e8a0afc01705ee4a644d6414b82e61d3a099c6ad086d02566128d2d125901ae3a887070daa139c3b4806b04722d3c3d4801703fa1f3412a800d084e025410c85d880d7057c3d486a7029604cc3838751002e1e943f587e103fa3a4c3f888dd00d6109a0afc7510e0e1b5476c813302be1fc4544415f8ea21c1c36a8ed909ce04cc86987ed02be005c0068f27002e00342c385fd23fd057e00b862f0019052e3a887070daa139c316855502da065c3d290c70f52005c00681fd029617642c0816914fa271a099c70723a9004e09981790026100419281e703f60b140af82170e5a08cc8b48fcb22bd05e620081790649057e2008013063e0b14192823f0426407c0f88d930a86057c0b6423f9de632cc7f641f18802004c00b800d1f7607c4114c11918c107c60f889d882bf153c3ca401382be3b6c2008133064a0a74550811f063e004c00b800d0f9a1ea40fd8c8706a60954114833118c219c40ac415f82be004a0bcc2a502f1057e1c487a9002e4242099c0cf002e2f740064013880204cc1928013192a3d4a009c0131f76136c0af4161802e00344e381fd1d6d057e2008133063e004c7e68fbb047e003c2a7824106fe057c21882170e4a0582120c0131f7608fc007854f080204cc7e68cb302c104ce20080170266004c0bcc4db1f75004e2008233002605e47a94013802e004c02b815f187a3b6a11fc07700ea08fc0c684c4847f08cc6c98fba8467100419281e713be1cb454041d781ce075a0f8c72d02b9058618f832503f60b1480f82130f2a1fea06bd1170b7d034e3b48961135a0d2c00b800d0b0e058410c8b9b0bfe17ec06b85c11876300433280d31616129400f856f167622741dc83bf0cea07c4119423d8eb2003a113c0170019089683d89a6841f069426541f3866e17ec2ef41dd89ea08f20e3c58701d106e62fc89a2831f112c28782828267) (ReplayFast.packedGroup 6 0x8b63d1932d14bd07262bf8e57172a36ec15081c8810315fc040422b826e0172064ca0b019107761de80b707b106865c18cc10e6214ec0c181dc833f0b6c1274125824a39120bac3c71d45008633480210e7605d20ccc2d9031d05d62b6822b0342066433386650bfe0dc40ba40438b7e1294021819b033e2b12115c6f516b9087e0d285ff15b50016002845108710876078800d0283050409e81ec8433276c14a8f2913c1071e4ed89e1038e26320eec1dd14a9047e08f8abc840f03c4006420586ee1f544d741e5852a354a0dec6e101d906b61288204834319a439c8a6e8337060c82a41758c6a0ef20b5c9a700fe1a120afc11300e9054e07886da82830454087c1070da901c6165824708ae01c40a09100800f0cbc00340c981921b5206cc6d520020326078805c811f05ac0e240878212310c1de40778fa2087432f406387c20f8c2044035859e2a5c3f9803480b300ec356906904ee08ba01ac3b700b1001e4f58d23148e018c01a8989059e1aa4003898d044e1fc41fd80730dbe1c6429840738fe20b3c7f88c9f0479001e00380731a46018c01a89890d5227ac16781bd0e5a1e5476c87410daa130a039c07300c600d44c48a4713d61b7c4c580c9011d00d601a80d9000e40dc2b6834513d6104c1138073131617f429e8cb11c5e318433386350df212a2039c7a500c500d60039037068a348c10089eb082609d45dc8abf02a605d401a406380e6043c03b918900c6001c81b8bdb068a348c10089eb064e057c1e1808682bf01dc06cd18904ea1f52043c56d0826022c5dc8abf0336054c0ba843b05561de43bb86f70dea1cfc043408b8c7e18f43e7877724be3a5404580d880ef001c81b8bdb044e057c4c58077043d057e1138073021e31d45ed407380c62f6c5238d2313d60c9c1678073131a01ac3f883fb0986016421e83f107f225ec007875702be3c144c5415f844e327454b87a721ee14ac0af40898c6617f413e407397b6001c81b8a47064e018c4f58d23059e01cc64e898b00060d14658841320363b541b8884d04be38341b0883b01121f5403e8ed307c906260788074811318fc0d9407397b6001c81b832700c627ac69185f700e6066c70686610cce18fc2b0808915be262c76a8cb1036502264f58a47035a17dc69182cf078610bc0448a9715ba43da044c98b178a1f4a039c32700c627ac69182cf18aa10ea031cbdb00c626244f58089075e25ec003903700e6263411387a700ee3faa039c007206e37b4620807307722044103821e80c7018c00387690d5d018e1c48bdb0312043c03189eb075e309433487a30f4e347a0c4cbdb0cd2001c81b89eb0826348c3b482cf0112391c53a8af5190502264c5838913d62d4c26180030f6a1ecc4bd85f70bfa1b7c83f80f1001a04f41bd81ed0db1018e632898a800f018c087800723121cdc0de4063948e348c04487a9064e27ac03187190dbe023a031c7a900f205ac3568085059e0eac3ca87f30aea262c133805d054606b421d83ad00c502264f58d23148e0c9c356803b059e08bc82781e5011105ae04286ad059e0a940c4408981120214151898b06fe0596001897a811302141518ade800f291c691803b13d60c9c00382cf0d5a02143f883fb15c608bc4a28c8301123fc40b287191fc5001e52382270342262c2fe89eb043206b40878d2309622efc5ed80790f5201747f5850d0b0217f45df81cd0c2e166c02483cf111e000c23a859d000e05aa0d0ca470432066c0d0821f8f4e26020d0c1a1044d08661138219015a087c0968fea843f089c69189eb0b9227cc067827517c5086669183270ba22cfa10ac137001903961a180e484270d144b18c6b12bd083e4c58013133907f6038838083f3085416941f1822a056a0c6c18d0649030e0d680c283bb0a240ee41bb828a06ea0f3c4e700e9072e1f5837f11e6405c21e41bb823601720dbd071151e0ef20d8c7f3059e017c1c1419d8fe63d5a05dc60f017506660d2819f048906562528df880ff26ac26789a880871cec39c835b0772326c03f8b590dee1dac021418f8f46161c11340218ada3b8c3b98777055e008424f818f0c6a0eec40a8195041e069c72e9324832b199c83985ff08ed00862b68777055e497c77184bf097639746fa8abf0cce18d431885ff0041063e2b686651ada083a046c587011905e61a28765000625820b9c64d0741039e31780e6819b18e406640d981b20af201fc2d7007d05a616d81ca82c7184c6b841618c7208d20afc5d30c4d00362f9800c82b717bc0064115822a00320acc61b00190516311800c828317a40064137826e003209ec13d001904c630e800c8237188400641138a0a0032083c507001903c627f800c81cf17e425940cd8e6e11ea00cc01905f5031e1fb832881670cfc0ce40a586a20c6a051c3f31d0901e63558e5a80ef17e45c5402f8d5a131a00bc077067e00bc4d08be71cf2005c006874b06e9005e03b833f005e26841a289eb060612846248be7161600343ce858b002e05cc93a8321005901de19f837680eb17b400640358ada06a4426884f102a00d424e84c107fa1c8c39d853e805f0cfc1a289551a4a27ac193803b06ee00bc0a086ad0d5600344d589a70b0e38d42e080cf00ea17241a64075934606e4051402f9a4a27ac19f834512aa0c9c03c81f9005e033c0738ca106ee)))) (q (q (ReplayFast.packedGroup 6 0x4dc10a814f0226011202fc071000a1eec505805f01560854089800e80e300140a2811b141601741238070827f18e457440e981d22702053c0a7131104be28b8dbb136d02de00284130f5a02dc12182fb04c20ea2074c9c301f643fa066c9c11e3a261205acb83036a18b40f340ab800a0ebc1f787cb070204bc50540058f4a0012033c2db05b21e7c32081810776019c3518a6d1ab6070204fc25514d102462c0807b81ce1e8a011c1f709a20e6c4444005813e005c00282270f4e1eb403d85810472008c0dc89a71a7628c42cd80910cd21264216846913563524012823f0021008e0028227002e01ec2c0809f004617e405580b500d60e3c4ea910f0c5a352411d8a68816b089c05585f91462275c08680b50d7216042fc859b0472039c3178abd1c3a352401482830bb102d64eb85810bf2166c11c89d5067a443c6a48a69144208ec72e81271f3a0332011c07b002e001401182268123001411382390b020e3c334862d0f460b6416e85f9032a0cb2011c2390b0217e409680ab1462166c2168b2f0166008c0348090804716042fc859b08d2140411c819f0046211c44a863102f902ce11c818880f71e9c00287cd04aa1e9c640809f000a02cc035813f00f502ce3d38005002e268c4e289c1044e02cc01089c101663204113862f1802087c02184a51b4a0e540cf804a812308e40488ed10315027e00287a70f5a027c0358017044e03a42c080b5134e3fe44c289d70bf202ac0868ea714620eec07ace3309d61e8a05ac0e90472160428080b5037225f4096859b05ae19a424c83791a92004205ac581016903a64c08c8101fd02d676880910f460b5c4c485f901660542048c79f0a0201a4768866d09d2024417e409f800a1e9c3e68255013e443c3d180171ff20b5c4be898704ea3c940c4409f9386260407489c080f735244c9404b99021e8a022c22302d9008e5188044800b008c3d380050f4a27242c085f90b3604b405b89af0156276c1bc8b2f0c5e01162c0859b08d23b441ee8128800b1e9c022802301ea1e94002401d8bf2012a002c0170d7200144d181b9009500163198a790656420411789c1000a36fc5cd866109fa069420a8845106a19a400e87a11aad00762ee809f0f450016840822f138218cc2ff85fb000a1e842eb85d500d207cc1b8816903fe13f2002c5fb0bfe420411789c1065618cc03e8a7906063204323807b0f4620d41b882dd003a0e6c00282b12631012e319858103c600a42cd85d900fa191c22584cc808b1e94011804501ea1e9c3d680070d721da402589af1392276c4c68581025a17e416b80bf016e00642cd842d073611c4240836108b21a1a025c63303d2111c95e40238f4a008c02589a7008a26bc3d386690746268c1818769040a0ddc032404b808a03d401181b70d721da43d387ad016a27244ed899f002e0a540348d9b07160bec05b804b0902095469d40b5808a03d401181b70f4e2a2c1e591ef07a60f544c98017016302c433483a30612076c1dd80b5082106de3848141036e046c10e41b7855a41f41c0838507fe091c007805d0226051410a414f80fe056c0a2805c80471e9c01189af1392276c4c6833505ae3a9c01f402381ea1ae43d38017036e094c61282410046269c4be898f0cd20c346a48c411bda113a011c8c520e22a3c3a683bd0046216c0a741b78f4e005c07a80450392268c4d3897d05ae06dc1f083e303b719a46f683090f4610941de41c981ea01143d3801720e207240db83d307a237b41dd83bd130a02c43348309084a10443d180b583b602d40cf41b78e121f4c3ea872d0c5a043c0f8814501b1008e4bd8997066a19a47a287d50c7a18fc0db851b0776107c01187a3089e3cf2011c7a1119e008a120c28b130108f60a2811b25e100a63058028847716042ec812909da067c423422f8bf218cc03d832b108a04a62c0812883d3268c7c8898081eb1e9407a41c995a6260207ac7a701ea27244ed89e1135e005c058818983121d84335830908461e8c16e84930b3e0bc488141298b3a04a475b40f58c7203d45ba89a881eb18e495886390f4e01143b4910f09a643c45ba8c0f06062d442bf8273172634ec04dd0710f4613ec04d8665034e00b2032c07d0afe0d9c6e08df90f4634ec1de84a305ce0b940e4802d00ca13ec07a86648103310c04041bf889e46020c4cb47047901fe08d8188808b1e9402287a700fe268c4d589a71cf605ae3e88c4d0cd218fc31e87d3162e0c1414682d9094502c6058804c819b3f4c23b925f073613da03fc0451646011439b80450f4e38b403f86b913ae1d2c3a6844720e208ba03fc7a5221e011420787a7019a268c4d489ab134e01fc0b5823b241629543508acd09921a7c1af81bf04ae07a2066c045048a09044fc89d50c723c94066424596fe277211dcdb5135226ac4d3898f050e29546208e970fa60dac11d83bd084a353209ac0b3026a41c45428309077a1044212804c848301143d382851385053e16c838b1d5e2cba002c3bb077a3b44034814f0a7200140cf423f833e0e5211ec76106c108e62c086051ea108d64e1866b138108ce580896284630b5c78e8e330cea0a9c1e642038306080a0d5c3bd07720dc410881aa845f0ef443283bb0cd215fc76887a30302067c23484550d0a144c27941f78a3a147c5c341c1838207da0d0c3090341) (q (ReplayFast.packedGroup 6 0x440058709000a0ebc0a0819d047a0e12008c019044e00f4003801b000a104c3d6803f13b626344bc82551392278416b81d9058e34ec3358010807f006c01e8019044e001c00284130f5a000401f89c112da012c4e1403f807a0064113803f13aa26147f986390afe2e5409080cd1e8a114c1be80df021212ba01fc0070036011401f804d031101164c38639010100fe75081d9039d00460088686806b18f43a387d08033011c01e80050b0e00640c8806b238500662c3803d000e18bc01a89db131a272416b85f9170e00645b680451c3a3d6c70a835f065900d62c38047007a001401a835f075e00fc384819d0bee3dd201fc03f003a270a01fc0070036001420987ad007e27044b6804b930208d416b920f078236c201fc6330fa21d1c03e8a790bf2160409683e91d6e17640f1837d012613b4257403d8f4a001402387f3007e00f41d783eb11ee02ac03d835116ca124422082cd049900f601e803f000a011c3f983030036012c1fb90bb0f4e3e9406385870e5a1d5c0b7910f014a01fc3d1831905ba20c47e58a6b05fd012e10c801b000a104c31780011332161c5fc87d50e921d1c0cd84a2807b00fc023801b044e00f4005403f800a011c00d87a700d61c2401f804507d623dc055806f1e1e07b4104818c808b161c01a89db13920a542fc8b6d017e19f424c4035803600142098001006a264a01fc04700d6006c0db800b8002002a01ec0050fe60ebc1f588f700f604dc09e8351152e06bc0ce8441059a06ea00dc7a5008e006c01e803f008a161c002804b0322470a025c03d008e006c01f81c7008b00143f987a700d61c244e485f90c5e29445c9808f137900fe01e801b044e0c3c4c687a7000e272402289e117ea00fa022c2270f4e2724022899f007e07d41eb8a94807b006c0238005059e0d3c043804b0b0e00f48878047016a0792043c0050fe60e3c1fb8c7b018d00f600282cf0fe61e9c03580b7139207b42fc83f5007a08ca025c047016a006c113830f133e1e9c3348166806b190c2fc8a7903c601f409483e9108a021a00dc035012a443c00d800500961e9c2c380fb0f46111c7fc404b8b0e012a01ac095221e006c3e680470f4e00d405186ad1d3d028e00283af059e1fcc0d88a970f8a085409b8ae503f900d6612800b006a1e8a04ac0050f4e1ae400d80950b0e012c00e80fa80973094696804a812b006c3d38045001600d402280470016006c0028c250f4e1c2416787f301461ab4556808f14ea1f2c2fb809507b623c2051c7a30cd218e4956403595b2347a00dc0470f4e02ec00d87cd16461dfc223871c80371f34002803516461dfc00d871d0e8215fc0974035800a028c1a782cf0fe61ab4556838314ea00d456f844506ba2d946568ae501a502ee0238005069e0b3c3f980b703da0fd40c38442816f1c2400282cf0fe61e5c0e28ed91e1d02d6002834f075e0fac56f407b800a0ebc0e5404b930a0b444cb40478f4a01ec00280470fde012c1fb87e304960c2c5ef407b80f60014023804b17be1fbc1fb87e30aba1cb411387cd0f4e2ccc0e88255014a057403fc9c1214a256a03dc047009600143f7834f00bf0fdc285404b808e089c025898905ae275c33487a714b22712025c7a7008e001411387cd0826095410d8c25009601ec6c185f90175011e3d2804680b71cb40684047808e27944ed80b5008e1e9c4e4805f000a016c8c7807f11ee17e408f405b808e27944ed87a71392001402f805b01e6104c05b825501da1b7c05d85f7186e028c007811319d2057a05dc2731c6a19a469d8c791462166c41384690c76050a05bc0f3082608e42fc862f1c6a209a02dc04713b6279405a804712c61e9c4e48d83068a017c4f289db00fe0a5402d80ec816b06f44f0405f808e276c3d389c913ca263416b80f680b702f40888f2c808f1e946358005008e017c1a8805a80bf31ac4af89d7008e001420987ad068a017c4ba92870002076405a89dd221a1bac00887a1016e1e9c4e240b7868a02ec0c440b580fe1e9c1a0405f800a31ac023834f00b7016c4eb866900bd02ae00283eb1ed101fe00283eb11ee32e47b4824900de01fa053c34512b901fe09e8137001e282c02e86d50aba01fa02bc34512ad011e09f804713ae015c4ee866b13120b5c02fc7a70345015e02389d71312001c16b80570f4e01144e28ebb12e9015e2c380a6808f03f40238db71645011e07e805701e6017c1af8005000e011c07480b70155011e003835f0b22032408d8131016a261c54280468237001c39e8e9d008e261a02fc0fd000a0d7c00387a701f6046c02f898682370d7c00287a701f602de542903f188602da07ec0fd130a046c4b8873701a1046e5ff804481fb001c002841301fa1e9c4c0873702d503f602b80fd06be03cc3d38a85207e310c08d80b787720ef443a82d70612109402687a3016e070a08dc96d008f40fc00284130f5a0b5c62181d9180a0ee446d815510ea0ea412e8211008e08343bc8d95097211e207ec045000a0d7c209873d01fa18cc53c807d094605fc5ee4045800a0ebc02240fd800a1e9c6bb80fa819325cc5c18731036a2d143708a850c662da43ef40aba592261a038c98901fa257a02fc6e10ec2068202bc7a718d62f1a022c07100be28fc02b82230616011414d80c880af057c0ad813d001d011600283af00ae) (ReplayFast.packedGroup 6 0x1400940a5800a085a051c005084d02760028102812f00145a04095800a038a049c0050441023e00291b6810f001413d4083800a0942040c005229901fe002923880f7001488b4073800a4b02037c005228d01b600291f280d3001490f404f800a013a030c00519a1015600289de809b00144c5404b800a26b2024c00512c1011e00289c6808b00144f14043800a279a020c005137500e600289d8806700144bb4027800a2672008c6330faa1bf437f85fd0092004444d83bd188605ec036814880231bfc04b4009800a00244ec801113ae009c11380371c5e0e5c1d88849000617f4016cbdd15b6051c55e402780122ca4008c009002201ac8878045031d007e09c87a28023001400489d90022269c864800500122764008915f134e276c3b4863901822bdc3d981631646007c308809d018a1b7c25582630e5a265c4c290750602043c01f8225015a02e2008c005001227644ed8769001618e459191210e82000c4cb87d507860044010c069007e439200fc00513b2276c3bf89d502321f4431f8032801b01a401f928280130014006822700161644334801f004e278c71a8009135a008410f8c010b0e18bc25287a300860b746d280468013001400f802713c619a40068227001616445ee8c0117ce161c320862f019e12943d18ed101ba0b6416b86f5133a262c00482c52585009e006852f044d007e002800d044e01ac114866900710036002800d0206002c2c888d9000a040c334901b1daa32c4041802d02e6012a006c005004e002c2c8801f13ce26bc0018cb120362bdc0d6899f0bee17f401f800d02b6041c0898041001e07440cb81f8808300144f38003133e0e7c1568249131a0e1c1e18122803f0014707866907461da400f89ad20e20ef402a8b7f0b12162c02683d8804f001400580410cd22ae4001801f133e32c480d836100c2094434387b303a6009a030c39911720d841ca86690ed2164435c806f0b0e012c243803f00d205a49418061131901be3d18a6b0296067a00fc6691572406c1d18cb1010618fc75687d502fe007a036c58d0bfa13c42ef406982b21c2c10e401f8ed21994624801e80cb18b40694041800a279c707866907461da45bf8a8b13be01542c385890b1601044ce803f00b2262c62182b7122e2a9202cc41306060fa42fb82072505010670786690746310420683d903a62974344851d0081015633487a31da20b7400289e701ae0d9c214404d8cd20b6c0e9805500d20be452e868902aa05da020c3b5077622c40cf90610e0500f600287a31a920b5c10740398332267400980ff131500de37c9018806b000c4cd4033800a27643d983a50f62184c3088035030a01b40758fd2804f0bb424387a2804b045c00740118b0e009a005c005001600444e38c97044e17f401c4011800a002c00889d92266275c0e6861714621ed40208127072a006c1138b288037160407a40118016004401e801b004a089a00dc005067e05840814011800a002c4f186691c6a00448db8c791da21e8c16e849300dd004600289e30036089c0818135002100963018bbf051d006e18485810bf204b411c80b30a020434518859b02a20de423480251dba0f341c88847112a05f2008c0051682278c4f38fcb0fa6032c3e886691c6a383c0c18545035606fc6d384a28017001400d89c70006264c005804d002d002e002801b138e270400589b119623b543b4801100d6272480d83710066268c838849507a637b41de4033800a271c76a8cb120360dc443883950006264c20980fb12da483c7458dd718d200cc204819f03c60be43d78bb0803700143b4801b13b20a3c032830e8037006c005c0050016005c01b89c701ca03ec00c40378016005c01b80e5068a1ab4167895b00b201944ed87f107f601ca032c005089a276201bc0050016005c00380e5068a1ab4167803700d61fc41378389209e25344b08b5312b900de0058017000e00dc00580510c1a3cba028c60d05d602a201bc0050606104c4f38669222e46dc08487d51a92383c1b384a28017001400589c7138212c43b4801100d6272476a901b19620dc401b89a320e212541e9846515620ef201bc005138e32c480d8ed506e221c41ca88150006264c20980fb12da483c6eb8e8b006e37b40d9863f068d002e00287690016276489986170f6a05343d883a50d7209a4255400b800a002c113806b0b0208a43a287a305ae01ec009898a8017002c01e800513ce26b454f90710161002e3b48065044e01ac2c0910f0f46089c0358051000a16044ef85f91da21d8411c800b0b35019601e806480a31e7c3d0805080cb00144f386690612383c03281db0f46418431f8ead03c6108c728860f06c10196209806480f7001416c899d025a046417787b280cb001416b87a10f3e01444f391170faa0424032406f85d21a2202cc2cf06aa0162028c3090f463b5430b8170809b03ec072404b8b12162c023c04906c2223c1df8473251d00b670783a31daa1e8c768836705ae0b7421481b30b8614e401681d906860142022c0051ff20b640098996807f04dc65a8140803700fc334801b0afe3b4201fc005236e26ec11b8669045900f6184866900373b5430b903303260d8200cc0031325004600289c70232270411a8db112da077c66a839f132603ec4d1400b9462124a002c7a50f4e011c00d8019044e))) (q (q (ReplayFast.packedGroup 6 0xc6588e2f001e3182005c007044e0014005800100e1002e0038227000217f40018053196231843da83890016003e37c8361108600b2005c2270bfa00d408f8aa0800f000400282130002027463580090002104c1ab87d102c21ea47164005800e002c01980e5000a013416b81ef23920c440bf800d044e161c320801e800b001c0058351000a089c1fb800f00a9001600080050017104c003800b01e6004400982270bfa0082009c0f30022089c2fe8d23001219ec000898912ea0b5c0ea87b1194e0d5c037865f0a3212aa008c001013a31ac6918001131225d416b81ef2392075465383e307c20aa41fe83bd01b60dc2005c007001600441a8801315fe02640fd4011800e002c1fb822706a2021c007c0990ba24122005c00701ca000404e800b01e6104c0078c6b000201cc1ab827c801f03cc209808918d60004004835724161f4439680148017000404e881b000f002c00380090cf6003c1138019009a0b5c00887a9012203ea00dc6031462006a00cc00f044e03cc20985fd003200861cb80530c5e24945ee4019801e089c00c800b000e002414787a901f5006600780118032089a007c00b000e002410080f30002104c04e800f0022025c022804d14e60b5c1f183e10fa218f43d483bd0116323c07d865714622c5c33983d88023104c079800b001e000404e80290016001c055400f80020274007806d14e60112007cc250002027400381650006266c39b8a73194e368c717806280170d540008011044e0fdc00c80131812422461b802b0666003c3f585030daa1b7c010800b01f6403401840198032009c16c85870f4619a401c80e7003b1ea402340198002007403286ab00761ea408e8018803b000c080899680230034008835f003a000404e830301e6104c0448b230e5a103c7018015052203ec30683e880230074000801101390076000809d060603cc209800b001a000c05891491c0618e4591920b00fa09f439680590bee04f408a810700c2117403a855902d900561f58c57048e00543888159091a03c406a8532802b08ac941400d8002001604e809700f61f42000c001002e00140008007064e1fc402f40058002005c1a28005001a258c000801516fe029a00ac63900020d1402480e50d520b3c38387a900ae183403b400d800a000400b80070f520054012801d01ca0d14181800d01f6113403d8041011e2c2a012c001000e005c0728005002a1c1c35482cf00ba055a008c7a9002100560008007002e00143d48015004a007602189c904aa00744f040258002001c00b8005002a02b400080e5000e00bc00b800500f20054126803b0f521aa43b4802507d603ec147837f1ea641fc09e813b0229009600080190006266489b801d80a229a200ac7a90ed2005402189c900d6016a00ac70701ca1aa4167894d0076021403c87a90106011c00e835f004a17e400a401d808e1ae40f0801d009d020e3d480e50ed2004407d806b851e00961f58707004a017661b81ec8023104c008404f82a62d2402e81070056030a008c00301650036027808c800b00040728345002e001c005800d00d6258c024895b0c7219a43ea80af0786001462280110231003604989db008626f4334800317ce02bc4cf800d0105024e1a28303011a024c8958119221e02ba046c07b011a0102049c00308260c0c04980b10019024e31c8991011b05cc099406b8d5a03ba02ac093044d0006046800100d6089c2c3809b009a3db402a409b8ed2002433d8001044e01bc2fe862f0b0e318462280530bb2144c255408d800201ac113808d012701542c3867100790236000806b0026089c043c003133201be317808c80cb000c18e405b8142010a027c003225100fe57b8161014500a60b080fa802b104c181803f0b020522000c0ab000200543488042802b1da4004867b015600a4000c04f0156002433d8769082600044e48043010e25e48c786170f621ed41328389024e026c4f0801514d235d421a83710846102c4388eb2800302ac02780010126104c004809f00de00cc6f680a90d721c1c032801d009a0b5c8e483c300b6009204fc0ab009e0004049841302c1024e20980090ed2011c4c9896d196204ac6f689c3012626048f08f451886075442f83b906c20aec425861104161ec483980f90351024e2098303016200fa027c0ab001219ec02789c90086021c6f58af7133e26bc30b80930f6a09941c481270136027c4f0409b8ed21ae425585190a3a197c2cd862d0b0202da027c769001202ac05a867b005302e4226804b153e37b403d808f009e2b4c6fc8b930fa200a434a809a8173011c4d180a321ea32c46f6839f01822a7c8388611077212ac419905104c6069c5eb40198032011a01fc70707d600fa05ac0ab016a03ec167841300121aa405d80b90d721c1c00e80bd00f6013c0268a8b00fa0c1c0f540bd8c1a1ed403b83890c5a02da05dc0ab016a03ec209800900ca02e60b080ac80cb0fac35c8707003a00fe012803f0e5a4a0c3e880f100c9009636b86d501b2043c1248113075a009205bc03f01a6044c0fe40b5882602ac05982d9000601ec6b080468167264c0b080268153015460180a8816318cc2fe810514f102b603d8b7500a902ae3d480088153299c5ba820316c100860308d0680231ba41af8413004218cc6f6807d0021001600281788027) (ReplayFast.packedGroup 3 0x4c1c5839b004e1004052872d0666075c0b78069000a042a009c001001e01140068007044e002c02382390c8216040088003002e002435c867b06061f34009802708020294396833302de042c011879f182a019a009c007044e1604001801705b2352409281751c660bec33a81dc8023001c0008095010201fc34c803c801f003400390c9044d00360018007002e00241138001009626ac01b8e2f072e0e543d489a303720a4c5b682ef0035001e000809d001a001c005c003002e02aa003c003000200fc591860d1c59001628e84d08007000c0028049068a002400382271b060072003c00d0007001c11385fd0016)) (q (ReplayFast.packedGroup 1 0x89c006800b001e011c026858105ae3a9c32080e104620eea000c007044e00040018017001219ec006800b001e0114023858100221ae401886410472) (ReplayFast.packedGroup 0 0x400189eb000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2307197 : (runProg 6 (evenMask 217) (s2307197,get4 s2307197 0) p2307197).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1719 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h2 h26 h43 h48 h51 h52 h58 h59 h60 h61 h64 h81 h90 h107 h112 h122 h125 h188
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u44 := (R u60 (R u48 (R u43 Z2229 43) 48) 60)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2307197 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3319,(R u1 Z10 1),(R u1 Z10 1)⟩,Z951,Z1573,Z2334⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3610,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1116 7),Z1724,Z2551⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3957,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),Z1889,Z2776⟩,⟨⟨(R u7 Z704 7),Z4066,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1477 u89 89) u125 125),(R u57 Z2070 57),Z2892⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3376,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z994,(R (R Z1613 u64 64) u160 160),Z2363⟩,⟨⟨(R u1 Z386 1),Z3696,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1152 71),(R u51 (R u43 Z1754 43) 51),(R (R (R u51 Z2617 51) u52 52) u179 179)⟩,⟨⟨Z586,Z3982,Z586,Z586⟩,(R (R Z1372 u89 89) u123 123),(R u70 Z1935 70),Z2794⟩,⟨⟨Z751,Z4090,Z751,Z751⟩,Z1496,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z190,Z3427,Z190,Z190⟩,(R Z1028 u5 5),Z1637,(R u43 Z2393 43)⟩,⟨⟨(R Z443 u2 2),Z3868,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1193,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2707⟩,⟨⟨(R Z627 u69 69),Z4006,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u26 Z1389 26),(R u7 Z1973 7),(R u51 Z2817 51)⟩,⟨⟨(R u1 Z806 1),Z4116,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1533 u90 90),(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z3198⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3505,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1074 6),Z1695,(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176)⟩,⟨⟨(R u43 Z493 43),Z3936,(R u43 Z493 43),(R u43 Z493 43)⟩,(R u57 Z1231 57),Z1849,Z2754⟩,⟨⟨(R u70 Z668 70),Z4030,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1429,Z2011,(R Z2854 u115 115)⟩,⟨⟨(R (R Z892 u81 81) u90 90),Z4161,(R (R Z892 u81 81) u90 90),(R (R Z892 u81 81) u90 90)⟩,Z1552,(R (R Z2301 u61 61) u173 173),(R (R Z3258 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3323,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R (R Z975 u52 52) u148 148),Z1579,Z2339⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3633,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1124 7),Z1731,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z558,Z3965,Z558,Z558⟩,Z1336,(R Z1900 u69 69),Z2781⟩,⟨⟨(R u71 Z720 71),Z4073,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1481,(R u57 (R u43 Z2078 43) 57),Z2899⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3384,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1000,Z1620,(R Z2379 u112 112)⟩,⟨⟨(R u65 Z405 65),Z3810,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1158,Z1773,Z2686⟩,⟨⟨(R Z601 u5 5),Z3988,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u26 Z1376 26),(R u70 Z1944 70),Z2804⟩,⟨⟨Z760,Z4097,Z760,Z760⟩,Z1505,(R u122 Z2157 122),(R u122 (R u121 Z2980 121) 122)⟩⟩,⟨⟨⟨(R u6 (R (R Z264 u2 2) u5 5) 6),Z3446,(R u6 (R (R Z264 u2 2) u5 5) 6),(R u6 (R (R Z264 u2 2) u5 5) 6)⟩,Z1045,(R u1 Z1644 1),Z2398⟩,⟨⟨Z460,Z3902,Z460,Z460⟩,Z1200,Z1831,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u6 Z638 6),Z4012,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u60 Z1393 60),(R u7 Z1978 7),Z2821⟩,⟨⟨Z845,Z4122,Z845,Z845⟩,Z1537,Z2264,(R u122 Z3203 122)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3521,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1086 70),Z1701,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z512,Z3942,Z512,Z512⟩,(R u26 Z1271 26),Z1858,Z2758⟩,⟨⟨(R u70 Z677 70),Z4035,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1434,(R u48 Z2022 48),Z2859⟩,⟨Z900,Z1560,Z2311,(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3351,(R u65 Z27 65),(R u65 Z27 65)⟩,Z981,Z1586,(R u48 Z2343 48)⟩,⟨⟨(R u1 Z370 1),Z3661,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1130 7),Z1743,(R u122 Z2581 122)⟩,⟨⟨Z563,Z3971,Z563,Z563⟩,(R (R Z1346 u59 59) u155 155),(R u6 Z1914 6),Z2785⟩,⟨⟨(R u71 Z727 71),Z4078,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u26 Z1486 26),Z2117,Z2906⟩⟩,⟨⟨⟨Z141,Z3390,Z141,Z141⟩,Z1004,Z1626,(R u48 Z2384 48)⟩,⟨⟨Z425,Z3817,Z425,Z425⟩,Z1174,Z1799,(R (R Z2695 u115 115) u124 124)⟩,⟨⟨Z610,Z3992,Z610,Z610⟩,Z1380,(R u70 Z1951 70),Z2808⟩,⟨⟨(R Z789 u112 112),Z4102,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1516,(R u122 Z2162 122),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3472,(R u70 Z274 70),(R u70 Z274 70)⟩,(R (R Z1056 u69 69) u81 81),(R u1 Z1653 1),Z2424⟩,⟨⟨Z477,Z3912,Z477,Z477⟩,Z1210,Z1838,Z2736⟩,⟨⟨(R u6 Z647 6),Z4017,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1407,(R u71 Z1994 71),Z2834⟩,⟨⟨Z852,Z4138,Z852,Z852⟩,Z1541,(R (R Z2275 u112 112) u124 124),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3546,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1095 70),Z1710,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R Z526 u107 107),Z3949,(R Z526 u107 107),(R Z526 u107 107)⟩,(R u26 Z1277 26),(R Z1875 u5 5),Z2762⟩,⟨⟨(R u7 Z688 7),Z4041,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1451 u61 61) u157 157),Z2038,Z2875⟩,⟨(R u51 Z911 51),Z1564,(R Z2326 u125 125),Z3299⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3359,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z986,(R (R Z1609 u64 64) u160 160),Z2354⟩,⟨⟨(R u1 Z379 1),Z3668,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1144 71),(R u43 Z1748 43),(R u51 Z2610 51)⟩,⟨⟨Z577,Z3977,Z577,Z577⟩,Z1354,(R u6 Z1921 6),Z2790⟩,⟨⟨Z735,Z4085,Z735,Z735⟩,Z1491,Z2135,Z2910⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3417,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1019,Z1633,(R u48 (R u43 Z2388 43) 48)⟩,⟨⟨(R u26 Z433 26),Z3824,(R u26 Z433 26),(R u26 Z433 26)⟩,Z1186,Z1812,Z2700⟩,⟨⟨Z618,Z3998,Z618,Z618⟩,(R u60 Z1385 60),(R u7 Z1965 7),(R u51 Z2812 51)⟩,⟨⟨(R u1 Z798 1),Z4109,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1528 u90 90),(R u43 Z2183 43),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3495,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1067 6),(R u65 Z1673 65),(R u48 Z2439 48)⟩,⟨⟨(R u43 Z484 43),Z3922,(R u43 Z484 43),(R u43 Z484 43)⟩,(R u57 (R u26 Z1223 26) 57),Z1843,(R Z2750 u125 125)⟩,⟨⟨(R u6 Z653 6),Z4023,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1424 u90 90) u124 124),(R u71 Z2002 71),Z2841⟩,⟨⟨(R u26 Z860 26),Z4151,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1546,(R (R Z2297 u61 61) u173 173),Z3245⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3603,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1103 70),(R Z1719 u2 2),(R u57 Z2506 57)⟩,⟨⟨Z532,Z3953,Z532,Z532⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),Z1881,Z2767⟩,⟨⟨(R u7 Z697 7),Z4047,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1457,(R Z2061 u112 112),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z929,Z1569,(R u48 Z2330 48),(R (R Z3315 u112 112) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3320,(R u1 Z15 1),(R u1 Z15 1)⟩,Z952,Z1575,Z2335⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3611,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1118 7),Z1725,Z2560⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3958,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1322,Z1890,Z2777⟩,⟨⟨(R u7 Z706 7),Z4068,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1478 u125 125),(R u57 Z2072 57),Z2893⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3378,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z996,Z1614,Z2365⟩,⟨⟨(R Z391 u137 137),Z3746,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u71 Z1153 71),(R u51 Z1758 51),(R (R (R (R u51 Z2618 51) u52 52) u59 59) u179 179)⟩,⟨⟨Z590,Z3985,Z590,Z590⟩,(R Z1373 u123 123),(R u70 Z1938 70),Z2800⟩,⟨⟨(R u48 Z752 48),Z4091,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1497,Z2154,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3441,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1032,Z1638,(R u43 Z2394 43)⟩,⟨⟨Z448,Z3897,Z448,Z448⟩,Z1194,Z1828,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R Z628 u69 69),Z4007,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u60 (R u26 Z1390 26) 60),(R u7 Z1974 7),(R u51 Z2818 51)⟩,⟨⟨(R u1 Z808 1),Z4118,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1534,(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z3200⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3506,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1076 6),Z1696,(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨Z495,Z3938,Z495,Z495⟩,(R u57 Z1232 57),Z1850,Z2755⟩,⟨⟨(R u70 Z670 70),Z4031,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1430,Z2014,(R Z2855 u115 115)⟩,⟨⟨(R (R Z895 u81 81) u90 90),Z4163,(R (R Z895 u81 81) u90 90),(R (R Z895 u81 81) u90 90)⟩,Z1553,(R (R Z2302 u61 61) u173 173),(R (R Z3259 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3325,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z976 u52 52) u148 148),Z1581,(R u48 Z2340 48)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3635,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1126 7),Z1733,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z559,Z3966,Z559,Z559⟩,Z1339,(R Z1901 u69 69),Z2782⟩,⟨⟨(R u71 Z721 71),Z4075,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u26 Z1482 26),(R u57 (R u43 Z2080 43) 57),Z2900⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3385,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1001,Z1621,(R Z2381 u112 112)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3811,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1163,(R (R Z1796 u107 107) u115 115),Z2689⟩,⟨⟨(R Z602 u5 5),Z3989,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u26 Z1377 26),(R u70 Z1946 70),Z2805⟩,⟨⟨Z771,Z4098,Z771,Z771⟩,Z1509,(R u122 Z2159 122),(R (R u122 (R Z2998 u90 90) 122) u124 124)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3469,(R u70 Z271 70),(R u70 Z271 70)⟩,(R (R Z1051 u69 69) u81 81),(R u1 Z1647 1),(R u43 Z2399 43)⟩,⟨⟨(R Z468 u90 90),Z3904,(R Z468 u90 90),(R Z468 u90 90)⟩,Z1202,Z1832,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u6 Z641 6),Z4013,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u60 Z1394 60),(R u71 Z1988 71),(R u51 Z2823 51)⟩,⟨⟨(R u26 Z847 26),Z4133,(R u26 Z847 26),(R u26 Z847 26)⟩,Z1538,(R (R (R Z2270 u107 107) u112 112) u124 124),(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3522,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1089 70),Z1704,(R u57 Z2493 57)⟩,⟨⟨(R Z522 u107 107),Z3944,(R Z522 u107 107),(R Z522 u107 107)⟩,(R u26 Z1272 26),Z1860,Z2759⟩,⟨⟨(R u70 Z679 70),Z4036,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1439,(R u48 Z2025 48),Z2862⟩,⟨(R u51 Z902 51),Z1561,Z2317,(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3352,(R u65 Z32 65),(R u65 Z32 65)⟩,Z982,Z1587,(R u48 Z2345 48)⟩,⟨⟨(R u1 Z373 1),Z3663,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1132 u151 151),Z1744,(R Z2590 u113 113)⟩,⟨⟨Z574,Z3972,Z574,Z574⟩,(R (R Z1347 u59 59) u155 155),(R u6 Z1915 6),Z2786⟩,⟨⟨(R u71 Z729 71),Z4079,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u26 Z1487 26),Z2122,Z2907⟩⟩,⟨⟨⟨Z161,Z3412,Z161,Z161⟩,Z1005,Z1627,(R u48 Z2385 48)⟩,⟨⟨(R u26 Z427 26),Z3818,(R u26 Z427 26),(R u26 Z427 26)⟩,Z1178,Z1800,(R (R Z2697 u115 115) u124 124)⟩,⟨⟨Z612,Z3993,Z612,Z612⟩,Z1381,Z1952,Z2809⟩,⟨⟨(R Z790 u112 112),Z4104,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1517,(R u122 Z2163 122),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3488,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1057,(R u1 Z1656 1),(R (R Z2430 u107 107) u112 112)⟩,⟨⟨(R u43 Z478 43),Z3914,(R u43 Z478 43),(R u43 Z478 43)⟩,Z1212,Z1839,Z2742⟩,⟨⟨(R u6 Z648 6),Z4018,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1409,(R u71 Z1997 71),Z2835⟩,⟨⟨(R u26 Z854 26),Z4139,(R u26 Z854 26),(R u26 Z854 26)⟩,Z1543,Z2276,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3550,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1097 70),(R Z1715 u2 2),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z527,Z3950,Z527,Z527⟩,(R u26 Z1280 26),(R Z1876 u5 5),Z2764⟩,⟨⟨(R u7 Z691 7),Z4043,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1453 u61 61) u157 157),Z2043,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u51 Z913 51),Z1565,(R (R Z2327 u105 105) u125 125),Z3305⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3372,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z987,(R (R Z1610 u64 64) u160 160),Z2360⟩,⟨⟨(R u1 Z382 1),Z3670,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1146 71),(R u51 Z1749 51),(R u51 Z2613 51)⟩,⟨⟨Z578,Z3978,Z578,Z578⟩,Z1365,(R u6 Z1923 6),Z2791⟩,⟨⟨Z739,Z4086,Z739,Z739⟩,(R u26 Z1492 26),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2911⟩⟩,⟨⟨⟨Z187,Z3422,Z187,Z187⟩,Z1022,Z1634,(R u48 (R u43 Z2389 43) 48)⟩,⟨⟨Z434,Z3825,Z434,Z434⟩,Z1187,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2701⟩,⟨⟨Z619,Z4001,Z619,Z619⟩,(R u26 Z1386 26),(R u7 Z1967 7),(R u51 Z2813 51)⟩,⟨⟨(R u1 Z800 1),Z4111,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1529 u90 90),(R u43 Z2185 43),(R u122 Z3195 122)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3498,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1069 6),(R u65 Z1679 65),(R u48 Z2444 48)⟩,⟨⟨Z486,Z3926,Z486,Z486⟩,(R u57 (R u26 Z1225 26) 57),Z1846,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u70 Z661 70),Z4025,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1425 u90 90) u124 124),(R u71 Z2003 71),Z2846⟩,⟨⟨(R u26 Z863 26),Z4152,(R u26 Z863 26),(R u26 Z863 26)⟩,Z1547,(R Z2298 u173 173),Z3246⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3606,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1105,Z1720,Z2541⟩,⟨⟨Z538,Z3954,Z538,Z538⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),Z1883,Z2768⟩,⟨⟨(R u7 Z700 7),Z4063,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1462,(R Z2062 u112 112),Z2886⟩,⟨(R (R Z947 u81 81) u115 115),Z1570,(R u48 Z2331 48),(R (R Z3316 u112 112) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3321,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z972 u148 148),Z1576,Z2336⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3613,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1120 7),Z1727,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z556,Z3961,Z556,Z556⟩,Z1333,Z1892,Z2778⟩,⟨⟨(R u71 Z714 71),Z4070,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1479 u89 89) u125 125),(R u57 Z2074 57),Z2894⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3380,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z998,Z1615,Z2374⟩,⟨⟨(R u65 Z396 65),Z3749,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1155 71),(R u51 (R u43 Z1760 43) 51),(R (R (R (R u51 Z2619 51) u52 52) u59 59) u179 179)⟩,⟨⟨Z596,Z3986,Z596,Z596⟩,(R (R Z1374 u89 89) u123 123),(R u70 Z1940 70),Z2801⟩,⟨⟨(R u48 Z755 48),Z4093,(R u48 Z755 48),(R u48 Z755 48)⟩,(R u26 Z1499 26),(R u122 Z2155 122),(R u122 (R u121 Z2977 121) 122)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3443,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1034,Z1639,(R u43 Z2395 43)⟩,⟨⟨Z451,Z3898,Z451,Z451⟩,Z1196,Z1829,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z633,Z4008,Z633,Z633⟩,(R u60 (R u26 Z1391 26) 60),(R u7 Z1976 7),(R u51 Z2819 51)⟩,⟨⟨(R u1 Z811 1),Z4119,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1535,(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),(R u122 Z3201 122)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3517,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u6 Z1077 6),Z1698,(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z503,Z3940,Z503,Z503⟩,(R u57 Z1234 57),Z1851,Z2756⟩,⟨⟨(R u70 Z673 70),Z4033,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1431,(R u48 Z2016 48),(R Z2857 u115 115)⟩,⟨⟨(R (R Z896 u81 81) u90 90),Z4164,(R (R Z896 u81 81) u90 90),(R (R Z896 u81 81) u90 90)⟩,Z1555,Z2304,(R (R Z3260 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3327,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z977 u52 52) u148 148),Z1584,(R u48 Z2341 48)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3639,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1127 7),Z1736,(R u122 Z2578 122)⟩,⟨⟨Z560,Z3969,Z560,Z560⟩,(R (R Z1344 u59 59) u155 155),Z1905,Z2783⟩,⟨⟨(R u71 Z723 71),Z4076,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1483,(R u57 Z2081 57),Z2902⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3386,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1002,Z1622,Z2382⟩,⟨⟨Z421,Z3813,Z421,Z421⟩,Z1170,(R (R Z1797 u107 107) u115 115),Z2692⟩,⟨⟨(R Z604 u5 5),Z3990,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u26 Z1378 26),(R u70 Z1947 70),Z2806⟩,⟨⟨Z777,Z4100,Z777,Z777⟩,Z1510,(R u122 Z2160 122),Z3158⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3470,(R u70 Z272 70),(R u70 Z272 70)⟩,(R (R Z1053 u69 69) u81 81),(R u1 Z1649 1),(R u43 Z2401 43)⟩,⟨⟨(R Z472 u90 90),Z3906,(R Z472 u90 90),(R Z472 u90 90)⟩,Z1204,Z1834,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u6 Z642 6),Z4014,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u60 Z1395 60),(R u71 Z1991 71),(R u51 Z2824 51)⟩,⟨⟨Z849,Z4135,Z849,Z849⟩,Z1539,(R (R (R Z2272 u107 107) u112 112) u124 124),Z3211⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3524,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1091 70),Z1705,(R u57 Z2496 57)⟩,⟨⟨(R Z524 u107 107),Z3945,(R Z524 u107 107),(R Z524 u107 107)⟩,(R u26 Z1274 26),Z1869,Z2760⟩,⟨⟨Z682,Z4037,Z682,Z682⟩,(R Z1449 u157 157),(R u48 Z2028 48),Z2863⟩,⟨(R u51 Z905 51),Z1562,(R (R Z2323 u105 105) u125 125),Z3292⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3353,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z983,Z1590,Z2346⟩,⟨⟨(R u1 Z376 1),Z3665,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1139 71),Z1745,(R u51 Z2606 51)⟩,⟨⟨Z575,Z3975,Z575,Z575⟩,(R (R Z1348 u59 59) u155 155),(R u6 Z1918 6),Z2787⟩,⟨⟨(R u71 Z730 71),Z4081,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u26 Z1488 26),Z2124,Z2908⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3413,(R Z162 u2 2),(R Z162 u2 2)⟩,Z1011,Z1628,(R u48 Z2386 48)⟩,⟨⟨Z428,Z3820,Z428,Z428⟩,Z1181,Z1803,(R (R Z2698 u115 115) u124 124)⟩,⟨⟨Z613,Z3994,Z613,Z613⟩,(R u60 Z1382 60),Z1958,Z2810⟩,⟨⟨(R Z791 u112 112),Z4106,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1522,(R Z2165 u105 105),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3489,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1060 6),(R Z1661 u161 161),(R (R Z2433 u107 107) u112 112)⟩,⟨⟨Z480,Z3916,Z480,Z480⟩,Z1213,Z1841,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u6 Z650 6),Z4019,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1418,(R u71 Z1999 71),Z2836⟩,⟨⟨(R u26 Z856 26),Z4148,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1544,Z2281,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3598,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1100 70),(R Z1716 u2 2),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z528,Z3951,Z528,Z528⟩,(R u26 Z1281 26),Z1879,Z2765⟩,⟨⟨(R u7 Z694 7),Z4044,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1454 u61 61) u157 157),Z2049,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u51 Z916 51),Z1566,(R (R Z2328 u105 105) u125 125),(R (R Z3311 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3373,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z992,(R (R Z1611 u64 64) u160 160),Z2361⟩,⟨⟨(R u1 Z383 1),Z3689,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1148 71),(R u43 Z1751 43),(R (R (R (R u51 Z2615 51) u52 52) u59 59) u179 179)⟩,⟨⟨Z579,Z3980,Z579,Z579⟩,(R (R Z1370 u89 89) u123 123),(R u6 Z1924 6),Z2792⟩,⟨⟨(R u48 Z746 48),Z4088,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u26 Z1493 26),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z188,Z3424,Z188,Z188⟩,(R Z1025 u5 5),Z1635,(R u48 Z2390 48)⟩,⟨⟨(R u26 Z437 26),Z3854,(R u26 Z437 26),(R u26 Z437 26)⟩,Z1189,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2704⟩,⟨⟨Z622,Z4002,Z622,Z622⟩,(R u26 Z1387 26),(R u7 Z1968 7),Z2814⟩,⟨⟨(R u1 Z802 1),Z4112,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1530 u90 90),(R u43 Z2188 43),(R u122 Z3196 122)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3500,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1071 6),(R (R Z1687 u105 105) u113 113),(R u48 Z2450 48)⟩,⟨⟨(R u43 Z487 43),Z3930,(R u43 Z487 43),(R u43 Z487 43)⟩,(R u57 (R u26 Z1226 26) 57),Z1847,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u70 Z664 70),Z4027,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1427 u90 90) u124 124),(R u71 Z2004 71),Z2847⟩,⟨⟨(R Z868 u2 2),Z4158,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1549,(R (R Z2299 u61 61) u173 173),Z3247⟩⟩,⟨⟨⟨Z315,Z3608,Z315,Z315⟩,Z1110,Z1721,Z2547⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3955,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R (R (R u26 Z1293 26) u58 58) u154 154),Z1884,Z2770⟩,⟨⟨(R u7 Z701 7),Z4064,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1468,(R Z2063 u112 112),Z2887⟩,⟨(R (R Z948 u81 81) u115 115),Z1571,(R u48 Z2332 48),Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3322,(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R Z973 u52 52) u148 148),Z1578,Z2337⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3632,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1122 7),Z1730,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z557,Z3962,Z557,Z557⟩,Z1334,Z1895,Z2780⟩,⟨⟨(R u71 Z717 71),Z4072,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1480 u89 89) u125 125),(R u57 (R u43 Z2076 43) 57),Z2896⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3382,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z999,Z1617,(R Z2377 u112 112)⟩,⟨⟨(R u65 Z399 65),Z3756,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1156 71),(R u51 (R u43 Z1763 43) 51),Z2685⟩,⟨⟨Z599,Z3987,Z599,Z599⟩,Z1375,(R u70 Z1941 70),Z2802⟩,⟨⟨(R u48 Z758 48),Z4095,(R u48 Z758 48),(R u48 Z758 48)⟩,(R u26 Z1500 26),Z2156,(R u122 (R u121 Z2978 121) 122)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3445,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1039,Z1640,Z2396⟩,⟨⟨Z454,Z3901,Z454,Z454⟩,Z1198,Z1830,(R Z2723 u181 181)⟩,⟨⟨(R u6 Z635 6),Z4011,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1392,(R u7 Z1977 7),Z2820⟩,⟨⟨(R Z814 u145 145),Z4121,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1536,(R (R (R u43 Z2196 43) u59 59) u171 171),(R u122 Z3202 122)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3519,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1079 u150 150),Z1699,(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z506,Z3941,Z506,Z506⟩,(R u57 Z1235 57),Z1852,Z2757⟩,⟨⟨(R u70 Z676 70),Z4034,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1433,(R u48 Z2019 48),(R Z2858 u115 115)⟩,⟨⟨Z898,Z4167,Z898,Z898⟩,Z1558,Z2306,(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3328,(R u65 Z25 65),(R u65 Z25 65)⟩,Z979,Z1585,(R u48 Z2342 48)⟩,⟨⟨Z368,Z3641,Z368,Z368⟩,(R u7 Z1129 7),Z1742,Z2579⟩,⟨⟨Z561,Z3970,Z561,Z561⟩,(R (R Z1345 u59 59) u155 155),(R u6 Z1912 6),Z2784⟩,⟨⟨(R u71 Z726 71),Z4077,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1485,(R u57 Z2083 57),Z2903⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3388,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1003,Z1623,(R u48 (R u43 Z2383 43) 48)⟩,⟨⟨(R u26 Z424 26),Z3816,(R u26 Z424 26),(R u26 Z424 26)⟩,Z1172,(R (R Z1798 u107 107) u115 115),(R (R Z2694 u115 115) u124 124)⟩,⟨⟨Z609,Z3991,Z609,Z609⟩,(R u60 (R u26 Z1379 26) 60),(R u70 Z1949 70),(R u51 Z2807 51)⟩,⟨⟨(R Z787 u112 112),Z4101,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1511,Z2161,Z3178⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3471,(R u70 Z273 70),(R u70 Z273 70)⟩,(R (R Z1055 u69 69) u81 81),(R u1 Z1650 1),Z2422⟩,⟨⟨Z474,Z3910,Z474,Z474⟩,Z1207,Z1837,Z2729⟩,⟨⟨(R u6 Z644 6),Z4015,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1406,(R u71 Z1993 71),Z2830⟩,⟨⟨(R u26 Z850 26),Z4136,(R u26 Z850 26),(R u26 Z850 26)⟩,Z1540,(R (R (R Z2274 u107 107) u112 112) u124 124),Z3231⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3545,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1093 70),Z1707,(R u57 Z2497 57)⟩,⟨⟨(R Z525 u107 107),Z3946,(R Z525 u107 107),(R Z525 u107 107)⟩,(R u26 Z1275 26),(R Z1874 u5 5),Z2761⟩,⟨⟨Z686,Z4039,Z686,Z686⟩,(R (R Z1450 u61 61) u157 157),Z2034,Z2869⟩,⟨(R u51 Z907 51),Z1563,(R (R Z2325 u105 105) u125 125),Z3294⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3355,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z984,Z1595,Z2348⟩,⟨⟨(R u1 Z377 1),Z3666,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1142 71),Z1746,(R u51 Z2607 51)⟩,⟨⟨Z576,Z3976,Z576,Z576⟩,Z1353,(R u6 Z1920 6),Z2788⟩,⟨⟨(R u71 Z732 71),Z4083,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1490,Z2126,Z2909⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3415,(R Z163 u2 2),(R Z163 u2 2)⟩,Z1013,Z1629,(R u48 (R u43 Z2387 43) 48)⟩,⟨⟨(R u26 Z431 26),Z3823,(R u26 Z431 26),(R u26 Z431 26)⟩,Z1184,Z1806,(R Z2699 u124 124)⟩,⟨⟨Z616,Z3997,Z616,Z616⟩,(R u60 Z1384 60),(R u7 Z1962 7),(R u51 Z2811 51)⟩,⟨⟨(R u1 Z795 1),Z4108,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1523,(R u43 Z2181 43),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3491,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1063 6),(R u65 Z1670 65),(R u48 Z2437 48)⟩,⟨⟨(R u43 Z481 43),Z3918,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u57 (R u26 Z1220 26) 57),Z1842,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u6 Z651 6),Z4021,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1423 u90 90) u124 124),(R u71 Z2000 71),Z2840⟩,⟨⟨Z858,Z4149,Z858,Z858⟩,Z1545,Z2283,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3602,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1102 70),(R Z1718 u2 2),(R u57 Z2505 57)⟩,⟨⟨Z529,Z3952,Z529,Z529⟩,(R u26 Z1286 26),Z1880,Z2766⟩,⟨⟨(R u7 Z695 7),Z4046,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1456,(R Z2059 u112 112),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z919,Z1567,Z2329,(R (R Z3313 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3375,Z88,Z88⟩,Z993,(R (R Z1612 u64 64) u160 160),Z2362⟩,⟨⟨(R u1 Z385 1),Z3690,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1150 71),(R u51 Z1752 51),(R (R (R (R u51 Z2616 51) u52 52) u59 59) u179 179)⟩,⟨⟨Z580,Z3981,Z580,Z580⟩,(R (R Z1371 u89 89) u123 123),(R u6 Z1925 6),Z2793⟩,⟨⟨(R u48 Z749 48),Z4089,(R u48 Z749 48),(R u48 Z749 48)⟩,(R u26 Z1494 26),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z189,Z3425,Z189,Z189⟩,(R Z1027 u5 5),Z1636,(R u48 Z2392 48)⟩,⟨⟨(R u26 Z440 26),Z3866,(R u26 Z440 26),(R u26 Z440 26)⟩,Z1190,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2706⟩,⟨⟨Z625,Z4005,Z625,Z625⟩,(R u60 (R u26 Z1388 26) 60),(R u7 Z1971 7),Z2815⟩,⟨⟨(R u1 Z804 1),Z4114,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1532 u90 90),(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),(R u122 Z3197 122)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3501,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u6 Z1073 6),Z1693,(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176)⟩,⟨⟨(R u43 Z490 43),Z3932,(R u43 Z490 43),(R u43 Z490 43)⟩,(R u57 Z1229 57),Z1848,Z2753⟩,⟨⟨(R u70 Z667 70),Z4028,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1428,Z2005,(R Z2853 u115 115)⟩,⟨⟨Z884,Z4160,Z884,Z884⟩,Z1550,(R (R Z2300 u61 61) u173 173),Z3257⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3609,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1113 7),Z1722,Z2548⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3956,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R (R (R u26 Z1294 26) u58 58) u154 154),Z1886,Z2771⟩,⟨⟨(R u7 Z703 7),Z4065,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1476 u89 89) u125 125),(R u57 (R u43 Z2067 43) 57),Z2890⟩,⟨(R (R Z950 u81 81) u115 115),Z1572,(R u48 Z2333 48),Z3318⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2307197 ok2307197)
