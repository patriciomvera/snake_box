import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s2465318 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 7449862207) (lf 548869) (lf 548869)) (node (lf 29140078370853) (lf 16644104312) (lf 29140078370853) (lf 29140078370853)) (lf 95509714830349899919622172) (lf 52233044189267)) (node (node (lf 9961593105864873607174) (lf 3408169) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102815948431523) (lf 117660227125306) (lf 102815948431523) (lf 102815948431523)) (lf 1597507) (lf 122610245099679)) (node (node (lf 2080579607) (lf 3391829) (lf 2080579607) (lf 2080579607)) (lf 106114751766697) (lf 113813212455107) (lf 7047274537)) (node (node (lf 12684894365) (lf 3441021) (lf 12684894365) (lf 12684894365)) (lf 35737953542185) (lf 6107603027) (lf 7449960551))) (node (node (node (lf 1089541) (lf 3227907) (lf 1089541) (lf 1089541)) (node (lf 6641602578041397330052) (lf 14362484822) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139100905971869) (lf 122610245066907)) (node (node (lf 1187977) (lf 3391797) (lf 1187977) (lf 1187977)) (node (lf 7315267629) (lf 119860995244116) (lf 7315267629) (lf 7315267629)) (lf 8338874188302428700867) (lf 140752254009504)) (node (node (lf 84626873552489231146975240) (lf 3277149) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 12148170915) (lf 5167996997) (lf 13355938164705535279146)) (node (node (lf 6375858207) (lf 12080021509) (lf 6375858207) (lf 6375858207)) (lf 106115288604825) (lf 14698569875) (lf 1657385142991847472))) (node (node (node (lf 1368199) (lf 3326221) (lf 1368199) (lf 1368199)) (node (lf 92370185240710) (lf 105563317338136) (lf 92370185240710) (lf 92370185240710)) (lf 516143) (lf 12839352759550854397980)) (node (node (lf 12013723795) (lf 3195197) (lf 12013723795) (lf 12013723795)) (node (lf 3288719403) (lf 138553095848026) (lf 3288719403) (lf 3288719403)) (lf 15369674949) (lf 1876069)) (node (node (lf 1269787) (lf 3424615) (lf 1269787) (lf 1269787)) (lf 103916265447603) (lf 15906480325) (lf 7315742765)) (node (node (lf 10625612834976808796176) (lf 15704342533) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 105016045559979) (lf 120960574963908) (lf 66527500640313))) (node (node (node (lf 1417361) (lf 3490073) (lf 1417361) (lf 1417361)) (node (lf 128104984289417) (lf 11275124776) (lf 128104984289417) (lf 128104984289417)) (lf 141300197744829) (lf 139103053717709)) (node (node (lf 117108257235091) (lf 3342661) (lf 117108257235091) (lf 117108257235091)) (lf 12819226795) (lf 15638077639) (lf 1062977070778040484)) (node (node (lf 1286173) (lf 3473779) (lf 1286173) (lf 1286173)) (lf 1396149973103820838) (lf 16040730831) (lf 139104127590605)) (node (node (lf 3422871587) (lf 12483354682) (lf 3422871587) (lf 3422871587)) (lf 35738222026797) (lf 12617996332616565440534) (lf 68726792364093)))) (node (node (node (node (lf 548899) (lf 7382745150) (lf 548899) (lf 548899)) (node (lf 88253503491431971867082756) (lf 10201735192) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139101174472891) (lf 52232909905995)) (node (node (lf 1302663) (lf 3162411) (lf 1302663) (lf 1302663)) (node (lf 129204361715875) (lf 128655343566906) (lf 129204361715875) (lf 129204361715875)) (lf 6644342851) (lf 17248805073)) (node (node (lf 5838725143) (lf 3359063) (lf 5838725143) (lf 5838725143)) (lf 864788446778294416) (lf 129206375243971) (lf 66527500738601)) (node (node (lf 14832607389) (lf 57349) (lf 14832607389) (lf 14832607389)) (lf 66524279119913) (lf 5839151123) (lf 7449960495))) (node (node (node (lf 565253) (lf 3482023) (lf 565253) (lf 565253)) (node (lf 8412526040113757855876) (lf 15302008932) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 9298023808193998979228) (lf 999920078253867162)) (node (node (lf 1204243) (lf 3522869) (lf 1204243) (lf 1204243)) (node (lf 11879686315) (lf 136353669906516) (lf 11879686315) (lf 11879686315)) (lf 55531042021443) (lf 6778806339)) (node (node (lf 84628054252200188107194376) (lf 3277151) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 837768498751226002) (lf 6241787981) (lf 130307900137643)) (node (node (lf 14966595743) (lf 12885426181) (lf 14966595743) (lf 14966595743)) (lf 864792845361676440) (lf 46734814781461) (lf 679987))) (node (node (node (lf 9740061023700435124228) (lf 3260687) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26940786663461) (lf 125354526933016) (lf 26940786663461) (lf 26940786663461)) (lf 105565935583406) (lf 16980353243)) (node (node (lf 7748434236364146507923) (lf 3375425) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3154468903) (lf 138553766936676) (lf 3154468903) (lf 3154468903)) (lf 56630687883331) (lf 13134568226422340206660)) (node (node (lf 102815008792731) (lf 3391851) (lf 102815008792731) (lf 102815008792731)) (lf 103915996881045) (lf 5436465227) (lf 8389501029)) (node (node (lf 12953329823) (lf 16912449541) (lf 12953329823) (lf 12953329823)) (lf 103916399583387) (lf 990909030104334484) (lf 1693419987324829752))) (node (node (node (lf 1679493) (lf 3244315) (lf 1679493) (lf 1679493)) (node (lf 8560118005452542083208) (lf 102266661453876) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115557171361) (lf 6376087639)) (node (node (lf 99516339658901) (lf 3342663) (lf 99516339658901) (lf 99516339658901)) (lf 16040583343) (lf 15638077577) (lf 61029808365607)) (node (node (lf 6241361947) (lf 3375481) (lf 6241361947) (lf 6241361947)) (lf 1396149972701069334) (lf 14966972615) (lf 1067481769849749676)) (node (node (lf 11208532131) (lf 14228185172) (lf 11208532131) (lf 11208532131)) (lf 33539064504349) (lf 999917328870719638) (lf 1711436585126035516)))) (node (node (node (node (lf 1597573) (lf 141304224751809) (lf 1597573) (lf 1597573)) (node (lf 125905424130211) (lf 12080783412) (lf 125905424130211) (lf 125905424130211)) (lf 139100906021037) (lf 12765570287405265141786)) (node (node (lf 1695903) (lf 3309867) (lf 1695903) (lf 1695903)) (node (lf 1053937981860438178) (lf 117660629778496) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 97322144410151951708749891) (lf 14832771233)) (node (node (lf 711652314142883974) (lf 3539287) (lf 711652314142883974) (lf 711652314142883974)) (lf 3557187619) (lf 129207314800843) (lf 15638241449)) (node (node (lf 2214846487) (lf 139269) (lf 2214846487) (lf 2214846487)) (lf 66524816023577) (lf 14430150867) (lf 16040935598))) (node (node (node (lf 1613957) (lf 3178761) (lf 1613957) (lf 1613957)) (node (lf 3154452519) (lf 15704662122) (lf 3154452519) (lf 3154452519)) (lf 4362592303) (lf 1810525)) (node (node (lf 5570224147) (lf 3473719) (lf 5570224147) (lf 5570224147)) (node (lf 11879686309) (lf 14362132566) (lf 11879686309) (lf 11879686309)) (lf 13758931139) (lf 6913024035)) (node (node (lf 101715631349911) (lf 3375461) (lf 101715631349911) (lf 101715631349911)) (lf 33538661834773) (lf 7315628109) (lf 1071986469458690218)) (node (node (lf 12819095703) (lf 14362001413) (lf 12819095703) (lf 12819095703)) (lf 1116998273120665752) (lf 12544200349672429731908) (lf 2023603))) (node (node (node (lf 368657) (lf 3490067) (lf 368657) (lf 368657)) (node (lf 89464347826477860678582280) (lf 138548666662936) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1581121) (lf 121510733455517)) (node (node (lf 46732801122323) (lf 3522881) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449468967) (lf 136355146301546) (lf 7449468967) (lf 7449468967)) (lf 12027736550504854511622) (lf 130307766132963)) (node (node (lf 120409073885339) (lf 3375473) (lf 120409073885339) (lf 120409073885339)) (lf 846776247694688404) (lf 6375989323) (lf 8389500973)) (node (node (lf 12953329817) (lf 1187975) (lf 12953329817) (lf 12953329817)) (lf 102816351084699) (lf 52232775720983) (lf 136905775456441))) (node (node (node (lf 918828892453732484) (lf 3277089) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58827831894059) (lf 119858847760436) (lf 58827831894059) (lf 58827831894059)) (lf 141300197695665) (lf 6376054815)) (node (node (lf 6641530511650192507012) (lf 3293515) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4362477615) (lf 127556637982856) (lf 13208337187768711561254)) (node (node (lf 4093878293) (lf 3473785) (lf 4093878293) (lf 4093878293)) (lf 3825639449) (lf 1712209) (lf 1957999)) (node (node (lf 11476983971) (lf 14630838362) (lf 11476983971) (lf 11476983971)) (lf 35738221977645) (lf 9076798001593970114710) (lf 141304224522429)))) (node (node (node (node (lf 1335443) (lf 3162371) (lf 1335443) (lf 1335443)) (node (lf 99517413531813) (lf 12886089792) (lf 99517413531813) (lf 99517413531813)) (lf 139101174472885) (lf 121510733439179)) (node (node (lf 139273) (lf 3244337) (lf 139273) (lf 139273)) (node (lf 4094009387) (lf 128655746220096) (lf 4094009387) (lf 4094009387)) (lf 13624729795) (lf 122060556337312)) (node (node (lf 1253401) (lf 3391835) (lf 1253401) (lf 1253401)) (lf 417811) (lf 1053962173398221003) (lf 59930565173291)) (node (node (lf 4228112411) (lf 10200743941) (lf 4228112411) (lf 4228112411)) (lf 136902151184565) (lf 14698602707) (lf 7449944113))) (node (node (node (lf 319495) (lf 3195149) (lf 319495) (lf 319495)) (node (lf 6912532515) (lf 16912621692) (lf 6912532515) (lf 6912532515)) (lf 4362592287) (lf 68725718605901)) (node (node (lf 10403094675) (lf 3391803) (lf 10403094675) (lf 10403094675)) (node (lf 15906218149) (lf 125358956118106) (lf 15906218149) (lf 15906218149)) (lf 125907840311491) (lf 15369789603)) (node (node (lf 828750302635278484) (lf 3506533) (lf 828750302635278484) (lf 828750302635278484)) (lf 11363464596172608782356) (lf 15906480331) (lf 1941613)) (node (node (lf 1318945) (lf 15301640197) (lf 1318945) (lf 1318945)) (lf 11584834534455804051498) (lf 12544200349672429617172) (lf 135255098540210))) (node (node (node (lf 630813) (lf 3227927) (lf 630813) (lf 630813)) (node (lf 128105521160359) (lf 116559507521576) (lf 128105521160359) (lf 128105521160359)) (lf 11806208975238511067168) (lf 16980353237)) (node (node (lf 46732801187861) (lf 3195205) (lf 46732801187861) (lf 46732801187861)) (lf 11879702695) (lf 963883583311200390) (lf 130307766132901)) (node (node (lf 120409073868947) (lf 3482023) (lf 120409073868947) (lf 120409073868947)) (lf 4228276263) (lf 7449862223) (lf 130307900350669)) (node (node (lf 2885984291) (lf 11275395112) (lf 2885984291) (lf 2885984291)) (lf 846779546229620890) (lf 12617996333166656897094) (lf 140754200477880))) (node (node (node (lf 647175) (lf 3227941) (lf 647175) (lf 647175)) (node (lf 10994736881380318609451) (lf 136351522422836) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 9445602264933595545760) (lf 14967070879)) (node (node (lf 7822230220957885309060) (lf 3244369) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 91880723694654925561987088) (lf 58829979623499) (lf 7047274597)) (node (node (lf 10537361557) (lf 3219847) (lf 10537361557) (lf 10537361557)) (lf 8120705081) (lf 1712335) (lf 7449927759)) (node (node (lf 8338730055520019054755) (lf 1106022) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723839311901) (lf 66526426865689) (lf 140754468700348))))) (node (node (node (node (node (lf 286727) (lf 901214) (lf 286727) (lf 286727)) (node (lf 55528357437477) (lf 16912449543) (lf 55528357437477) (lf 55528357437477)) (lf 106115557187765) (lf 52233044189259)) (node (node (lf 1302673) (lf 3424553) (lf 1302673) (lf 1302673)) (node (lf 129204227498147) (lf 119859250413626) (lf 129204227498147) (lf 129204227498147)) (lf 4765294659) (lf 1004422578034032798)) (node (node (lf 47830836387863) (lf 3424597) (lf 47830836387863) (lf 47830836387863)) (lf 797232803100295312) (lf 120410416455883) (lf 66527500754985)) (node (node (lf 14832378013) (lf 3473789) (lf 14832378013) (lf 14832378013)) (lf 35737953542169) (lf 5704933443) (lf 61030076833871))) (node (node (node (lf 73733) (lf 3350935) (lf 73733) (lf 73733)) (node (lf 8412490009117514285188) (lf 14630469649) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 7084401006900703232156) (lf 122610245001371)) (node (node (lf 1319057) (lf 3424565) (lf 1319057) (lf 1319057)) (node (lf 4094009381) (lf 125358553464916) (lf 4094009381) (lf 4094009381)) (lf 1613893) (lf 1859683)) (node (node (lf 84628054252200188107210772) (lf 3342685) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12148170899) (lf 6241755211) (lf 131407546245347)) (node (node (lf 10805829787) (lf 12080685108) (lf 10805829787) (lf 10805829787)) (lf 136902151184553) (lf 1744981) (lf 1657384043480219696))) (node (node (node (lf 1630343) (lf 3162383) (lf 1630343) (lf 1630343)) (node (lf 95668787273862) (lf 116558433779736) (lf 95668787273862) (lf 95668787273862)) (lf 516127) (lf 12839492372788972978204)) (node (node (lf 14161207443) (lf 3277117) (lf 14161207443) (lf 14161207443)) (node (lf 3288719399) (lf 15301656676) (lf 3288719399) (lf 3288719399)) (lf 125908377247941) (lf 59930162520101)) (node (node (lf 10404224882845128286226) (lf 3457383) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103915996995733) (lf 15906611405) (lf 68726792478821)) (node (node (lf 10805829789) (lf 15704563818) (lf 10805829789) (lf 10805829789)) (lf 105016045559963) (lf 990909030104334484) (lf 206716307046488))) (node (node (node (lf 1679505) (lf 3522841) (lf 1679505) (lf 1679505)) (node (lf 6789194545579406164104) (lf 128654135607336) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691389089) (lf 139103053717661)) (node (node (lf 99516339626131) (lf 3162439) (lf 99516339626131) (lf 99516339626131)) (lf 16040452267) (lf 14027382921) (lf 1044961022799544484)) (node (node (lf 2214830107) (lf 3506547) (lf 2214830107) (lf 2214830107)) (lf 1396149973103820822) (lf 13893198023) (lf 139104127590573)) (node (node (lf 6644097059) (lf 12885426183) (lf 6644097059) (lf 6644097059)) (lf 35738222026781) (lf 135804653068439) (lf 208915598770268)))) (node (node (node (node (lf 9518817198302440767492) (lf 7382745150) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274378863047984037892) (lf 11274616849) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 103916399665325) (lf 12765570287955625001034)) (node (node (lf 1433735) (lf 3195179) (lf 1433735) (lf 1433735)) (node (lf 129205167055019) (lf 136351925076026) (lf 129205167055019) (lf 129205167055019)) (lf 5033746499) (lf 14966988961)) (node (node (lf 84023517438318590189256710) (lf 3408215) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1466419) (lf 129207314784459) (lf 8121032745)) (node (node (lf 8117414157133615939732) (lf 1105925) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524279119897) (lf 6107586627) (lf 7449927759))) (node (node (node (lf 1122437) (lf 3514795) (lf 1122437) (lf 1122437)) (node (lf 1368103) (lf 835601) (lf 1368103) (lf 1368103)) (lf 1564735) (lf 999920078253801626)) (node (node (lf 1543675923) (lf 3359031) (lf 1543675923) (lf 1543675923)) (node (lf 11611234469) (lf 138552693194836) (lf 11611234469) (lf 11611234469)) (lf 55531042086981) (lf 6778806307)) (node (node (lf 88520954929301) (lf 3318163) (lf 88520954929301) (lf 88520954929301)) (lf 1482805) (lf 7315529805) (lf 131407411962027)) (node (node (lf 10671579287) (lf 12885991488) (lf 10671579287) (lf 10671579287)) (lf 1116998273120764072) (lf 51133264076869) (lf 203416228479026))) (node (node (node (lf 11342651529) (lf 3293455) (lf 11342651529) (lf 11342651529)) (node (lf 26940786663433) (lf 10201382936) (lf 26940786663433) (lf 26940786663433)) (lf 105565935583390) (lf 14832853149)) (node (node (lf 1220629) (lf 3408193) (lf 1220629) (lf 1220629)) (node (lf 4228243499) (lf 15704342630) (lf 4228243499) (lf 4228243499)) (lf 56630687948871) (lf 13134568226422340206628)) (node (node (lf 120407194837147) (lf 3441003) (lf 120407194837147) (lf 120407194837147)) (lf 846777897163571364) (lf 5436465223) (lf 7315693645)) (node (node (lf 106113677893785) (lf 16912523388) (lf 106113677893785) (lf 106113677893785)) (lf 105015911276715) (lf 120960574849172) (lf 1693419987324829752))) (node (node (node (lf 1417373) (lf 3277083) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034123400) (lf 105565196386356) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115557105825) (lf 6376087631)) (node (node (lf 117108525703317) (lf 3162443) (lf 117108525703317) (lf 117108525703317)) (lf 8781505959783715651750) (lf 127557309087940) (lf 56631493189671)) (node (node (lf 2214830101) (lf 3408249) (lf 2214830101) (lf 2214830101)) (lf 1515577) (lf 16040714439) (lf 1135037413930401964)) (node (node (lf 11476967587) (lf 14362001415) (lf 11476967587) (lf 11476967587)) (lf 68723570860085) (lf 1108007568553951382) (lf 1711436585126035516)))) (node (node (node (node (lf 1204359) (lf 17249050817) (lf 1204359) (lf 1204359)) (node (lf 99517413499043) (lf 12482723857) (lf 99517413499043) (lf 99517413499043)) (lf 139100906021021) (lf 122610379350227)) (node (node (lf 1695919) (lf 3522863) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 119859653066816) (lf 1417261) (lf 1417261)) (lf 13356277955) (lf 17248788641)) (node (node (lf 963853893275631750) (lf 3227993) (lf 963853893275631750) (lf 963853893275631750)) (lf 3557187603) (lf 129207314768067) (lf 16712016041)) (node (node (lf 4228128799) (lf 1187845) (lf 4228128799) (lf 4228128799)) (lf 66524279021593) (lf 14698586323) (lf 16040706222))) (node (node (node (lf 1105927) (lf 3211529) (lf 1105927) (lf 1105927)) (node (lf 56628003282983) (lf 16643981329) (lf 56628003282983) (lf 56628003282983)) (lf 4362592287) (lf 51133398294605)) (node (node (lf 5570256915) (lf 3506487) (lf 5570256915) (lf 5570256915)) (node (lf 12685025453) (lf 128657222615126) (lf 12685025453) (lf 12685025453)) (lf 14295802051) (lf 7181459523)) (node (node (lf 101715631349909) (lf 3391845) (lf 101715631349909) (lf 101715631349909)) (lf 29140480991253) (lf 14027432139) (lf 1071986469458493610)) (node (node (lf 14966579351) (lf 14362386518) (lf 14966579351) (lf 14966579351)) (lf 1531963) (lf 12544200349672429731860) (lf 1859795))) (node (node (node (lf 630801) (lf 3522835) (lf 630801) (lf 630801)) (node (lf 89464347826477860678565896) (lf 98967321215016) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 35738356260913) (lf 139103053766861)) (node (node (lf 29139004497941) (lf 3547567) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449600047) (lf 138554169589866) (lf 7449600047) (lf 7449600047)) (lf 13893165251) (lf 128108474425541)) (node (node (lf 102815008776339) (lf 3408241) (lf 102815008776339) (lf 102815008776339)) (lf 846777897163456660) (lf 7449731147) (lf 68726792429645)) (node (node (lf 7084274890716363292816) (lf 10200743943) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 855787295844221098) (lf 52232641470535) (lf 141303956185273))) (node (node (node (lf 253969) (lf 3359011) (lf 253969) (lf 253969)) (node (lf 58827831861283) (lf 125356405981236) (lf 58827831861283) (lf 58827831861283)) (lf 141300197630113) (lf 12913148743045081579550)) (node (node (lf 7822122132367603810436) (lf 3342667) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3288703017) (lf 127557309087880) (lf 13208364209916567142438)) (node (node (lf 6241361941) (lf 3506553) (lf 6241361941) (lf 6241361941)) (lf 8120639541) (lf 1513254010252525584) (lf 7449960551)) (node (node (lf 12013854883) (lf 15301640199) (lf 12013854883) (lf 12013854883)) (lf 35738221977629) (lf 66526426882133) (lf 139104127525053)))) (node (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 125905692598437) (lf 14227767313) (lf 125905692598437) (lf 125905692598437)) (lf 139101174472877) (lf 121510733439131)) (node (node (lf 270353) (lf 3309873) (lf 270353) (lf 270353)) (node (lf 7315234859) (lf 136352327729216) (lf 7315234859) (lf 7315234859)) (lf 14161600707) (lf 140752388325536)) (node (node (lf 18143619768341) (lf 3440987) (lf 18143619768341) (lf 18143619768341)) (lf 3959840803) (lf 1053962173398212802) (lf 61030076801067)) (node (node (lf 6375596059) (lf 10201636888) (lf 6375596059) (lf 6375596059)) (lf 101716973658265) (lf 14430134467) (lf 1657385143260479568))) (node (node (node (lf 581639) (lf 3244301) (lf 581639) (lf 581639)) (node (lf 6912598055) (lf 92369177608216) (lf 6912598055) (lf 6912598055)) (lf 516155) (lf 68725718605853)) (node (node (lf 12013707411) (lf 3440955) (lf 12013707411) (lf 12013707411)) (node (lf 15906349229) (lf 14630568026) (lf 15906349229) (lf 15906349229)) (lf 125908377182403) (lf 15772442819)) (node (node (lf 828746454143238280) (lf 3539301) (lf 828746454143238280) (lf 828746454143238280)) (lf 11363446580124630417428) (lf 14027432133) (lf 7315742821)) (node (node (lf 35736342749209) (lf 15301910628) (lf 35736342749209) (lf 35736342749209)) (lf 11584834534455804051482) (lf 121510330785989) (lf 16712130775))) (node (node (node (lf 630829) (lf 3277079) (lf 630829) (lf 630829)) (node (lf 101716705222821) (lf 117659019165736) (lf 101716705222821) (lf 101716705222821)) (lf 11806208974138999439392) (lf 14832803997)) (node (node (lf 83418980732527781374738436) (lf 3227973) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12819243183) (lf 14027382981) (lf 128108474179749)) (node (node (lf 837756402579759250) (lf 3359091) (lf 837756402579759250) (lf 837756402579759250)) (lf 4228276247) (lf 14027448523) (lf 130307900350637)) (node (node (lf 3422855203) (lf 12080021511) (lf 3422855203) (lf 3422855203)) (lf 855786745484361882) (lf 12617996333166656897046) (lf 136905708339384))) (node (node (node (lf 385055) (lf 3309861) (lf 385055) (lf 385055)) (node (lf 10994736881380184383522) (lf 138550545711156) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 9445602264933595480224) (lf 14967038159)) (node (node (lf 1237015) (lf 3342673) (lf 1237015) (lf 1237015)) (lf 97318524526761) (lf 58829979639883) (lf 66527500755045)) (node (node (lf 12684861595) (lf 3375485) (lf 12684861595) (lf 12684861595)) (lf 3825541145) (lf 1712333) (lf 7449927727)) (node (node (lf 1351717) (lf 15704342535) (lf 1351717) (lf 1351717)) (lf 68723570810925) (lf 1549287205854937112) (lf 1153060608667254972))))) (node (node (node (node (node (lf 286739) (lf 901182) (lf 286739) (lf 286739)) (node (lf 55528894308389) (lf 16912539772) (lf 55528894308389) (lf 55528894308389)) (lf 106115557187757) (lf 52233044189211)) (node (node (lf 1433745) (lf 3457321) (lf 1433745) (lf 1433745)) (node (lf 129205167038635) (lf 125356808634426) (lf 129205167038635) (lf 129205167038635)) (lf 5033730115) (lf 14967087313)) (node (node (lf 5838675991) (lf 3473749) (lf 5838675991) (lf 5838675991)) (lf 864788446912544912) (lf 129206509478091) (lf 8121032805)) (node (node (lf 12684861589) (lf 3539325) (lf 12684861589) (lf 12684861589)) (lf 66524816023605) (lf 5704933395) (lf 61030076833839))) (node (node (node (lf 172037) (lf 3416479) (lf 172037) (lf 172037)) (node (lf 8412526037914533249156) (lf 14630920282) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9298023808194401632412) (lf 120410684874907)) (node (node (lf 1450129) (lf 3473717) (lf 1450129) (lf 1450129)) (node (lf 7315234853) (lf 14227914836) (lf 7315234853) (lf 7315234853)) (lf 46734412128323) (lf 6913040483)) (node (node (lf 84628054252196339615170568) (lf 3162463) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 12550824099) (lf 7315497035) (lf 131407546245323)) (node (node (lf 10805829783) (lf 12482723845) (lf 10805829783) (lf 10805829783)) (lf 136902151184537) (lf 51132995625029) (lf 811091))) (node (node (node (lf 1122313) (lf 3211535) (lf 1122313) (lf 1122313)) (node (lf 95668720124038) (lf 117657945423896) (lf 95668720124038) (lf 95668720124038)) (lf 106115691405487) (lf 14832853205)) (node (node (lf 12013756563) (lf 3309885) (lf 12013756563) (lf 12013756563)) (node (lf 4228259887) (lf 128658162139236) (lf 4228259887) (lf 4228259887)) (lf 8412670172895966150788) (lf 55531981545509)) (node (node (lf 10404368998033204142098) (lf 3539303) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916265447573) (lf 8707854109071898132676) (lf 59930565189709)) (node (node (lf 106113677910169) (lf 16643981317) (lf 106113677910169) (lf 106113677910169)) (lf 103916399648939) (lf 120960574963860) (lf 206716307046456))) (node (node (node (lf 1286277) (lf 3162395) (lf 1286277) (lf 1286277)) (node (lf 8560118009301034123428) (lf 136350717116456) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197744825) (lf 9298154428528259072156)) (node (node (lf 117108525670547) (lf 3211591) (lf 117108525670547) (lf 117108525670547)) (lf 12819226791) (lf 15638077637) (lf 1062975421309026468)) (node (node (lf 1946378261) (lf 3539315) (lf 1946378261) (lf 1946378261)) (lf 1396146674166186006) (lf 14966972619) (lf 1135037413930598604)) (node (node (lf 6644129827) (lf 12886007872) (lf 6644129827) (lf 6644129827)) (lf 68723839311931) (lf 135804116066455) (lf 208915598770236)))) (node (node (node (node (lf 1204357) (lf 7382745150) (lf 1204357) (lf 1204357)) (node (lf 95119098552483) (lf 11275477032) (lf 95119098552483) (lf 95119098552483)) (lf 103916399665309) (lf 12765570287955625000986)) (node (node (lf 1695879) (lf 3244331) (lf 1695879) (lf 1695879)) (node (lf 129205167022243) (lf 138550948364346) (lf 129205167022243) (lf 129205167022243)) (lf 6644359235) (lf 17248805025)) (node (node (lf 118207768879251) (lf 3424599) (lf 118207768879251) (lf 118207768879251)) (lf 434227) (lf 120410416439491) (lf 16712016101)) (node (node (lf 1302559) (lf 1089543) (lf 1302559) (lf 1302559)) (lf 35737953443865) (lf 6107586579) (lf 7449927727))) (node (node (node (lf 1220741) (lf 3547567) (lf 1220741) (lf 1220741)) (node (lf 2751782947) (lf 1187942) (lf 2751782947) (lf 2751782947)) (lf 4362592315) (lf 990912328639266970)) (node (node (lf 1812111379) (lf 3408183) (lf 1812111379) (lf 1812111379)) (node (lf 12684992683) (lf 119861129461846) (lf 12684992683) (lf 12684992683)) (lf 11953868503918561476612) (lf 7181492323)) (node (node (lf 84122774184073) (lf 3342687) (lf 84122774184073) (lf 84122774184073)) (lf 31339638579237) (lf 6241755205) (lf 129207851638955)) (node (node (lf 12819095707) (lf 14227767301) (lf 12819095707) (lf 12819095707)) (lf 1116998273120764056) (lf 51133264076821) (lf 2023651))) (node (node (node (lf 6198790635083801870468) (lf 3326223) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 89464347826477860678582308) (lf 128653061865496) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 105565935485086) (lf 121510733455565)) (node (node (lf 29138736029715) (lf 3440961) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449468971) (lf 16643981414) (lf 7449468971) (lf 7449468971)) (lf 12027664488512300269574) (lf 13134550210374361710628)) (node (node (lf 102814874558611) (lf 3457387) (lf 102814874558611) (lf 102814874558611)) (lf 846777897163571348) (lf 6376005711) (lf 7315693613)) (node (node (lf 10805813401) (lf 1187847) (lf 10805813401) (lf 10805813401)) (lf 105015911276699) (lf 1761367) (lf 141303956300009))) (node (node (node (lf 1679517) (lf 3178785) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034107016) (lf 116560312827956) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197728433) (lf 6376087583)) (node (node (lf 117110136316053) (lf 3195211) (lf 117110136316053) (lf 117110136316053)) (lf 1450033) (lf 114362498449544) (lf 13208364209916567371846)) (node (node (lf 4093911069) (lf 3424633) (lf 4093911069) (lf 4093911069)) (lf 4362543157) (lf 16040845519) (lf 9298226494919463764140)) (node (node (lf 12013838499) (lf 14362402902) (lf 12013838499) (lf 12013838499)) (lf 68723570860077) (lf 1108003719927611542) (lf 141304224653533)))) (node (node (node (node (lf 1335431) (lf 17249018049) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 12483436602) (lf 125905692565667) (lf 125905692565667)) (lf 106115557138605) (lf 122610379350219)) (node (node (lf 927837191354318982) (lf 3178801) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288703019) (lf 125357211287616) (lf 3288703019) (lf 3288703019)) (lf 13624713411) (lf 17248690337)) (node (node (lf 963857191877664902) (lf 3342681) (lf 963857191877664902) (lf 963857191877664902)) (lf 483379) (lf 981897982156300482) (lf 136355080077480)) (node (node (lf 6375612447) (lf 1089553) (lf 6375612447) (lf 6375612447)) (lf 106115288703145) (lf 14295916739) (lf 7449976937))) (node (node (node (lf 73735) (lf 3227913) (lf 73735) (lf 73735)) (node (lf 6912548903) (lf 16644186232) (lf 6912548903) (lf 6912548903)) (lf 532543) (lf 68725718605909)) (node (node (lf 82814444134824463330082835) (lf 3522871) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 15906250925) (lf 136353804124246) (lf 15906250925) (lf 15906250925)) (lf 15369543875) (lf 15772459235)) (node (node (lf 101715631349897) (lf 3424613) (lf 101715631349897) (lf 101715631349897)) (lf 33538661720085) (lf 13758980293) (lf 1062978719843958954)) (node (node (lf 14966841503) (lf 14630469637) (lf 14966841503) (lf 14966841503)) (lf 34638710399019) (lf 12544182333624451366932) (lf 1859763))) (node (node (node (lf 237573) (lf 3227925) (lf 237573) (lf 237573)) (node (lf 128104447402149) (lf 102265856147496) (lf 128104447402149) (lf 128104447402149)) (lf 11806208975238779568176) (lf 139103053766813)) (node (node (lf 46731190542357) (lf 3391811) (lf 46731190542357) (lf 46731190542357)) (node (lf 91277957943850287122169894) (lf 138555109113976) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 14430036163) (lf 128108474425509)) (node (node (lf 120407194820755) (lf 3441009) (lf 120407194820755) (lf 120407194820755)) (lf 4228325415) (lf 6375989319) (lf 68726792429613)) (node (node (lf 1335331) (lf 10201653272) (lf 1335331) (lf 1335331)) (lf 855787295844221082) (lf 52232641470487) (lf 140754200477928))) (node (node (node (lf 385041) (lf 3457315) (lf 385041) (lf 385041)) (node (lf 10994520702001000833058) (lf 12080431156) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 7121298999747529801888) (lf 14967070935)) (node (node (lf 7822230218758660702340) (lf 3178833) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 4362477613) (lf 127557309071496) (lf 13208364209366475784230)) (node (node (lf 6241624093) (lf 3539321) (lf 6241624093) (lf 6241624093)) (lf 4362543145) (lf 14027448525) (lf 909419)) (node (node (lf 15235080355) (lf 15301927012) (lf 15235080355) (lf 15235080355)) (lf 68723839311925) (lf 48934106603545) (lf 140754468831452)))) (node (node (node (node (lf 1597603) (lf 3195139) (lf 1597603) (lf 1597603)) (node (lf 125906229469349) (lf 14228267092) (lf 125906229469349) (lf 125906229469349)) (lf 139101174472861) (lf 121510733373595)) (node (node (lf 401425) (lf 3326257) (lf 401425) (lf 401425)) (node (lf 3288703013) (lf 138551351017536) (lf 3288703013) (lf 3288703013)) (lf 15235342531) (lf 1153043565163184288)) (node (node (lf 13745439023113) (lf 3178845) (lf 13745439023113) (lf 13745439023113)) (lf 3959840787) (lf 1679437) (lf 13355938164705535475786)) (node (node (lf 4228112407) (lf 11274616837) (lf 4228112407) (lf 4228112407)) (lf 136901614280873) (lf 14430134419) (lf 1657385143260479536))) (node (node (node (lf 1122439) (lf 3260685) (lf 1122439) (lf 1122439)) (node (lf 88859811084653856798556166) (lf 98966247473176) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 4228341807) (lf 68725718556749)) (node (node (lf 14161191059) (lf 3522875) (lf 14161191059) (lf 14161191059)) (node (lf 8707709976289488486564) (lf 128657491050586) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14295867589) (lf 15772442787)) (node (node (lf 828750302635278472) (lf 3359079) (lf 828750302635278472) (lf 828750302635278472)) (lf 11363464594523139899412) (lf 15906513101) (lf 8389501035)) (node (node (lf 35736342732825) (lf 835589) (lf 35736342732825) (lf 35736342732825)) (lf 11584825526706189451290) (lf 121510330785941) (lf 16645021910))) (node (node (node (lf 9887797121271134814212) (lf 3408153) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104984289445) (lf 119858042454056) (lf 128104984289445) (lf 128104984289445)) (lf 106115691421881) (lf 16980353229)) (node (node (lf 86321931657363) (lf 3260741) (lf 86321931657363) (lf 86321931657363)) (lf 16040468655) (lf 15637995717) (lf 130307497435301)) (node (node (lf 981871590655615122) (lf 3391859) (lf 981871590655615122) (lf 981871590655615122)) (lf 3422871575) (lf 14027448519) (lf 139104127639757)) (node (node (lf 6644080675) (lf 12080701492) (lf 6644080675) (lf 6644080675)) (lf 1548349) (lf 12617969311018801217558) (lf 140754200363192))) (node (node (node (lf 647199) (lf 3227943) (lf 647199) (lf 647199)) (node (lf 102816082665643) (lf 105565599039546) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933327044768) (lf 14967038111)) (node (node (lf 1677910035) (lf 3277139) (lf 1677910035) (lf 1677910035)) (lf 106114751783085) (lf 12175256455500821782594) (lf 57731273498665)) (node (node (lf 14832345243) (lf 3391869) (lf 14832345243) (lf 14832345243)) (lf 8120639529) (lf 1728595) (lf 909391)) (node (node (lf 29139809902627) (lf 15704580202) (lf 29139809902627) (lf 29139809902627)) (lf 68723570810909) (lf 1549304248486510616) (lf 139104060407996))))) (node (node (node (node (node (lf 548883) (lf 770110) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 10200743953) (lf 55528894341157) (lf 55528894341157)) (lf 106115557187741) (lf 51133398278171)) (node (node (lf 1695889) (lf 3522857) (lf 1695889) (lf 1695889)) (node (lf 102816082649251) (lf 12483084346) (lf 102816082649251) (lf 102816082649251)) (lf 5570601027) (lf 17248805085)) (node (node (lf 5838659603) (lf 3490133) (lf 5838659603) (lf 5838659603)) (lf 864788446912512144) (lf 120410282221763) (lf 7047258153)) (node (node (lf 14832345237) (lf 3383707) (lf 14832345237) (lf 14832345237)) (lf 31339638497305) (lf 6107619411) (lf 7449960527))) (node (node (node (lf 303109) (lf 3449251) (lf 303109) (lf 303109)) (node (lf 8412526040113556504708) (lf 15301640209) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9298010295745849426076) (lf 999920078253867210)) (node (node (lf 1712273) (lf 3506485) (lf 1712273) (lf 1712273)) (node (lf 7315365933) (lf 128657088397396) (lf 7315365933) (lf 7315365933)) (lf 55530505150531) (lf 7181475939)) (node (node (lf 84628054252200188107210760) (lf 3211615) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12550824083) (lf 5436448837) (lf 131407546245291)) (node (node (lf 12819112095) (lf 12483338298) (lf 12819112095) (lf 12819112095)) (lf 136901614182553) (lf 51132995624981) (lf 811059))) (node (node (node (lf 9739988966106397196292) (lf 3244303) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1384489) (lf 119856968712216) (lf 1384489) (lf 1384489)) (lf 106115691405471) (lf 14832853197)) (node (node (lf 14161240211) (lf 3350935) (lf 14161240211) (lf 14161240211)) (node (lf 7449485359) (lf 136354743648356) (lf 7449485359) (lf 7449485359)) (lf 1630279) (lf 59930162274341)) (node (node (lf 10404369013426501156891) (lf 3359083) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 101716973625493) (lf 1695823) (lf 59930565189677)) (node (node (lf 10805829785) (lf 16644087928) (lf 10805829785) (lf 10805829785)) (lf 103916399648923) (lf 117112082825364) (lf 206716306915384))) (node (node (node (lf 1417349) (lf 3195163) (lf 1417349) (lf 1417349)) (node (lf 8560081976655523119240) (lf 138549740404776) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197744801) (lf 1826911)) (node (node (lf 117110136283283) (lf 3227975) (lf 117110136283283) (lf 117110136283283)) (lf 16040452263) (lf 15637979273) (lf 1062977070777794724)) (node (node (lf 4093878299) (lf 3252619) (lf 4093878299) (lf 4093878299)) (lf 1396149973103722518) (lf 16040714443) (lf 1135037413930598572)) (node (node (lf 87650737709102135901454371) (lf 14227767303) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 33539064504365) (lf 1108007568553951430) (lf 208915598639164)))) (node (node (node (node (lf 1335429) (lf 17249050873) (lf 1335429) (lf 1335429)) (node (lf 99517145063587) (lf 12080021521) (lf 99517145063587) (lf 99517145063587)) (lf 139100906021045) (lf 12765561280206010400794)) (node (node (lf 1433759) (lf 3260715) (lf 1433759) (lf 1433759)) (node (lf 837765199746654370) (lf 116561118134336) (lf 837765199746654370) (lf 837765199746654370)) (lf 6644392003) (lf 17248788689)) (node (node (lf 118208171548823) (lf 3490135) (lf 118208171548823) (lf 118208171548823)) (lf 3959857203) (lf 129206509461699) (lf 136904835899561)) (node (node (lf 2214846491) (lf 1106053) (lf 2214846491) (lf 2214846491)) (lf 66524816023593) (lf 102157552558725185994768402) (lf 16040935630))) (node (node (node (lf 1351813) (lf 3383707) (lf 1351813) (lf 1351813)) (node (lf 56627600613411) (lf 15704342545) (lf 56627600613411) (lf 56627600613411)) (lf 4362592315) (lf 999919527894007962)) (node (node (lf 1812127763) (lf 3424567) (lf 1812127763) (lf 1812127763)) (node (lf 15906218155) (lf 125358687682646) (lf 15906218155) (lf 15906218155)) (lf 11953940561512599404548) (lf 6913024067)) (node (node (lf 101715094462613) (lf 3514795) (lf 101715094462613) (lf 101715094462613)) (lf 33538661834789) (lf 7315497029) (lf 1071986469458690250)) (node (node (lf 14966579355) (lf 14228168788) (lf 14966579355) (lf 14966579355)) (lf 1116994424494424216) (lf 51132995510293) (lf 2023635))) (node (node (node (lf 237585) (lf 3358995) (lf 237585) (lf 237585)) (node (lf 89464347826474012186542088) (lf 136349643374616) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 105015844126878) (lf 139103053766869)) (node (node (lf 46730922074131) (lf 3473729) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228243495) (lf 16912449638) (lf 4228243495) (lf 4228243495)) (lf 12027736546106338197510) (lf 13134568226422339960868)) (node (node (lf 120407060603027) (lf 3285391) (lf 120407060603027) (lf 120407060603027)) (lf 828761849185206420) (lf 7449747535) (lf 8389501005)) (node (node (lf 12953329821) (lf 1105937) (lf 12953329821) (lf 12953329821)) (lf 105015911211163) (lf 52232775721031) (lf 141303956299961))) (node (node (node (lf 1679533) (lf 3211553) (lf 1679533) (lf 1679533)) (node (lf 1400875) (lf 117659824472116) (lf 1400875) (lf 1400875)) (lf 141300197728417) (lf 6376054863)) (node (node (lf 117110136348821) (lf 3244363) (lf 117110136348821) (lf 117110136348821)) (lf 3288719401) (lf 1044949476048404616) (lf 13208364209916567371814)) (node (node (lf 6241394717) (lf 3449251) (lf 6241394717) (lf 6241394717)) (lf 3825639465) (lf 8781650092566125297862) (lf 1135037413527748780)) (node (node (lf 15235063971) (lf 14630469639) (lf 15235063971) (lf 15235063971)) (lf 68723570860061) (lf 1108007568553853078) (lf 141304224653501)))) (node (node (node (node (lf 1597575) (lf 141304157634752) (lf 1597575) (lf 1597575)) (node (lf 125906229436579) (lf 12885426193) (lf 125906229436579) (lf 125906229436579)) (lf 106115557138589) (lf 122610379350171)) (node (node (lf 1187857) (lf 3211569) (lf 1187857) (lf 1187857)) (node (lf 3020251173) (lf 12885737536) (lf 3020251173) (lf 3020251173)) (lf 15235326147) (lf 140752388325584)) (node (node (lf 963857191810515078) (lf 3359067) (lf 963857191810515078) (lf 963857191810515078)) (lf 417827) (lf 1053955576194228418) (lf 1925227)) (node (node (lf 2080595991) (lf 1187973) (lf 2080595991) (lf 2080595991)) (lf 106115288703129) (lf 14295916691) (lf 7449976881))) (node (node (node (lf 188423) (lf 3178765) (lf 188423) (lf 188423)) (node (lf 56628003266595) (lf 16912449553) (lf 56628003266595) (lf 56628003266595)) (lf 4362592303) (lf 51133398294557)) (node (node (lf 10134659219) (lf 3359035) (lf 10134659219) (lf 10134659219)) (node (lf 12684992677) (lf 138552827412566) (lf 12684992677) (lf 12684992677)) (lf 117111747289283) (lf 15369789635)) (node (node (lf 720660063086346376) (lf 3457381) (lf 720660063086346376) (lf 720660063086346376)) (lf 11363464596172608782372) (lf 14832738507) (lf 1071985919098699946)) (node (node (lf 8191210140627843104918) (lf 14630821978) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638576115755) (lf 12544200348022960848916) (lf 1728691))) (node (node (node (lf 368669) (lf 3277077) (lf 368669) (lf 368669)) (node (lf 128104984289447) (lf 105564391079976) (lf 128104984289447) (lf 128104984289447)) (lf 11806208975238779568160) (lf 14832804045)) (node (node (lf 46732801155093) (lf 3178821) (lf 46732801155093) (lf 46732801155093)) (lf 11879702699) (lf 14430101703) (lf 130307766132933)) (node (node (lf 120409073901723) (lf 3457393) (lf 120409073901723) (lf 120409073901723)) (lf 4228325399) (lf 7449731143) (lf 139104127639781)) (node (node (lf 2617548835) (lf 11274616839) (lf 2617548835) (lf 2617548835)) (lf 855787295844155546) (lf 52232641372183) (lf 1153058410315186360))) (node (node (node (lf 647185) (lf 3195173) (lf 647185) (lf 647185)) (node (lf 10994736874783114616866) (lf 128654940913716) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602264933595545776) (lf 14967070927)) (node (node (lf 7822230220957683957892) (lf 3211601) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4362477609) (lf 1663051) (lf 1908841)) (node (node (lf 10805813403) (lf 3187075) (lf 10805813403) (lf 10805813403)) (lf 4362543129) (lf 14027448525) (lf 909415)) (node (node (lf 15235113123) (lf 835591) (lf 15235113123) (lf 15235113123)) (lf 68723839311917) (lf 66526426882073) (lf 140754468831420)))) (node (node (node (node (lf 873787397950718084) (lf 3219847) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229502117) (lf 14362001425) (lf 125906229502117) (lf 125906229502117)) (lf 139100905971885) (lf 122610245066955)) (node (node (lf 663569) (lf 3375413) (lf 663569) (lf 663569)) (node (lf 4094042157) (lf 117661971955796) (lf 4094042157) (lf 4094042157)) (lf 14161633475) (lf 140752388227232)) (node (node (lf 48932092846103) (lf 3195229) (lf 48932092846103) (lf 48932092846103)) (lf 12550840499) (lf 5436448843) (lf 13355938164705535475754)) (node (node (lf 6375596055) (lf 11275378728) (lf 6375596055) (lf 6375596055)) (lf 136901614280857) (lf 14698569923) (lf 1657385143260282928))) (node (node (node (lf 1237127) (lf 3293453) (lf 1237127) (lf 1237127)) (node (lf 96218610196643) (lf 102264782405656) (lf 96218610196643) (lf 96218610196643)) (lf 4228341791) (lf 68725718556701)) (node (node (lf 10403111059) (lf 3178813) (lf 10403111059) (lf 10403111059)) (node (lf 1433647) (lf 136354072559706) (lf 1433647) (lf 1433647)) (lf 15369609413) (lf 1053967672365564066)) (node (node (lf 828750302635262088) (lf 3408231) (lf 828750302635262088) (lf 828750302635262088)) (lf 11363464596172608667668) (lf 14832738501) (lf 7315742797)) (node (node (lf 10625473221738958618640) (lf 1089638) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 11584834533905444192282) (lf 121510330671253) (lf 2039929))) (node (node (node (lf 1286289) (lf 3424537) (lf 1286289) (lf 1286289)) (node (lf 128105521160357) (lf 125355600674856) (lf 128105521160357) (lf 128105521160357)) (lf 106115691421857) (lf 16980353181)) (node (node (lf 99516071190675) (lf 3293509) (lf 99516071190675) (lf 99516071190675)) (lf 11745452199) (lf 13356277897) (lf 1062977070778040516)) (node (node (lf 981886983818403986) (lf 3424627) (lf 981886983818403986) (lf 981886983818403986)) (lf 4228177943) (lf 14966989007) (lf 139104127639725)) (node (node (lf 2886000675) (lf 12482723847) (lf 2886000675) (lf 2886000675)) (lf 35738222026805) (lf 12617996333166656798742) (lf 2072701))) (node (node (node (lf 647215) (lf 3309863) (lf 647215) (lf 647215)) (node (lf 129204361732267) (lf 116560715481146) (lf 129204361732267) (lf 129204361732267)) (lf 9445602263833815416992) (lf 122610245099727)) (node (node (lf 47830433718291) (lf 3375445) (lf 47830433718291) (lf 47830433718291)) (lf 106114751783081) (lf 12175328513094859710530) (lf 8121032807)) (node (node (lf 10805813397) (lf 3416479) (lf 10805813397) (lf 10805813397)) (lf 8120639513) (lf 5839167571) (lf 909359)) (node (node (lf 55528894275619) (lf 16643981319) (lf 55528894275619) (lf 55528894275619)) (lf 95507501207548606221221916) (lf 1794139) (lf 1153060608667254972))))))
set_option maxRecDepth 524288 in
private def p2465318 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31bc4964989863e100c1a5492d910227141bf811f1352268449687b1137a2ec41af843b170626944ce8403072a0d2c5d7821d174e26e2496c023004a22044e2837f023e1f1c4b9882b10c204a408080fb00aa26444c481c110da206c421892d100a200c2208c6d010124b64c8898918ad213649688238102208c4264881820a2202622c3eb07752f763da8730970f16646234881936222041b587bb0fb61c4c1bd899c914f1ea42da488198be26c43dd811f01f6009c0128c6f135231344d0830d114e0d7c19d88a1104a220462748a78f7631344d0830d17ba31144d688a71056241c5c34c5f98de3182624c30d06752e1e0148025170d047e082811e9723317c5d04ae582b20f6a08fc9b1023e03ec5c889c50bf226b45d98c490f5a26f41af835b0b222b94417893d0dfe1ddc6394ae5804e009444f896906762b92624c0fb189226c263ac4190ff131ce3798803098e199c2f44c4998921ddc4de4887905a221a5c8c9b1023e1eec63789a9102a31344d0830d17660d7c6278881104a22845c84c718cce316a441c96f110531b6333866b18da17aa637c435176531b62cc89b4974300a40138ba098d7130436f4af595ea228a634caf51205319e3bb8c658d4a1bb2631c6a50eee1be43774c61902a26a262fcc41110131763c68804975f1bdc37d8bae98b71ddc4014c5985ca025262bc77d0efe020262acc4b1195153e2a7880298a71e2c4014c51917e1002627c7bb0faa306601380230dee1c4c60c4c4d87321f62625c97f114131262c88bf90bd52e1e2da8b870afa26d4623c6750bd531163dd8b91804e00945c887d898871eec5ea4c4192fe24ca572c7c515ca268261fc973187b24bc4304c3b8f762dd2572c6f70df61c0c4dc8ae5133930e626086e297bb1eec5ee4c378f021bd261ac657186712f42e04c319156261c4644c2f904e25b2432c97710c930b64b6896f119930ae11a899c985306d42264c27900e15644024c2581020514422886792f2219a611c7490df22de2610c669183f10ac4034c1d8efa200a60dc40f07a93066127899c982f19a44034c11804e00941fa833f114230444514c158efe2012609c029004a302a608c825104e232c4c0880508aa1e5c3f24c0f92e22d443774c0d898601c2605c57f0b6930261f287e6980f20a44424c058f56227c4c3895a980719fc288862e980312dc2e04bff8ec601c25fec4d50bd92fee1d187d697f3199c4014bf78fce2fd64b58bf392fe25f25f8c7bb17df20543ea4b87805200945c347958f2a1f8a5f6c027004a0c3419d836117d72c3c44f4be987462f9e3898bbc97cb1ddc49986ef17c7209449f4be18e262eea5efc6670bd52e0e381802700462e0c1274bdd8b2217ac5edc667100d2f4e2c98bd297b31dc44024bd78a2618ba5eac7130fad2f4e3228628979f20b44544901979e24025e8c33b11422f3e4128bcd92d61f1a5e5c41b00e12f264b5897f11420cea5e3c82b120d2f1640887d8978716d4482c93712b224125e0c92f114d2efe4bf8900977b1eec3ed4bbb873a1f6a5dccb3f11492ede3568bb58f021bb25d9c9bd17631ddc4024baf975e26e25d3c6a5174d2ebe4c58021043a0d2c3da832306421b8c25a801e975b1d244dc4bab8dda2ea65bd8968974f00a401386cd16b21f225d2c7a1174725b44b7895497431a943664b9f859e201243ec96710f92e76168880497370ee445bc82f116d2e66040854701292e5e2ec855710052e561878b93804e009419d4b83970622125c8c399067626825c7c7570fed2e3642388e792ce239a5c5c6ad0f552e2626386ec970f16042da4b858b2217b25c1c82912e21f225abcb571141223e4a7888e97030c3c1f5833696ff0c341b7823506762df6378889f16f7261c49e4b798d4a1b2a5bbc74f0ea201725aec53716b92dd62c885ea96e70b0413a4b71851a1cda5b7c6a70e761c7a5b6c6a70e861c725b5c97b16d3261c4a34b6782a205640ab8b67003e0a0414380710a0602525b3c15102ae141c286807104fa02525b2c539055e01c25b1c22b03f12d8614383da96bf14e43164b5d8a721fd25adc7b7078e18a25acc93316af25fc4b54b558212041c5a74b5391622d464ac8942969f08e411d8afb95f6002a5a6c0cb0b652d2e19b8b4983f61b925a3c0cb06752d161ea81b50c512d0e0ac86289683111c1ea4b3f905224da59ec10506c52cee11a8360966b2cd44844b39904a228419c4b37903a002a59ac82f11fd2c56005820716292cce32980709663104c3ae4b2f864a0c9c00f4b2d8e621cdc15d853900e12cae17281f8965325e44374b27908a2c9602e8b23903e20e2590c7730ddd2c7e40d80d1103320640054b1d8d76144c39a4b1b8d761af400f4b1981b22c5e0058b1580ba20644bb883696270d84588c969161f261c4554b0d8e0a1b2a585c0810ae62c1e5838842961313f42b988eb160f25dc47a475d8ebe1d740384b05863e100c1ea4b0388762012580c74915ff0fd43f24afd89a614342504afb810220744bc884495f321140404af78fc62bd6413898095e7125c24a872e95e3166c2ce801e95df1bfc3e24aed8e0a1f12575c20f069d2ba61bc87c695cf1bfc3e14ae589822b8e10e86e295c31bfc53a4adf8dfe2a9256ec4c10b812b6e1b5834b15b30dcc1bc8a6a95af2b5c56386f915992b5e38286ff1585) (q (ReplayFast.packedGroup 6 0x28a449f874900c725fc6ab406199d2359451c8d4d110a17fc05380a1012e02140308997010e018c3d687b10bca1e4c3bb8d670f8a34341be8a0d09da13cc2518711145213143b7848115e615245184ce99aca28e46a688850b3233dc05180a1010a021c2f587ad0f6228b43c987771ace1f141b5837f19d1359e442863112d625fc4be8d290fc61f9c4028b0314621ce41ee842b142a1cbc30e83d49acb19244424d5b9aba28b26acc08313a2354e0888c971a8702fc1ea488599ee029c051805f00c622143328d530d3d221632c888496372c6c3dc4941840a0cea442c8851452289467b863114721d243f1898112de25046a18a351ab2356c51085910f76179c2638d649a8734344428d431ab728a437c8a2c9a8728946ad859119ee28e44428a290c62350c51a87bb0bce1d2426387e3130225bc4a08d6598ce28b26aec7770dd9350e4428a29147218c44b64d2b97ea1f12442cd5500be018c3328a391aba164467b80a3014a02144cb80870c62354451a8a2d1a8622145088d0d0f8a25ac4bf897d16da1f8c3f38a190e720f743c987771a522014518842b0d6a1cbc23a85150036125424c85c70bd204bc0784885946a18c467b8d431472164405380a1132e274469587ad1a1a1f144b5897f12fa1f8c39c84c109da171c37284d501ce2212695c5910bd616442608d2b0b8d358e21a8caa9aa3029c051869f102a35426b0c31f1abf1ad43dc4d5d944a356e5108d598cd233d26abc97d0fc5350e37b8d429aab352c6a9c8131aa328646a7c435176228b26a6c6ff1459352e67b8d49814e028c34f4d478f4235164ac89569a87130405380a109e935063348cc69a7f203c3ea4d3d8f8634ee62385b09a730c8c3dc4bc18b22179a483c90717820ce269bc73b1a6134d6082837719be10d467583629a672c3c47f4d318d4e1b2a697c36316aa0d82423c84701012eae5d587c29a5b10ec4034d2b8106274407680e7022134a639e87e29a4f232c22b4d25803605644684b6b96d61c7a691c7b70a262c741e8862e9a43161c66f4d1f8e721b8268ec3eb0fcd346e11a83649a331eec3ec496d95da1d244b64d1796f625ea68ac985179e0cda689c98712a134463c9872e9a1f0c7c1ea4d0d814602841b5837306fe284450480ed027d342e4b687c49a130c3419b4d078e721fda682c0cb0946171a681c6bf0f7134061028b7899ff1cac1ed4cfd983e0f5267dc7390d912e362668b8d010133e606b833a99ef199c67acc5b14592f8e11a87ab0dde2f8c4ae48af92de22ba679c96f128133c62fc80d7120324042d94c038bf2035c60187c899df10bc4034ced8bf20e443e34ceb921e24bc45946bf8032006c35f4b358bb22cd42d84ce9827a2822673c23519cb0bdc1284ce3898e13b2670cbd112d1337e08285da905f23fc082882f1212176a66accd50671337617b879c99b70f7419b4cd98afe16c266bcbeb06c533565e8889e99a716840ad4cd18afe16ca637cc6f0d9520de02e84fd11d620da667cb590d95333632487f889df1bdc2774ccb8eea33262178804998f1dd44014cc58ed21ff2661c37f0f8d234628b862e905b20b44684cc1846a1bba65fc43506c132f63ba8af69977041465cc31506c532de37d87c2996b199c3134cb3820a32c621683628e8b1a9c3a284ab0d9132be3a187e4966f1a9c39d87050d9120764bc881c903f207c2548b36964f2c9c0404cad820a0d92655c30d06c532a63c08bec994f034c19c4c0b81ae302a652c385061e0f7c19b4ca3906e017257bc42b1009209e41387e692db2bdc4b64ca18afe035c2d94c9f87161f1a64ec805178710ac1e9481b97861b2240cc81b1031300e4b98bc70b65209e4c0882712da1f1a5b6c3f50fcd2c2606b8338928f1b2457b8934904b16646014809885e20222a4c6a70e861b244988933126a20bc4128827128e254c4c08b6d0f361f8c2918549161123ae4bb88ea9937125429a84c49933164c3144c97818204425e5c41d1795325629e853b0dbd32466488c938cba1d843fa4c9197fe3232647c1cf0cbe1a6a646c7f50fee197c5e5476d8a8601c432f876c991714fc2624c89990a1d843b18b3300e2321e20e87f8990b1fd43fb841b166719545994c83874232060e8813c98ff10641a64c7d81d6196c2e54c7b8cce31da442c217003d20a6442882918f325c43e24c778ee2200a4c8c0ed027122a645489910f8931ce25a86e29893009c0128c4898df2d643e14c138be6304a636c3790f89318611f826898bf012c09e482b8be620ac6094c578982172a627c7cb188f2efc4b5482b920e1f14415897298230adc0384bed886a20125d9c39f0fb12ca65df85b8926f20bc48485d886af24dc1ab8bb2926f27146088b291342047c4cc8027004a2fb44de830d0676229441489370fba1bdc5d0870d13712fb61d283a7135226744de8235086a2fb2608c9c51652268440a880f1352272421a8c10985710d422a4c198cce2eba486c96f12192ca608f899918be2ca25e8c98712112ca61cf87dd137a1c4c6158b28975f10d44034b9196f624c2594c6f70e1a2ca460c492d925a26f2594c9bd172226e208fc105023d24b65d089b8918325e446048819652247a08fc92d110227141c5811f004e00941868bd08a9f15342a74ba78b7e0d425c1c435176126464168974924b25dc492492d9362) (ReplayFast.packedGroup 6 0x204c3bb8a1d135e2aac40186671ba60f74203846f080a1f9c03886311bb315ec34c4dd388ea07240e78db7935e27a46db8a1d07a60f546e887af0bd2131c26b86ed012a1ab41458aa69ba32e1c2f5859d02b9341e521837f0eee1f144b5897112fe25644be89571ba22aac204847705da341c3ce4b7796ee178c54f8dd31bb137763c08802960f2c1c040493d954609940fd86cb0e9224f26eccaa914860dfc3e2897112b2250c55186a50eee36ac63384c71bb12bc63db8af11bb70a341e94dd99552290c1bf87c512d625fc4ae8dd89b6f1ec46db4dd9900a200c1ac8667122a375e3d785e89b6f1edc5fe8b2e96ef178c6404b678eee1a94123896b12e237544bf89590e961d344998957128636ac633822b0476131c13181fb0d9a128c24184ad09da236c2b889670f42226417c45e3953e091c4f48a1b135a279c50e89af01f6178c36087110bf629b41868bbd15522d9c1b987c512d625c44b4897f12b2261c450895711560d8c1b28443088208ac11c8db71486375c5558dd905da21163bb879d0f421d442a78081108a25e441cc83910ee2ddc10580d30675376623b826507ba07ec19b4db78e22043c025810d04d609a417f8211012a007c26b8db696cf1c445de8aa90bf629b418680fb1bb6290c1b887c512d625c44b4897f12b2261c450895711560d941158db113d226bc3bb8b671a8611d408882ed03561e741ea87390f6a37626edc5fb14da1c440258bbd08e72aa41b987c5061a25ac4b4897f130e22844558365045609ac134847303f62d1c09f4dd9965e12d436f4db187ba11b46d845fb843a26222f1c9e91546374c55485e30bf6290c1bf87c512d625c44bf895912fa255c6eb8aab0eee37426ebc40908f2350c0d281109ba31d243ce87e505da0f7423b45fb8bc62a8c6e98aa9153e043c0258dd10bf62aaa6e8c04b13d228744d7840908ee11e417f83010396025403884d70aea13b42588c8b0a821fea2fdc7770e923754576837303a229b420184788bc72a8c6e98a9f0bf6178a6d8c33703f609925b3c1a508de354a2f1caa914860dfc3e2897112b2250c4b5897f12ba25f435289e9143a26bc3bb8dab18ce20141ac84c710262aac3a4896d0fca24543d588030c6218041ee87af0f62178c55083d307aa2d9c3134d43864e350a48ac7ab100615f433385e68bf7012c5518dd30bf61ec448a893d90262aaa48ac77715521a944f487491baa07444028aed06aa1d9c6d582ff08da24f41e981f1048917ee5518a9f1ba617ec55589e9135e31c448a87b7165e2c6e26a85e6922b1024086804b021e2a8c4f489af07a60f5448a8af10b320a340ae8db1039604fa48ac10d13d228744d78b1b1ba117ee3bb804b153e046455489e91436279c50e89af0e9237446ea8599100a200c3e185fb1542110c22089150cd6208a6eac6a512d625c44bf89591266255c4a186cb0f3a1bbc0fd82ed0456098a6e9cbe7153d37463bb86a5021e012c08688030cce179c26384d709aa319c04a801f047e24f24a8c4c712a1373e25f80709b9b07240ab81b69903012c6404dcb95522a7c2fb8a431b93012c6414dc784de2dba6e2c6311a5136e66dc86ec8b9f1a943bb8aa9153e17dc4098a431556012c3a4893d18ce173c40149518ae213b249ec93f127a25fc4c3893312a21b2c3ce81fb05da098a3ebc70f0fad370e1ee8409155637063a487e49b7f1e6c689cd13127936f6201840701ed36ee2c38aa09b731e942ee4db7896a13c26dac79d0fca2fcc4a94db3897e1b7a681c3db07a605ec596476786d60dcc536840308e91d963b2806f0ecd031e0638d029b63061c6d287fc9b5f25dc4714dad8d961b3c35484ac9b571a943bb86ee963727a44d7873b16362a9a6d4c70719b9369e18a843b07753696036806b0ed1368e2c9864f0ff232645bac627057605ec5ae8070889706c40da8b748893112c04784489b43110c6cfc671100d36765ab83369b37198c33080709b33197432f80709b2f152c2ec4d9580da01bc2114d938df61f145d486f09b230d3c1a5818501e5363e54483e51531363601886e29b170c5421683609b1325743d54d8784221b8262cc04118b1361601680310b8d360e2c885c4977308145dc8d00893f18a4315849f0a2d360635286a7159535fe4bb884297732ee419b4d7d892a145a5c8c6ed17221b226bdc02d006217226b2c30f066d24d66b289349af31d0c3f14d7785ee1e8a671c0a70142338a6bac6f90d9135ce1a386e2926b28e40308a2d0b9a029c05089d1010e18c46b98a290d4a1d2437c8d6b0fc6131c4c084ed12de128c49a86c89ae71c3427a84f3096a1362481c96f1205018e3cd806312a535c63ba8bec9adf25bc49a485f92de217a6b6c4351ad93546396862e80c333dc0308d51146935b61868b6d06da355a6b5c74918ce345c3f1406180c228826b4c6451439359e32288849ab31ab43c08cc09aaf2604686c8af06c522d646988b491a3006c05f88d099d31cb41ed45e588760d8a2a4c0c502b5120606b85b880c328b46748d6514723534442859919ee18c403085e7098e02940518777090225ac4b8897f12b225f44a187e70de6201458183dd046a10ac21a8a15141a356450c83a108e912063bb84c7014a02844cb89d10f8a0dac1be837f06e628345048a11021a135400f820f04c609b411587110de6))) (q (ReplayFast.packedGroup 6 0x20e63528c671b56341c11d86c9090620e246fc1cf08f509861308a9e908b0f742048aab0fca1d2455187111bc509860d2836b07462aa41ca8a6d061a0e842f187c5108a25c44ac894312d625fc4ae88a112fa27a44d7826115461c446f188df0dda1ab44018aa70cce2bc42f585e71a8613540888b2f16ed237e26386eb12290986352826118cd21165fc8b98903b2074005483988a2286c4d68d0716f21b24103879d0f360be4293889b095a24ac46f47d7834a0e8c1d08a43072a29b41b589090bc6091c552845110262aa43e2897112b2250c6f2895712d625fc450897d061a286c4d689e71556211440282c50fae1d4441c82f912f2225a3ebcaab0f361f5c3f14b9992d2261c455897112b2250c1b286f301f6131c2f748398ea220e2591c2f900ba2c8c44b493d97ba0f4a46dc96711b524260d2836b07462aa43e2897112b2255c2f1881315522aac3a4879b12da1f5e2948dde8bc71ddc552447385160f4a130c4c71229069650e89af0bc6069423987110bf629b4186893d14860dc448483010fae1eb43ee8aa90bee1f244b5897f114209841ee8407066e01c40fd84bf0dc509862f1893d1486041423985fb14da0dc418681a50e22242418087d70fba2aa42fb87c912d2261c455836504561ec43d682ff143a26bc23c83d507a606e40bb826100e209a425f82110dbe1d6414847d788e617ec536893d14860dc41868711034a178c3eb8aa90bee1f244b5897f12fa22845cc82610372378c23c4b99848e286c4f389ad127a290c2f18473034a1f5c55485f70bf629b41b887c912e624bc4308105061a25ac4bf88a10e2225a44c388ab06ca08ac13481fb066e0f7423c81b9024e0124418897710860d8c167890905fe27a450e844303922e62484c4730bf629b449e8a4306e2178c0828711034a11dc23e83dd0372242413087dd155109862fb87c9187e09825f5c0cb067111ce5f585e31a3e11ca46cc97911b1347e0d28c809a0f1ce43a48aab192b10243fb4c818e261f725f5caa3034a24f45f58aa51a0e2aa25f5c1a517a924f649e8c80960f1cec553493d834a012c4d781d1027e36f423c47679a3e1e722e7c0b902f203da113c1eb044d06962f18815034a11ce2e687bc834b06941238a1b135a279c23982ed0b9e2a8c2fd8a6d102a2aa46408a4310262aac4228aa483e707cc0f883d28b9f11cc17681a50bc6173450d89e7102a2aa46e587c312e225644ab85cf14860dfc4098aab0e9225b43d1879d1b4214a42a785730efe2c1a2e7c1a5190111ce0d285e30b9a11cc38885fb14da0c342e783dd08de20543b34909861a09b413581fb04560cdc5f583648b9f11cc2fd8a6d061a1c440d285e30b9a11d40dc88151552372c1b987c312d225cc4c3892f11562184130826b04560d940828c81148511ce0d285e30b9a2a8c23985cf07ba100c2378a6d061a1f6c3b3caa91b961d9c3e1896b12d225fc4c388a111560cdc6d881fb045609b41b2804b11c7041452145cf954611cc0d285e30b9a11d40dc88151552372c3e18973125e2184130826d04d607ec11587c312e624bc4308969130e2424455897112b2250c4b5897f126606e41238a1b135a279c6d58c81148604141bf812706ca01243d387a910621b342ed85dd12ee19bc24188e3099d11ce0d285e30b9a1c4c5548dcb0f8625ac4bf897d1b86178c3898aa90b9a06946e587c312e624bc430897112b2250c5528475037209846d5822b0b9d0986022804b148604141bf8126834b178c2e689e904c206943d8847308da350c6e744738f5a17ec536830d0e2227a450e89af1baa2aac6e983dd080e101403884bf192a1b7c371873903f61f944c0896f11460cdc1b88a43009613d20d2c2610bf629b438880fb0bc617344f481a508da350c089804b08e5069613085fb14da0c3438880fb0bc617344f4881515520dcc3e2896b12d225fc4c388a111560d94115826b1b62012c23a81a5022909862f185cd13d224f42368d43022e06ac13087b107a9098649e846d13d2178c2e68d43022e06ac5828a6d0226012c551826101f611ce3ed8472927b24f45524de792fe25f43f24dbd816e36f26eac4091ba711d46a181a5022d2d9e15583d2927b2a8c35282610bc617344f48777102a2aa44098aab0e922d9c5218113022a17dc00c808f0f8609144b88b3f12792d9e02581d11baa1d9c57642618bc61c4c5528b6704ae09842e74dcf822e2dde0d583d48b9f2aa42e687770b9e1f0c4098dd50e922aaa5b3c71315522a942f185cd13d21ddc4098aab16ce1d2452181150bee0dfc0d981a50f8625b46ea863109d21a625b3c71315522a942288a1b135a012c0e8876716ce1f122f1caa5153e091c50d89ad13ce28744d785e316ee1b0438885fb177a29b4554830d06e6374c3e2896b12e225fc4ac897d1142255c6f1847708f20bb418087770f3a1e8439c85711b9e290c42287f7155521161b987c512e225644a187771bca255c4b5897f11420c344028443088221126f2c2390d621bba6e7c7110096072c6e784f49bc728744d783dd0812101c2028337155601c40fd84bf0fca378639c86e69ba71c445de8aa90bf629b41b987c512e225644ab8dd305da1ddc3ce87a10a56377e50d89e7100620142a78573034211045834dd38e2217ec5368bbd15520dcc3e2896b12fe25c44ac894312fa) (q (ReplayFast.packedGroup 6 0x387651280170026005448c4e1b85ee261a70cc30f11a9385e1d287d89c27384c0a14e158fea1fe420e875c90b3216442348ef801623ba709c86715f13846708838f070a294a708ca57071229aa707c37d06e6294a4e8c3df13a1383618a83609c1709fc39945698abe15a42794e09851a340a703c0ef082e0d322efc1050bbd38161bf837d1475380e26186e49c030b8c17381f89bff024c2b28737131e0a3a6fec5690aca12826fdc043007e17b26fcc1b3022937de2b484d896431ab45904df19a5a37c26fac7730e3937ce0d7815a9be32ebc53e4de392be24bc35386c89b1b00bc6c64d898d7a324619087b898cf165435d87b898631c1c3858ac697730c843dc81ef069528161a683530642088a500c73d0e922b124fec5c7030e17024fcc3230b2e1ee24fac495096e27824f8cd1d0fc61d2453949ed95ea1f924f4c06d02b52796017802d06a52786397898f0edd262e0f5898a93bb1c2c3e249d9840a2e024eac34f069a0adc11149d1861e0e041028336939f10b41ba84549397144c25049978e1a1f6a4c7c72f055e1cda4c5c2ab0441261e18a842d06ea08d41b08c3108a925fe1868de292f31bf45dc4977902632424b7c6f918cd007e4d9801e92cf26bc4b34965935625924b1c9cb12c525864e3896092bf270c4af495b9346256a4acc99b12b1253e4df894e925f26ec497492b933e24aa48fc9a7123d24664db8918812b265c04a4917932e245a489c995122500f6015803c8067263401948c78042231a113c02f044d029616b80a4809b00ac02640478132011a024c0990091011e01a8046809300d40244095931e025200bc0170129005600a80948027004c04a401f93da007a4b3c9e9003d25964f2801e92c7281400f49619402007a4afc9fd003d256e4ee801e92b3275400f494f93f2007a497c9f5003d24ae4ec801e923f278400f491993e2007a48bc9d1003d244e4e7801e8117022c00f40898112007a021c043003d0106020801e807b00f400f40338066007a463c98b003d0236046801e807f00fc00f405d918e017244ec8c711390206495808091e324ac478483d929e20f2410c94f104123764a788dc8017259c005490f92ce244a43cc96710f121664b3885890ab259c42a483592ce20d247ec979123d23b64bc88ec911725e4445487792f221da444c9771111214e4b7885291ab25fc6c4449192fe1242469c97f123122e64bf88b890a3261c428484b930e212a420c987108122f64c3891685ab234c16a40b591a602d2449c8d31179218e4698862909324bc4244875925e243a0f3c95903cd1eae4b287aa90e7258c3d5485392be1eaa428c95b0f55213e4b087aa8b1f23f42c7449191aa124216ac89305a9079e43a81e6909721cc0f340b590a602d2424c8510169210642780b48103212c040483d9092020202ec84100b920ee41d805c904320f402e400b9042002a5b8c6bd16e135ae37c8d6a97231a945c84b55806e2d525a7c039169d031e06280c691a316844684c038716300a692c5a11a49364e3528d9292fb1ad44be4c378d5a30da6f7c3a719012fee3878bfa9bdb0e9c62f4c1b863e306a680c6fd1a01323e4098c8e821700dc08541c1813607020dfc09b037d036e01280da85f3027417c4209804e0822105c027041508f601c823c899b00ec26644d180761342267c03b099d12be01484ae895b00a42564573813e15ca023c023008d012601180489bbf1c345de42278556089a225c7bb089532564088c94992f0e644c440a5814a377a2fdc3950bf5322e0188c8a96e700fc64b44d980861362078c02d01e103d601680f481e700b407940f7805a03da181c0a506050c1e05283068613029418441d38146074a026c03d00990a5614a8b72822300fc0884115807e0452089c03f0225090e0208242822f00fc08b40f9805a03e2182c0a5060908a6017822884830104120424580820912262c0310989088e0178222844b00bc1124221805e08822e7c02d0b9d35f629a8d7c993700c464d4deb8e1e1f6a6f4c5f719bd378e3d3831704121b2a6efc2a90609375603784289ba72a9c6e7c7751009372e28886269b87144439a4dbd8aea13b25c5c409199925764bf895d171536de288856e834b2a940d2877715ed36c61b88b3c929b25644a64dab8e0a2a8a6bfc9570f8d354e33386989a8711044024d1f809604fa683cbf90c4d2dde3348802834b2ddc0d286f715be2aa461fc3a30fb92f7619b88a392de228a5ccc66915412dde40a8aa915be06924a4c97f12912cbe25a84a095e31d6425f86e692fb1d6439785350dbd255e6f3896a928706bc1ea49338b0e2a7a48ac75d0fed242614283d2915735fc04048a1855e0a42430c2a5066d21161fe87e685a70b4c16883609087034c1fe8338907f05cc19c483980ba24ac41f47d7985e1f123b3c1870d3109863db83d484b71cf43f241a5834a0e8c55483a114860e54536830d048e11441b5825b020a17dc3e48969130e22ac1b189e7135a286c4b9892f10c2110422182610bc6200a130c66f01022124421894f12ee21c44188049024a049c06981c084b72a9454f82610bc6091c0d2836b07462aa41d0839514da1f5c18687c512d625c44bf8959126625f445089571286211441c8aa30e22096c484847a84b71eb4176825b0ecd24264f481c9039e200c3338d531b6d) (ReplayFast.packedGroup 6 0x23546258e770be619a45df88dd1d460cd475289ee866b10ec6e783349d473a8c51143358cd219bc338838913ba25ac625830f172625a44b88c0711722efc385843b100a1dfc19a49219062011a46ec57f01ae32842da84890a5a12bc32188dd12413a661c489dd12d6312c18783b31eca28945508aa30c923a647354a258cb23bfc34b89b7144a15ec5e587f89ecb3d9450e89af19122a827b2ceff191e26dc51289769ec7192433a869a9ec315cc02e88fa9d970c3c1f48eca963f0c3c71b8e7706762c7c6514f5f89561d2c7334f5d971e10744bb4f5b8cb23d4479c8e1f158e30c425186a71eb31cec3644f57958a26ec5148c8c9eab18cc2d84eb59d6a3aa6754838907022a6a754c43b100a1ddc7548975105a3d4c54b4ea993ba2b3219ac8471d520cd2166c8cd1196228c45c8e371aca0eec16683b89ea70f7c71c4f518cb2164456e4ef5951e27445514eb59026399219acaf91116219c72b8389061e15fc73b85f3184a21445928eb5061e0cd4068824f028a078c77a4f4f81ae16d27a6c6450b262b727a5c3ef0fcd3d263a88f4785e61e8a7a2c3ed1e871d443f24f418d6208bc3774f3f9ca629d2101c8d9164a080c6d64f3d9e0a172279dc5810b613ce62c885c09e6f0b141284f079e0e06fa38cc1e50e313b8618786310c0a360c1dd80cb1dc13cd645183389e6715cc3cf4ee3907222441f5830f1dc50b36613880503fa066c1668f3195f21dd477b4f2f97e622b2796c2f90f453cae38686e095eb2bd468e4f29870e2c22790caf506713b8e5c08ee31e413c9e17987510f393c96012802706793c8e3bf8277112228ac41c4f21877a07f413b4f1f8e1a1b8a78ec8e509993c6e2178e2b87be38aa78cc4c709413c5e6f9862c9e2b360c7828c989e27158c28b4f099e12189a788c88904ed3c3e56886a7158d250606589409e1b1af43dc44cf8c1a148c308448d891a133a785c4cf0bc13c260d7862c9e0f20f44384f0582f202e40784f0382f21722780c8b911953bfe2c9864f1af617042e28c990c4e032c0bc80b902b6125429a83390122020c1ee85170eba1ff277dc30f1df53096187833907760ee4068819b18493bf63ab87fc9df70fa441f4ef98a622c9277bc88b04ed3bd613b83be994f0c3c1f48ca69de725c45a886f29de309bc3984eef87da1f9414d83b89c471dfc7114eed887e10f457c4eeb81f60dac2f2c3150bc92c4e381823516261f12774ca110026005c00a895a9dcf15ac3c94ee58b22171a0cbc197015e0512771c1991da12e6e18783eb1a3a1f942988b9b1dbe05a40b983bb1dc30ce445188ba9dbf190441089209dbb00544954edb83f2023c1214ed9802a258266bc35719ae2e4a5cdc30f17351c6638c827680470094011811f02493b5e26086e69dab13042e34ed389761702768c30f1c6e0ce441080ad10d605122c7c0050012163a767cc271d930c3c1f5883d115621ac7648d1d0fca18f431f8ca3173738dc14d8b9b113d3b26187898112f6228c45b8ec907753b3638d82769d97036419e4ec9861e39dc19c80d102893b1e2c280d10b653b166318b51109d3b0e33785da972f19bc5cb45d98aae1762760c66f18a53afe13b83bc894b22ac2528af89cc3193c3fa87f90b2639845ba4ebd8eee29d275dc77514ed3ae606a8128894b328c252881c903f3adc42886cd0636207a75bc6ab0d52207275accd10a5a16d2759c5830b0a2072758c4a30dc53abe35a86e09d5b2ec45674bdf915a0d8c40380fb17bd3aae42889310d953aa641a80469d4f026404e825285a30b1c168824c9d4b26344e68c8913e53a8e4ca80971912289a750c9c7146a32245634e9f82820eea74ec58501a22402252c583094a16c274dcc2f117521661b182d310b2042a74cc3dd0ff13a5e5598d1914993a563bb8a969d27331c54c4e9193761d5c3ba89c29d1f1dd45624e8d8eea2a62745c6a715653a2632a8c869d0f035c742c9b31a32266a741c59916e93a065248aaf1a330e9468c4e7f8e1a1b9a73ec6bd05061cc273dc57f0bb539e62bf88529cef0c3c1f48e7581b20ce2020c01700260102739c867111609dc1de80ad028939c64458af89cdf1ad43ad86e49cdb331c5184e6b840a1c24734c8a91ac9399e10286ce9cc310745e58b5d0a8218b473085c89ccb394c5674e638eee2b3a612c2cd18492dd63fc87f516ea18a272fc5651af9368e32787f90fea0aec2c98d7b1b46397c0c2807116ba18b4730c0b91be5397e2c9864f0b89397635786b115f5396e3ba8b029cb30bb43d04e57871238de1878e369cab0cec2d4c7a50b521b32729c77716053946263896e9c9f160c2c288189c9b1a9454b4e4b8cce03ec61d4e499c1e1f123c2c78511aa391e2c6800a8aa7154c5934e4599de295a721c43f100d39063dd87d49c7f28ac4fb8b269a0b08146208c4b0d9a341419d4e3d8f022c0a3c2c6b304e7162c46a41e796a20c3c35688d50b1a162c71e86ef0f0a211c005827303fa079a71ec233045e2bea71dc6e30dbe0ae41104e3985ee1152717ce2f0b8938de1f38201066d38d63dd8e338e1a1f52718c8eb194538be2e080cb0dae0ce41ee87fe926f24dc4b44e2d88763832715c2f707021152714c3a50fb9389e47484ce9c4b165425d84a09c470bbc3d04e21887e10f45934e1f938e28d45688c8d9c2a198c330875d1919)))) (q (q (ReplayFast.packedGroup 6 0x19ac68e8f450c7218ec5928ea09ce338bc51989ff138a0fac1878abf1ce226044bd88a31c8a0ce455480cb1d0d39c67178a3313fe27141f5830f17363934686c19b033e0eec68688ba9c9b395c7674e4587d60c3c45b83bb1cae309c0cd8ec89c831d243cd4e2f87d60c3c1c4870b13ba25ac4b88bf3189622e46a28d1d0fca3d1479283371cae3bec3a7873d03fa38bc1dc88050eee3c8a717cefb061e0fac79288011d06328c77188890c0a3afa467c5c5112718c468e42cd8c7218ec71041e792f622f430541e5912626120b2c1e702ca299c1668667101e275c505830f0766390452b8eed085e0f7c1b68a5d0cd619b43348a5b119e29642c08e2f113e312c45b885111960ee472b880503ca115457c877505ea3bda717c3df085e275c505830f067239dc06b80d11c5e10bc46684571cae3c1a720c80f133e283477f8eca96131a9c429494183a21a6a166c2cd1c89207e1c18b088e37203c32c85cb0b8a1a843d784e50fa90b36407899f141a3bfc75a416583ce0c3c696881f02ca280c51b8a9d085e0f7c1c082cc82cb203c333830f07663bb40b2836f0e36227c62588cb1c822a4c5488941152a233c54785811c9a2142467c80f0cb20cd461d88cf02561a6a720c42f1ea5250640783b30cce3bb40b28e40919f203c32c833518761a6c05b817f01e11c6e0b2830f1eba19ac336871b119e3bd42c08941085e0f7c4e88f5306723ca44f98a27119a0344717c8af10b220124a0c30f1726285c4f18a950e0e3aa475048cf861e233c1ef89d106722abc0658334919f2a4454a894106691c6e336866b1c6e203c333830f119e38bc2c08e41085e0f7c7a98d65119a232c0fe885311720ee472b88050e361ddc13b89f7145639c2720ce35152138be5478aa51a8f10bc5d848cf901e0c3c32c86970ae238bc5488ab1085e0bdc7a987010eee351c4674e2f901e38bc7204f5d952610bc739cbb11575059618786710cde19a454989ef144610bc1ef83811ea6233446588a31172359419c8e370776395c40281fd02ca2be43ba8e729ddb192434d87f50ff20604753c2bb0845207e40f8e649d432be47768c149d2f3d7c57c4e878b2619142e2481f86de207a4dbc7071a6d207e18788150f7e1d1421d8cd71eca352c72b8b03184e1dd43bb8f5d040a1c1c4db866d1d0e229444f8b3f180e2c3c7538ea106c62be440f8eff1595207e40a87fb1d0a160407e881e9d0f20546a58f5d040a3a5c19d8eff1d0e1fea4dbcf5d040a0c3c4db88a5113e301c5878ea71d420d8c0cf884d909a19ca7b2cd4b061e10ec66b8f64936f3d744db820507ba35927b2c43b0cd219bc338830f1cae2c0c3ba8f5d040a1c1c4db83dd1aca229444f8c07161e3a9c750836315f217540838f5f9d6e21424dbc9b7199a2af24dbceff0ff219244db4f5d93763bfc5624f578f0220127a8c65f0ff138be32c85911c5d3a5e40a8ac515663a5c102836f0676032c06b8335154d34de1028d369d37205458f8757126a1fd2643c803198e1ddc5654745902a352c38687d50f5a36344bb865f190d079e0f3874514ae35262178c89900a28963bb8a6091fb0ee474d87c48e8b079c533881314ca275c4cf8a0d14160c3c7a8866711fa296c6478a2514ba19ac3368c8914be1c147ab8a590b02352453187750d4e1cec46a885112a624c43cd8e570e8a2c2a7adc8f50ae53d5e409899f141a3234765ce5b14c53226647899f141a25da47ec9d7133e26745068a0b14ce0c3c1d986710cde19a452e8c891cc2297c52c87050afe17cc3e1896b177e312c46a8e5715f223f475b80d11d8e16d425586c51d96190a7a8ceb51026267c5068eff9c2a197c6a44eb5998e298a166c2cd1ea53aa6102830f1c6e39dc19d8b2501a23d7c75b8ea5967e213a751cd450f353a8601a803913e63a66102824e9d07027c04e87a09caf10f460a4bff8ec22ffa5dac19103812c7e7ae86b50eae00bc01886e48ff700b401889af0cb2172a19ac6591b05079e7548eb5061e0ecc696866703ce271c51a8ad5066a2ad464787fb158e30c41028a25157e2c7c55485811a922b44353873b1d552c7e32c8e1f1eb61a5c3ba873b188215c44a9879a944b192474147fb991e28d44e389768b531ab44278b5117690cd651a89c70cce19a455f86491cc23a84554857f040a28d44e38c8f0d361a5c0e8857b149e2f2c1c380d70ff60cec3ae889f15a21a9c42841e79cca0e244ee896b1896395c1878b9312e2301c620870b066a079c73b8a251d3208147af8ea706762c9406b85a91066235402386a90d56093c01c8b1e9d33199c4dd8a29191e3524735ce5b1589352670a891508363662512c38913ba25ac0f3830f0cce0ecc512858111aa1a8c6a48e6b005e00c43728757137e1ab44e14e6b8cce3a62512ca251cd6352474c4e6b991e00344db86490b323d8c31481c902b528964d98a2119122ab20f3c38913ba25c44b58c410e16199c0f382051cd60f7446e8a1d135e323c48a8d37154d237632c87f883cf23741878c4b1726199c1d98aa313e6289c5128f57158619ac33681e691bb199c46e8a1d135e3a66647897691bb3d4464789b3144225da19ac389061e27744b58c4b172625a45e88971180e310438586670cd23a642bf85f311aa0cd41028f5f0d521aac7538b1f007600dc2ee4335871227744b5830f0afe) (q (ReplayFast.packedGroup 6 0x1e1427e4fbd93762fcc6208011001e00344e187430d4e1f8c6f185a511a93eee36285b49f7316bc19d4fb78dee36366c689ba9f6b08c457c4987930e259a7d9c833008d3a160e8847e999f1c24102899f999e1f124c3c7b7006200b432c85c8914b199c6964341914a268c006800f00220d044b287b11f590d061a08451130e267c3898e84930f22944d1834113ca0c7c4d383dd05ee261c4df4341937e22944d1839913560044007800d073a24ac1a0831f134e10b41b5830b046a0d844588b510e1a318c4dd4341914a268c18f89a7073226ac216836b06821ec418587b70f6a0044007800d1b1a1f544dd880f12c60f943a48b7d9bce2f7a452c011001e00345be8963101e22927d0c6a90d562062742c067005600bc134826d05b20c12452c7b10faa1bdc006800f00222df44b187b106161c3438987d9137624ac4a7836b040a3a1449d8d010e721fdc1ee83371f32229411a89ab180e0bdc1264e8586d60d046c289af0b9a0c2c4438bcf0676035c74289ab05ee3c7e11a824c96fb0044007800d16fa1c347624b878eee36d25bec7b116fa0dac3ed4b7d8f6a36344dd8d85135e1ec4185803100560044007800d09e21f6c263894f0d4a2e1c06b899b074e0e9449589ab040a1bf41fa823516fa0cda5c3c6a50022003c0068b871256081437e8b7e970f0d046c289af0f620c2c3db8011001e00341d383a313560fd419c88a313023e843188635123219d43148ee1170d0d0678f8341137527b64f68338868326fc0068011001e0d046b589629f630bdc4e74faf8d4a26fa7d6c81518993b164dd89799ad6253a1a0c7b1101e1f644078ec50ff20f743fa87390f6e35ec4d789b306160044007800d06d60d044ad8fad0cce3c7c4dd8cd513360e9c4958979137d33562bf85f501ae335466f4d358bea34d27d6c00d001e203c76287f906820ca40088fad16b624627d6c80f1d8a1fe44d98f9913563eae3348bae9d8b203c4d987b10022003c0068659135e3c7c4dd87d50e26253c762892a9f5337dc2764ec58afe1a9418582351d893e9e5d789aa9f4b1ec43ec4fa3846a24aa58bc4ab09522c5a78fc7b5006200bc78f4fa18022003c0068c09123e0c7c5b6895a9f3f1ce43a486e513753e76428897a9f3715943164f99801e00347cbc41908120ca26c2c7b71b0934c61038d309f2b1d6c3ac80709f2708d43578365020e002a7c8c0ed0699126e24d855d09b13e3e26484cb15f53e3620f842100e130463fb87f50dc206246084f8b8822104c6cd80710a821fd26d1cda30c9e1fe43fa8411082615040384f4f8afe17d47a74f8982a218b27c3c9810fc9241e2bf85f501ae241c2da4f85892613627c1c8d511593e062fa8ca09eff0abc1ec4b39967222b27bec7b107aa0f6c15684289ef70f5415683da97cb1be43528d01046a2f927bcc3e51c35355e0828d569eef1e6c5d187c49eeb068c34c42c98592077c13a4f739a1e0f6417088a09ee308743704f6f85ee1c2c3d04f6d8d461ecc71b86c89ed710d41868d5715fd3da638386a70eea1b24752cda91882254a69bc6a71d4a34da101c573040623da7b3c3f9037a116a7b2c3631d9610cc4554f5f8fca1f8c1fc83f70a523d827aecd6f11461b2c38dc7a7066d11a632c87f50ff20aec38d80710a7a1a5c3508469035306a40e9471b8302061438d4f539d4a1b22798c21d0eb61d641a5834f030a01c258ac1ff16293ca61fd8f238eaa1f9277ac6ab062223526b5c7490d4a1be43bb8ef50dda2e446b5893f19e600a42968c4117e625545bc87e51d061e6c0ba82a31c2d3bd63bb880510061be435287490076155477a895512a635bc6798bf316f21b245d08c630fc6120c79488e5099a174c7914f298a5a075c46c881d095a1614791c35910a53bde01d8ef69deb1ddc40185550076201477a81a10df21a943a48e830f3622ac47a8f230d922cfc4c187e31e4b14a42b94f238aaa149c2b94ef7964a3b4277ac7770df21d2416782c518c6344c3ce4eed961e21441b183610d5e03f40808b4e9dc70e5c4c44ee183560442768c5551d9f068457c4ecb86c60b3c1b24ec9819a0c4c19c4c0d8b8a171c0c48c0c9d7f1c4402584f09d6b1b6436d85449d531c243e24ea1897a3ce273dc015002e00fa73bc1d1027d39363358c529c8b1c0c3e24e3789461702717c66b100534363348aae99af16043064c8980062e6e21d8c8896af17e406b8c9f12532d5c19c45ad8be639ea14bc1d9052e09da0eec70514bd05960ee820a80f317cc2bf85db19c21f1a001c1651c5e34b421d836f1cee2e6c66b83eb061e01e471b8b9b19ae000c44f85ac8007347431f8f450c7a20e444883eb0fca1cf431a830f116e39141dc8e57000609da2d6cb9b1a3a18fc7a28cd70c7a208449483eb0c6a01e418783390b4e16b46868ed11c9a19cc1dd803b006e22ec48685dc80f301f403c807f0cd63b3a5cdccd71cee2e6a66bc7bf061e335a73bcbb114552e6e1f5830f184e2e6c71bc98112f6228c45788b7170238dc1dc83bb1cae20140fe819b0eea09dc4488081006e0d8a5cdc3eb1a3a2e6c3348e7713ce3b844f54e17964a153c47b85729223205470b486390c62442738c5730f4138be0b28d2d06de10ec7178a3313fe27141f5830f1ce219ac3368e77130225ec45188b7170238dc1dc8e57100a07f47984e778cda) (ReplayFast.packedGroup 6 0x34007801112c608143848373061a263401087c512d6312c19d8337090e333c35586a9103203443fd448782e211444ca8021054e1004462874b107100ae102870906e60c341d9899500421f144b5896912ea31045f98c4b161e3ca419d833707fa3ebc651883b10ca236c7e3802b01ae03340a18de10f4a1b3424384ac9f8f110c1b1819f100d3ebe3a98e67012b14b43f1402b805602524cdc0ad028502561b9896c8057266c1b98205061a1c243e2896b18960cdc1fe83dd06762fcc7948969161e31040328995131a00b40158011001e008400687e1199e399c35386ab0d5214b44af8819164a02ac1b18ecb08562be41e983d50a8e0a2c0e88095035604da6f0c30d131a008446a8ef50d52206407e80cd01690d066f083409e870fec7a14f2d8a523cb2762c44302020d8a6f0c011001e00346f087111d8937861b9803100560044007800d005e13d42b8894f1ad61ddc37f89bb1bc23dda7ccc7c719c333842ee49af8d6a1b921a0c9a70022003c0068faf12b20034007801112c610247cc800d001e00444b188130022003c0068ccd0ff224643188659068226ba7d7c3a11f8d269e7d789a69f9f17cc3e34faf88762ec44df4e9b801e00340088fcf12be3a6c7d789ba9f9f1ab44df4fcd874a3f1a7e5c63d0fc53f260e883a1027d3f1e016802b1ced3f0e016802b06d60dc47e44fbd869e11741a84fb7890a13f27d3c4630d353e8e08485da9f3f25a458783649187208446183fe9f331bfc4df4eb38c4e246269bc7071a6d37463e28d8590a225a2607c23506fa303c4ee4cd188060f4a5dac7730d5a2f8a4f2c38b16ad26ce33485ac80cb01943bb89be930f1df4337880a909317cc668416d88b205b422a406580ca20120a3c5270a523362094c06708ae05bc0b58cd080cf05d40b88cd080cb0044007800d00ca110421a843b0886259448f831f12b6261c7d18fb712d6312c620896900ca1ed44ca898d006200bc094877d15f222ac03389bb1d221b92033c147061626544c6802100ce3adc3a6874b10a2328c75980d903fe0cea094c0651f3204a4238c8130fed04a67d18fb712d2200c09480651f3225c45a88d4512d631044d987b5132a2634018802f0e721fb43cd854d15f2019c4dd86e3171e01a603489c28683160460140698022003c0068068825301947cc8d8c80d32794590894e80cf051c4d9830b131a008475b88510d9607fc7594065801a004400789631f4e247c18f895b068225841b98d85135e3edc4b58bf31f3e26544c680210fc61f940ba863d07f62c9403380650cce200c403877f0efa110c57c4065801a00440078fa7123e0d044b08f9f063e256c1b98fb712d62fcc6c289af0fc618d448c86310f6e18a431381570a2202540078011001a0d044b08f9f1f4e247c18f895b06e63edc4b58bf315fe259403281d11f861f8c3188d85135e18d448c87b70c520f441e68969161e26cc185802d005604fc09b869908e203ec2b883651eee08ac3b882ea80cf0044007800d068225844b18fa7123e0c7c4ad83731f6e25ac4d9830b0f6a019c0188069005e1dac3728fbc80cb0034008800f1f4e247c18f895b068225841b98d85135e3e7c7db896b17e61f8c31a89190c621edc31481570fca0fec0ba863d12d22f4458787b1061601944ac8ee110923f1c6e84125824a2ed40944fc7932a00842bf810519be0d8c7658ef70bb93f0e0068011001e3e9c48f831f12b60d044b083731b0a26bc7cf8fb712d62fcc3f18635123218c43db862902ae0f343f283dd15fe25944b98c3d12e235144d987b100ca3f0c4a089591dc2035c7e381b9024604146e8cdd1003d3f1e23d869d05da15c43d14fc390921a6c0e8899a9f4f3f3c7d1c00f002200347e38fcb12c9363640987f89af70fac6bf48498022003c006834112c21edc018802d0bf23f0a0a3c011001e00341a08961005a00ac0a3836b06f20dfc7e48964828f051c07e899b001a00440078107003e03ec3d887b7005a00ac09b85eb03a2199c7d3414790920044007800d068225844d987c50022003c006834112c236144d7830b005a00ac4b48b0f06c60d940a385f9133610d44b281d1027e0e844958235137d051e1858011001e00344b48b0f06c625ac6258bbf12ea36144d785850876110c48f831f12b6034405a85b506760ce40b382a307ba3b1c4ca8011001e008400686310a5a328c3fc886512c618d40a349e58022003c00687111f46253a4d9c011001e00341a089610f6a1bdc3828d8c90930c2c42489ab1f8e10d44f289b306c527963d887b7005a00ac008800f001a03ec08380fd003e266c2f5868d026d26ce45a89751f6d2126008800f001a0d044b087b71026258c7e68fb712d625a44b98bf317a23e7c3f187e50c620f746bd89af13ca18d448c88490cce19d44d981070b5921263db8d7b135e16143d8830b0022003c00686290282212407d81070bd6007a7e7cfb712d62fcc7cf87e30f6e18c46bd89af0c7a1f940ba8969161e22e41858995131a008421d8eef1a5a395c6138363164a067c57c4f9f8f6a00c40178f9e9f6f0044007800d068225843da87c515da3eda7e6c00d001e00447e5c34112c200b4015836b06fe3f2673b899a93cb034406789a313360e5c4f24fc78022003c006834106f225827e2c44105a620127e1c5c712cd3f063338df09f7f))) (q (ReplayFast.packedGroup 6 0x1cd27fac34f069606147fa5029863e0d2c813c40b081a01c2812c3210d720d3c1a586e10dc606142a08ff5857601c2798c6f7145a1ad437086e31e620c8419184b51fe9408e38287c296571af439282b91656340a810c2c51829407e3f187e70e9e0fbc651501d8f620f541ed8189055a01c280dc39d073e013280cc40702a2062a80bc543031201c2723c58b1c8d405618f8f90a02705dc0ad50118cf615ba709c6110c1606640b48e12a01f1d7421087f8a01b1eec7d6500b900a309c73382c715f1402601480270d9d401e4ca8317001540165768b59166d400e07380ef02b93e6e2c98f9b193140065048015002e004c4ac4fff861a0db41b0449b89ea126c2784ffd817a03d27fdc34f017a36426d1c2f5164d00360068da29f1700347c54f8d801a3e3273dc00d1cf52ffe0068bfe9f2b00347ca4915801a2452646c00d19193cc60068f30982300346084c0d801a3032234c00d08d12dd60068b74990b00346424041801a0102730c00d1cc138560068e149c130034704408b801a022a044c00d011100fe006803e811b00340464dfb801a37ea021c00d0085366e0068d9a9b3300346cc4d03801a340a6c8c00d1b211db6006876c92ef00344bb4bcb801a2f2a599c00d16652d960068b6480e300340384b2d801a2cb23aec00d0eb92cc60068b309f2f06240be83d69d473a8c4b84785801a3ffc49786591f2e245c7fe875d1ff61fe4407878512c13ff63db86590b8a06143fc8fff125e203c7fe89609fff19643db8adc9ffb3e5c01787849ff70aec3db8c330ed13fc66c287c29f2f19643fa880f0ffa3e5c4b28ff112c13fe629a85149fef0acc1824ff58dfe253a7f8c7b70b8a0d0c7f8895b18960e144b58aef129d3fce21a880a9fe30f7418580cb0686256c1c283389fdf1d245bc4fe98e161c14495821d125d3efe155828e876f204c006841901160edc7df839506060ad43fb4fbf801a0edc20c808b122e31d43fb802f056a150c18180710ed2061c10e8352876f10643fc800d08320edc23f89171f7e24543fb8bff0a861da415c835303a2196407943b788320e641db89609f7f10647df847f0732258463a83b7876e1fda7dfc41903061fe2767c17d02b936761b9830d1b3a1f1264ec54d1d9d1e164af87750e7200cc48988c70d821a9c3828765198e20140d08c9d0f8a3ddc4b589710a9e31044a48d450d961b2438e8b6f0f3a076429384850596208c0408af9108e23cc448881d09fa0a5418e8784993b257c3ba8805087610d41b9891f12ca256c18f840919390ede01783b7063e247c21d8de39b9e257a1dbc00d0fe6150c017895f0e72245c0198913118e197c5ff8071125e0ae435387050eea0d2c1b587c51eee25ac62089491bc61b2c5b7871d198e201464e854f0a4e076416584850342247c4118847076e23cc7df402f9fd200bc4b24401923e10ec2004fed8eee253a7f5c34d06a20e741114fe9922e3bfe0068efe993b003404588a119393f9e0ef823c9fcb19c421c880a962b12ac2548b14801f0b3c0074103820619c42ed4fe384660b443774eff90263bfa092c04902493f860ff831106753f7e08281229fbb311c2da4af595ea2e027edc75507ee1f927ecc3f1040e0cfa7ebc63116d9092e093824b08b13f563bb87a09fa719b440340d387fa034c19f4fd19026333274dc5871d353f362158f569f871dc43984eb388722c9a74dc6690bb53a463138e758ada1cba733c193032a201a6f0c2f707ea36d2650c4550fca271e5f988ca9387255c3e249bf8eee1bca4ddc1c90d3126ae3bb879c934f1c4437349a3859e268a0f0c1e103ae0cda4d1c2c308a9265618c858511a92636207835091af17d466f48c58c6a1f9a45fc5810c6a16ca418c3f1066e0a7422a40b581a202d23fdc341108d1e1e43c820a895b1554376448791962fcc5b644019762253a1a0c87d0479094e174844c8493228c457882d066e0d84124806587ea1152023c3f31ce900863e38c2d08ad00464038c271099003e40e8ed0801b00340078011004226ac017cb83129d00b61fa8b5680430044007800d005e269c01089c7192e256c186802d12c610244088c950ff21ce43188fc30ff633347e6891912b2160406b8031003e1eec3ec8e9b0746214c428892b1296227c19d820504a500c62c085f5194219a4417402d8042271c01689bb102a00c4017870d0dc61eb43ea402d9ad626fa015c8150fb900864d38065005a00bc01089a308060d42010c9a70022003c0068341125600ac4dd80470042258a034c787115500864df837300d21f144b48b0f12e22d444b58bf3061a26540188011001e0084006802f046a0d84590844112be1ad437287390fc61f941fe83fb0eee3ddc40186f30a523bda023c011001e0034495804700d31c0c4df4047861a0dcc008800f001a24ac015804713761f144b5897116a2100439c8068880325244dd840904a601a44a4840111a901a6018802f0dce1b9435a8068880315f44dd8011001e00343ab8e910fda270c38e880309ee18243338eb284a726ec0328b8f0fee270c748871f100a09bc5e14047937600c401786a30f4a1b9437187570dee270c5da89be80570ecc0158487117e08143848373061a11443e2896b12e231046258c0706760cdc0b8840100b60a7c1538253199e399c35488d71062011c06b84ac890f) (q (ReplayFast.packedGroup 6 0x884372506188121fe282ec77720b31c2c3568c0e9f6b1bdc36f4d0986da3422791c3dd1b3936c619287b881e300640784da3964a32726c8c3731dd1359e1f589ec9aab035c1b883389a9f0f947d84d4d86e233e26a5c667183d33de0768cb987360d3a63cc3eb0fc92e7e10e8b9d872a0d2a5c4c4351ffd271e1f29057138e3ec251cc1eb044528d620787fc945b2e242764a29851a1cc2510c0ed06a1287659f8c789433006407b4a15885a32e2506c39b01da347a4fac30d06c9273635581d70d95264e38286a71b2122163c68805059e029a1f6c3ed1e4516c61868db08aa7006c07844cf98960cfa093c439100d029e35286ee81471d34651405f814e028c02f8cf6814305bc22b40878c7618e45924085897627d2041c7930e61018600c815a80bf017c6b38a1c80bf017c05380a3010a020c043857f0b0228840309058812f06742ed405f899e017c6a78a19024e355451c80a7014602840428083010e352c40a8a35173e018434c8a2d0cce387431a85530b66032c09f83a1012e1c2c5064553977e240c4b5898110061e543e144cf9a9e286405380a31a96205451a888519ed025e4e68097010a020c4c9808706d60e5c3e28ee912d625a41868bf311a62c3c7e387e71e86182c401903f07fa154a02fcd4f1432355451c81270b46029c05180850106021c31e8a290fc626044bd8903185e22f42d88d4b102a28d44428699145a199c70e8d4d100e160426787c51a5a10ac0a0836b142a2c1402f45b19aaa28e431e80a7014602140418087173a288403086990cce19d470e85810c1614842d84b9d9a9e28645cf8d4b102a28d2514cd550e9e28e2508c57f1a7928261fc89358c7e1f9a02fc0a30142017c48bc13f027a02dc07b48c986f20d9a42ec2f11b4513be30587e309ee1ce4397424b88562f62093cd4b20ba15fc50485f51aaa28e42d184ef010a020c02f8087126a18fc31a863d1c3a049c51a88151432113413d8a1104960f741f28a15063e0f541e9815901e60d441a681eb0f9e245c16ac59f0f71092e21a8377020a13bc4e680971326092c5f987e50e721d243a88a29164a1c347b88a0d05ee115446688c9115e24345cb836702063ed2125c43506ee041442e88ad1196242c1b3845519be1774761880513460bd43bb824a84f70ddc06b83f5061a2ce4828412794120dfc6aa8a39126a18f431f905d0afe28242fa89cd012e264c3e3896b12e225a44b989751a8a2c3c5e88c3d105a041466f85dd1d8609ec3f0812707ee328c41d8f650f4e401c264824b08622e741b3424b812e27344c98ca31eca0c5c41c887f164a3bdc57c83670376092c11e4127820a3b0c4e6809702060b5414f8c2b108e208c41e883511f621c42b981c10f46049c385804898571dfc6a142d5939a025c4c9805d164a23ec57c85730efe40843cf427b8f8e25a45e881050bba337c58789751aaa28e404b89931afe0b5450c827b1d962cf43a88ef685ab1f1c4ba882d012e264c61582a1164a273404b84352016115a13dc315142a0c345088317020a3b0c6aa8a39139a025c4c987490e7a1d440818a2910722c942fd889115f2283413d82d4a0bf0fdc3a88d7ea097035c19f503b853e1e8a6adc7510fca330e14f879c8bb315642ec4b9797a22e5a5a1c5a11685317610b8350966b10dc62e49359ab6417450485f5126a1bdc3e18a350e1a412c5144935a0ba15fc50485f5014e02846618a35126a40ec27a84f30946131c59a4d5ba0ba15fc50485f51aaa28e42778097132625ac4b88bbf17e62d442d985b10fce1f8c06a84a30a5e0a9c39c874900ba28a447086df0dee12bc24484831ab5417605380a300c233de67b8698a0b71d2482650599c3a19d434c505787ca1f9282ac0f306a1414e2a685590f353eee7dd8cf8a0a310d459e4fef8a26189a516c0a701461a6433a8a2c9b231cec63744ef89de355451c4b57869e02dc6c848a787162d5c06b88a69cdb127426c4cf585421152518c7390f2e1ff41ee8454945b2e7c51044ef99ea28d405380a1010e39b431880610b9a22148288a1d145a1adc26c8a311302240c6178cd90f86128c2774a31945a39b435a8dc5146128b667a8a351cda01848288a1d0c6215fc5168a290df6221469e8cb712d62fcc3f186c71fdd41466b38e6c9ad305641ec4885910a01842f98d689cdb029c0518e6d0d31413e3a186ca9fdf33d451a8cb712d631047f74e6da09e199c736504f8d6a28b46b58a28928f1d244a3504d8c6a1f8a825d04b145933d649a8cf4a097203c6b58a3899eb40ec67a5049892e1312823c667198d41160ac862ca08723544568b3ca083030c06087b8a07f11043bf880a85ab11043bf82ef04620b5281ec5951da52e7e5cf8a2ca06f081481b503b814e028c6a94ce3827a04fc05b8116973f316c2e68ce3014e028c0428083010e199c3348e1d0d32191450e85f30f862e7c4b44ce3814e028404386f71f092e7e5bd8083010a021c3348e1d0146199c05386990c8a28742bf85f30c9228e4318866f0ce2273404b89930f8634f44b584a3177e2fcc67185b30fc61f9c0b8852f054e2c9457c878d173e1bca81cc0ed0b8940de36687a706753e162798f8509e940d63ac84b90e5e15ac2505033881e40c618f83d2a05f1cec38e502d9ab22a22780c01b01e5273e2168315139e3c041dc502b851a) (ReplayFast.packedGroup 6 0x33bc4b5897112ea19b43358c411a8a20b472b880508aa05b44558a3107c2328c3d185270d9d42f63db8213083e0d4285ac36b07220d3c0768a448b77164414a8a810b2e165400f85bb042e29bc1088c889c071ab485e45bb8b220a54540857d21b629bc70185bb0ec21d8c3ab90b515661fe455890bf10262a422ddc7b30ffa16ec3724e038b220a5454090db14de15f4701841d152243843ab8ab3156242fe35690bea1c316443d982951502436c5378e0309f21074548838507ba0c3c2cb8595003e1edc37090e111fb07e4137842f11f9380e2c890db14de0a5454085970b2a007c3db87b317fe380c37082ad083607e454890e18dee437e1c2822b085e1f144b48b0f1ffd436e86d841f0842380a86dc7b706a243642de8bff0ff943663db80ef06a14056203840500e137063fe8c398826104403844f98f6630e214ac591052a2abc80a89711a8a25ac4a48bf30b2e165400f8593155a1ecc6e08ab3198e1dd440290d904de07ac14090db156e13e461cc6f71871436e694873d0c061c8227cd0a70b22164c5568cc70cd619b43ba8a1f13d626c4701816108261ff43fc873910261e743908a9120420bd427c8b269c071ecc0388bff1c05436621585910f6e0f4c1ed83dd02f6096c55b897721a710d45484dc18b22164c14a8aaf0b2e16543db87b321b2007c14683d307b60f740bd815d1f2a024438c8ff90dca1b7c0fd82170dee36745374295a02a25c46a2896b12922fcc1d985910b2e165400f81d50b262ab450f89eb0d82434c38290db07ba0a5455990dd0ee2201421a8a910812370455b42958d4e1cec66387750e3e19b4335879d05822be44458294a1bb1ecc5b8873116620aec29c876ea1b716443db83d321b310ac86bc8050eee2ac2869d01512d6252486985910b2e165400f828d0eea2aca869c5910b2e165400f828d1b8e2aca80ad0150b22434c5768aaea1a7434c37b85910f66165480a8597003e1304371821121ab277452d50d38f8a40562c8837314de0dac1bc837f15222914201901499eb0a9c67a422d86ea0c5c1168cbea1a30a041e94b2b9656297c3818ac296571bec3848a6080bf017c595501780be405a80dc05f2035407602f901c9feb017c7fa502980be40a2812c05f20493bfe02f8efe801b017c0064f8b80be3e2a7c6c05f1f192ffe02f8bfe9f2b017c7ca491580be2452646c05f19192c7e02f8b1e9823017c6084c0d80be3032234c05f08d12dd602f8b74990b017c6424e6180be398270ac05f1c29382602f8e08802b017c00a401380be004a00bc05f002d366e02f8d9a9b33017c6cc4d0380be340a3b6c05f0ed925de02f89769797017c5e54b3380be2cca5b2c05f16c9013602f804c80e3017c0384b2d80be2cb23aec05f0eb92cc602f8b30a19f0a9c4614ecf87b20f4c0d68ece9b0b15fc6c28fcea19b160c2c28b4ea1971a9437d86c8a193017c328864d00e1431e3db85950b2e43161a7820f007d430e1c28aeea18317cc3e150bf861e0e1485ecd8515dd413e353904ea1771adc35c8960a173017c7c687f7216f0ae41a84ed980be005c76c50b580be366c3b550b38f6615042a185c8a163017c10e8f710dc615047fa50af8f4e0d92856c7ad0f5e4272813c05f204d42ae15d82b906a51fee58187771cae34b42ac843b062a38347e387faa15303a41cb8a049fc72ba40efc42d03bd3b7602f875d0e61314602f80171db9250e0da89428aaf0dbc11a86fd0d4a0814366893112762dec5878887179e029c378836106ca3f8c12683370676155c0ce829f08a605c44558c50a14f017c32b865b00e14296326862c933f1c144cf50a380be004c00b802e851f1cd439782e3051d428602f80150026005c48f509f8e5e1ccc35e82e1051d403e02f900f0fe9427602f84c115ba1b7c37189fd0a860ae4038509b8ac6126428a5099803a143c148509780be142c038864b029618a284ac327064a256a83ac1ab20e9424e0bf81d2a12305441ec508f850a1cc2788c04b04c5268e1fb82f508a9077e4ba882d12d22c3c4b588b917e60f9418a8c0920ae3d1470683bb077214c40b4873d1946268c0ef8f109337183c305819b133542360d880c8a11710ec18a8368a02706ac05f9012a1134214539508788762032842cd6b14e9420e3388807033a1782840c05f0a26142c0a8815900e22cac045507f862a29a283ec5370a2d32c61b68cb09f3b3e743f1507b950a29545f28a86a0f32a141028a54a0ef1d245425075817e056a73dc05f002639ea839c6a50df21bb2838c10d01ee04fa837c18508512ce659c8b3ca0db017c00a80170026258a835c4d920d313c4279853b0989414639c872f140140d6025826ca05f0b9c020c05f00812f963a48be4976b1c045da4003848e000a7b4c73b1ed1140635d85009a630ddc8284cd5861a33523a3c7471a611e4602f817900e11e3e3c780930f21080e04f8202a00f1e9c80348a78bf2229a58ac0271629303e3818c0e9f1f00ec7c74c8986563222280c501206900b61c8802c9ed70db47b54ccf8712333a66ac37119a9021624b80849c7f26f471f502b8d4e40ba6ffc56d1bfd327604f8c9c9da300ec76847198d7a40aa14dc29b0e31389635b8e249f7f07ac7df4ee1817e3b82833c05f002a004c00b894ea0cb017c00a8013002e259262cc05f18b1010600a8040a0c7))))) (q (q (q (ReplayFast.packedGroup 6 0x41d28ccc307233145ce05c9172a333464c64d9148a32f0c542bf8bb4a32b02fc7709173027d464e2cf85a10115463e8c787d89eb32b247ac8ad2a32328043f2518f88c61a828c5cd6b15993c5e55590c1156d14ee036806f08490c1e183853b2312005478b918aa31b2a541fa8a72a3170c1c29d85931afa45228c4c1b5035a32628c3c2f71529460e500918315913c5e35e917a8a770c1c78b853b0d721b6c8c2801502ae06d43158d7d051a020a8c2c32505ca457614381f88a773c5c183801d0946131464d853b1a9645728c1c73b15a545de85a87c4a2bb1c64215913d0c56055c00a844522621c4c8ac915b1ad629847b4cacb1ed22a5a898c8170d2d3c5e00e801922621ecc36984c5193601b478b8626a2630c1c272915d0db645dc6be917b226200528c0cb13147545fe5458a7f13ca28fa8bdc2e905c21cc28bbc42b22ee2f6c8bd517d94ca2a2c0018a78a2f718ac0a5801518b20b840fc87b70c4d457600e84c5193645e4036801902b645728bbd17722f306d40d6862aa2ef006400a8c5902b60b8431687b703f145d65428d6b150d45ce0bc815a988b0c3c62251718d2e119c34c4e2b94c22a1c54b8e2b14e93f767ee87c2a2df04ec09e817f01ed45b635686eea2d72b545698a6720ba2b3a183c30722d302448b3c093089d45965e587fca2c72a042bf8a7ea2c313742f3515f993645762158bdb0c553e461cb8f90a2b72b4c7ab8acea2b33a3c40247cb9c221f2a8abc7c31599453e387914ea2ab0e7465251539592280c51b8acf14ce29ec2abc30d0aad36066c08ac50d5a2b0a8a8cac51586356452f514f848607e2183c67709ba1394183914d8e321e3c2b743078d2e1a642338306a297373c56851499a96189a8a3c7bd0f7145161a58351073603ca8a1ccc715a545064db8a58a27f2ad45578b37156544f631583c30ff944ee1868b12a26f44dc53c5139953a2b4c5648385200944de53b8a7315b24012183c503064a007400c91350c520f3c1e181510ffa205c3e6870d0e261ee40f78306a26b164c262870d1b82205a899c41300e144c633c81a70d3144be14a8adca25b14a476f4eed82a206141ec4e5d9dda21442208e5ca2530a14894807102a21664317862d0cce307c80e512985160a343d6859900da142c894872f0eb2150c3ae862d02ae056400b906720da44ae6b5892ea253142c14285990cfe44a477c85430e5d44a62858285051a1664412867f0ad6056477c808d0a7e1282848d0272121449e172844ca24b06ac05f8116a2472b3c31a8aba884f01b4037842697531bec0538ba90f893fbe2cf8fee9ea308741ca835292ef204c7a88976a24314ec29f86a0931b0c7c4c64f9b8b263e6c6be862ca23f01c48758dd69a570e146958b00a23b14fc875431d863a214288dd11701da171429f8d9b1f1a446610c8352a22f03b47724e39871e38e288ac1e50775444e3fc841d17fd44461f5825aa21f1a1c2e0510d85fe098a885c3f508ad44265e587fea20f15b40da82e900293ae60de8eb8a20b21e441d5103802e004c00a801ea2031c2c530430584d609a41588304a1ff01c426185c0a1fb0ac418150fba14e171287cc217069d43de5fa8c089d6b0d3c1a689d51d6a43aa87ac4d70bdd425e33c9096a1e70b6418147898a8620443c4847b030601c415783d707a6068c193864902b91e262a182b500e23e5c16b830280d31e240344ce18be615fc67090c09baf03a41a645ef9bae17ba878c5f9193d43be1b987c4a1db18d4307430781260244038815d0a220c1c3b282bca1d7105c20a8070a1d315040384ef98c52189c0a8850b00e11ba621a86e9100901961fa88cd1302019422b8aff16da0a84805816f1df1439e45788530d5e34ba872c59f0b42253a62ac45518aa0cda86fc7bb178142fe2088908a16b0dfc1bc8a4083531a840d4869698eb1c2c7bb476d88321ec41a587f718ea0ae43b64e6984221b8a6c6c43b1b1938be4088c8c9b1b164486b4ca5841e0d2a47ec9d10d4a30122ddcc8914dd13e640a87d8859b085c37242958b2216ec55b82951502164c5568a1f13d626c427c808711fa1f12043c96b17e6395c04382cd15d71df471742cd887e3d1416688ab203d021e72b896b17e63d144038c270cda22ac57c8087203d23f61b585910b2e165400f87b706e60dfc1be8a6f148a296c0768aea8ff7013427644f98b22165c2ca801f0e0a1c2c5578a5b042213e2144c289002916ee2c887b7194a23f454885bb08320d442de8d8c8b77164453783730b220a5454085bb155e165c2ca801f14de1c140ea8a1f13d61f140018969161e1fea47ecca50b2216ec5578705052a2a042cb8595003e1edc3d98e6914de0c3c1c283df21be23f2734c591052a2a042178ca50b762abc3828593155a165c2ca801f03aa287c4f589b10afa39a43e2896b12d225d4587882d19de395c613866d11562be443683150ff60d8c46a82f71d6e11640b680fd037d39a62c887b7216932962c885bb155e1c1414a8a8103f642fc5378e6915220e144548ca49cd319642c890bf0b760a5454090e51b1a29bc0fd8aaf0e0a0f7473450e58b2242fc871c37314dd42fe2c885970b2a007c1098d9b217e2a44870c81318e942fe2c885970b2a007c1078a5b0426366c0fd85bb155e0a545408593155a287c4f589b1071e0bdc382842f0f8a) (q (ReplayFast.packedGroup 6 0x22c905c23f03f148261b98338a40f004c8369067002a24bc3a490caa40b2adc5558a7b18162942901cacf2403477c5d8414b811e1e4c0a551ad811e1e4a063c0c70b26168464584c509ca326c03691f923c9031e8dd91ad018d47fe10c834aa3fb467c89b40c7898a326c03686270c5a37cc06386750f7947ee6b58aa4a3f3199c64351ada35a3e6c8f085c4a3ef19e433b8014a3eb10d453e51f38cf247728f8c3eb077947be2f680b71bf52c4e21d8b12a3d31af4144873082ab19e464c414b829605548f48070a3db2a2c6648a9aa3d7189c8f0862ca3d339f4044507f861a41fa8f3ccef152d47963158f7502b5478e1cb813ca3c306bc8b951df88762a328eec4e50d2d38f65468acf1c7a2b4a6c7cd8f1509476e546842f15394766544842f1531475e545843b229547561028a7aa39b193c64551ad8c4e427c0488d7c9b1f10b454a4465a35a1f9c6bc8d8e860f0c1c25a8464a38f1ddc3ba8aca9b970e641a6446588ca372c18343318cee15ba183c331060e1b4c36d8f2a860f0c1c8ddc53f0c8a131289fcd811302260c6b7894d0d922b146fa8ac293d30c7c4f44331866212d489f518185c20b6c15e513f88ca0cc46e5cdcb092e12542cf873522f62bcc1e7862f036a46ea6e5c3070c920c1c318842b09461bdc8c18dca9273460c49c913f0d9228428b4c37314e5456e14287349d172b445668ca915350cc618386450661372e6e5915a9ba73a2c5574d4b959644ec53149e9864a089248bc31f13d10cc618384650a7e128c37b8c8b0da61b6c27384e50e22192c038833108cf45ec14287310e6a14443c943318c92192c318842b08ce452c8b58e0f1c9245a44b58bbf17e6471c3f38dd3100e199c231833103a2245a198c3310b7216dc2fc87a91a950cc619880d71a97460452544678c920c7c81390291a960d44231881708ce0ec28d2cf5912cd45a66f08e4912d62fcc8e38b6d229137fe14282bc9bc32b445328acd153629e439e87731bc1119e099869e88cb0c1c8d286d308ca45ec233870d22d1119e00e84671bfe06d400b516988ca4694369917b060e473430c872f22d21e4a8e6c3070c8a0c1c23291a50da645ec31884a30dee137438891d1089e06c42f787bd239a470c8be91d39eb216ea8e8c6150e5e15b43c944678b3e119a8e7c37d162547363dc8d8906460222233c01b0a26119a8e5c64b00e111966a58464a3931ec419083231bf511968d284b508c9471e6948a769f7b3ef487580f3237b0e5c1a55167830e06241a84465a34a13042324f51a1d63d42232d1a50db60c1c26e84e50e2214fc2158449237a061c8b38463232e43ac1a580bb238d118e23184650d3d46f6224864b22ce465c21591bd1f79459e2cc9166a37b46f48e3c3211bc547160fc808aa38729fc6448a6ca38317e42f98a44989f313c66c51bf862a2ed28dec3231f7946ee2b680169b870a0c00a86bd1b8546e61f583e514d546b65428c09152946ae875834ca34b0c1c32291a4a2cf2f1c2f78d7d0362459a5e3c5ef20ea18ba3e5d1830f9528465518a11158d24e649c8b3f178e25c43e18aa919b22ad28d2c42b17b646927b4ca611ed22b0a8d2c3071916167c64d801b08cf119c31751898d3e118c3ec4dcb9b02372a89ecaab156e2b547acc57f0be634f26e5c7e3130235bc36491588f9731045f987e31eb1119e0be81ad02b50c1e2158bdb227a1f2c369917b08ce0c1c2158fef1686462c0468c2d9762419a4f4d02706a11f2e6a587cb2312119c89e83071fde2d0c64c808b125e02341e187fd20da35ac83347cb88ce44f42158c9b17b21cbc39987b3079e18b2233c9e90982352c89e89e90da645ec183842b0dee3fbc26e84e50e2212fc386918b1b96259c01f892b12c217bc00f84670be63bf48b283dd1f1a25943e58c2d1c71372e2d08dcb0025462e0d680890b4218a2233c42b12ce258c48f892b12c2007c2f987c312ea20b434c86970372119c4b283e5071e115a84fc593234a18a24f4c307227a27a48c485930b8a45cc6a58c989c172b1c8c58ad493d3326c8bc8e0b13d246743138dff0ada4124037909e93d3326c4f480170c5a13143d9806f051d382e1748e0b213d45c62088413097e01c289ec307227a1b6c8b891ad235610ac5ed8b43236e167c8ce895f1eae419a8dbcb432352189a8d6c09305c20b6c8c98d7d208a18b404583c302a212e48d651b580261594822c5a1208944465458ad115aa444453c51b395a62b3c6ac8a66a32f46cc8cb8a6ea3670c346448a8922c62a1c5da8a54a32f29a453b8a6d14a6465c53a5171889210ac5ed9170a05b2a1c8168a54a2e313948b84fa788ca3e9a8d8d0eb06a146be70887c4a35b0af40384999951a322453d45bb8b762a02011c023133137a68b18a811bd228fa8d5c0911afa45e28d3c4b501152e565ca89a4a2932a647ab8a96a27b44f42c991a7060e3e6c0ac9149235335f424a808ca34f44f48c491a7089d41e683c8a68a34f352c89e85930126023c6be862b234b45cc2e251a395a61e04567519995122a148028a8aa2bf0e6c1a6513da2be326c8d29199060e44f433391790cee468a8d2d15f060e10ac5ed8c9b1686189c2cf897992c625e449751a3802e004c8d0ccc712bd467e56c836d153546762cf85a10119457e8cc915f035a113a4f4c017002627a4262519b82f6) (ReplayFast.packedGroup 6 0x25844b3895b007e007c2f98fdd01ae256409b81d1075645ba5b0c4bf0f6e031418391350cee19e43108b61002944d627287b7018a0c1c34c8697226a11bc0e7925296cf0a341ed41ef818a0c1c18f81ef24a214fc2df90c9204e2d9c48b5159952a10d48ac5255863e100c7c85253a1a201c2928c307018a07bc926c5930b8a039c077831f097a409c03883d3050a0a044af91b7129e47363338ddc83df031418381ef0a7e322c813870d1a1e05648e65245802a08fc8ae41ef818a0c1c0f784a30dee491426284e509ba01bc9268713208a28d418f924b12f21c646c0878f066244ac14383d307ba100c18491c71ed20bac11586ef23a624fc5f99190a49f2a3c6548aa6a49b031418381ef2496491451a84dd09ca411418f86f70e2a25e438c820f23061e3c198912b24920a1c11f87b307a60bac31383dd05da199c8e38db52285492e0ab86790c5549268ae823f225549163869244a48f464c148515da2ba005282ac31f08063b8c82a5245818a0c1c0f79045239948ce38c808d242f1cbc1718792a39b1b6c18f8711097e409c48b83d31a1e1e44142828112c224ac4af905d129d07be18f85351936409c36d83d31a1e245c0ac8791050a0a048d440c5818a490c0f791cd23cb203c3fa51d3959e41ee5c18a9c9d6b35ac54247cd991229ca0f7c0c524861c4c6f981ef097a0314743830701de01c43e6839921d620547d684770f620ac41a547cd818a07bc74380e701de164c92191bb207212f427281a90f9a48fc91691c51b12022c89541ef83de031492187131be7480c79f907a8a772604679923283df03149218713098a01bc0368c9b09ca322c1838df30a7647948e981ef044537ce3898399102a3eb48ee87af0f6247ac3168eb5003237ca8f2cc8b19361314037806d0a760c248e9822303d607a400c8735242e47943c7867705d644aa921c70d0189345e68b8d28a483110477b4f3f99123cfa70dca7514a6386c535523f8b2647ac7cd8d7d247b02448b9523585c62c4c68851d3818e15241a885a123d541ee83d8a68a3833de454a454986a20d2c1cf80f2818f1edc3168f090a9103160628649018e43de56687771c732c0c54541318f6e4722063c0c50262031a68dca8d159e351c54e41318a7e18c436d84a30dee139c26e84c10e2238e42cc81311a3619d487590f722c217bc0c387b1016e0d2c09780f29a37266433a85ef01f641fc7078e4912d625a45f98b0f2382295468d8a86a383347479f50f78b3214fc33a91b10f624582098c4e509ba18c437b881721ee19d409885ef030e02dc079812b0d3d43de70887c512d62fcc91d89988263166427284dd0cea45842f787b1069e0ec4098869e9c7348d48e9923f1c7248f487590f7019649048e080df072e0d2c19081d10112338a920c7c312d62efc2dc8e53154943de87591b106a60c84191836b072e007c4b39225189d38e687b8e38a47f29fc7ac8a809c731f141c78e38a47b2a3c7ac8a90a3a7474c8e1523b8fce46e45348b6d14f948e68dc922314d148de19189608faf260470887d6a46b2aac7ac8ab69c73296c8608a589103166433a8626818b031c06288810ff938ae70887c512ea20b471c8e2b14a938e66448a6b14a610bc71c4e2b94fa10d471c488187ba1f7c25186f70bfe13742608711097e3e345e5919b22fa38448e187c512ea20b44408777243e38aa440ce110f8a25d441689711a8a25ac5df923514aa2a048b18a6914fa17cc7ac8c0b24320bdc7f28f6f08b6051c0df88810c8548d664491f3999229aa8cbc1050bc905be0b7845a818b47cc0629197018d48c639e879c973b43ac5ce51bd81960d428cbd197237a478e2cc84e509ba19d434c85ef039e41d431451bda32e205c33a91dca32f1c4426091d7097e1b6c918919721d6478c08b8115018246f28f1c4c10e22465c273923503a2478a91ad1c70dee48943e1897116a248ce581902ca463205c8fc91dca45702fc01f521f950e10bc54b4fc18cf23f0431551f389ca48ac40b91f29f83068c34e4e9181d61712589c5111d21100617e82bc82970df458940c59f82139491584012426471406386d30c52052c90f87bd018a1ee2200cfc109ca48ac06386db0da61edc2d084010512144433b921f0c5510062d08400829712fc0a5859909ba1b6c369862922c217bc3d880bf007e0a26144902e9f83205c7e091dc9ceb144473a522f86e624a28cdc6750b3218a48cd85ee82971664048814b0d0218a2916d1c50cf2052c31451c58a2219dc313502f8e6240bc8e28792a45719e44dd5229877206640a25227976a28ea150c7a105421e6a912d1c1156a2aa42fa8a4ea383470454f85f7148509de1de83bb059609da911c3f514f948865c989a0a43f056c0bb84e50d3148768bf8a68a437441410452199fba05cc69e5187a30e297a6f4c6671ee924a649487c49a6b37a45458ab515522a6c527857f062a34d26f4cde912d245da6f4cbd11a5a37a284fc0b7007d3dd6403843b198e2a22063c0c71eea1ecc2c985a1191613142728c9b00da01bc3978735051e427c90bc67923c9427e0ad82890ada18aa7bad1bb213e19e431484e51ee9427e909909ea3f72a8c8fd8aaa85c71cbc1718734a13f46ec313909f193548565818a84a427199c908c803241f1ddc906cd2d150d44ae009906d20ce0054895427f84fe))) (q (ReplayFast.packedGroup 6 0x485c34f88151c7a471c29d846485f71eec8b04225a4ba007c29f81ef04aa1c4c262859f09ca412464d84dd018a18c418384a30dee18bc325815700e2456c3c7856f002e09f417d881523ca089217dc78f230636043e591c71ed224fc4a986ef04560bac176879c84ab007c29f925d03de13142cf80c50c96326c317801b09ce139482484dd0c62128c12a907502b62f1c04881a30d3e485c37b8d810e2a24e440b8c832449095600f853f24ba07bc8248c9b098a167c062864b00e2456c6c0862f02ae139426e8631060e128c37b8e0b0e2a1e3c3e5856f12d6005c3e282fb04aa102c80a8ad8a27b2a245438ca914f907be0f784b52485349652d8ab1156608d48b6461b8f6e186c7bd41ef8e1a07ba3ebd027063e1522369c7bb0bcd07be00f864924ba031400f853f0c620c1c25186f703de01c40a881891f2e40741ea87b7064a0c9c31791a90a2614441458dfb011246920f7c6d3018a007c18384dd09ca12d4041878f03de15bc30c861d24ad07be183801f0da612d404181ef0e2201ac92e86db018a14fc31884a30dee34948d7913d0fae10048d28157240e02228d2ced9002a469488147d79bc21f5c93251af8e2212d437b859922c249643d8916b0502471c1e983dd202a46bc3f352658fc61cf493051af930230bc8d78b591009498e11a8a58a4c329dc5b68a98a4bf11ec23b81d1075d44e648b831f055644e292ec645003d020e8ad82850c3a14449038f7b01060f5a92dca9d159e32a45695259808600fc2f752578c5e481c7bd83272351494e156873499d340541eb461788f61f4c23a40c5818a007c30a86672376125c8fe82e3190d031625a80c48c272fdc3e140c5803e0c1c062853f0c2e407430986670c8a13146748327064a155a903c32505020f6a8fec6770cf2005a25cc31f0f71089625c801d044a12c420051e5863e100c1cc91b787a60b5c23b44b98db612e4200d015080201c25f2c7b107a5007e00f8be5092a167c31351b5a0420a7c6d14cad995a290a8d0c43514d5453e536820514b144fe07d85ac8f03200c4038781106d44e681383d2a26f12c403850d1880227a41e94fed998e2b42784c4050801270e66389c2880309f42004be5803e125424b828923f12d6621a8a9a84ab09f412a82bc96270de41be8a5693872ebc54c42898b3e3c2458982e3002d007e4e1801f018a0ecc0f784a30dee0a245ac83dd17ca189c31491b724a62d6c27b8d7d0792104415b80931fda460c3899153227e46427f6c6d3229d33a636987b897cb0a248fc4b598512007c062830723f246dc929832521a10a2600f80c517ca2d645a186270c523be47f68b5b02ae0f2415b851119d21af41444ce98a22022c3c987310da625e25acc9c323ca2f9418380c522722d648d08b59060e031489c801f03de14d42b2862319d2326c80a85c5010606147be87b897cb007c06283071bb61ff45f28b431df2022c04682850f2624f2817c3d10e692f9618380c51bb62d648d0862307aa0c9c4bc4b598e1a270e4e1801f018a0c1c5ac913917ca40bc67490450c5a022c04683c90f261cca5f2d137060e03144e18b5922722f9467487fd234341144bc4be59386007c5f251398e32188c5b34ce98f6a188c6744ddb864a376a817d1390a6a0f1689c862316ce2c4c333808307b60a141458071030a155c81791b481070c9c1e2808b0105453633392170c460f541938556a26f270c89b801f0da62f965898b590cce031418392170c460f545b387b117c944e631683c90e6944de3698b591386007c062830709ca12fc61c8b13242e188c89b8b67864a2d9a89bc66717ca1ec41ed828500e2101c0c088170d4140be0d980c896b3270c00f80c503de0c1c2518b430c4e18a477c8fed0a22055c1429137205e0f4c192909512c2022c4a7837316b140be142815716862d6c15b902f0d7a25e25acd20716b22bba89bc0c51386007c77c82850da61cc436d86270a2244dc15e82dd0f2544de4e180c5003e189c288862902ae3be414286d30db62d0c5ad902e9387031400f830703de46848a691f9064a128c37b925305020f4c1ee8411080a382c89b91fd2306270c89c51a1818a007c8a687112341494e31386290a6a05440385251886a2a628d0c6d30db612fc8fc83250c4e18a46be8151012601c41218228a29b007c06291b70cce397c82291a09fdb007c0628ef908221ff25f2c5570c430c9c3dc45579fda200a114c28103f1007e06283b303de128c2c985a1003e494464d871304521c644ad892f0066244c872892b17ca155a114c01f23ca16849288593003e25e43c784c500de07bc389822900da137464d84e50f6e0314183924b066245348958429050e20541ed862123b94946386801ea48b0c345da514d8f6e1ecc1ea81f30c4245348ae4b6b8e7a2dac12d401f818a164c00f8c9b0b421ecc919801f0e2a03142c984dd193613942d081ef060e128c922878f24960cc41d58015044e097412ac25505d549164b0895b125e257c1b99004a3ab475453346b392d625c45f989491a8a1aca89acbed153920ae41589ac906f10d454b46b384b634a439e81750f3a1c7c390829f0d6620da5b0c9490e3d25661fa825a87571edc3d99244803f164c2cc85a10afa128c37b8b61075625844b3801f019617cc7ee43ab8e22139c2cc85a10afa07bc25186f716c2) (q (ReplayFast.packedGroup 6 0x3bda73ac22f0dee1c4483f8e0f1c9225c44b48b51161e3cfc5c6c9df14262a1c52a8777181e08d46158fc710061abc1b286f30bae15545c64b4998962fcc63c8b810e722d22718c37314d9384618a91ce9a73439469c894e9ad3164c0779206917722ec1dc880504de3f0a67ec3eb061e0ee264cc6b11f2508ce1198f3696d7164c32290388daf0df452a43078dae007a117c0830db208bc3ac8f950eb60c1c0a8831f204e459c1ec87210e52199c5b54307810608bc7ca875b0eb21c440a88f6919324054390866716d61ca42898ce907b2187c2158325060d32660a888170da2199c390818123512dae31687b719f91c8677c862b0f6e1ca41ec46d1900e200c3bb8836845f08bc04186d90dae1b44388872116d61dac03685390a864114359905496d7100c18f806f00d60abc247861f08563ef422384450b26090c1148de315fa005a390c7210ed6150c29e91311057199c4e14721863e102c157846d07a51ace2c985c088d7471c402422f81061b5c36886f708d61c44117448f880a0bae15783d2845f1e3c39c846d238e08bc3b5851d0a72150c8d782eb23f2189a175d16b0bfe15f43db859905d62b345688a65248a29e2175d1c71c1e3924401896b12e225a45b58bf312922d4458787e51a4a0f740ba882b0cde0f4c13782eb141e1acc53b42eb87f60bac51789fb1596298c41d8de5181e0c347c942eb8e421c7c24786ad09fa28ac718422f80de101415a82af0c3e0f4c67487b7064a055c57e8241045e0bac76c446b81061b5c36887110dee471c235876b0a8614f44018667226111ae15a82af05761e3c235846d238e2d641eb83d302ae0c941174b6b92d625c45f98b510fc646ca29dd0c9193111ae29d914a878b05442144221802a0a42041c01f078a088435a86e51272020c5998efd082601c428590452465020e35a82b708ce020c77e430988222cca110c3c504420c2485d8ad1159a19248e68b4286131c4411083c5238e19243fa8a3510260c24333846a86132d0c5b542218e220f1400f86e50ade471c3c7898b044208540f48b330fea1ff44098413061201c42bd85450a062bdc4d742218dca15bc11082b70f0319243fe446b9c221e04928846a9a9708d46ac830d16a632fa4d7c32507b60bac0ab80148c3f0c9c6b4456f946a087c599446b9a9629da1e2c01f08d61ad42b7861f078924e62cf8938878b26bc73a83c522f606d476c456f8d6a0c9438c828d0ade142c2888731042a01c43c9815122f62d9a4d7c9af0b3e16844b049af927241244b0461f88d61ad400f861f0dca087c10b89af234a199c73a92170a16188c8138c1f1a1d26be2cf85a121ca48cc28586250eee409c57b8d0e8c3f11ac35a89af1cea0f148bd81b50c2b31c483343c59cea485c28986230c3e18542858b67078a45324d7c46b0d6a007c4d792430b3e168491985110c4a3c8c1468b670e6245ec3c94f238b3e168491986250f6e07ec37b895b129e1ddc402842b1e460f52921c01f08d626bc35a8939209248cc921850b0a220a3410a87311df201c43c9917b1f2d412619381591b6a2d0c317846722f6142c28880712092004a921c01f1272023404587930e620a148d2cf691df124e628984a10e5e15ac90b456f8e320a340fc85110e620b9c3c9446b88d615bc8fc831f238e1c44402842b1b6a2daa2b7d1f908d6007c3728217043e0c7c37b91a515aa2b4439e89390f5e16842b7493995aa472c4b08de12396258418f8631127218743f184a11302131c67981eea34b471c57b91a4a40f43242e451cb863e056449c8b42a34b085c10e91c72396167c2d090e5234a24aa8e5c21d042e0c7c6da821f238e3da4314862702a201c4283892b129e469682c895ea2931354250446b8e2211aa89dc59f1bc318a431381510a0e01c2235d1c708da11ac3da8b6b23f236d25b5cb6b217536d60ac8b431ef63da25b5c6b90d6e1a8c4a78c0f125511ae8fc846d003e11ac0ab86e51316095419283da88db471c57b446ba34a1bdc00f8de104420c940ea898b238e0ecc1e983db07ba05ec232807108d628cc5668a6515aa2b4412d873d0d5a26046da8b6b19e60bcc177827503de321c402888b1da111ae1ee822103d2262c3c7913b002a0bac236846b229146be2c990c90b8145268a4916aa3533da434d51498dee39244b58bf30fce18c434d513b803e44ea6f0c98b238e1e3c03782b1056e08541178ad51bc2452467483d302b21edc4b08afd04820bac00b422f95ee0f4c3db832704823924175897116a22bf400b8c51045e419a57ecafd0119469600f86e4a2db10140f98228a29310ac8a5446f8d2e11bc34c513b8aea140c7b4854484ab262c12a8220a23f0e5c88f50498362412276cc0131db141260c380c888e745ec2394f698c8e472a71ec6450b81212e10f8916845f35644af41fd83fa0c44117884a8a1b143400b49398c5e14dc81387cb9a1e0f6417082908adf42ec3dc86e50b3e085c4b0453b9c221f146179149100a3aec29d8f57145627dc4de8065159d14ee51789fb138201945694465856e10a2183c95b129e2584495837d2275095615b83d6844b1adc35c803e83df2b345db8ad082b7167c00b81570c5d03165528f591561007e00f8649044a497400f853f03de095438984c50b3e006c27290491936031431886f70c5e192c0ad80910346) (ReplayFast.packedGroup 6 0x25c44b48b51161e25bc63184c70aaa492453d823b241d248e02e86439246190a11dca37140617fc2e685e901f634ac11d8e74a493155494b86670eee28dc4e486a523ae483e94a8671099226545a751e3872a0744025813f09da03a42b8857b0f4201c417686bea3af0e542cc8b03151a37844c45161897a38f25cec6450b264a4c5ce8e3d1bc2478a894c6a523ad41263b885992292483c7acce0924ee25e25e3c5992292144c8b08bc722521cda6b1c19f1a570dcc6554b1996e2144492445ab851a07e2229c8170106382c37b84530b56199c58c8c5b1a552c66322859316d63a1c2e080ef09ca06a22d5c64523ba38f2229c0831c161bdc2d586670cea316c5618acf152e031422945ab8106382c37b85ab163234ae5618acf14ea34ac54b4b198b56020c7058b190dee26e451389f315922a5453990ef070a30bc21a8064963316ac0418e0b0dee4a5c58c92950d4a43044b88b51248a25ac6208ba10afe23546b58a37153a29ec3bb896f1dea0c4c40288030992207421b8ed096331bdc0418b19102e382c34b84e10bd22b6407d87c512d22c3c6b58a9d1ac629ea58cc6a51c1618c47b4829320924a542bf90c11eb225ac4b88029095612a45df8b51109249143528d6b11aa28dc53d8311163141267059049237b2b643e250498b9a1a942ff897116a249146b58a370eee25bc63188052092200a2d5c8170106382c38a86f70b562b0c5678aa5152e46f4318863d08a64a8c94e44538e922a944de89f714562e34558896b12e225a42bf85f3177e2fcc6a28b971fb61f947af879b0f461dfc22991af100d4a8e5a1831f0b323784314929902a2409c8a251bd86f225b22d5c0830b5646f4950ca951a8e2a1294fc17f03020d3294ec5990d361a5c27085e9202618a28dec5ab23794a4e3d88b1b239146f66b59200978f166426e8c9b178d44c651f8d47148116ae04185ab1b6b2e0c54a45ab8d4a020c37b8e0b0e2a205c2d587c312d6310467d8bbf252e36d494a91bd2526409c2bd9130a5272d0c18f9293230611ac637842b03f6343c0a89144a5272d0c18f8fef12f2083c14691451dda0d428dec31f0c62191c7b48849204e08648de4db5863e16649498de1253211ac8139029122e10ac1cd8db51a1e4a6e0a880f28b574a5c37b85f30b564a543e2859906d64a648148de18432083c7b48de1168625e294cc6470af61a5a94bcd6b155516ae2f985ab252b35ac55b45ab8d4a25ac6208cfb17e64a4c8c190cb0b561f8c92d52938b3245249498b430d3618a477c91c512f2068c205821922561af48c28ddaa5270c7c32586471ed2409c10c82850c3e451218ece4f063a2062114c32504514a4619283d8a51f10ac406528d85c20f52945c30f10a1334e3138cd30c554a2613e83d28ff707443fd44cf899e25aa943d015088a11ea72acc411896395446a5285803203ca594cb2912d51afe1ca821904c5188635f8620a5071d5463782a30fc94a0680a82d0a4ff102c10c831f0695412616790489d0b0e84742419b8336213293ec50b0e3142361938db5211a004a93dd0910a161cd2848c31f212201c230cc7b30c32456a93ccf8d0ff149de0ac83271b6a20941ed86810516004a704c6bd064a382258cc313163149d638c8ddb0a164052939c3271b693ace21b8eb289971e2c26586eca2931aec2899148a4e30c7c81382d0a4df026c04e845898a3004c628526d8a961bb2899c2d1217e44ca935cf8d0ff93d2e31f8f4a85a30f541e9815124c909361688805058a0b3c12640c5954a12ac31e80c493971aec4e552698a621b22933c23504a146a603881cf235149961428070a4bb1ce4365524d8c8e1512050c975105a25ac5f983f901421f9a04acbf318821d4c04a90caa48b00ec01c86f0a4872ccc77c52078f1a350a8f9c50b0a8928465f98bbf154627cc51389b90be646bc31e8a1123db14bc3f1493587fa24d28ebc96b188233ec71ec5931c7933ee37b84a319f6007a8e6c5930c8a1704259924c94730aac51c4eb394123aca8d9c4c701f617ba8d7c6710be62be459291a58c7e019c3f3514d8aa23eda8a5c541003d44f60d190bb82ee074a82ac43514ad41262aa8e7583422132715c38f072228ea117d04920a9020e11780831cea38ac56687771dfe47b2715c711060e08bc73a87570d6a1b9404186f71dfe38aa82ac21f16663bf2715c7570f020f747159049856e1d5c35a82171f1a142c1474fc399922a3a791d1f314d139d60418e7523ad3bae8e3849e9ceb020c3888f22893f2c0c89e4261812219e424f4083845e020c5ff84130caa05443ab82609ccb298c6608aca84c3471c401846b0cce10ac1308628927318fc31e8ca28bd3166433a85e8845f24e45668777045e38e25c6caa521822ac249cce75045e0c1c37b8711171a24e437b87c516060df45124d6981d20d4a49ccf231cca2c0c907855910021dc44b48b0f12d622e45f983151dde24e439c8f950eb61f8c0b08d690eee1dfc5308aa506fa18f47e38e3e92730c544b48b0f12d622e461786b512721b94398872f1176087c10b826f1f7e142c1ee83bf2326022c03881410646038c0648eeb06993ef635786ec971b2a1c52a86d70eee303c3e287a712e225a45a88b0f17193c8e8e38f371e453e4e829855512aa33cc5db4f37a38e2c0a791ca8714aa41645444ef7853e)))) (q (q (ReplayFast.packedGroup 6 0x3a1c71e80ef04ae360467d8b3f12e245da017c05b0c92031404187150dee114c912802f238e0964207849e84b3471c6c087fd0e72369463781fb093e0c7c8a2801902b23dca017c0830dee031438a805b08a648943e1896b1882192412b806d24d61ce42e1825903f6083c5bc921f21ca201c3338fef0c52053c01742598dee34d43338fef04b20c8c190802e84b33fbc036926b08420d2c1a8825901c605e4017862b0d7a1ca40fc45c38c9201b4935842100d60c7c0a8913321221c84170828d0cee19e485144538dee0e6c025827f04ae36042e18f8d22963e342bd840f04fe012c32484ed0a06151439c87ef08a64a646fb859f018e47ac65c45038a06141c26c45c38c921ff439c85c3043243a422945c3a38e0d2c18f849e88a707ec10c86cb00e224c459f857b16f625c42768e511719095e324875d003e095c3fe427f873603a40e68d1e84af19248078f8d0fde08ee2bd91f2818b016c04187150b32192433a8629018a2dac71e84dd02833b842f440c58b3219d432486291102326c06285990cea4a4c3248629110245242858f8d24d61d7c3ae8791029e0d44107925881ff086403840c5a38e201424f842b206628d40a88b64816f445c05b84b3239102de88b9039223a3e4202dc08300b62b0c3bb880300b6020c38a8e0b08a603145578ac915861ddc4f98a2713721bdc33380ff14e602dc524838b0f8a25ac4b88bf31a8a05042c986450c523c142e1801f0e721f8c6d187e482830e2c3e2896b17e63d0c4b88d45177e19bc51389b91546284449a8f81204218f470b87a0816f2b243bb81d10cce2abc37b80b721822a8c32291d6816f201421583a10096074409f813d016e199c0a085930c8a45840758071060211d43149015035645ca0a0ca7312d62fcc7a189711a8a19bc33380f71422192c81086990ae21e8207fc05b01061c547058453018a2abc56187770dee03fc402842b0282473490a41419586382c5578a490bee1f0c4b4897116a219c4551857f0eee20142158a27137248540828de51856100c6878ce11f1e050418c80cf108103fe1ca86f716d607440258aa3027e04f42f990c10afe032c07d89711fba33846a284a3098e201427691e3085615ec12b90eb08e903165618777100619d42cc85cd15922b0c3bb89f3144e26e412386f70bfe031453980ff14920e2c3e2896b12e22fcc6258d4516a23d0c40281a1061a30ac421884d0476414c55187390c8a2f4c00f8f3c84771ddc40281a107160c346f28c2b19f22134105905310f61d3c41c40ff94e617344f98a270bfe0e840e8804b027e04f48b480cb021e0c343e2892912d20f74587880518563f1c215884d08ea151c17f8e7a818b19d44128ac30eee201421580c5242a0e5433a859908063784687927325360d4a062c805034210ac1ca85cd13e6289c2ff81d1009604f490a810f1856100c687884d221a151c73d405b88a6020c70587150dee08ec567874900b609fc07f8a7521de29d45678749137a28ac2ff896b12d22fcc5e887e30fca3ca463c8803190e201c31883dd02ea2a1c3b8877f0efa10ac7048641149603142d18edf0a3a0b4435983270966155a320c3a103a2012c09f813d08ea427c17f91fd1fdd03fe11d80830e2a382c2298acf0e92016c13f8ab10dee03fc3e18b8d0bee164c3229039149503fe041871508a608ec7058acf0e92016c13f8ab10dee25ac4b48bf317a21f8c3f28803100e05d43bf877d0856190452580c5239a4832062cab10bee26f44fb8a2b154a03142d6819d01fe38fc57c8eb7250519061ca8b6b03a2012c552913f027909fe37b867504fe29d48778acf12d62fcc3f18c791006321c4038631150e1dc47f7842b1eb109fe33a8acf0dee0e544128aa50c821f0c2fc8a4b04fe200a320c96b17e61f8c4018c87100e18c421588811936412202dcacf08a2091c37b85ff0cce2c64558805b0f862e342fb8645241e292a02dcab10ce219bc3a489bd13ee28ac4b5897117e635143f187e502ea368c3bf88ab112a24745ce85a30c82016c7964b9d956219bc51589f70ce226f43a489711a8a25ac5f987e30fca368c3bf88ab11ea2efc55280c5235e15cc81d4b198dee358c3e187c506d62c641b98a74963317343338825154a17e452581d1009604f4087827f13ee28ac2ff8c2b100a2c0c21581a1150e21342018547160a4434833427f8096074409e810f0ee209fc8e34825a2c22e7213fc59925262dac0e8804b027e04f406f80e904fe1aec5e3427f8b32427c10786bd163241d4412862920ce09fc7b44d638b9a2b3c3a489bd13ee28ac37b85ff12d625c44b48bf31a8a2c3c3f187e520a6368c3bf8801225221346b18a749b4705d43ce879b100a0a7c81085291b4544a61ca8acf0e9225ac5f987e507ba1f8c31886f712e235148298973187a25a45878c410b32173433389f7145617fc8e3877f238a21344408629031a067c0ca850b20ce2e74552910d149617e41bf8fc702461e9c2d786c8a21b0bfc0e8804b027e11d4222917284771ddc4018d6b08a6020c70587150dee199c11d864522521f0c3e2910d14f60e2c528920f83a2475e34c84e51c7944368b08b6b173a29442fb92948477199c6b5877708a6020c70587150dee08ec3e28f1706e6475c53d4e75847e443211dd2971ad628dc4e486a508a6020c705871512d6) (q (ReplayFast.packedGroup 6 0xd6446a402f95861ddc4f98a270dee17fc0178ac502fe29240628a7307161f14401897116a22edc5908f570aaa0684167884d0ba60c3470140c5818a040a0bfc8bb020732a454a402f95861ddc0178a951026040c02b92148207204c324801f04764422017c64915861ddc6648a85005e1d743af8b3102a21c8402ac6671fe500be324801f04763702007c05505be00bc02d86490c86003c02a81031fd90506478889a8207016c081881305be003c527802f14f22aa406b864900aa2b4439d8acd0eee1a944ff86f70bfe199c7c9869b037205fc55a92250afe206c25581e1129625548158b6f0f3a1e6c4028fb7058205020f0cacd0d4a35bc42f8cf310a62de40f7832d0bae048a0bfc6490b322dd2081c00f00aa3a2a02bc75d0caa2cc43fc4055801e2b343bb802f14f20b7c02d80570eba1d7c02a81031d0e38f477f8f0501ca12cc54d8bd312c2199c664880b151610ac5b34103956a1d740b08739149e28cc4ff89c50fbe1bdc2ff8aa9244a040c77f8a9a8207035c352857f103612ac3bb817f121624fc4a9810318c61e7416182f51946132c455417f8706035c5df8c4b1f023f6449140558b3219d49218c8f00a9015e02d8649001e2b3400f823b0ffa3bfc61c805584b22a6a007c2df005e020c37b85ff001e1ce402a89f714ea292c1c587c512d625c462089491a8a015c6c091c715961b247bb879d2056331c40285270a9e40847db814191da327202bc6f7005e015416f805b001e19243ae816114ea292c1c587c512d631044de89f714561ce43ef85ff00ae2a942c98e871c7a3bfc7b68f05030a05fc07284b317a62cfc4a78675064a451a02bc38b0f8a25ac6258bbf01ae17e402b87a50f4e3eea02bc7c512d62efc620899f0d92081c24f40558dee020c02d802f05be1c54007864903c2471c4538739048e43bc352896b12e225a40a08c411a8a2d445878057009e015402c8b7921961e743cd924512de318c0ff82c30a9615cc24188f511f636bc40c88ab113a133418982f911df0de42198d2e914f1a944ad86439d0e38f4273cf051f35078602d802f05be003c39c875d02c2078437b8141196e1f14861838b1482323c4098675191a48920a0c77712d625c46208d4516a22e845bc90cb1d061e6c4b782070a4e050224fc4ab162a01743218ec683c33af451e89a1141e1bdc0f08a6d1c7a3bfc2738a6b14220e443e241e18d4a17e43e18c6f12d625c46208d4516a2432c3ce879b12de12ac14e81418a963d82007c2df005e016c04186f70bfe007c0a08d81238e127c00789f7137a29d45258acb07161cec3e290051eee267c401896b12a2149c2a681ff129215f481588d51f6e121418988ee801f471c71e895b0ffa0f7400788131909003e5aa91c712d625c46208bbf189635145a88ba11d0649144b78c6316320e2c0f08ec9249e229c2548c87001e11aa5aac7c521860e2c520495b94ee29b451e873b0bf231bc3e181fb12d625c44a8894916a21ecc3db859f0b422dbc631895b04de2d8a58cca41195229320a0c01f05be00bc02d86f7163229d4525838b0f8a25ac3248141156217dc6258bbf047638f45528c0b0afe3704543830f1c321b1467c4b19803e127c11d805b005e0b7c00f849f22ca08ec71e87fd07ba30e489887771e462c64186917e96330c3c58c4141893e007c16f805b0b3205048b2850b23e648d431684e10f5a3b842f64141893e0b7c00f8599229208ec33a922d0c5242ec34c84e102812c664f28fc28f030a1430f42df80b6020c38a88bb0f0107c616f81f1048925464b589492056331c27b8cb491770e8402586491026074434d8f630cf2338a3c0c78112a23a2a3c0c6f7010600bc4a88d81238e17fc3c08a9714ea2b2c1c2873b17191e0604187810e2a00bc4a891c70096016c58c873b153229dc861896b12e231045a888bb199215ec61c8a888f031bdc041802f12a236048e385ff0f021ce45aa8a9714ea2b2c1c28b8da00a1f147bb880312d6149c2a689490ae61c7447a88eb1f6d2d5639c8b1892a3016c4a88acd15362e345aa42598eee09625cec6530fe92e363bb8b8d166238e25c6c6490eee007c11d8c3904b12d564a88a9b159a1ddc02d86490f021d743af8259039a0544390818b0cee19e406e8ed905160f643db83250c5a144c04547818f02016a4a8c95107ba00bc02d86f70bfe2d5439c875d166228b458c8b8c96ab25441ee849f005e016c37b85ff003e08ec61c8e3d16aa2e3651589f7152e29d4552921f150e0e1418787c5125225ac06c8c4b117233244038c2718492d568de87770d4a25ac4b88969188235145a88b0f17423a0c631896f098e466c5818a7d14d22a0426584c9086a2d546954b658a1630e24a8c49f005e016c37b85c3039a1ff439c895116322cfe54b8a75243e2a1c1c283df061e1f14494896b019622e474f818a9633020c38a804b005e1bdc50891bc945b03ac7434a118eee1bdc4b58971188235145a8879b0ae222ea4a8c06b02a21c8448ec6670da122ee37b86a50eee33ec5164841960620965f68a7c8c831a943bb8b79126231045bd89530dda25443cd45c38eba1ff224fc64900b5114e54b838514e9095e21783df061e22ea017c05b018a00bc745802f15362b343bb805b04ae170c12cccc9151500be02d802f018b10647e8402f80b6020c37b802f16d6) (ReplayFast.packedGroup 6 0x259a81dc30104361952812c94d109d407e0e3869aa02f15642a6879ea0271d341038b78992b3d1480f4469901e11a259cc30d16711e263c48c949f03105c7c0405f864a017a805c7011ab1359e1cd8d669927160487640b5862602d24bbc81312ee324c5e54203a012080a7afc09f1ebd32c621a8cb09ff305648464ff3813a402a6d6d0091b593f8e1bc8fe29e630874798497fa01225fa3fdc68b0ff5029e37c80a69a970e046a54fed888a46da3e5c31f0f953f76192916c9f8706ac8ca4c4f8be6313a7e0c01722551fce14690dc8f131fcc3c44fbb8e5242027dbc06f21713e0603590a880bf0a3402f4f738df622127b6c31f1ee5000e1958002846f1ac411b4f63888a479257ed19d15f93d8603791389eb316fc91f4f2d836a462a791c32522b9359e2c8911a8b0b0c3c6b340b58b0a02d2778c7b7252502de2c880b68d7f0c0435f41fd8d6207f2758c30f23e13abe19091549d3f164c8524e2988a238a24ecc6b913b11ace32786b29d1714848a64e898656467a73cc32121f1337e049909898d314847db4b1f90262c7a5bac31f2129238e24a8ff88ef70aec80b4655874240d204dc09b013a116a26dc7571d5d08de3bd82370ddd09de056827681831f34060880f0c922dd43d787d486b314e43b443298ac613ca0cdc8e3153d03063e6819b06b21eec2cc8bf101823bac35a92930f7103061ac85990f7617ac07d819b0f9a2fc42f38c690d6a1ee4060832903da1b8c37084db0eb63da432a4c699a363cdc53e8a6915121cf47b543e7987e0874136826905fe09121acc7cd06b20f9c015c399005530fe10b902487d331a47c043e786b21f342ff907f1bea30fc54689c9146e2aac55b8a7b14a217d41b8810523be179459c88ad07ce0fa45df8f81124748142968922987f30fc5588e53150130fe3e68df5102a39442bf8c3f134a284c5438a69147e1ddc2fa8371020a1f741d18a550e0208d44fa88ad116222cc5df8bf316a221d47c08f43126a36e466f88050c7a4902728caa5171a2ec261fc7cd102a30fc79f4b3981ae0dc459c43599a360d6470bca871a8f2e0c53e43599ca21f340cd8e17195a1ad473c843b1a8e298418a8d4f11962f641ac4e798d6a0e7485887b117c139861cf87dc9c2f066c83f8e171cf226945098a8713be458c53e8a69086a398273cce510f9a351c8dc86b520fe26f44fb8a2b154a29d469a921f19120db45258cb100ca0e9c07d88a31a120ce40fd80cb0dc204e40e68f949cc30db403288af10a61ba47ff4e17a0fe39844d28a13150e277c8b18a7d14d22a2421a836d1c2d39866568e519d2a2c0a71cc3a70fb934d62178d349c53368c1bb8a3c9c2f385c0324e1985c63efc39a4e178d5a214a6f9c39f132d32ce0fd8eb085130e9c4cb419ba4061f34659819b102a40346f987dc833745d40cd8ac31a8e2a520cdccb30b9a17fc6b58a970e92415c4bd88b7243e28ac4fb86d10512395c613819a99630c541b68cb09beb20547144cb3996620543e687dd073237ce1d18df2996732cc6f6d2a1158532ce8ba87cd196635ac54b874920ae26144168d4f14c20e9c02587dd1b5e37843ed4daf8d1e36bc27a4de18f5e189c3148c9b224a012c6f6869509e932ce6b58a971562292c3a483e50fca26044578cb29a6b0f941878d3499670c541bb8cb29b5f13cc24991ba9b470db41b88a409ac74a5c5514d5190a60192658c065115e32c269ac38301ae34be79a806499f70db45ef40f3817205e40794cd3874e1f6a5a6c30b0f522d341a64cb7882e061c0f04cb594e61cec53b47cd801e1f3465a880f0c9233343fa82bb196e108c65cc1810d3532de66686491d122f2c5ae853d1f82334a65ac00f0f9a203c66692991f19271e15c90ab138e0d2a656d1c71991315617b8c54938f02ec07947cd8f9a271c53a87cd150e003c3898c889817388440249c78f9a2a1c79b800f0e1a1f34543800f0e262b3c561874914c2302c4e38a968f9b003c38687cc984b1c3c64447cd801e1c4c61289991d6a35ac3e64ca9812246b22a5c54b14a132462a1876e8c832b248ea8640990b1ae46484c6f803e38f2612c00f0e1a30924ead09f13a90ac615882b306a130969008c251d6a35ac7354c259ad6003c3898a85001e297c8e08c0b902a0e647d692990f5a1ec48d490eb0696084c15582b905622c74398873508ee11fc4bc82e90a22072400942c180260b025e3c16100e12e8643a8872973b006c0884b8d887629fa5b1c76117392d561b78a78967f086c15e408381b2020a58cc31507ca415c2169114942339e455a49d98ec6085437249cb843e1b924b0ca8f14d633e4520495b86f22a624a8c17b00e12346296926891773da484b8626914f073434c40bf817e234431785370c5122763568df4903714444c74425965a0ab421241a7834e06c409e46558c52404c34c414182820be2321c3952355175e18084748a972aac55b8f8114f50a2654b8a8707ca0a22265ca7f24c6383224fcaa524c632b21acc3e517e622e482b83b90e723bc216fc38913b10b0e55585f3156d0b0600a8017125d0a2618a83ba84b30e8423e423b8d76144c14441ef8f6605646a8861e83c31ec41a6417f8b3e272a081c10d007d029e5a88d450ef6029c161879c8107034458a405b832206fa017d0611cc1003e02d80830e2a003c0178ac6818b))) (q (ReplayFast.packedGroup 6 0x3da425182d122b60c2c3d887390fb60dac4828afd98e245348528d570fc524165678ac90a961a944828d74860b03e457e8305199b090c8e990a508d61a347e0867724e633341928ddb051a1af488481f8999b15e433b897909a62f646db43058e26012c71c83a71b5e1f6c1828de123ee091257ec80f0612015c6f786770cf23ba4833801500260b0462886fd1a952596786808a8793203c32487f9082630e42bd81a881f31c345b183c901f2013484689650126023c9238f850d1e1a245a191a692cb03e41e48b630e1a2bf41219233209219dc939896495fb0f245b18ccc81f30f243868afd011e045492485a1064e056406480f91bf5492692486b70d72022a924c08f01264924045823f04223c8a924c4b522f23da448e913aa4872a4452088d78afe235a57ec3c916c61c346669233209219dc939924f15fa4924108913324861b8c0f984bf045201c2927c6b70d720232924cd8715f9490e899916095fb2bf425a808ca4672d8c386867902ae49cc08981b703863df43ea86930d2a098492584bf235f140c2754ccd8d1a412433b92428d1b19e48d743c996c61c343468ccd2466024c92391a700360c9c0ac8dfb1ef60f6c214806d1ed2145c1e451a79a26469c192828707a60f6c884815122c21b82923c0930d6a0a2c92382e72492469c572c32715c949269248ddaa34f469c71d524785161ad46818327248d492619291091e45491e14586b51c121cdc71d8495011548ce3868b63199a090c9238ff71c6619dc3d687af0f6249cc919896496c719245b15233a23a3fdc16886770a2247148e5877b24e648ca923c2430e1a203c6668ff70cee49cc4b292438a2233a432591e51ed12596689924912ca490c25a84bf0dba491c04652438dc638ec4c5924292cb1b7c37084b5131625941e95249a4921b8c36f913308c9492625a84bf12ca023488486e1248f08a43b55109931644242324ff7a0ce2e0c8324ccd8cf2055c8d781c724e633346898f690c36495c8bc468d8e1a012c71c83a71fee023c671868d24e6045c8b74ff7860a091410881f31fee09b21e4c2870792491c3165243864a0f4a920c31f1a1e0f4c0a881591472152291fc15122c11f5e15c87d69aa32abc54a89b913e6289c539857f1aa148de0ab8b432496098431490b90f661cc26a5cc5120ca005c8338d4b12bd066e0cd8f6aa45b1ebc80e8628a41f2adc5558a7b16722942902cb43050e09f489d808aa093419483691032092400413d8ee8a4032a145438d6b151947f617e9286a3e70e948f8c1d119c5479635a82851f2a1cd28f1c80f00ad2d8e4078b630ff1475e8bc86df0a7201c28e8c3a503a204e2638cc71156135561868d54a29b292c6b58a4899d33fbc5a186b524664534315461da23a1ad43258f691f2a0a14233915b0c3a33a28e6c7b10f5a0b4480e877b0c3a1cd28e5c5131fde3da43bd915aa14b20dc21a90a4a393429454b4e679cce115a8e0c467050a1dec1ec51798dc60ae436f4ccd82ae333492547f382b6055c5a191790c523cb485c87b70fe60f628dec30d06da3c828dbc3271abd46be0ad815724e62d9c044415b811e02440ad4ccd8d3214cc1304309901e19246668309187214f434b49c1938227ec5178b26a35b26e44f98a27164d46ae2a1876aa33f1eec2cc85e70bd6135c26a8f0d0b32496484f9277088a3fe28cdca7b061a29ec6a68a50a2db0914135478990221e24830513f82a237ea6d8c6b91b6137ee94683d8844b17ac2f3810d09aa08946d88dfa97fb44fc39941119bf604445fe4f0d864a3c3283ec5990bce17ac8b684d720f946561b185e523e9202e69691f51015462e1d38bbca2ff1c3c1ce9098a0fb3b84317907d0c5145d61b6837514a532ae21a846a96eb0db465540f9830a03e24b2c327064a257c5ba892b12ca253c3808d4aa2db16642f385eb09323b843175161857610a28aec7130fa9015e02b8308a2ab0e9c5f34f219e421f9a8a4c511233a18b288ed149223945360a88f94a23b1ad43ac850b223a467490b514b874a265a8a4c75924f90c6618c800a83df05643d981ef227e18ba8a3cbed151d44fe285902696bf1dbc6488b5e9a271ae435b895f12c624ac4b28d13129d44ce0369132a2731b8437185410fae44ce035876a9a7316842cf895f12c624ac69c89651a271dcc39e8d12a2631ad418f82170b5537e618f91cb02b237e43e58345019144ae813807102a21f2a689c7012016344c66e5129873e445288ec6b50eb2142c1719217246a4744280862f02b248ca88dc70f073a42c288ac31f204e40a41a6821f01d201c22b7c6b50eae15bc372801f0dc144360fd8d08886310c417884589f7b13247de510982a20f6a374c30d06da1ba46a84b6396c630e2752cb83156134067528d0086131fd418487f6a1f329d45398d6b14f5334e3898cd282b7144c0ad50ef8a261cda876c4c709d543a64038803085643963b88e089aa30c3421a836d1aa1437635d82d4a1770c347ce50b98a260a3404450ab8e1a1f72854c47f05b611e2638d295155d229606088a518e22a1a7b8c70f1ee142966b58a94a147087438886e3187e42c425a9236a133087461f82d984da09a416c8244a12b0d2c10f911e997f402c52b4bd5873a2f52452c8a5018132061d18c808dd31ba465f508d87521f72840c04d1f0941260098017002a) (q (ReplayFast.packedGroup 6 0x20e02b881519021e24041815b0eca089c33b86791f8209843d882d505d6007c3e88fed202a191c2a286a10a061fea175c815190237d484042d58af61a2c80a91fd227e01c2130c083044e19e402b881519021e2433b8fc102b61d948c190f907661f543ec86f7003e0e94110804d0c620984192832713d203d44bc83310802073c80c42618cee09846fb8e6d05a909863fd84ed0af6405494382d707a5089e02b881519021e24041815b0eca1e3c9399299202a0bac3d687b1245a0f4c0ab8151044e01c47ee8f0912f209847e042eb80ae205494c901519021e24939808302b61d948c190f907661f543ec86f723520e9411081130c62373434b85791f824814868415b80ae20546408789010643e48fd868d05d6199c33b8fc105162b940ad81170f620f4c1ed83dd0b9e47446388cd5066f4534528415b80ae2054640878901061a3417586771f820a2c19b873915ca199c0ad86f721f247ec1d987d906d60e9402682210c620eac3da87b7064a25e4289862d0e6e0f1c16e861703720fa426387fb0946454c8a68c710bea15fc4178f4e87d343e41f4914d18e204142fa80d70afe17844318fde87d32b3c564915314ce475435285af16fd0eae94090dd0af615047d4433795ca49d458e897885d7015c0ad86f7102a32043c4808321f20ecc9399299202a4a046ed87b112f21f647f78d23074a18c439c8221a3f601341108c71229a0fa43f14221959e454c251864082b720546408df50faa01343d787b12502191c2bd91c51f09020e02b881519021c346fa87d5009a1ec4041815b0cee19e47c2857b0d16405423d83d305ae0aa4110415b902a1c343ea87b10f5a320494c9015245a0f4c0a8898b00e2123c7954083a23a4a0202bc057010611b48f182eb02b60cdc813876f00d61e043eb43378c8e142c925904504a611345b882e112f21aec39b415b85d60c7c0ad86bd0d7625e40ac81ef0cee19e47e0825305c22ff46fd42eb8d6a44740ad875b1ed242441458729249611320add17b08ce056c93d844d1ed2168485c924a8107020c02b82eb2482103c813840b23a60cdc34940f9995603e219bc64723a6142c82290a50386199c89d897921ca2012175c08300ae1c345b1833707561eb42a582eb0af612fc27a850d00990bae18f902705d61daa2a5c6e10dbe085c10f84bf225514368e383ab0f5e1eb4386912900da191c25f91d71a0d134e356871e87931c0466e43ab8e1a0c7c6f98997075600642d081591ef637e21d5cb63063e344c3dc8d39042e44e219bd11d24e1020e02b831f0e262f841ce87ad0f5e1f7488d880f010610ac235831f02b60cdc17482db05ca0b8413287370432142c3b74337889a024433c81570f261fcc8e088ba82b745ec233844d1ed219e477c408380ae056c041831f17c21eb488d8692866315ec2838544860b199c0e1d0a5100d056e389839d0fba203c54e843508d6020e5f087af24e201bc323891d1df1015e02b842b08d6015c18281c302b610ac8f191fb1d5a31c42bf86d101060cc44028ebd1d2a2bfc18683f51302228c45788531a12134c352820514c10cc639c833122f5020e333857f0856113404887930fe618c47b48285075620143f18ebd1d2a26044c2830d1ada45d41fa8903114622bc41689ed066e00dc2e88cd909a649bc04143ab8e721cc4198c6a30e923542182c15b00ae10ac2ff83c9060a14348c680f907ea42120adc05708562d8c1d58ead08d61ad4215815b05d20b848bd87370e721d6c7ca85131ed2054430d83dd100e1f9433389811df2228c8c98805230a3af48868e9482b7447435a842b089a090c048867902ae056c3c983310e721d6c7b488bb19d21c8479687b70e520f740fc87e503f6260445188051d7a342474a43ab80ae10ac235805708561ad42a5917b0eb63e547b4815107562f6c314461b9bf6187c192808a8757023c049919304220eaa2a5d11d0d6a17fc02b842b16c6070c182844d012219e40ab815b0f260cc439c875b1ed222ec9258f2d0e421edc394821107ba07e411587e5130222bc4028ebd1ffe3a52198c67908ce3da491b4305956e2aac4e48a37153a29ec52883310b6217d41f983f1115a2efc491854a8387012c1d381a7089a024c0e1417f97b22dc207ccd6b152d015e07c817f00ae0f2418280f900ae0f2430d925b0d274294235461b8e26247402b83c924e605fc14580f918e214341ee8ddb07a625e418587b11fde348c3ed86310e720dac57e8a9d14a2152c6998d308a1b31c48fd8331229a429459c908880af05fc047809301f2015c0e18305a3a642943688667060a11aa269ca95158626e44f98a270dd229ca182c28b24e60c146ed83d312f21ed42898bd90e6d0c16939828b060a191c7b4877b239a186c58e8964860b49cc7f78b5b0116442435e8e011c11070e389804b1c720e9c7c2869519c5015e407830900ae20aa0bfc0f9060a0f240bf8713199905fe18283c901f205fc3c781c31f8219dc2bc927304c225e419284d307aa0f4c89e82811ed21a62269c3dd238e0cc4852880486632a7421a920e84c315e4269850d0661070e1e480910cf2055c9398113036e070c7be87d50d261a5431582611afa46ba0bfc305079203e43468fc10cee1444939817f12f2376c5b3923f0e3105fe2888677079203e426986bb1fde05fc8e586310c8e) (ReplayFast.packedGroup 6 0x1c423a84b104c614642764245838a02dc62c8131021a0f9c01f84d50832043c02582451cf60bfc4098e84848b024c2af824509da1afc89b413189c204c4131c1c5021e043416c8713001e31640ae83a10096137422782ff05ca098c35f820f00e200fc258850909aa125c250444f9cf6113c26b8403063e0f64142828d00e200fc2588dbc89bb043c08683a10b3600fc1078e751dc6113a098c4e105b2071438880b7021e04341d0804b0eca318401f8131041e139426e8c9b1cea39ec3c7901098c331640e282d90e26003c025801d09aa166c24b851909da12c4875807104321afc8c0824498b30e8407485758396347a28cc4e5094214cc2ad8518892f07142cd84d5021e012c3d687b5092e2c6c276855f18b21afc2bd911e89c30714087810d0742012c270813109aa13b42bd85748c872b345908ad08aeb0e842ba8d1f0396352a2bac3a101d204ac6ba4131826200fc1078e751cf6135c276857521d60d2a270c1c5021e04341d0804b09c204ac0e586431cf6352c258803f041e39d2321c0930c86007425882450d7e01c2321c131218913860e280b705b21c4426e810f0742012c68f80e91aea12c484f820f1cea39ec33d8c60838b0e842708a0d01da431c0e285c72072045c29f864289c30e8402591f105b21c4c38886f701f60e8402581b1038a347c0748d7500de36dc26384e11b9a3664670d1fb1c1633846384dcd83661a626dbc1b11aea36dc84f84b10af613b26dbc1b11aea06cc388801d18c135ee2c0857f155931862bd84ed19161a621f3c20f064210648a242d98742012c6308091021e07141f38a0d05b2007483542d9874231840e28d1f01d2043c02580911f0a0b6410c857b00e131861d08c611aaf074468f4c618742012c07680df01d204ac630909f1aae13c426a811698c300741078c3f18c2005408b84d720d1355e84f84b121d601c41808d569aeb43ac2eb80708c870c8c3214d57a2da3546049808f05fe09ac62c84749a9743ac88c80709a73006c08b4caf9882413c0ff874717e61a9c6bc8caf11a20cbc1fe88d51076391c76f4d338fea14f43504d238e1a42b2689c41910221fda684c80f0fee1fd4683c65d1f192c5658a85b4890f1edc769436387ea0bdc243845484930fd421a8b6d00ca09244c24191832606441b14ce98cce450c415866710262e2c7ba402f902619240174cd5952217cc5474ccd86ee293a64ac2b5057611ea62fc21f0dc1313e0a38f770a5e14c4627435d8be60de482f835c82c7063c0b18f0695d328fc6aa8a6886bb1bfc2f98ae912d22f44587897116a225ac5f9837911de0d72618cfcf15de2ac24afc017002600544af4c2d94ae0e4c52048ef8e9e3f2a1aecbf3141217cc2bf883b11de401c3d384c906b92dfe7af8d76927306fc22c423185ee08c4783845891df15fc2f98d850d5e1ac45bf807d11dd09660e282588a93459c2a448bb88a622ea32acf45127232520f4c65503d209125fec6a70e0a3fc25d3c373174d2dfe41d8ca300162dfc0838eca877b05141de4bdb8196457a155c2ab05212f2617a87410f392e9e1868d8496ff22ac40c81071d852d8e01d803719c227aa56cd1030026005c00a90a105823ba42bf8ad912bd2d6e0fd80cb13192ce661881dd14c90d767cc835d0de12bf6937885d164a0f8422a4ae587c22c9256cc6a7251518863fc86210fe927a659587c4935f012c13349658e92299a1d7c3af08e90c261848a72928f1dec85b43ad959231945674265875a0992491ce8915b229e2482c7111cd122ee5678a751af62a1a452c37306fe28f2431c3a118bd20be5e487c48ff70aa423a46418c822a1a3f9d26b1f1a42da3ebc4991bed0c266c783088f031c14539472194ee096c53d46b3843e39ba345c68b150d085635c82150dc11a565ff80710ffa0adc370468d873642c2345c9bd14562a5c7f18ace8c8329d41f58ace8c433694753461f9f161fe230ed0b50f8d186e39d8ea30f850bf620282fd08e9185e1fa89288b5f40541e9454b863e245c20582ab07b114361fa91bc8a071ad484e449d8e0e251a236c59323d61712233cde71159118e3bd82b9174d003600686b28803490c54743e9886a2a721e2c5070c590eae3f187e70e924632198c6890fa90c2655785b114910bae09a804c85ab37d440a84f319020132130c06d1ba9089e14083d8844337ec7fc41f7902241820fad251100907be1868a7281831dd455340bf80960e9c8b7408380ae1eec33a80c10106205468c919f20f9020e02b867501821eec2cc85eb0da60c24041831f0f72127426b8be1017e474c349831f0f7236240f78978817f1ee46af80bf1a25020e02b867501820c243dd85990bd61b4c04191fb21f2135c26a82210f1e188402183250f7207dc0fa846d064a26bc1e983db05660f12110c0fb0b323c344bc909f24ee0c9c0ac810d1ff2368c186842b1bf60d8c1ee88ad1896056e6aa83368107166433a86d30f7636c411284d520fa46dc0214057914a015c40a8c8101060c7c64b840307323d8c87e90ab08fe0d3451c81d101e60f62041c057102a2e2c64083b30106111c222815b1f8219dc2bc86970d3e118c3188f6903a21f643ee87ad0dee088439c84672305088611090f882b71114223842b102a42ac0ad86771859056e22284470856118c7d385790c3a005c00a80131bc5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f3e38685570982348c719901b09ea1a3c56e85cb0f6635ca3e5c5f70f8d185e35a87570fea1b7c29f8c108c2b1fe432f89148a930e645e240bf901e02fa24bc093089906e62e085c50a821e4205fc40f0ff202fc0dc864f010502fe20787f70ff2150c05f831f00320edc48a80711eda02e47db43b780d6061c7f541b9881e1fdc3fc8543017e0c7c76782af1b3601c42a4818703d63faa05fc31f081e1fdc3fc8b8f17fe1d8c0be9167042e1f2a021c41f0fed00f65838aa28027004c833403391de2c9200bc2350791004e00980431db200f46288703017e1f0c4b88b510f4e3be4660401380863b6401e8c510e0602fc3e1896906fa06e4587896b002e00540098913118e00cc46a91cf08820edc7c343c998a61e2c2aa86f2876f3f1c64c8ec1108d06e60dc80bf00863b6401e8c510e061f0c4b88b5106631ea43d28703198220048e742c18e063562135c773079108ce4b48b0f046a0df44b88b510e061bbc3d3836506c2067435786f31e82301c08281071f1e2064490823284d30b041224041870a019201ecff71f0e17340218ed9017e005c00a8013007a258c8338ae718b625a43348041123100f600a801700261f7c4bc803d04d63b04833403d8e22010c76c80bf04d225c46a2896b1896005400b801312be3e9c33489191e9a259c01e82ed0eea48c437f906684d7419c1358f7d1c3909ae833871100863b6405f826912e235144b58c4b17e6005c00a80131226231c7a68967007a0bb418087930dfe1ddc47787a112fa1e742b980710ea223dc0b08b248083005c00a8013076e204c77f802f171625dc56c8966807b005c00a8013007a0104135826706d60e541d081fb1dd240041868cf885832cc424b404380863fda08ec30f11f9010e40a8331220600540098017017e010c01e811d1bea1f74800836b07460e646288ee9020a419c11a89f509e222b445888b309462efc5a888751e9e318c74d89671eba0b0208ec6f7066200540098017007a47cc83390011cea1c34628892f1f8208d41bd8eff076e257c77489b7040a04720f4cceb13e904f621a836d061a07a205fc13d017e005400b8013008600f430a86170f9e1f4c2788d3f09823f023e7c6150c2e02fc00b8015002638cc4bc813d017e003430a8617002e005400987d51cf6010c5c286830cb21a6c8ee85cb026611a230bc13d017e1ebc69187bb0f9e3f0400686590f0a11a434181330d35185605f813d002e00540098557125e185c30a871320ca31447e08811178a0edc0068c8d0f763ba470e895f22060c342c38d368c2f02fc09e85570fba203c7e046159706419a2abcd23132d04f605f8015002e004c01e8e7b12ce0cc488185f52002185409e81d10aad185605f8015002e004c4b38331220617d480083a50aaf41940418fab1c390cc600b8013002a0cc205fc017002a004c05f8331a4b2199c2ab40bf817e005400980171db2440c2f989670b2638743348556817f005400980170c2a02fa0dccc5b20cd02fe76c892b002a004c00b80bf008600f473d91030be617dc4b390010c2e3ba40dc87c5066207444b5897118a204dc6208c4b16a2032c0758c83061a13b419d857b03f6081403882c11cde419c805895e8c2f005c00a8013207203b431886590b8e41b4260896d125d06e68328ed9220617dc8008015002e004c2f98967125602fc01e8e7b061a1f144ba882d0c2e04dc0dc878520da10d488547858cb2171230bc0cb01d624a430b83dd07be258c48f87850cb21ff4226875d11420f4a641c4a3098240dc497492b92560de4832492b802a005c009837d12560dfc1b98f068663005c00a8013007a39ec88185f71906400205fd067017e1bfc76c40bfa0ce1bdc00a80170026010c01e8e7b0df21c04160892b09e213cc260917f12ce02fc80085f522061eec198925884d31f1c3e186f706d6005c00a8013007a01041be892b04d23fa46c84fa79bba419a7cccdf5102a3c141cc87dc9f0f005400b80132206185630a92589efb19a462d4f5f8cb22b727aecf4d12313cb603582851db93cae3d68f098eb6423a783d001007e3ba277cc77720cd3b2e2e3853f1b05376632b8dd89d5b1eec5d94ea7873a2f9a751c7a907160ce2744c7b10f5a0e5485841838d2e1a7c0c181d28f070a542e244fb89f61e0c38e4e75902a32025fbcbf70f8939a63bd81890d7614fc24a925300e1392e2ca84bb0b921dec3724e39872a49fa6fcc007015a324c66b8df78aa213fa6f3c5c10fea1fe42a08bca860f0c1c71e4de39eba3e1a572c3e315c937861ec83d3035a094a6ddc42b07a637326bdcdbb1af62a7a6eac7711081373621d91f49b7b10d45494dbb9af636ea6dbca9d0c6a2a3a3f4c3e50fd116162c2922313d935d67bd906f07a934be33b85790d2d318632c861e98b31f8c3f3852502ce433a35fc80f09b9146646688af1be2392c8ca4227864a089a270d1ff00e113763dd915c81471d2c05144978ff21d7c6cc444f840a1c1c3a48f5c823b0c34498893b161e221c5e789f5049e047419d43e78906133216cc67b21e9098e40782458fee1fd42088d9883d30fd469741c5897a172a098c07117fe36ca095c7b50f6e1282086c3a1009607a4135403f9b920e8402582d90e26003c0e280b7021a3164098841907ce00fc26a859b048a3bc42f38c7f06961eb4095821904ba) (q (ReplayFast.packedGroup 6 0xebe29d875b1ed23e541d78acd154a16844c08c2f1f9e2ac42cc88810cea00543148513029e253a2d0c757159e0884543853b159a3e540b087390fca23bc82b8f450c822a5c2d0896913ba1f1453083951e6116864de8a2b13ee2c3c581877d1c4238321d7c7570a7608842ff8f9502c21ce41d78aa914fe2aac4d68a1b09c72b7c577877712d63ddc5f987e31e8a44b21d7c53b0e721d5c1108f9502c2394c4d28a1315162a3457786ff0eee25ac4b888031b222fcc5a890210fca23bc3798ef71009052e57386ff12e235144d540158a761d6c7b482211f2a1d643ab87390d6a16644408675238a425c3948629002a1e440bd81770d36205c27187b10b4224dc1d78217029615c434c43af83f246c417290f3075d24de108920a8b431a6c40b911f0d3215c40a583a11a3d052e8be8e0f0295138e2cc86750c5232142f58ee10bce1a642b884e31f860dac1d0917d029741fc0a58a55150e1ddc63a414b9912294c0a58a748b3f15fc2f989371f9d14ee3ad8f690a7600642d08ed3010514ee7ca853b010603bc743453b8a76164c041453b9f2a020c5168e870eb63da456e80f48443088433c86771f2a05443ad8f690026167c333853a8b3f167c8c9862c968710d4547459f96ce441c5b8453b8a261ca41938c1f07b508867ca815104423d740c487570eb614ec0418759202a205c65c42219f2a05442cf83270eb62d0c86280890ef6061c2d08220a18b2d0c8ce85110c5e05f40ac80710a02022285cc57f0be62e5a69dc5f30afe34ec7e74327864a0c9a85bc1d10d3116963d287e30b4a1b2281ac2b500e13c5625a80889d570b6c87e4d05861a1a941b786fd1a093a6611a836f0dfa3a62502ca050ed938a620189891ec643f423f4d158e1a37d25eec08f1f6d139e1ba830d09cd2eee5dd84111662366c3fa4bbb8ff2198c48a44e7840a139a5c8c30d040a3aaa273c06507ea2f72232c41708e90ca62c990c90b8217147cd84bd0f210c163898083060a0e9c1ce826d89ce3a1a106c20d04d90c1623280831d0e38f432287dd0fb61ec47ac8f9b01720c148ff8eaf225612dc044430581062eec71e86451f36429440a8c7109463a1c2c990f91e0a0c345c88329060a189a194cd7d0ab6012c1944b91a30636045698ac923462b3c37c8cc71722174c7a94465810638f47438f5908ca12f48134465810642943b28e3d003e3a1c3228f9b1f320614782846508520e9c1599034977719143dd867523162eec78a44e79c7a1914273442395fe0fd47148d148693061415b834908454296407800d801a020a148c3d91bf60a423e9c80f0fa542865298bb514ed4266535830d21310b961728242a133295c5da8a98a1230c34124c3810491113e1c08b0107ea113c4c0508f99122a1a844d1c915393f7e2ce87b70f6611ac402828d0ee23f7c24b8d02970f1d441fb8b86a10b28f46448a3ea10329349138a4aa0fb29645538bb5154904462cd801d00361eec26a85e70bda06cc0884da39c52368c535506f8f761c3c69f446988d21f62836c66914b941ae32e8bcaa0d32aec2c08aa4a0cb29742c08a58823b2abc5408a6f1522296c08e8ab0a09f2a4c2178a829d17305c53740c981920222574cae914fd34365588669157523c66868ab88aa3154413a889111e202043368e8aa09312ec3724fa78a861dec7d34b099612298a822c1d10d4132de1908cb69ad30e6c6b450378832204c3ff4e158ace238a689c7711991281640884191c2a344c48a875f1409403e80786150ef6342280ec80f1a1240642108bfe86470c841918088a0372e346e750198fee1fe43b18d9881c7038c04450118f5a1ec488d50078f76167425c4cb7863e0c8c147849501112f5623c847f05b60c0a502c187073232dc5ea8a04a00309bc3994327864e02227ffc8e30ace1cc27fdc28d0d6a1b7c7f488e30e313fe60bd8b6687e73f6419d8fe1067e0c4c1f98b1683cf079c3f147798df21de4936879a806723344c089a3141200ca24bc091092d3fde5388fef94d63eac53744a7903a129c5924fed863e0f627c1c3151f0638327f4c7b31fc71cc42b387349fbf1ecc2cd85991fbb1cc439b85390a2916762ce859b0111341e8078d070c290cce19985b69f971ddc7e0cdbd10093ede1ec83d3035a11327d3cfa707a93ea63d8901d1f4f123c0be80709da73be42e28ed301cb03940444f8781062a9455d80310c6207dc8914d4d861a35325a1cfef168602225ebcc5b159d167e2cf8bd69ebb0a34948478d8f1a10f440242738d5e09ca7a7c5970b2a02243d98f07898224124ddc67d13753be685390fe9dd31b8436f821f1db3130c0384ecf81de196c2e24e7b8572088a70ec7b71ff536464b88d450f3935ce3828ab89a4340244dc4cf98f620d2a675c44707a53266223801299072b043348ab698a301c41808e84811716842cf80898112022a270c23d06c102361ca8e0721d61382045c08d0116004a5c7c9eb143e26c455b8a81010e2ab25c5c6691a592c1e2a085c895b32aa431a8abe935f08d46c9497990262f2c23c496795921c1c5334265935e0992154c2a90605258e2fb8d2092bf0c54540492f81de01c2495cb0f1a5a17542f2492181da1e1248fc5811f392466864903892273a5440248fd8736012c3889098918f00dc01c89f491671c4463547d3848a2ffc32f84130ff1) (ReplayFast.packedGroup 6 0x2f160418a7f150e2f1470b4def97062a1a5e2ca830b022a1435283a51d6a1be43bb8a8d178a20445028def20fe2f8c52a4ff9874a155a375c7a70dd60d9272ac1ff1caa3bd27efc1850eb93f0e2ac82c7115537e6191835082870e645e28eb5151901f62c0860d0c1637e40a1807d09fd3ea610d8d989a77436c10b80e6964f18fc06ac0d512012c367e7896b17e618f48f68d3a8e3702547b98b2687e31d341f882070e362c326cfc4391b3d3de63bf843710093d161c28aed17ea2c02798c31301a20cea72ac7a50f523952253ceb70d961b240ff84a69e2f12cc2e04ee99f2a3ba20f2cc7903ca33f278ac5c5207a038277bc89d0c061f8a58dc0e70f7108c61ba82308ef31a943bc42c38dfe0b0a1b1c38106c5186e382861a93ab0c8c4ea44fb8d5a13ea48cc59b1635165e37c90128b2b16748f7415f8b26246207ac6f91109039e2ca80f48113039c044414d829a02220a9c1530111037606e808881c3038404440df81be02220acc159011102ee05d8088817b02f404440f58b2e022205cc0b90111030e0618088815302a4044401b803603d207bc01b01ed057600d815c803300640af4ed38032057208bc019022d364652e863514b1315e6db8a92853f1d5c567829f20f511962bc84d709d50a7e62b829f1f2a164426089fc853f1d5c0cd8ad518ae2b3c5d887570eee00547ca81cf15561bfc5608a37140627240b087390856364452885f90f86316c4b589710cda19ac6258d450f361e74176902115f23afc59282f3053a0a7c533846514f60e2c8254465872a119275fc5810c66149c69e4d918eee1bfc3ab842b1f2a073c3ac873923be40546ed859d1b22200c7bb86670ae21a647d482249b230df41b98a6711fa29ea62bc757002a302e0ea8ac096fb03ac32d8c5683ab2adc7be8ace833700543ab873909c6018c72881d503362b0455b86691cea2ebc54e419b8e1e066c6fa8c0a90632fb45498b771521066e73a8ff70336253c3bb8bed14822a4c5488db70061066e0cd8a8e88470e8c6ef41d580c61c3c8c5824709c63e543ab87390d822fc45de836b16fa1edc2ce81d523a6108c1468d911fbd108e627907f1b9a48e448987e5084626044c288a3115e20b441888c708ae115410588771fe52df6031870f0eae2fc48c587bb02223aac68d84e300c61eec387918b02223aac83f8bf1177a0dac39c8b7c9d570c9c6af4b7d9b9a48e45be4c4fa342313a741d19b155539460318e0d8e1e140e7a78502997329c46448a8282ef06040bb8f5c996732cc2db453b819622fa031c01500c614ec3868bf11ce631f660b90d6989f3af4402453b80c61c346fa870d0a7610ac03184e3002a1d5c62787bb18fa2e348ef85bb9e7e42142dd8a69150618d40184c7d8f623e543ac86b5202a376c1ea8e3b029a3c52627c70d17dd14ee03181ed8e1a348c260850322961644026849a80c71d5c27180151f2a1ce463e81ed094614ec1f491a1106e1ddc6de8435151e278c4d48a57189e36dc826870108820c3411a836f10063e7403189810d621abc64e8903115e20742db80ab13e914ee00a89ab0eae138c7ca8c7d0e72005429d81ed096a0c9c35a8e0c83db1d5c2718f950e72005463e853b0d6a1c3471d86e303da07ac6c88cb91c1b1eec7ef87b89b2310ac7fc8dba997300544d54c7d8982155c63e83a88a77346c6e691c30a760b3c8914c8594c22a5c7d88a86989f2a4c2c08a8e988f2ac43808a5a93f315944714113a082044a49bcab715622a0452d8f7915211ca64fc8c670111138e39486b509c61d648138015126e401c605c9ab161736f4368866921a526ae5d8894f952e34345d74937863e1ad414682171bb646147db47298d6a138c18f911b0eb2409c7ca8399192e4a7c39444e38f9e138c3ab80150e7222ec453899691770e746f548a78732373468d853b0f22394431a8e5315051e468918aa48a771f8c40289851d2a20b43bb8a871a9e2982271c7b1002a3e543ac853b1fea1ec494f901109c643ac394c8150b4311fc755847889c71eec271453b8f7600541cc84e3859e2a1c68691e6859f1ddc4204221807e282a00acf4d0a76088400a90f685871c048518a64802b0b3c1b580150a761d5c1108f9502c21d6c39c82c3150e2a945678ab10afe17cc27191570e1629847988ae1117631e41c581cf1302292c481890d10c6347c07d80cb0bba16d426384a31d7d138e4de8a2b13ee25ac4b48bf321721682161cf690dfe0b0c5b189e685871bfc39c87770e52138c51b8a8d15562adc1618f171d82316c4b589710ce22efc6a2879b1cae051c58547298eee1bfc4c08983185e3514573879b100648942b88667114d138e3bb86ff02c21ce43f28e53134a284c53f8a81218223bc4b88c5b1a8a1e6c3ce91b510090ebe4d68c13188e4302167c0150a761d5c11085ff1f2a058439c83af0072138c1678ab71362287c55a8ab115022bbc37f877712d625c44018bf31a8a414c4778f451815138e5548a7f155626b450d84e315490b3e39c87571f2a0584110853b075e43dc7e7896b177e304c4b48bf30be615fc01c8b97059e2a1c5678a2b0b43395c4778f451c7e38846cf42cf9f9e25a42f9857f172e25ac5df89711a8a00e437f87771762316c7418c4f0f3606841678b0a802b1d6c7b48f950b32220433a80150c52144c0a7c14f0111))) (q (ReplayFast.packedGroup 6 0x8ac41282eb96ee31c2115cb7715220c341154135826a1f747308739023a15ec1b587bf0faa1eec1db846305d6474c87c8c7121122bfc4cc830d038610d47b5844f1302123c337803706ae175451390e688c71ec4692826918721da41578dbb08d50ede03181f5189e1f4c69941358e7204742bd87dd06d604d43ea908d0f5a1ec43dd92790306209403180830ed6229c4d582af05762f0a0c1c7390eca1dbc638806b05720abc15d83511b76060c1e98de11f6e0f648c2898f011e02e47dd815c830702d468d9089130a415a09ac77b009a04742bc857b0fba0dac3ea908d0f5a1ec43dd813509e2136424c818322f2018c80c91aa830700743bd86310e720edc73d807106a20abc7808dbb0cb21d94638898f1bc202d468d9089130a1fa209ac7b10ef615ec0c181350f1e138c30a84c508c632420c1c77b003a12d425983b71cf63c041a84135826a318480e8c8a826b15e42bd8135104a018c04191330cc904d63d68765192246ec28a898e823b04740268d150306024458a411d9cc215ac09a8631023a474c175819b21f24224227843506c6297a175c1f50ec904d609a87dc823b1f7408e81358d2e1a841758d14823b1f747308d3f0f622e742b5836b0ef6366432486590cbe245480c82af1af6471c6dd811d1f6e024c0478b150d0604d434f411d9b0202d408e880b1f0641b411a8d0c8ad71f7468b891d0d2e1a7c31882eb09ea13cc24987d5162a1eb42b1856b197e19646088c8a997f32fc8e94d33991202d2692c0b51912313a65fc7ad0e5e32fa68bc7dd1a2e13d40268135123a1a7a68bc06d0fba14fc8908697035204d468ac569162b1f543dd8f848aaf024c047868284572a7c4d88aad143e27ac52d8635049107d668a822b0b4607d48e380831f8108ae3868df5162a155c1d3870d1bea13043e791c70e1a2fb4115909d0afa426454b4b15a38e451a0fac5a30b0207d468b8d250c6a34a44bd8d411a661eec58a8a6f0d5a0c344284d3399a6452c65f4d25a38e1c346fa91349a2f1c346f9839f202242ac68b8df524b5345e31a8815197d07d68e3870d1bea07d2623cdbd1ce518866238d248c3f19644078143178a187c3104c618cb2203c5e288dd1a1215047c64b9d8f7634fa5a2c089069911a640787d90cb2318446e84690b9634cc61c4af58eea2af24c8c58706e20c3482144e7952e27dc51589bd106e139a134c80f04d1166e2cd87bb0da617b433e8b9c8de31bc46fd86290c5a159400946f182ae2d1236ac093047e3c8a214c77520550a4620c85a1069509961cb8990845729ac186822b15361ae435b87b30b82171c4fe80cb01c202e46d182651cfe1ed439c877b0a862ffc0388a9d055e0f642c242658f5a08ac54d86b70d721ecc2e380e11b4602e42e0863113fa29ac35a87b503f61b543ed83a90436366c54e842915ea0a4405a422b952e1bfc3df8d17152e1ae435b87b50f661eb435184c10b82171c4fe80e101721bc4115823514ae099410d90a684cb1c4413286e70a8640d268bc5f51c351bc6535830d1482368c3788a910bee04147cf87c88de329ac1868da30196165426386f1127e251462588b506720d841ee842b07aa3732606cd17043e30342e3834d09760c8a68bc34f1a2e0d4a13bc0db000a09da70dc7b31da9345e3da8e4b0645198e6cd841f0cc517d635c85f48cc7198c6cd8bff043e345c1a887b520920c8a68bcd9b043e198c5ff85bf0dca27642fa4b5380de1d8483149638cd2258a59dcb531675113e6b5844f14c116562a980f10b29315e8e38cbf17da315a65fc46b106e10d49288d17197d266605a8999191246e470d4cbb8e92415a4c2c3e513022614457882d08aa0bdc65d8a3a9a6704cc6994c098c6a3022733c36f06f628f2719ca4701ae2a8270bcc8914d536fe78285c69a8f10e473348458c7621124a0d0a7128130161868c051aa9314e3388fa2983b19a494741ab983a06ac7694c1da45606ac0ae4b1581061eec8e38d0d1005123e56787bb156229d40cd8b151a1a070c40a848f0ede32442a0853d178a3e1c8228a4a978b1ebc2e0448f8f7634343d88c1f091d2c560cd8acf145626f44fb87b10f5e020c71e8e870c8a150406591c50ede04f415d82af152e0b44675844520cd12b6629878b095921861fd88610fc92ba653480b5151641fc9174a1386e60c347e3483f861a0dcc1fe883f17ed010621a8040824f19b409348ff8d4a31045f988d518460cbc3f246c58d8a3ee244fca811a822a223b6c80f1a0d16ee6c4808883db19bc60e40b59c2e1db405a870d03da020c53f874517e200ac73a85bb15191db605a870d1bea385a0f6ca870eda295438080b50eee2e0c53e889f009a2094260870d03da204427a8a89205a2a342b8873d1b7d227e7fc80b4904b348c719476d8eda0e8c70b476d8aae02d22fac6b7011102d65438eb5151a2a1c3bb80b5104a203c0a1891108d1050e40786590f5e379a05acbc5147e020c5438a7f1506160454286a5016a17d454087bb028629a483f8851113e353457490791cea1c4c91c8d3f1519050e3dd8fad1a8d02d6543808315062f145428a7f147e02d475a8777151a203c0a18840816b2a1c2c086a51426277c534907f200e035c42887ab0c6e23fc44f8d4d162a484407e86050169050e77f83990eda050a803ca6920fe035c42888ff0b65) (q (ReplayFast.packedGroup 6 0x5cc410883910d6215c4488277028b169c06888d5028a10f421f829b0779051667e8c45028a0a6a26ccbf307d6036c3f38c790a623d0c12d82df1172312c18785ff118a18ec56c89ad13ce208441c883b10ae224400184d91aca0cf41c5827689b32fcc1f587e70c7631e429882df11720c3c26c87ea852f0fac18783bb1d620b2c14b47eb854a2352361c749154518164ff89c515f513663038e4703b23ac2152c2a5220a05921a3c3a31bd5036e6258bf307d60c3c30283470672032c06d87af119d036e06d881509b20cac5fd8f3e89b3036c40a84d90fb20e8c64444d98c0a312c1f5830f068e0ce40658e8711722fcc3d687af0b8a171c318843b0fd633f439c8a0104de13621a3c0db102a181445c8bf307d60cac1b587dd0fb21eb4108843b19fa09bc4f88c79232218c439c87350e622f146378e148423205441240db8c0a036c6258bf307d60cac63c87e704b61d2439c863115322a5481e86b50d860dac644870f1bd61b843d78da304220d1a361c32b170207ec370870f1c2d051603d81448c0b020c3028e531575181606d832b076618145478e75238518165f983eb11890e063ed85c506d62faa06dcbf316da22e42178c4502d22bfc2988cfd061e3bbc16f8c4b07d60e0401280ad107220ec651889110aa21943028d650706036c60485a7028a01ec14d88d48c0b2db40b48959052e01ec3bf81450c0a20221c0c339067a0e0401381d910722c0440542df8d86032c4348a1b05be28cc6258bf307d631e43f3825b0e721d243188a2f144e1ad44478b8103f63094370488f86de0dc45058a0705121ebc2e246c385be28cc03b807500e6014c027805118962fcc1f5830f06720cf41b581fb06de282c71f8d6b144e31e43878deb0e721eb437042df98960fac18782df0196482216fcc4b00a6013c03a807700a201cc44791ad05be282c361836b070a0e2c50b8d57140d1b0e5f989cf1446312c029804f00ea01dc0288073111e46b44348a1b061e2e0436188d50b0e224c50f46c38d8631e24e7c86914362fcc1f585930fce18c42e2488f90d2286c4478f4d1445223e4478587143e21a450d8c4b17e60fac18792090196224e4498d82911f2fcc63c830f11aa1a8c4348a1b0e72223c4348a1b09822d22447c3891166282a434cbf31a3a168c31a8a2310d2020c519486998960fac18788690b4e4822434c88f061e0fac31a8c4b10d203449044869861e23545f98c7900ea01cc02788b9139e21a4446814505363ac24e7c30f11aa014462583eb10f205941b98d6482cb1b0c0b2488f97e618d463c807500e6013c45c8c4b07d60c3c1c4843b067233f462280d10b4e051446a886b111e0a6a4d5c63b17ed26664098c8c8ccb01bc0358664931f2c94292852f130b266c2db494f87ca2fda49bc1571681247622282e30a164a0248ac7c317461e8a478c6df22f21daa453c0cb12010c6e18d8850901721ec10547e98f6a0c2c5a547d5904220ec435800b090a266a0aac64502ae0552341c01d0d7a04d2290c2b7030a01c2200c08b02b218b45b286f083e72a440f984008a3f23c452488d7155d07d61a286d100c647ec1a2908901061484341912314c22aec4de8a2b13ee2b0c383866d0cd61d2424e8981130625ec4818d45117a33746bb877f11562be447a85730956147c649906903e91a0e031834517064222290d1d3068b018c1cc900d102a3eb40418a05068a31c405a8d2d09c723c468686691ad62b0224ecd6b0e92448c3f141998c1a1d243f189811206200c403903f0efa066457c88ed03ea148425484fe83eb12742db80ad1d6d047640380e3887602d2031c70d0d0600ac0418683102a047403181f5238e1a0c71a80e314e22ddc53740e3991202d46bd91c7061a42040718a5b15622ed455940e3861a3e1c5bb8a5d176a2af2031c0830d06138c35a870d073230fc03186e10dbe087c25f84b5196e43ac071807089c71c3427147d39e7e02d2341c6830e1a020c3e984e383361ad4271468381061a0c3e9c11d18ae496a3c7c57b097e13d23a2cb99153d1a0e35a80630e1a1b8436f821f042e1d1425f8071096a125c3419027029a343a341c11d0d6a018c05a86831b9a244c68987308e8b020c47192168d0702d41378d1b1b9a244c1f28d4905ee273a2b5c11d0e1a07d435a856b00c6020c37086df097e12d489481351c323efc04988e28ad704740fa86b50e1a018c04184e38dc2262c36f84d99ffe1cd208ec70d101e1d1408e44c58d6a136c3ab8e190dbe238c25f84b501263efc09a4463864e1ee2213c0ed1819038e0718dca876f341449f434781c217121a2cc4d0f620e6464b8f63080638a451c8dcb1fda33ac0e880f32006004c3228d2e856706b4769422b863e1ca41468b2d1eb906266fa83a503a211f423c8427056601c40c481850d4213a473b41358e621cd42b38514823b04d408e82451a1234920f9c669152504763ea87b10f5e1eb409a811d0af215ec3ee822b0106209471e8e870966032c84491d303e6313c2278a2713e626e409e41f39d9e0d141a3808900e20d5c73e8f5904520b940f943579c021e4a115c7d50f7608ac3bb894e85d7305c558422b9f821f543dd822b16ee2ada115c7d50f761ec43d68135023a15e42bd822b189e0bac5bb8c71126e1b7c8138c5711c611cc68842eb8f9e0baa115c7d50f76) (ReplayFast.packedGroup 6 0x49547c88a5b18fe0d3c52a83dd056e43ac533831502be12f452e85c70b96161c3d980e70c62150c29b82170fce386452f8b09130100be4fb8381007600bc4f58035074e27cc37e84dd13ad00d601789eb070200ec01a86a51c6a27ca01ad245128a221c1d38035038e00d49228945116a0e0401d802f13d6310c1b588c6806b00bc4f58381007613744ed9245128a275c01d802f13d60e0475689d3116a221c01c8035006e0dec1b28367049e0c540fd80b5192e10d44f143a7870200ec0178e3513d50e064ff838106e60de41be837f13b6278c4eb803f13a50d1e33e901e807700e401b834713fe16b44ed803b0d1a27cc2d38423128a22d41be89d70bf60e9a346c03b102635ac501403b93c60d1c4ff803900761a341bc8d928d1b278c1a389ff06f227cc38789e7068e27fc4f185ad13b600bc4f58039006e00ec3a186f70e06275c21a88c9116222d45a88975186e2ebc67689fb0cce274c35a8ef10d191d0e1a389ff007200dc3e2897112d22d4458790af24891c3e1a389ff13c600e401b803b0e86364c4f9870f12d22c3c21a88c88e87278c1bc89fe8e1f16b44ed834713fe00bc14a87c50dee427426085f50b8d16b61a389ff06e6108a2d3c03900761bfc4df4423868e27fc1c0c03900761bfc3bb8ef315dd0d1e01c834713e60e046b58c631406251440888b51712278a1c0c38113b50e9e84589de87030d1c4f98d6b0eee280c40880bf13c633244ef4347868e275c01c8035007620544f187770e021bcc4a2888706ea33921a3c02f13d60d1c75389da868f00bc4f5906f14060d1c4f3808313de18d41c0842313c50e068378a03006e35b21a3d06f14061c3c3dd8037177a16441a3836b118e278c1868d6d115a0fd43188c4b070100be01785cd0eee169a017c3a713fe16b450186ff0b9a00e401d87770de62d8c5a889e712e200bc63689e28b5b0e9c4ff85cd0dfe35ac5b189f31e9a279a1d3c0830b2619148528a031ad62b744f941c793e600d474c89d6827703b4506809900960e6c0e383231a7204ea18cc31706310d6e24288d911da12bc3a184fe82a70034335866d0f8a25ac5f9904d118a0a9c31a858111a62efc4238af911b623b40a9805902e2059c2db860f090a13fc6bc84ae82a70034433858111a62efc4c74149a14229d204ec00d17a216b408390b9100e40fc1ad8e9681372b5455b8aab1906167a03bc6f70dbe2b5a03ac28d050a054c0a480738a1201c2029c4190fed014684d89e0809f2f8487c400d80a2013c029807300ea01dc04e8a331c7e026c51b800d1446020c7a6886881370274519800d214a288a006c00d1012287a006c09d14660034505809b0d7e28da04dc00d141602745198857073a283c18683a7140e0dac4328a1707ea026c46688cb11462fcc19c881f0196286c7eb8d8290d335ac8d64865801a282c04e8be91465215e0068a0b013a2f9c519409d80e601d40288077009e014c04e48558cc6172426184bb1f1a37e2414c7050e763dda405cf4f15b90966388821d06961ed4110cc730645027e02583a103a2372467181b3036225041808258813b38fc110809d013e1ddc37f8ba515dd1fae38890ac8adf053403845498f62204c20482451f4e1fe204cc549013108861b9837f06f2283c5038a17001a08822a4ccf7041e039a04cc0ed19ee086487d400d801a28cc1be807300ea014403b804f00a638fc0068a330e0620a4039807500a201dc02780531c7e027404c800d14661c0c933400d8fd628dc03b807500e6014c0278051001a287c3dd856f141e02fc2a4876d138237346e7400d8fd628dc407800d14462026039807500a201dc02780531efa38fa3f5c07300ea014403b804f00a638fc12387df0ade283c0fa8d6b0f9e289a04dc3f5013515be039807500a201dc02780531c7e1c0404e809f0ade220c4aa8fd48adf01cc03a805100ee013c0298e3f013a02641b79266898b0e24754422f89b613142b7822e8c0f203c30a45f18966171a26cc8051006068426c85a715f2288c5bb8a1e8b4f27bc5bb89ea89b319bc3358aac887b408417c43bd87161f2a1c3c6b518bd0b7e191808c854b00545af828507b10a6e35d85130476456c7b44297872a262213bc30100e1096e3d78c34841b01c48538c3283b31c4c1d38a2d00960384106807082cb144c19341458ab6238a059d22b0be1000e06d82df1172312c5f983eb0fbe0c3c19583b318f21f9c12d8f430e7214c43a480b30b46076431d80031aca0cf401288211072215c448827707160e1c8888ac7028a2992001c1d911722fcc1f5825b1e861f9c63c853105be18ec013883911220a5c303887b061e2354001816483b302cc2d18bf307d61f9c63c85311e860b7c62582a50536009c0ec83891df63b7a0ecc2a505362fcc63c874907d61f9c7a1825b11720762152c3b306561f7c5f980db18f21ce43a480b322222b1c8be81458d6a22ca059cbf305be036c15289c5155219544448865126a13641f587e718f222e4625830f000602cc0a2833c854b13645f98c790e923d0c1f5825b0fce22e414d800303b302cc0b48eb1052e07643c3888c8167009c5f98c790e920fac3f385311e86096c16f88b9061e208441c82a510d621ec44888d504160a5c05981d924510a6e5f983eb0fce31e42988f4304b60b7c45c8c4b061e359419e838b004a)))) (q (q (ReplayFast.packedGroup 6 0x6668b591831a15054e0d585ec8273375c038409d806a173400a803f072e04643df84c709aa003c19180e9187e02c449b809c81d3037c0818138816300340178b2b0f8a25ac4b48b0f01620c545818d2d087602bc7e38559000a2162058ca87150a26bc52a40af801a00bc45c8315160634b421d85e51f8a3f1c2ac8859010202c4057889111aa369c1df82991d99027618f840309aa135c00984451bf640c41438158808710645ea815f0085026e06f834c808b0b5c1544035802a00fc0e88045022e0274037857b013642dc3338557060603a4098803481d30e5c16180e90806307c23a409b822e02742bd851d008a074400a803f072e0cac22887bf0c62195c29f82c312d603a45df8bf311a60ecc0cc84eb098e026c3f387e302a607740e382b683bb1c2c52d41c7801a17cc60981dc83330ecc161896b11a62fcc22886f71816054e0068d7b17ee1f8c0a989ad0e8a2a8486781670c19054e006802f17ee06644d88aad219e30ac0b3815319ad06662f98264822f204c08b409da1d6071c02281d1002a00fc1cb82c312d62fcc0749115013a2a7c5568ab720b62aba04ec02f001a0b0c4b489711a8a25ac5f98bbf1af636848fd85f3182642e404e8a5d15822ae46b98b0d234a30ac3a488ab11ea328c2b98f46813b00bc60985f31b422f443348e9b013a03ec564853b027103a64b4896b17e62efc5c780e901f604e40658199171a305c5504199961e17cc60990b903322a0c45f8a8c833300bc0068da1062a34b47e28c8311561952074cbd1161e179454189b314fd01160e882dd018e43ac7e88b6b002a00fc1618969161e01140748da1032f257c7e3404583a20b74022803f002a2dac06390eb1fa2065c00985790d3218c4161896b17e62efc1cb911504a2032c0cc8ab710922aaa128c31f06a604e451c912507b106667b4863100261f8c39c8a010a22370c14d861902b218ba0cbd0eb031a03a418f893681d300bc00682c312d225c46a2896b17e62efc0748a8d1502269452a8a7f185642e42f98b0d0e16208c57c88fb0ae646940cc40e9801a00bc58788b90bfe0e5c18a85e51f8a10ec71680e9160501160e882dd018e43ac7e88015072e023c671804503a2031c5b5803f001a00bc1cb90eb05220afc1618969161e25ac45c85ff04a20d1c18a85e51c5a10ec5818fc701d303ec6138011027220f4040892b01d221ac448885100e2078c1498ecd07720efc0b38196868f003401782bf058625a44b88d45151a2a0452a8a7f1b4242e4586870b104623ec2b9834317622a1a1a1c42b1002396423a42519a5a094440342dd8cce19dc33c801305ba33a477f8d2d151a100c222828b20610b761cb86770cf2004c0e88ce3008a199c5b58015007e1efc161896b17e634b440188070ee209441ee90eb08061f9483b8f75001e25f2128c42b058625c4603829108ea2a0452a8a7f05da01e4385835f04a10b0e86a8fcf0f8a0ade3858a588523111481882d708e9099600687c712d62efc1d78b0d03bb019c86741c782623e420cccf491649045e20c803f072e07440e3401586fa0052063c57b0c8e1a62061c1d1072e0d2c1a6821f042e037c88f859d0d6e12c426a857b094214dc34c4039801a00bc31a85810e92079c3f1897b117a331c0cc403583a202dc0768f9104ca10540d98d3921f6045c0614015806a0c8c18f87b7007e0e5c0e8801521d6105c1a1813920ea00e452e86470789005600a80c6838f1fdc0afc47f056a2f52098c3230f6e03b42f840c7807e00e452e403b8cca2f5201cc31f14aa34b433386691de2296a00ac323063e00fc3df8fd114ce093c00a806d0c8e141c0634015896a1ed400786df002a23c201ac03f03a200d401c839700761a642bd90eb0262425452f4131838e299a01dc03f0cce2894401403783a20e5c34d8347208a19ec2bd801321d642a201ac03f072e00e453380350c8e3da453090eb1ad6297c10f834a806b00fc01a8a59006e00e453383970be6296c52e81310cca074401d86310f822e6c36b822502be0a44402895308562fcc23a8d2906060b7416b81dc844b1eb43d9834b044a2ee41114291807e00e4533839703a2057c402842b08ea0bb418182dd05ae48c40eecd0314c5057e01f8a2482630f7487584030ef6231429b8a5512f60c5421d8b03116e373c1dc87712002298a01dc6670cea1a1c3328bd5080634b452a403983a200fc1cb8813052100de01f8035072e00dc01c8a5f02620adc5338c7f06963e0406581fb042601c40ee87c312d62efc01d8b330b86057a01dc03f007614f42a1881320890ade01c82b683bb00fc0ee42b7807e093e52f81c79ad62982098c037072e0d3406f80cb007e00e452f8037006a0e5c1a581fb147239ec0988b1d02bf264c531413194be00ec5df896b204500ee8328a5d14b222fc2d98a670c6240da01cc03f006e00d452c83970f7e0d2c1a68217043e032c07480df0d6e00ec4b58971177e2d445cd86d714c20b0c01c800f0db2297483288bf0b66299c3188a34807312d435b81310dbe475c5338f95117e298c52e8bb701163c6201bc035006e43ac01f841914ce0f743df8039130230bc01dcae714c100e625f87e50fce1ce43188d91001e07442bd924d0d3213ac33a87d6806f00fc20c8a6707ba297c0ee87c312d62fcc4b287e4806b00fc1cb80b701da) (q (ReplayFast.packedGroup 6 0x93a1cec34f00560b5440a80cd0f7629d41ce8c8114c10e7655d8aa515621e440188a4b1bea2b3c68689bd0e1a00e4561434f85aa03341a7436592362604306860b1a5a0e721a7ce7503e901961b68065115e0d3a16ac02b0f762c2c5d882d485d707bc07f42d5906e1eec01582eb157509ee21a827b182e29c212dc1c701fd079e6da8ac2818f031c561414593622adc09e8a6e819b00ac3dd80cd1a46051418c86d0828b348c3d78785101e318432c87f50ff23f7c30f4143906e305c55d40cd9a46079c1d18143019a298452f8d6b14cd03360f383a302860e6487c836b0f7631c41d28337020a322405a830d00560c6402687d10f5a096c4de8acf15862aec3a48707040a161c5c88de31b021aac35483fd07f6123c066890b0bc22ddc263877109e20b540a2872e819b08146208bf318963ebc19d8139019a002a12dc30d00561ebc11a8365115a34147be8ab883cf1eec01581431a460c6464388150fba348c0f3877702861eec01583191005079e12d87bb0056050c18c8c71102a1eb45678ac315761d242c381e718ee27820f3c7af09ee079c31885c113f2477218cc4e318e100be0178318801b00343024425805e00343ea4041805e00340204423801a44b2008c02f001a004220bc00d005e129a20ac00d005e3f0a1f9c00d005e1c6a1e2c02f001a15421dfc00d15c9028e00680a28067003401943b9801a00bc1f94233805e003411943a7805e003458b413d805e003409e439d801a31621c0c00d005e32ba0b1c02f001a058a1bec00d24350d9e0178afc84630034017823086bf003432a435d801a00bc1ae4357801a2c8a1a9c02f001a32c21a7c02f001a1ba21a3c02f001a21721a1c02f001a34d218ec02f06390ca600688c2860f0034017884c860b00bc0068eb280cb0034017806485bb00bc7d04069805e003403442d7805e003472e4087801a00bc04341df801a077a168c00d219d0ade00690cc855300bc0068e12854b00bc7234293805e3fca148c02f19390a1e006802f1ec909960068ed084b300347c74257805e393a128c02f1d6d0926006802f1c4108a60068ede844b00bc00684a4842b00bc006885883f300bc40e400b805e002a0f7c02f10310776017800d15f10766017800d108d071e006802f115506e6017800d10450666017800d10790206017800d0101060e006882082f3003441c405d801a017209cc00d107504b60068b2481ff00346514057801a2d3a015c7bb00ae1ec43d787ad025a3a1c71e802b1f363d640ab80ff03720aec15c82af07a604e4183903d1f3202e489381f8827338f418282e5045212cc0ac40ff8f76015c71e812d00563e6c7438c6f1f3203fc0bc87af207a3be410a80b881ff00ac3dd812d214a0c14844925b22b2113c09c90f880571eec02b8e87019642943d68199030600ac87c830d01fe071c05a8e7521120db412b83df1e6903fe0cc87bb025a1ebc8e280571c7a42943d885410ede0aec07f87930e4a0ba4168846c81ff42940cc87bb00ae38f42a0876f056a0aec0c1802b1d0e04b43d887af010a07647828bd30de2484a015c7bb00ae38f43d887af1d9e0e74015854101fe3fd2015c39d0f76015c3d78ecf025a471474390a50f621eb4637823b246a00ac044850b041e3abc81483570849060e0cc87bb025a1ebc8e280571c7a3a1c85287b10f5a07747678b6b030608ec91a80890a1601c410983571cf9060e3dd87b10f5a150403882bb057233e41b58399030507760cc87bb025a1ebc8e280571c7a3a1c85287b10f5a43e464480b502aa004c1458eed038e150403882bb054a0b447dd82e913c1071e3dd812d0f5e471402b815500260a2c74390a50f621eb411d923522f611cc48e87310a1635d42908357017106663dd8d2300ad04e63dd8057065201bc3d785c10b8a3e6c2598f590172409c14082130f621eb47db9185206104b63228056822f003401789b114de296c5489091156d03a6006802f14e607bc4dc8a9514be092456440c794ea29842738ace8187415440340b78e3214dc34140b1a14e24bc2e2409da14e360a01dc315151500de39b85651fb900d61ca8258802b2c0c541400f872e00d40e880b7007e1efc00a8675001e031c77890eb018602742f4834d069604b42d084f11b5e326c4404015872e00d408b81d1016e005401f87bf0076100c18f8037016218c433286870186089438a8c9101d211cc18184750856111c40280130ee2119464d872e81d32cac3df8198816300d401d8403063e0744074857b01621a62074c117006a0e5c01d8403063e074405b8015007e445459591fb0f8a25ac4b88bf31a8a02c485b857101d204e44028e6317621274561413996560d0a074c31f08060e5c403842b02721fec1e940b18cce19f433d8c87100e004c1458bc2807700d408b85cd002a00fc08c81c721d6077407487c512d22c3c12880c3240202c48d985e4806f045c0e880b7007e0e5c01d803684a31a14344803681873bc406140e9a1d6074401f83970dee2cac61f80e9096a1adc8bc8bd502721a2477841dd806a02dc08b81c721d60e5c9088667216e3bc43328138838f07442bd81c724261a620e3c015006a045c0e8857b240601bc3df85cd007e0e5c08c86310a7e071c5fb83dd17aa1a1c77880c30e2a43b405841c78dee2cac61f84eb09aa03a204dc3230135) (ReplayFast.packedGroup 6 0x13ac041811d0c6a16041d5898112060edc3ef811701d219a401c80c2818f1f7c2d184eb0106047431a80c71cea43e48448b6d07ea056e4c088a302b5090e186843519f5056e8aa815a8483090412182e505ce3822063c7df0b4613ac041811d0c6a16040638a0121f2360485d40c78fbe168c27590f90106093c1b78ac3018e12741028815130234644518d4d066d0dbe1b7830d0fbe168c27585cd0106047431a8581005635ac3bb870101d2201440a842b1d02346406b8f2107ba376c2ce8be30d46044423144eb80562f840fa43b7805200942db43a59ff61672131c4eb095d038e00f880f005634fc3ec870d0e26038c5d983a503ce429462785e9101e00ac3ec836b1a7e1bdc08e820504c626a474a8a97046a0c3463183b7127e2a646258cdb0c29098e407802b0fb20dac8528c89016a09a413191c70c0a1ce468045e994ae2e0c53040e381c6007a1dbc73b136e34dc49885870b1616345bd8b6918ca3d0427d85e881c700ac69f8713076e1954215878901c519561db8eff08d518865b488510c1210a2302cac314c229d4565830d040a26dc69b893b0afa41a45e78b470f090ede407802b0fb20dac69f8713075202fc80780b5238e37346648a99152e295c18a84e8803f0edc00f8aab010604742c086051592299c0fa896714f60c345678e630d4a2f8a30fc3a500561f6202ac055037d186616e86cc80ab0664438401f959e007c08e86210c0a18641db8a6715922b3c37c8e63005616447d680548c330edc533860515922b3c00f8a9d023a398c30f90730c3218867be8ab68c3f2b3c59a82f70df2398c67989551c9a049c6d487a1038e1d2c7ad46199cc600ac2638bf9178118362b9805d11f50ede5678e7520f5015653d86a5076e330200fc605005638f402a8765003e2fbc8e940559cc6181402a8e3d0966128c7438593005616ec53d8c8922a50156743860d00562f8473a8f05153a01545e9460d805624448e9460b892e3f72302c70d0c0a474a303c70d0c0b00ac5f745f18a2a1cca2f4c1f91e39178658982c28b7b1adc24a86de86430c8462e45ad911607722d3c73d1296260477b42eb81a2036417545a180562f822bac9811a51059638182330f9105262c9864f0b8605447c481650291133e07585508943128406587b30b7a1b943fe81fb07ba133c3e2438d87120e322abc7b30b8915461d085748a7f0a9446a438d8e120814417411d805616847d68551148e155c08e80b50a7e297429d8ab91526413c1c68dcf157a181c2d345518aae047429d8ab9005624448278dcf157a181c2a845a795820f9412245578056155c7d685a194e2047405a853f1911155e1ee811d016a14fc52e853b15722a4c82785571f62373c4668abd11461db44e88a708aaf14fc52e8a9306ea047482783dd0a762ae456082458e920bdc650411d8a762ae408e855083ef00ac7d6411d8a7e297429d8ab90056203c05f8469048a09a45388aa1157a08144db893b179e155c54981f70812366415a811d1a9a291a2aec77d03b9155e6b88abc8a7f14ec55c853f101e15465608d6b157514fe015915c8a7714ec29f8815152515063bb8aba8a7714ec623453f97062aea29dc02b17f62094031412b82560c9a291c31f19a1148620a80fe89eb22bc8cb44f191ce0762275c05d11c1126e26084f109ea1574736849b2139109e1cf842689d32cec80544e78e762a52271c6b51dd1137604485c4884f03b42138e7901cd12c63f68e910eb9129e8c09288894b12ec19344a18b96171c6cd89d901cd04de0818136893f03bc2fa89cb00e10b363d982cd01cd123e10e87111dad11fe0e38f5a88fb350453b41b383662dca000c6ff000206263bb8f931005000637f877708fa331c000894d1292260c4a987e31e4a1e6a000c6ff03122ec40d081b911e607743bb889d09a600044c08cf3185e2c841aa87c480031f943f181750532148c301812d000213f223ec6ff03121ddc47a8803038e06847ab41898d5a1ddc6e7902105960624918446d8eee25c46a290210f39119635b86b901bd080610083fb1b390a5e1078296889f292c2fb8ab0873b29242fb8aae869f05d4114434595a20dcc53b4303825e171a16acb2b1a15085e50087e283d3164c25d8eab1f3506265b0895282bf383c5aa8a648293164c37840cd842e3b8a022d1130fe900ae01587bb019a35ec16a80451dfe25dc8e38d811cea0d140af884f20fa05245a890810c4237d437b8189101a3434660906c8313011416a842b0876152405a415f808a033416a8e75068a3bfc8e3802b0f760c3483f8a6f14e230742a441498232360443987ab029221d45e7851f1a9a081452d906d11ad047640a83a503a23a140af4045873a0474123802b05aa20543dd80cd03d20e946fa81d121560c643bb804509d2411434f86650aae0c0c947847c808b0b540f481d1074a0474123834f102a03343dd87b123e639dc0d385cf031211f402283da83d3113c1ce811d046a091c1a780cd00561eec7338063063243e46388337020a07a446b444f823a091c1ce834f00560b5440a87bb019a35ec54f8a6d061a0dbc227849f115a235435280631545113e1d290ab1ac5047616a87bb00560334227874514b2069408e444f85aa00ac2278e7514b9113e1a782d5102a033401587bb1cea294c52d8a671b2200c451d83a52156))) (q (ReplayFast.packedGroup 6 0x237c038404582ca29c408e8abf06e614340228503023a2afc409857109fa11ec0e7869100e21ffc3af8763157a2bd44148ab8808b15c408e8abf08ee0594538837310260c046cc8045094911de0b28a71023a2afc1b988130a1a32e42048977094a497a13bc813179625e423b81cf04ed147e409865f1b32197420d8c508a1b10ac73945038af62f2a27ec65d0a7a1ffa26ec445193112766e7881309391296176811d157e35cc3e289711a8a15043d0449d8c2a2af2219c753025905960b28aba84f7414c1834165823a2afc219840117621bfc3bb880303422bbc4b88b511ad62ae44da8c2b1ca62a0c2fd827b14ba059411a848987920c1a219cac11dfe2af44bb8ab90e761a9c08e8abf0eea10cc811861b12d631044a48b3708521c7c6e78cc70a9e149c24284fd059623b414844339582204c20c843311ba2a82243c57b2089120e0738c0106c5120672b81c706bd100608e8401157d116e35284ad07e50d86083825886830d040ec4317939a0c5c1b0427b8bf6297413d8a4724aa10cc550427b823a2afc2fb85f904f62ab4550896b0b2213048978bf31d9e3be431886b31a522af2173c11d157e2bbc4b58bf30dfe26d43bb87e31eee14a41a7427982e20ca20fec7110a05042e55d896b18962fcc186845b10c2047455f8969161e0c347e28a1312d62fcc49a8bbf0b4626d4085823903fa07741738e9d044907f613c89b5023a2afc0fe8969161e0c347e2896b17e624d44b88d450f16153c47783570f4109e608e86ff157d042e4da811d157e25a4587830d1f8a284c4b58bf3126a25c45a88bbf13ea042c37f83c88217168c0e381dd033203fc173885b161a1f8c74e852f0902042a0fec969161e0c347e28a1312d62fcc49a897116a2000c5df85a30e06080411a8d590792077444582e704f23a740fe822488b7047455f8969161e0c347e28a1315262aec4b58bf3126a25c45a889b508b629743818201046a0f240e388ef01fd116e4b4811d157e1f7c587830d0bf2291c0e88abb12d62fcc49a8c4b136a091c1d08dc91a3e03ec06589f511de12747a1833b04720b92219c11d157e17e40078a4688030dcc1bf837914e2291c0078a9287eb25a45e889711a8a17648298d971eed0e963e38969172e2c3412d4325864a16aa1c1c031003d086e1ca821a86df1ae4783436d81ce17042e284bd01ca01c21b1c0e709b905265dd864f02920c9c200423b894a1fa20a4c64f02921fbc11d4343955216044ae432f9c5630b2173c2e70c7218d44d6812c85cf26d4550863d025906464ba882d12d22c3c219819108ad064e22a819308b50b963c3813883df2a846258d4d023a2afc55085f9193e25c45a880d7177e16cc31f89b50c7a2fcc7a1813910f216d43ef81ef001212a4241848904161c2c6ae879083df035c2fc8bbf0b6618fc31e8bf30716312c7a1813911b603fc17283391d92076c0f742e58bf2035c1c58c4b177e16cc31e85b5065e235436284ae84f70e4c722416f87f205ba130c1c707ee03fa121c1bf08b508864b58003010e29c210dc21d044242c20f9c0811135070e61c8efd1f52136a0a1c21b1dad044667985a7190d019603281c3061a0444195802b0fbe422474a8c89100a02d421581170a76050c72886b503d2039c58d8eab090e12ec32d90a70dca0a1412a8731195205720f4c28d1bb6098434141c380ca0c34088832b00561f7c84482891c1a368c54c873d028614ec7438117019616120a1ca991d2a2a5c4d48c870cd22a4435686670cda19ac2d38bc119e6214c26386f50b16163402b4065822201945c18ac3137a04f406587491d0e3dac0e180fb0cce30ec6864065822201947068caa80cb044464480b5022e01944de8a61106e04f41b18143019618c46c18ab0822f00ac3228e3d0b2607a481e8db102b10196088832b00561f7c29d80650c622db43688bf30cd2045c2c8824280cb0db41fa830d086a01940138c551339019621a813d00ca032c2be85c482b7049c72681c6822300c4547803117062a9207bc2f5170d031e5488aaf14b60f941ba8244818703dc0814039982e2912018c5a30062020c08e40318fbe00e4303802b0b4613ac0318cd30e1a17fc31a80310222030c91d87e31a521ce493083a51d55030e01587df0b4600e438680630c0e13ac31a8cd3189e16044cb836b130225ec48188a301860c3421a88511482258435180d71965030e4c088a3100a1ddc54b8a4b07ea3552018c5ff006229ac537827b147900c60188a451f562902018c63501ae14340188a90807300e405a87df0b4613ac0618e75191243e2061c039016a031c6448039018e168c0618083023a1f7c275923902b62312063c5a30fbe13ac87c40c38fbe168c27590f90fbe168c2758039018648e405a802b1a66334c06d88cb018e29245208749085e368c72b8b19184e058c88540c7861e035c0638a950e92368c4f640c7861e0d0c1c18029120e26c2061c7df0b4613ac01c8e751a6643e201cc5a30fbe020c06384eb018639d40f990f9023a18d401c89810fc61d245578031149100e631a85811206228c48683b70a3e00e43348a4514b608146a640398c6a00e452d8031147507ce06180e9902a187a061c7df0b46031c2758083023a18d401580c307562604451890d1fee334c08e85a303e60fd47d58d551489030e3ef85a3018e) (q (ReplayFast.packedGroup 6 0x441c34e40c9817a052414686bd003a125c1258fdc816f0a343bd80b6817b02f401580e70192055463386bb079608ac22582530e6e125424c8f3913fa171c86f85ed0b2a1a1c0978fa4845700ac234801f019202f40a4842b036b00540328e8a82ab0554015846882ab032401580e71d5602f408ac36d003d032601581150192118422e87d8822b13740158c670d76143c1e58737036a158440a918881930524717844709ba039c05e802b064e3aac23183d90d460a140aa80c901d2027408a4155802a10ac84f80e102aa157c853802b102a463a0aacc3b21f20cdc4c88c70817b00ac18f8c6702aa100c6e58f5d017a16ea0aac02b085605543d980e71eba10345ec822a82ab00ac18f8c671e1a12e46b085bb019206c40aa825305c20a141e08fea85c33fb439990b3204d05563968fed204e14dc29a85c8829300ac2c981551e1a0ee4226814905c23fb4813850b1d3d0ee62c984dd2292144432690c90c5e405414281b507b21ed440d41498056164c7868149003e191431685131d560db603290f883d345840f443258d7a0c921b1c06514d90c4e05a8a8a85cf366c0a042c588e63eda12cc5c910aa130c36e926a82171af451440af84b20c4c0854005984e0c5405780050429098e076915e84bf1bac2ee425d8626002a12ac12d0a4d08ee37786f30d5e1332081c9190205088e3d386eb044303f416b41ef88060c7c1a8834d072a088a059c6bd0d761cb42b2856301663fb20d7c1a308f506466ed8b67035e05ec7694123850a3662080c1bb0202048a0b2d21901b21b1c1dc41438be621247ec85b50a5a12a407f800b0626011a055c969161e2dd41868975105a25ac6258c4108ae0ce40c8811b015606fc20b886e802b2aec00a8fca8283039c78b836c826b1c440a1411d81ce3c5c1b1404585161ad46814015808a31ec00a410b8b122352053caef12d631042cb897116a235144a486ff136e1cec802871d0f3a1de4053814118d1034e3a79052802b095456082210ea21d3c00a8abb0802047455f80450ee205945388451136a1bfc5d88aef10062fdc0d0897107fa35145a8812d01fe225c2208291038e1e841e482350879005611d82551582088406981d1008a1dc43a48ab90e7a2af435a80150e9e1d444da86310216168c1148699207a058409a806f0a663be438c80e6826b499409a410b954209542528ac10802059453884510215034e08e8abf02ca29c402284010e7a2af43b8874915721ad400a850d0e9e1d444da8a4704be09741ee901504c6034c55090f113ca25ac3d481ee81a7168c26182290dca1b7c0fd86f71152034a131cab90802047455f826317ee130c7da425f948e2ae435a804502ca29c4318825f04c6376c85380e7050a456c1eb856711c636fa131ca470802047455f89b5154238cc87885f9120225ac2c18bbf17e616e449a826284bf18c408e8abf02ca29c41ee90150fce195c4c08aa1185e43c212ec11d157e059453880450e7a2af43b8874915720054286874f0ea226d4523825d154238cc87885f912d62efc5f98c4b03de24d42c18ea300ba1f8447084af0b7109766ed80e715b9095611d88130fea204c11d8d9908361fda11dc11d157e0594538873904422b04409823b04aa0e241c58a5d148e074428f869a84771ce41108ac1023a2afc022877102ca29c4228896b12e208ec6208d45039e1d745ff8abd157235cc4db8cc71b9e1d1c3ce905303420b140f9c1f30879095639c82211582047455f87c51ae6323c5ff423b8e7208845608813023a2afc022877112e2351411d869d0ae21e6c4bb8d728477204c32f8d990eba325465e8abc8443047455f80450ee20594538845104421bfc55d42218802047455f8d0b0f8a25ac4b88bf31a8a3d0c3f283fd05cd06d617481b50ada004a02bc5e51d8a03f402b41c9861a3f12022c11d157e059453881c91582088455e823b076610244bb8ab90d4e1cec57a8045133e4014576880303fe081c4b58949093a40ac5b782cb078901160e48ac1102601140b28a71023a2afc1c4838b14ba291c28f9044847708845418e5b157908860e48eff15810726286816514e226d423b84a512d608845f98c4b1506382411d8f43039108ee200816107fa1f9c3f2893502e61ce43a48aa1067e2ae4073823b03f61ad46af86e51e563b620e4c477008a14340b28a71136a12944b5897112d208845f98d45161e2a0c70484fd0e721d2455c86b50e5e1cc4145852909b21f9c1ee807507aa0c9c2de850f15e6004c37281c904aa097c12e847480eb0a2c14280750026141466f856e89b326d43a780ff124a04b40b28a710c6208a42d184d900fe40fc33386730afe07bc85b8a4689b307742a3877d002626ec26c4529823a284c55f44fd97e611443f287e30a820b9e08e8abf080226d4401880505ce04b427e88f700fe408479942e7880218f41738aba89fb068407f812d038e225c148901718ea10f223bcabd0e7a047455f8001157501160b28a71008a2b0425284770d1e13f2293cc2b03b913f608e8abf094a10042b88451157635ac3bb86ff15723ddc39c873d157a1ad4397855b0a66145481e810b1541129608e8abf08022bbc55d44779576047455f8045158205944da8221150625c46a285710a1a35ac3bb86ff15721e6c3d087390e7a0bb455e86b50e5e1cc42998285202a) (ReplayFast.packedGroup 6 0x482a032c01f216a333454d4031803e33cc61787c50c8500ae39880750e5d007e018802b003e0e641d187d2805700c401584f880ab0c8c77884d503662e1201bc8cd02da1164613812700a900c60718031006e020c0328a6d01c600c43ef802b117647ea032c06501c5020e0718031006e007c05a8a8f14b2020c53680db11963c6a041c03701c61f7c0fa4037803e02d4071802b006e02142d0923901060a246e6907f1b4602dc6c68bdf17e6036c3ef81fd0e41020e01b85a1010502de071801f24721f7c05a8a91136229bc522814101b60d4c08d8d26810b00dc0158be10106007c6e68f4d182e005201bc0e30fbe00dc042908906ea093a042c085006e007c05a80e30fbe00ac05b87db211210bc402846b100e1dc433387cd063216443698c3b1de20bec26a89d51e721af4853865704260a0c7fa8730816f007c05a80e31b9a02dc1f28912816f007c0428dcd073e00dc05a80e3017202dc06340b9803e02d418a803701c61f7c28c90891a9e093a05bc0b9016e28ec52f91971e5e32ea05cca41152a465c3a48466816f09146a78a4909ea2332042c0370107038c3ef836c806f038c3e78065189d007e042802b01c6019440a801f07461f6200fc0b7010a0cac01b808304da038c00f803701721f7c18c8c868173038c04280650422020e0718031010a0c3400f8037010635ec83e40b7810a038c0748064810b021405b801f152200dc05c80150cd23a4a05cc0e30062021405b8a8f0fbe045c84440b781c600c400f803701d207dc5378a7714ea29b46ee86670cd200547438f0517a5018e0f582aa809f16b413a401f803e00dc05b869301c5007e00f87df01c5007e05b801f006247ec05b80370eca007c8e3804f1b0200ac5f78fad18de43e437b8015061a093c05c8acb158626dc0318cc6817336046b58cc102222b12027c0b70d7e007c0158e7500ca013a05bc0b7017202f40d2906f070502f605c80b70106005401b80e317e200c437b8aa7154a29640888d58817302dc05c906f1d4e007c01883628173377c05c80b7075202fc27540b9816e00ac144856a816f00ac05b801d0d6e12ec05c842705121c3471d40b9816e12ec35b8591005627f42e384b90aa502de2c8802b1b62164405b909f1da902de2c88c3b104a13048874085806e32aa031c621126100de05b803700c6021205bc08503361ad40718031006e06947b88362810b00dc0718031154a038c018803704d2358a028c10704a100de01b805101ce2d9c2c98ddb02f63b4c0d180b7032200ac23486990d36205404290270a7a14cc38c408596ce376c0bd81e880a3014401b802b1e1a04ac05e83271d56118c05c872b07a6021423490a7080a3d8408a408580563c3409580bd010a118a05ec12b006e00ac63386bb07a202f439a8495028a3e5c7814145825600ac63383d10d7602f439a8495063e05242e340bd825600ac63383c707a202f40288771006e3c5c7cb854300e20ad40a2814d1d0e20540d7815c829b3a1c4184145806e04ac0158c6707a23c5c7cb831f0eba02f402887710196154c2df80e91c7a0512095c02b00a200dc0be812b0e4e0f5c15d877b1662170425b84bb0edd04ae015803700a205f4633812b029a171c25b817700e10536015803700a205f40958c67063e052606585530056319c18f80bd00a21dc4234829b122205160a08b77002904ae015803700a205140be40bd80a200dc01585911e1a02f4095814d02f904ae2c88144817b052401585911e1a014401b80bd00e23b2c0aa812b02fb0c9c67f8462825700ac05e807118ce12dc284812a82ab02e463386bb0a1240ba05ec149005616447868037050a05542e08d83017a05de3da8327092a456a0aac02b006e16440a4815302aa3dec3da832722b639a424c85ed0bce166c18186870fb1055601580370b2205240a984050822102c1e38d5f0229054e14283d307ae1ed4193915b163a12640a941498056164478680510e461c9458d8463096604ae26a812a828b12cc4fe4141828a2a42028c0371c120144142814100a20a1485340c98b0e2e842ed40858172155a028c0371c1200ac02880850f6a43bc193408598ce05641ed4051806e3824015808500a202f663380b907b5014602880371c12039c3da83270e6e12542e04051810a00dc0158f97017a01c406482bb0eba3e541e983d7003e1ed418f81ab1e0a01444888b8500ca46840da40c99c1224f43989027187240543da86bb017235d2042c0c9010a02f62a185370e65021601b80c91f2e382407380bd1c5e40541e98085064d032601b8e0901ce171205ec0371c12039c01580bd08c63b74042c0850b8d02f601b80711ec21ed435a90bf022900de01580bd079a0f3c0d68c67006e056405c8b1b029a0324129855702921d7433084970be105260648497019202f41e7802b079a319c01b80e702b202e40a681ad04a62c6c6af83c302921ccc859807105720d4408a41498a2a238c29b85c8819300ac05e83cd006e319c0ac801501ce357c915842b1c5e137416c8c1718e100de125802b1e1a03242c980bd05660f3426e817d02ee1af463383cf16e200dc2ad8698819302f41e7802b1e1a164c1e68c670d7a06b4129860a817b00ac05e8f0d0d7a0a34064810b22f63fa43c940c9829202f47ae80b7051a1af4064840708c2405422f8b2d0a7a))))) (q (q (q (ReplayFast.packedGroup 6 0x3ec1b98ebd02be04fc1348135027e09a407d88a502be06cc2678f94827f03ec1b9815f114a14ec0d9836b0b4604fc3ac8f950396012c388810f14de2014215843b16ee29a480a8d510a96004a09fc15f0e2203ec0d9815f114a0db4025878f12ee1daa087c04b10c6043c09f8013018606146a840fb817e0dc405e853b02be06cc1b581d101f6004c17f81e508ea10ac0c641e5883a1dec0d980bf06e202f40e88407202a3e5429e855703690636279880481f702fc1b880bd0366074413b80e3061a14ec39c815f048e063426b855307ba1f944c088af0abe1d647ca901502f60c4c21d81e5100e395c7298c270cce07640db887d01f63f9c1b4455f84ee154c15d877b017e0dc405e81b3036a1dac663853d0cce42da2a9c1b302be14ec05f8371017a09dc26b81d106d6175c2a98f9500e206d48d5853d0aaf354c6634553836602fc1b880bd03a2057c29d84d7021e036c2798b0316ee0c4c2a5c3d10a2513ce3bb80b689af137420ec3131ca602da13bc0bf06e202f429d815f03662ffc20e827710263a1417f80130362372213bc1b30ec2057c1b58276821f043c43142ed86020aec742410d8096024c26b80b7021a347c279856905da173c2b8855b0f3e07dc00f89528a770dac0d9815f0a7622940e8854b036a3e542a6c04b0e2215e468f85690ecd152e29d81b312ee229438b9133208e152c452815f0a830db40d9453b82be06cc1b580bf06e202f40e8854117fe3e540da91c7208e14ec2a5c071235615dc85b453b80de0c0429d88048a873d0c07f4541836602fc1b880bd03a2024439c815f06d601b403589770ed615040258ce28a8306cc4bb80e3017e0dc405e830d0a8e173405b8777100a10ac21d844108860c4c0ec90151bb6243c296859d0a5209a42c0904d0c6a26047ce89030d621abc00685fd1d8d14ee215843b08ea4054189453780e20544226452d8a2a022c295c3c707b6113a294cef901d6027228fc405080e3be228dc3b9089d146683f8ff081872864061449b90263664350448f8e021bfc08b438987960ebc56e436f8e7a2b3a115c32b071208aa09acf4f1ebe04d20eac8a5017e0dc405e41359e9e2b741b7849b091e0f2c1b781d506de126c31890a7026a1ce468586ff0a31126e07480db198e19a41e5448f86de123c24d88a4891f1c447a784c1091e2b8c3da85f50b92251c8d5451986de126c7a78acb06061f1c4b58bf31b8a2b7224dc7110096126a1b7cf4f0fd60dbc1a28711070e1adc84f91f90bd514161e78504863b0564226431b86360c7228ac3cd07a201c2289c15707e20f543db844c8a1b05f4286450f879e28d2238c0e908e205f46e744718a1e12bc0718739081211c2288cb7701b5126624c8f128a1f0c4c72d80e8885b0c4c088842d0a1b373c074450b87be0c4a283c34d06a2087409545058116113a27ecb0306250b2e35c8d86809f0b2c027406381e6018a081c59d020617aa27cc17d100913d6942832089df13dc22744018d6e1ee2031cfed1bf6018a1e1c4010786004a20bc7f70fea105c5e543b5876a2032275c44f23c20052273ce5f1afa48f422644d9854a04e2266c4e7153112e6559873b155d12be39e80e8846f133447288e903f208dc0dc44a58c6a16045f988d309dd127636f86e50e22262a1bac37906ea045a24ac7c312d62efc2a681471d7e0c1a23bc79d0a561e82234c1cd07a21a62233ca9105362a3c2bf8ff0874701ac1d1446380de1fca015c10b0055096669d825880031cf4000446180d6479200cc5ff0031117e2ff8ed282bb17fc0ae445d8bfe1452229c5ff0a3500563168014889f189c00a444d8c5200520acc1590029053e0a780148897193400a44478ca20052213c623002905460a8801482af055c00a44258c4a005220dc5070029105e329801488031a0400a43f18cf200521edc67700290f5e33a801487a3192c00a43cf8c9200521e6c64700290f2e3228014878f144400a43c38cfe00521e0c51300290ee628580148117022c00a43b18b3200521d7c59300290096012842480fb18d403e41c986e607221d4d009082d06ae04281aa80ab04c402a436182120d821c2c38507e10e9e2fc8b2687470aec4e343778d1602da12cc66304b104061bb810085d70094175435b8a5e0d6a1cfcceb17b90df601483a6804f009c1be439d80de152a1ccc5cd225d0e1e2c8909c8707023c36a436d8e2240ea1b1c3951a950d4e35c890485fb111417e43458b223b5203ac28d00e90d0e1ce80b4863319847504303889e02da17dc75b070d0b861d78114856b36ac06342b38f0202fa155d0e301b50a6e66a81108513114c05b427592b603a2136d169016909a671880c684972b7c063424595c202fa115ce0f022d0846609811483ef18ac00a41f58c5e00520f4c71121f1007e00f8342836b007c1a241b3803e248a0afc01f02bd00ee00f803a801b007c0064077803e01da0d7c01f1e1d06ae00f8ce08347007c59c419b803e428a0c8c01f142105f600f8b5882ef007c7054155803e46620a6c01f2449052600f921c828b007c8be4141803e387a095c01f0761046e00f8816822f007c5324115803e2712088c01f153503a600f8ad081c7007c56a40db803e2ad2063c01f155102fe00f8a78817b007c52740b9803e1ef205bc01f159902d600f8ac6810b007c56b4083841e) (q (ReplayFast.packedGroup 6 0x58c1dd40778256027c7af84c116fa2ffc3d9807681271964049815d03a5024e0498553075d024e01c86590f0a30cc2e080eb187214b425987fd055e0c9c0708fb7044e024c6be855c807304ac04f8659007204440be81bb01b60cd423580f1083906ee05f830d017a196469888ad1896373c60b80e9075e1e1406580f10a160ce201cc12b0cb200e419a839901963c1405580f120fe027c42080851d7a3a5449483df1bdd02ae1cc8f3909660c642c88eeb18720c9c2968f7f0ff900e6095809f037a00e47af84c10d6a1d5c03bc0770942313a01cc12b038a25a40dd8975105a2c3c4b58c4b188206f404f865904c641fc6e683091082488401c8c170e0a29bc5488a81070a28c41ef8ca70155098e07885c50f06039c0c2c66921d103c67828263030a104407882e684c7170c7ae806b05cd06ee0de865902560ebc2e0878509663c1400a844d078e199c1f880131be206ec1938dfa837b04ac2a981bc838b18748bb8705068506f632c83af0b821e14782854c83770ebc32c8c390a6a2d747c58f3d002904c60278b6e825704ac7c68661038a04c20d4c45508ae06ec0de4131835204ac2078dcd0842107c1a68131041a096660b829482633e34330840f075e0ee4275813083a70ebc27385c4835304ac7c686610842107c25e820d0af6120c1d781a9003a1fbc2a284530aca02440e98dd88263198429d412b8cb204ac09880ed06a207ec1318259069a14f481c87fd0b961e0c1d787390946068c1cf8f7d158504ae32c82d90b8603bc0958784873f287436742d985b203b41cf42d985b20e7a095c7b701ce04ac86c454d802a397c226439f8cb2153408e85c50b9642f425e8cc485b303bc2af831900e2196479c811d09660c8c16c8eeb044f0a04113839f08bd0b6632c8f39063201c42c883d709ce089c2278ee105b235f22a9c5570aa62a422afc6590abe0574273c3af09d6139c2e0455f869a196408e80ef0abe08341d785570529157e00e832300de0a04113839f1f6e117c04983af0a2e1576415844e82bb057454c8d41152105760ae8ab319962a020aecc171a824762047c01d1eda057404788a1073d155e33489c28aa735c4559455192a610ac4a48dc72065153669d8f5e869b19640be834d01da24846c183af182e036a1a6c50d02fa196408e834d081e107c2108313041a363460b83ae869b007419185c301de0d44095c34d041e04aa2a5cc670b760d420e2c0ed038915064c98a948a7b01941ba8d6702750dd61ba8b1302210cb66b78c2f10a61b2c19687c4812f068404b41bd837a0d1a29ac3af0a763c1400a844d0a6a443a29dc3af0b8914b63b480711b3617140c287fc8a27421c18944d79722045a23ac7f50ff20aec227844d16ba25421b6c3c7089d07561918ca5011106d63da86bd0d762d120d3cf910f6e40e20c3c7b7194a039a0afc3b90e69043e31a891e805700ac582410d87821aec39740fb83fa04d204fc09f08ea05dc04f80fb238e11c40da81d502be06cc1b581350e220db4025810d01b635040e8878f0a2a347c6718071016e069c0c28e530a260c4a086c0bf061a074468f810d030e11e2086c10d021d03ee04f847502ee027c07d81d502be06cc1b580b70eee2c0c26b83128a070ee490b44d78d6a1c44635836d009607443c782f900e23df42a6810f01b5133e3da86bb02b20f6223cc04b20e2218a23ac1b302be075407d83739026030c835850320890dc61e384dc86d330ac401829110090d561808405050a2cfa17cc6b503a20aac26e82f9080a175a17cc1d10a2a0b8c1dc901501ba01c2171c2e30e32004c04583f1089d0aae1e384610e3214b203dc897124e0be403d807f0ce509b68d986f284d31dfc2ae41e983d21cba09fd0b90901030e4098e850ffe0c046cc409f827e0f740af837301f607540d9836b14ea091475e836904da43e404f826906aa430415581d11026372468f87ff030e030a1aac97116a20d54631409f86e60da404f90f886d3057c0ea81b306d211d403884cf06e611e453d81b306d211d4038816102be3af41228a75027e2684228826906e225ac4b88bf31a8a23bc72982d119860ca223cc479036a2c7c0d9447986d211d4038815f06e629d407d81d50366000453d8551030e459223ac15f03aa012c388878e86e31c441b8436982be15040ea435586aa20120f4c3b900e104fe09f83731d7904fe09f809f02be0dcc0ea81b306d607440f4880b21f107a68538301214e2c0c4028a690856101423a409f82be07540d981e91026027a0f4c0fb03660c6432c9164827f0dcc0f48a7b03aa06cc1b581d1102604fc4028b03085629a4204847885ff204c1e787fe83d30bfc1b987df03d2057a17fc26905fe18fc31e81d503660dcc0af87df13420dac1b8896b12d22fcc3f28c2b0ea204b424d83690555126e85c8da103b90dc60ea81b302be0dcc134836b06d229bc12290c086d3074468f8dc90186043c2a690f885ff07540d9837303a2057c3ef826906d61f9c4c089031b92347c06588490556030c87c81e905db153408740fb81f6075213bc6c90d9e1aac151802683971dfc17c40fb82be072c07d81b303ca3bfc0bb41e583a207943b241cb81f60dcc87c80fb02be06cc0e581d103cb204c17687690a7a126a0e5ceff036503760a88f5d0316022c06e83c1002904fe77f8eba81f7) (ReplayFast.packedGroup 6 0x43044b58975177e20b4084837902520d9a084d0c112d22c3c4b88d4512d62efc2bf85f3152a09ac24a8d77062a0abc46a81e30479014674a814b0032014454f8379150210bc3bf877d13622bb44b58969161e04240a1c269002205ac2fc800480a31c147d5801905c2367c3be877f04d2071c0cb832b03662bb44b58969189601442f9857f02860594051405180a229fa0cbc3790389029e0e388f50146065c2558495014e1b3a0e2c1c51b3e0f3c8608975105a25c46a2896b177e31042f9877f0efa071c47a826910ee00641708dcd1be204a45188197095612541cf80a78d921aac05341c59b3e09a400c8a7f06f20b84576896b12d2014658783151256285402888d482bb11dc154414b82ba052c27c415d89e6052e01e8019038a2a3c54a8a911d2a2ddc0a58a9702ba29aa135c52f0a623362113c581177e310446a80ab095212443668603066508261dc8544838b07145f640938ba6024a0e2c777038a08241138ac284c706e40038e26844f1c143bf877d0eee2ac44de8ebd051217cc2bf90c11b3e050c4b581c70146312c0b2420980322a920e2c03d029607147d58aae838b1ddc0e2803d02960c7c1048a351b3242fc6108ab084131ce43ae81610efe1df409381c706f2081e382858115da25ac4b88c41177e351469082ab095618cc1cf8b5b0b6d071601e814b0032058e7d58a9e82bb1a945d3414b881e0f3c287814b0b861c9c0a88fec8297103c18f83cf0a1e170c3af815104c637ec4a183db002500f601e8eea814f24546bb82f5041100f601e8cab099900f600c803d07661434042815d014e2a645c18aca814f471c0428d81014e2a545618a730366430c7bb8803176225ac4b8846d052225246a28b5111161c7c5e482c90ddd029e8e3814b152e06cc53580a715de1604098414ba38e20147bc8439036603067bb90050a9e12ac23f403da38e00f45f684cc807b00f48e380850a1a36042e6801901822a9c5628acb029625ac4b88c411a8a2d44364879b12de1de425583e70ae6239c47c414b84ea1f12060c0c117da2a52060cdcf081e0c7c215903304de20dc269894b1ade30bc5bc8aef03f62b6a01ec0190296030425c814b0032030465a81b3007a13340b184711f9e25a44b88d4512d6312c5df85f3158a3a3c3a0873f1fca42e47bc91ad03ba071c033804701b221dc47a833f062215cc7b7820a82c711c47e7896b177e084462589690afe17cc382873b0e9a1d2c0b290b91ef2367c4e040c187660304286413192d625c462089491dea35143a38130818303045598aaf1ba629bc3828162818303045478a99152a0a6c535857f17fa150435387050622081c196894b12aa04c2060d1590e0a03040ae85f30afe43044b58971177e35143ce879b1fca0bc40a381b3044d0616382899317fa076c098415d830a2a9a060c70505c2030475d81b302871c14860896b1882312c1c28bbf0afe1dfc3be8e551b3e09a40ec81c70286036406883a8829700640a5811108e203a48e380b501b602dc0e2811702ba2ddc287415d9b4a023c0ae41c59b9e1544135415d9b4a05741ac82b9041e321c5bb81c48573103c18f82e682bb103c18f82b902ba118a0a5c14b0aa6143a174ca911efa2a5a173c98d02bb0d2c1cd80f082971ce40428d81076600646558a8f15322a54548829b152e119c8608541029625ac4b881db053a0572113c3f508fd023e207831f1b320f3c4a38227011e037c07842ab91ea0aaa091c31f081e28d409182c485c70f3c1d881bd03d20f5c226836d0782104414281570026056419383d305d247a216ccb0f184e3de4093834117110ace1e781bd077249aa157c3791b1507a66cc83d7076206f422683b902a201c20a7c3f10025043635a8757021a07a4045814f08990aa630687a082d716045768975105a25ac5df82a9077e0d9c22b863702d62402155c0a3032d0aa62c084ab1ea9065e2b983470f4504261bc819700f319c40848078852b059c30741e98eba07a2131c3cf04c60ee41e08c3900e203ac0a88f5c84c72dc4282425d8d6a1d5c15583cf03a60b8c1dc8c3884b309447f841d3879e1ff200fc949003e227427b81bc81ab18dc06a41c58cce14120dec3d7079e06ee1d8844e830b00f45518a6d0d4e058e0d987c5133e25ac4b8820703fe05764a48d45026101de03b850e8263331c6e7877520a60684098412b954e350454f40f1a50a03cc7b640eb81160c72070ca871512417452a40ab86220972049cef5015d001e003848b055101de0a88bfe807311f453740198072196403b85911b060c6479c80eb096603840558093003210b2055c6591b063ce425980e101d60c64038859102ba1d7435e82830e6a1cc47f1845d07ae11346549172803300e432c80771b063ce425980e101d60c642c8809303a60064055409380e20c9c61c8281044e0f4c1eb84970a2e113a03bc09300ee036c08880f11f560eba078c0390cb21e142e0815d01d612cc2e1820d01c20ab435e8dd51db9024e2868077807204ac04f865900ee024c078816320fe37340c28259075d061632c8785019603ac2e183dd010a24a20b1c15d075e039c0c2829482bb2eec61984b11b8103c601c807701260464095809f0cb229cc53582b3234229bc576896b12ea22e44168fef130e0ebc3c28c33019603ac2e183dd1872115c574907f1ef2))) (q (ReplayFast.packedGroup 6 0x199c835869a80a7027c3e2896b1882360409181130bf2292c6078a3a8087011c01c80c10032204c04780430245011e00c814900a6027c06080390032048c0d280470bf215245258fcd1499014e01c8019102610641ca80c3026e36641d180528247052c2fc8a3f1cb6293201cc03902231644091403980323bfc0608019102600e4088816282531dd46638dcf0cce10ac34f847b0ae23962089c1651545010e1cb81d1008500e60d180c10032204c089814d03a2003c724896b00720f3c0988de90d3500e6094812b007217cc1868dd311a904c600c840903a2204c1e782ff090e41143b4857909ba3252089c1130031044632c81110211011e0b18019076610240d285f9008e16040618a49147a1c1457681311499030e00c81e50185011e00c81bd008e0bfc29c849882c700640a4814c8247196400c88131bcd030600c89770286048c0428d81238e1f0c4b5897118822d4449680c115462b0c5628f571bba2eac59081558342155405340c1810a048c3e1896b188224b40aa809f02c61ea4643846b034205ac0a58581014603020b5c019102610240b2858102d5058e0aa8d81010a14646c080850f8625ac0aa89711a8a25241d98163061a3fc20aac123010a1f0c4b58d81028e023c0a5921108d61604336815506d610ec060416b879e1fe20b2caa714da06948a041638e0a29dc75d8cb513261e7414e818482ab2efc6208019083223541858b4d069618c40fd925d206d03063828a890eea1cec61580c08297406c553408f8032204c0479060829307941b9414780320f3c87041318e7604c20a1ceff003104a62c0893281471f1c4b48e570e0a2c3c7e3843b1a5a2c0c2f2801104d2041c2ea8258811f197c00c8eff1026023c0514123803225dc32c81230b2217042518019102641844cc8143013e04a20a1c659026f438400c41299e6e0552089c1130211048e08480191332044e40986590223418444f8e5b17162aca084c019102619648308999075e105c4bb88dd05760d645e584eb160d0316812871e814f0adc06240a5842226c2051c40f0fed01de1e783b107ae11d201bc15707e2113200ecab117162a1a00cc03d00ee37340528019189e2ec48474019814a01dc83f8037003a028c35a875700321c44165810909b6185c36f83dd1b2a1fc41a484b50d2a060405381491ca604365528a7513ca292a053c04b026d029601b801d00ee028c3ab8dcd0b9a006411782b30dee1c441ba87c512d625a44ba8bbf161e20b44208aeb24222ec4642877f1d2a178c3368a87137a29841f183e11c7e08b400285e50c6617e407e822481473bac03bc01d006e02943ab86b5024601dc6548253014609743ab80a71dfa376c6cc865f0b3a42fc3d88152814f1ad461c8413097e2d4c22f8b66814b007401b80a7013e02941ba40a7814e00742e68019238e32ac4d48a8f15322a5c5358bb10d5a2bbc37f830d088625ac4b88e03132a2d442c184ad046e1bb2084c7fd1f521b82053c01d006e02948e38cab15322a5c82c8a56814b0c7c20780190e2223f410e850701e6306c7f68dfb092e30a405281f10026099c0d885ef09be0d4c7b686e681471ad43ab87111b66070a028c1470c19007601b801d013e019447e8374803b007406d817d00a2373c0748c17006e1ad43ab8111079e074c0408f8d028a1c441658695011605ec60c844c810315ec25f820880a305f401b850d182e097200ec0510892373401b801d108237c43b8866718fa1ad43ab87310e5e0f3c0e983b9078e0ab47c68071021a12740c0817b23d207ac22681b709b61ebc08984e508d101de35a87571e5a1cc46cc849d22e23bf202dc30d0be62e9c13986b10016041c12f4051803a00dc12e82e9003a00dc12e83b30032014475285811f9e19a462d896b12d2167c46990b91b3e201c7bc826280a3058c12e401d806e00646558a8f1d1a2a64548857f1a8221046e7801d23420c347018a96803b0f3c18f840f00ee143c1ea8dfb1eda1d846148497003a145c0fb4037806e00f60be818c806f00f401b805b03660dac0328b1304fe1d7474a805080b70de401b405190820c7c2078a3500b60d2a01bc037152a0064547803d00a202143e2897116a225ac0518b0314fa02042c08805152e1a940628c62814700dc74a404787620f5c2f34037806e014400c8dcd10822ec45618bb1010a1f144b48c271ef22c3c4b58c410b9a2a1c49685e3062a3f1c0a14037807a014404080850b9a00dc5c18ac2806f00643688bed0f8a25ac620892d15d625a47bc812703b2239c0ee8975105a2c3c62587770bc62004268803714ea0c3472a8227008e2dd45c482d904a203f4118403790021ddc3e2896b188224b47bc8aeb024e071c4ba882d063e103c01b8a6105ee05b40518206806f20043bb8aeb0f8a25a47bc812703b221f40ee8877161e25ac6208c2f048e029c2fc80370f2e0bd418b897f09c1029e0ec8835048e0124195858103ba21dc3e28973187a25c46a2896b1882029c31b8eb912022f6c525408183d21d7c171405b84323662028c14b00a204441898cc909e601460a58841029600640288aa3155e1ddc2bf85f30efe1df45428d8f152a367c6778269038e06e443688e901021e641bc83151f9e36144b5896912ea12345df8b0f17a220b42ee81291a62016c22c4081810221fc2f98a951372) (q (ReplayFast.packedGroup 6 0x7b4785406980d2350c0e3401980320dba0d5c01917ad069e00c920083470064731419f80320cda0cbc0191d05064e00c83e8831b00648444185803236da0c0c019035505f600c864082f70064638417780320dda0b9c01923f505be00c817682db00648c1416b8032477a0b2c01923b5058e00c89c88237006408d415b80322b4a071c01901c5055e00c8a9c82ab006453d414b803229420a4c0191555051e00c8ace8287006455b414180322b2209bc01914cd02b600c8a8c80f71d5421940778326090a023c01900ee2b245398ac315de25ac0018a8517e63d0c4ba882d189602144dc80470b461ddc0008803158a199c03d8a9507563de457f86310e9e04441d780a90452018c22683c102de02b40ac918703f61af41c1407b80322b0c3bb8ac915de200c3338001158a2ec4215896b00062a1403d8aaf1efa0ebc062407b80322b0c042877717622b2457788030342199c0008ac5085625ac0018a8517e63d0c2c880c501922114575807a818b0f2c054806307820ee414580c48263239c11d40a9875e0f2c2274093942638fa03bc019008e168c03b8093010a43e43e2896b188224b405486a50f8a25ac5f98f2918821d244b688ff18461f9446881ff02ea13641a740c5864e16ba054c0190b4602143e2896b188224b41c0800324022fcc79489711a8a091c5658f450e9225b48e487e502ea0314114808f084614743518e410f461dc421e89e1112a0f041e382dd09ba382405440c58b460312095c7550fca0a8c36540f58df61f144b88b5112d603d41f789aa81eb2fcc1f686fb0d4a12b404a83f304923f4a049c01914f6006456786fb0d4a1f144b88b51110a12b44b589c9012617347318bb11006068407a81d88127006456786fb0d4a1f144b88b51110a25ac4e48ab71cc625bc5d888030342024a094cbd1161e177c40085b081eb0c1c1868de50a7d01de07a807713d225ac5f98b2b188224b462580470b4635ac7948a6112da08147d780ad018a08a2088c15b01fe04261fc89aa81eb006456786a514ce398c60740d986d21e82064c74f0c72342a062c7050f8a25ac5f98f43108a25c46a28c4115d63d143a4896d201218e40bc812d0272226c47b88db0ae636b472087a3040a072a05ac435175e2014613819f0ba20852056c17302ea0cfa04bc96d0e922bb44b58bf30fca05d457580870c72025c19480ff1ef2049c0e3409795da25c46a2896b18821c1417982030f45023e0ba86cb11a20a8c11440478032011c0bb407f83ba09a42a78e4080f730ac8d64047808e2a8c15a809f00322aac5368f45151e1d244d6896d15da25ac4b88c4117e6234c0018381180e3ca43f28a7f07fa069452c914f1f5e333c1268229025a03fc3d287a70d520b7457581dd11d60e3427f80ad0cda1842023c019008e01ec4dc8ac914e62a540d980850f8a30bc020407b808e006487c807b1e8a422203dc1b3011d011e00c808500ee114404f87c5008e25ac4b8896913722b245618bf31a8a2d4449a8f4311de1ddc5d8812d1006068403f8265052246b424d86f30f42393411a807a80ff01fc810815c808f021422887c512d63104496808f061a1f144b58bf3126a3ca44b48b0f12e235140238a131f8a1d24477812d06ae09a43ce408f803202143e2896b188224b44b88b511cc62b3c5d48805075a200c352815480a31f1c4b88d4512d62efc4b4857f21720144711804280ef006487c405587fa18fc06c8f20809f0ff45fb81731251011e3848205098a25ac6208bf31896395479489351f5e3cc407f837d0c31010e3e3896917a2314c1d2403987ae0ec42f5401f889e0f040754019803225dc00c8813003e010c20c8d070072045c07480470cb2069c83080bd062600ec21d837b09d202da023c0390032204c0218d07003e051c0748117011e031c1898581237e02da021c0191026007c02186591332418401c8117017e02d40a08313040a0c3c08489b71a6e24c449d858716d22f3c06d8d83238e10a40658b6f0c120ed419e404380323bfc01c80b5018e02fc00f81a3035e00e400f811701d226dc4988b6908e210a427b80430afe16040de80da8087135c00fc043007202dc0a180e9003e036c02380390ee600644098096808f00e40a180b5016e03a43b986a5008e03a4238801f01b6006405e814d020a013c1ca814700aa00ec03b404f817e027c02740978212196433490610a25013e06d80bd020a0c34063814d01ae15fc46a87ab208603144858bcf012e10ec7618fe106720a6402740778cd20322029c5810f92300c4b586370c66312c6a68d5505460b9200fc019003e014c4bb801f010a00e400c88131a0e06bc05a80b7028e471c07484710b9a031c0478581062600ec2898f53018a16a4335866d07ce09c4278401f803225dc00c8eff007204440638085016e03a40d791c708e202d405f8115013e0c3400f88ad127e03d46318de5008e02f476280770b0203144298f53180a252c254829909f6227402b83c5009e203203bc019102601da091ce530625044e0ec82a5060d030e0028b0281830ec41e1806386da11340ab801280ab006420c831f1312018c63f405380320c6404687b100a9011e00c83731dfe079201cc039008725dc00c403980323bfc04280c10032204c6c091c70072011c021809f0f8a25c46a28b5100a6074473288030252) (ReplayFast.packedGroup 6 0x1bfc0b181a3100620140d08b0f07160c3411a8331079208844fa4007800601140a58007028617dc0a3815507162bbc4b48bd1161e25c45a8896b0dfe058c0d18bb11006068408281c91bca36e437580ae800f091c001814702aa01140a5838b15de25a4587897116a235144b58c4b008e1bfc22885cd034607246f280fb100a05540a5838b1006068402386c102c605240cb85f91aaa014c15183070416153c43c8899000d01160018155008a08ac0e98969161e25c45a88137028e1bfc0b181a31006199c02582330285012e11a826d13e9011602580450006051c37f815502c6068c03a8143013e2bbc5d88803061a25c40d084410cde19a45a881d901ba3ef46f2800b02b616247014075809603ec104404b813e011a022c003015a000c72981468007027c0014007854210f43d0400388a2001c4d0824514ea1f1475e8001176225ac4b8880317e6234c6a28b510342000c0648aeb240e37940ee81d9054a23b46ad8011025a330431d86af17ee13fc14a40118f8a481c0e388f5112a25c40648d45087a39c2001c00714ea2ec41228ebd100606843e2896917a22c3c4b88b51000229dc4d08003008e00442e6866f1f7a481c6f2823303ba076452981f9005e037407d8589020e37440a6825e80232ec440181a10f8a25c45a88011044a294a008c7c512d62fcc5d8842b000229dc401866714de0ec40628a6d11de06844b88b511a8a26840238451048e037451e9207060e153c25682a10f4a0e9c06c4007808a004403a8ab10cd2200c022801100ea2ac43348587137a000c1d9877f0efa012c0e98a6112d625a43858bf311a62f440648f43108a31f402e8e3f033a23a48418007035d012e03a8011008a2ac43348771238e011c35a81c3186212944b54045802201d45588047061a024c0228a610e16080461581ed1b42034c71f4045808e01d4186809300222ac40018045100619c43378c2b01a638fc3a883fb1afe27b418180cb00963f22049c0550125034e0238b0d01270e245524045861a2ac48e3877f0efa03745258303077a25ac4b48bf318962c3c0948f431086368459e84c71c7e10ac5868045154a0c9c1e08e24808b1dc48e38e09008a1ad40458d0303a20a1428a40758022024c03a40ab83ba0bbc0ae409395de25ac5f988450dfe03247a1877717623df45758803034226c412a407580ea2bbc4b88b5112d6312c5f98011008e1b042288777061a2e4c1c48093046607c454f40939e861bfc52c899d14b624d44778fbd02f204e443d80ab1b0a1ac4175820b067501d61238aef12d62fcc7a189711a8a312c37f84510eee0c34903883f172603643a788ef1a16108c3cd4011802201d40499101002201d402380fb154a08240698a4a81270c343e280c915d6013c4b5896917e62c3c7a18c2b012501d60088aef12d62fcc4228f4318961bfc064877715d6200c336830d240e2e4c12d401995de25ac5f98f4312e23514625817c80231734001804707620f5c0d889bd021a074c530896b12e225a4385820118562fcc6258d45161e20fc50980110856006435a80c5154a23bc02d8e3f04d20da42a38c750e72485c1dc83c1064e40541e9807507a900665658c87003209ea086c1b1061a26f40238451048e07a40a98a4b021a2a942fc80d707fa43c44b5897317e630f402d883310de04920f4c003008e0e8410382088363011c0d88aef12e22d4437f85cd08a21ddc5d8880303e2054c0f441f197621bfc3bb880303422bbc4b58bf31e8625c45a88d45189623bc49a830d08822e4c1838017042907a60d092630792110418341b18006011c1238aef12d62fcc7a189711a8a312c2288153034a23bc49a817d861a2e4c10a40d38b0207a202dcf4311de24d4096400383e205f402d81d312d6312c0018b95150e295454087770465016e0be804701a607cc37f8aef019225ac4b4907f17e6312c0018b0f17a2013c7a18b95150204e42c3805b01f606c20f9c047150e2ac4001896b1f9e070e07d8aa481a7091c0be845101a62a1c5588003038610ec69688ad0ba234aa069d07f0dfe2bbc069804f12d625c44b48bf3189635145878f43172a3b047e382150eee30ac0f9847682fb05f40e9896b12d22fcc6258003161e3d0c5ca8a8714aa1bfc1138845019204b483f8235239e27d40ce8e4d0a4d089e0e9896b00062a1c37f8a5512e22d442e687771762200c0d08225846a30ac24441d393ba2bbc530417d808e091c0e9907f044a05f407d82090219089683f84510dfe2bbc064804f12d625c45f98c4b1a8a3d0c5ca82158dfe1ddc61580d883a7091c2e6845101a6074c54340d3a0fe1bfc577804f12d625c44b48bf3189635145878f43172a30ac9088a130eee0c1c06980d883a300dc295801282a716440e8406b80d60a143ad8be502a507461e58adc81bb0e840e882f90eb63e5428a840701b908463388e4284130e840e8871105da11e2103c3b107ae07441e58529006e1a6422782fd0ab6004a102c3b10a350366096835701b1080e0b581ff9762051a0f8ca751ca629a20f5c4d5165d07a631a8cf0836306c453641e58e72342a088c11103ba14bc29288671309078e5f989490fc61c7431884ee83a7000c456830f0876072e5818fc705a600420e2cd470021070e0018bcc837b2ac45908ab2836f0b0451d41b18292000c53f41af97a2)))) (q (q (ReplayFast.packedGroup 6 0x295200ec003000a164400e4049864602248d840478eee356a022c00309820e641a280450083127c31881e4803b3b3c77c84c101f61acc0704005803a0014010c14702ca2ec2002c01d1bda00740028041137a2a1c54b921f15620f940258b2b00922a942f98fcf004235fc4ba804700f620b414984548093000c1f28ab1137a168c09d8a4b06061f2c60b88271afe011c3aa804880971f144a7805512d6011c5f983ed20ae305c024c7530451010600e80050d4a1bec3e2896b12e225d46208bf316a220b4496812b1ee6012c02480f50082084422d8f4b008e2a3a024ca8114fa458c53f8a091b3e17cc1d24047885e0282020ca9107ca10bc0e2401d800a00740a380ad0282050c35286fb062a1f144b589691256235200ec003000a00745428aaf009202aa00ec005008200740208047000a1a9437d87c512d625c46208bbf17e62d44496812b1ee603d40274041808e01044de8a8701520c540514041808e001435286fb0f8a25ac4b8896918822efc5f988b916a224b40958f73095a013c043821107e60fbc02087e6809f2a040349163009e29fa023c005008e0074025c0470df61f144b58c41125a03d40d34047800600141d783cb2072011c5438ab1149601263e58b11232d011e00183af0796001405c86fb0f8a25ac6208095125a069c0248a011b1204740014005809600146e6804717622b0a023c04b000a373402381a700ae26f454b8aa5010a015202bcd6b0095001602385cd00ae2b0c54289b9154602bc4b58969161e001404340af80061f1c2fc80ab801e2922043c43b062a2c3c0e54057808e17346b589bd150e02a43e38969010e015a054c003154a17e40078a4a80af2a1c21d8315161e48347e28c2700ad027e00c88c504f222fa034c00314fe17e40078a3e80af3f1c183405587ca1f144a7896b12ea028431e8bf3105a0fb46778cc91a8e148422a40498df61f144b58c410d4a2fcc09589691a161f9486583ef069e12a407f85a50635011e0238049028e02b409b816b1c2101260238b2b0f8a25ac620892d0092021c0d34049800625ac6208b2b0b2217341e583d70f06170425181a70092081422680b1023a3bc48b9821305061af476d4047808e012e0a381410d4a1bec05681630b9a1f144b5897112d22d44587878d095a0c546968e2d1f8e235411c8112808f02143e2896b188224b40d38087008d001603a80f51c9a485418a843b1c5a00141398056808f069c04287c512d625d4620882d0b220f2c2e084a30b9a012402383e519de351c664842f08aa15641638306809328046c086c91cd5011e00183cb07ae02a410283c105be4722022c44b1d4101060b48da6805b112c1e1820480330cac001c003007a000c0d9804900d2011c0168a9713523a54547804515de0c341198b0d00aa0062016c047000606cc0348049170626f45528837061a010409e802d115e30bc0688b75016a1f1a022c00303662a5c54786ff008a07c2023c003036601a4024804700962e0c4de8041185e03ec0e9404b800606cc0348049008e2a5c37f804b071101a6001805b832607fa024c003189d00c67b3815c8007027c001401b880a2422006c0e71e29000e00180b70092036c7be8003017e00c4063804901c6003425780e9016e1ab406d857f022a038c186805503223e746ee89810c7a19c433780690a85003600180bf0062031c024800d0626036c2bf80b70eee05bc08a80e30036045c247830d046a30ac02a8be3100a1ac422180af12aa2604793805b03da02aa057c8af19e627d41b086f280fb0f3403e401b81ba031428a807d202a01c40e7815103163d747fe801b017602066fd81d080fb1d64040400d81b602dc08a80e3061e0fac1088e5703da12044c088a303220ce435786b101a20032024c003016e01242478117015e173401880c702de02fc05e8777022a038c11a8c2b100a110c62d866b03720774474807d00b502f6001877701c60ec41eb806b095e03a435681e3127e402a035c0d900d60dc4230406b87620364202806a809302bc0018031018e02dc0b780bf01c6034c05e80e5095e03a435680d7048e17343bb811501c6114402483b107ae0c340f180551a8627b4456893f12a60fec7628803060e405c2aa843d06ae30dc44a863d0472095c7ce40e5818e02f406280d90093160406b82470eee04540718451061a015462d866b0cda350c0cc81d903ba21c441a805b038201244c0897b10be0b5c07e812081b30ec41eb8515040a14da069c003006208240b740af80061072018c0030062036c00180b702de024e7be83888063000c0b780b7017e038c2c880930a3e036408b848f01ca054c05780e9061a08d406980310ae902be2c88777015e429c57b806a81cb000c05b80d9091e045c2c8816f0126147c2e6877701c614a411a8c2b100a10ac221806b095e03a401881891bba169c18340d9800603ec0b740d38d5a377430088530b4d03163ad8354815f16446c1903d1e0a0c9c7ae83d901ca0a1477c4093800605bc07d814480fb2604679823a80eb10fc7e9404fa34a010a025c30d0f8a013c4b5896917e6312c5878f431892012a029cdf700f9012e6158a13000d011631a85810f8a2bac4b58969177e2fcc58783b700b630ac50981dc800f2bac064825a8007000c0038137028e0554022814b07162bbc4b4897116a2) (q (ReplayFast.packedGroup 6 0xf5c1d88013015a113408d869b0a7205440c5807102660384083402180e602a4002805700de1ce40098119017a01cc589807717ee1f144b88c07004216044b58bbf076e25d441688d3054e1d3c02c83f9030621c405d843100f5016602b805880430a9c54789ad14b22a941fc874f0042339a03bc0571626046431a86390c7606143f089ad14b2092c636875105ee25d40c1882d10e201da039c1a700dd004e07d83d70236004c1e685150242062c07084a702523edc0978191050217bc372849301bd004e1d883d701f602b422680370d361a5c0a885330ab604840c58071002604cc070827d02ca0af2037c0dd013a01bc042805702e618d40ab406f810a037404e80570d8618d40398b1317ee0a9c042805716261f144b58c4100de472409383f9018901ce06e809d02e618d4002816d0e72021402b91c9086a0de45fb83dd0da220143338771021601ca062cc2b000d01ce062816d0286040c3d6813d02ee414406f80d700e5037600280570166021406e81579a160de40c640dd810a015c08d83b107ae001407d8631015a00dc34d8697039a14cc2ad812100e2004c13e83d31b76449c16d891318da25c45a8815701ba03e48a840dd803e03741924157818a035c78840b381f61ce40b680d9050a03d404b82c4813b015c00280fb01da026405a8d831dca164404e86310cae03d40ae8129147207240b68157027606b412984b30e621ccc3d680b308b9072602b8b1305a9071607d83af0f71070e52b8a5914c20d7452d41c1954a2d0c5d840978d7a133a00cc019012d03c600c8276800703c40014187830e000a0dfc54b000500ae0158002836b06d400141bb83aa000a0d9c5070005020e04180028363288400140b38166000a0d7c4830005069e47e8002833b07bc001419b95c6000a0cccd610005065e14b8002819b033400141958d66000a0c8c4650005063e291800283174454001409b8136000a04cc0990005062617d800282fb138c00140df81be000a0bccecf000505de67c8002811b0234001416b9c72000a0b4ce890005009e00c802682cb0ac4001415d928e000a0abc39d000505560cd8002829f44c400141459de2000a0a1c27f000504fe00c8328827b0784001413b9ec2000a094c9170005049600c82d08243409c001411f96ae000a08ece070005044e2fd80028223343c00140ef81de000a076c0ed000504365828002820f0d4400140fb863e000a07ac40b0005039e206800281cb100c00140e1843e000a06ec2130005035e10c800281a7087400140d1872a000a062c39b0005030e1cb8002817f000c18f86b5048244c439440bd800603b488b85910a52130c42540bb837e06540c78cd681631f144b58bf31412049c82688c5054e160431a8bbf076e234c00283b3086e20dc726811080b300644b58bf3209a231415385810c6a2efc1db88d3185e00141d98a9701620d949038e4d00b219b40ee88c107fd02d600183cb075e40e2058c019054e00141d98a8f152e0ca42c092071c9a0d940b881670cda16dc30780af86b60772056c3d7037502ae5df8bf3013d0226044818d071e093a01ac18d0722067a002c005006a37341bc891281531bfc8804035806a001402b8e048127164477c403f812645341c9824e806b00fc0018711006a086c87586b5097e15ec8e380690ef6200c333846e807f000c002803f014502964ab87c280db000c29583c707a20f3403681f481470dfc0cf4093826e0e4c0a54091951e17e4520408982ae0e3c09b408786fe052a03ec3db029d003600180ed0642003203dc127000d010e2bf804280eb000c16686b3214e1702037cbad1a4101b6079836280c313d400140558006022c1078e1c804304b47d9401d8f8a2fd48c8400f800613040768ed50b96039c166877b0641001600780210006003c0028dcd122600744de8a8702ee32b40ef81d303fa23f4023caa50bf2292a00ec2cf001f003c10140178006164476780550039003e00b8047001e10ec63e40558006130c0378759059a0832007c005001e01d41e6806d00a9003e0018017008e00141c4807b072a08748758075001e0f445cf8f511ad23874030832280f70b0c4b58969177e2fcc5878087009601ec108813e80eb3cdc00b400f800a011c05c8389000601c410f8e6f0d6a003c25a832323621ee4942808a80c30f0427540558d6a01541dc80611f2a485a030c09107b601840fb4069800608744d3404b814a26b2024c003098612ec36d8048808f005c00280470dee01d4025824b0c6a01a44b58bf30f2a2c0a03ac0470dee173400b80050096021c4b480698f8e1bfc054404b80060e1c2fa8344808f173400b87c512d625a45f98b0f008e01a403a92110cd60c545818fc50bca012c2f181c7023e0d7a03dcaa5171a132a034c7c512d21734043801680af003c001405580de1ad47ca83b9051d012e4b48b0f12d610ec0614047800600142c88ecf1df20106037801d800613041cc80410689005e002801d002e2a0400e87c512d2012c8b18bd114fe17cc629896b17e62efc8d289711a8a26945438047009f30ac1d2404b9502024c543401d8dfe2a1a00bc9a508a21f144b58bbf17e6007453f80170c6a23148268581054e01a404f852f1a79005e00287c512e22d44543877700022ec44018a890342000c2e6807d21d6481c01a8307002e) (ReplayFast.packedGroup 6 0x3401f4011801a1c5c0cf801f003205cc2fc80108033007c006819f001238144f4896917a200644b1817a8033007c004800d1c0a27a44b58c41125a17344b88b510b4600945308019158500960278e4d240e06e44748d6b14be1ddc11a823a803f0034004801f02f6009c0b98025065e0634006819f0bee00243e1896b177e2fcc8d28c41125a00a4530905f00a100a62fb87c312d62efc5f991a5166a00b47ed8042804b009c004800d033e007c0bd85f7000a019c072803f004a18c40e8808b1bb63d74215842502fd009e0028009003e009c006819f02f617dc3e1896b188224b45f9818d12e235140148a6115861d240f68b7e80530024006819f003e05ec2fb87c3000a009c0c68d9f075e25ac620892d17e60cbc1e581d105160afc76081c7005a02547ed802901fe0fe4413402d8bee1f0c7608975105a25c46a28a5f0eee0bdc07b803080530ebc2d1896b17e6001407d80951fb608a40b080a108560f4c07a820c804f0ebc07d80e5017207140df8a39012d007e0068005001203ec1d88027065e03641eb80b301ea0a1416a80970c620b1406080ad00be007a013c00d033e00a40b985f90f8625ac5f9800501f6039403380c10c621f8c39c802701b100a61d8800d000a00a408d83cb07ae360c34d8037212500a600280fb01ca019c03b802d01821ce42238071004f006c14284dd012e3f8a010c00d008d00462c08635000a0ecc3e180630c2634f44b583f907ee00a45df8bf311a622fc3f1852f00ba060c479886b1336121402940098022091c0068021001228046c0800f006a01640c687c5003a342c4cf83f907ee25ac4b4863d004e31045f981db0b4a2142004c0210022091c0068009029a1f0c4b5896912ea31045df8bf3161e2f44416892d033e05ec01a81730afe4694012863d020a0604761818d00aa02941fb813901fe21e4143802f12fe13245614055801a067c3f08435035100960b987c312d62fcc5df91a50afe31044968969000a0ecc3f1861304d604941538b97060a305402140098e2e0084008800d000a0ecc0cf803502e61f142fc896b18822efc5f988d3125a015431a8581117e018c46287e31e760e9c06783f70a5e01740c180b1004a23cc4358c27001213fc4cd40558042003401a87c512d62fcc0cf801102e617e400280fb0762015405287e307ba18c4060828b07ae025c041801e80ab02cc0024021802200340028451034a00840a680551b02280400283b30f8602944b58c4117e6252449682170c7e18f403c4055800a019c0068011004205340d280d108a203ec031805503a201f428a806d09ba006a031c7c312d62fcc31a80630fc50086228800500220694010807b001a028a03dcd81140200141d987c51a1625ac31f863d18822fcc4a4892d0fca01e609f812b05322b0c5628e8f09a500860028011034a003401080770c6a028c6854077800a019c00680c1014618c46854067888a0a2c0c74021800a00440d28451001a008403185f92299018e2c08635000a0ecc3e186131a7a25ac15380290a5e02aa010c0050e72036407280d7060237fa008c0630042004412380671b02168c006806522ee342c4b5897112d231045f98b51125a1f940ba915911a204ac365802703ae076c428808f0b0e06f2033c06300420044006819f02f600d42fb8d0b0f8a0294318896907ba2f444b1800501f60ebc05c8c671e1a05640404063800a015e07280d1030e03ec08e816b0419008602b802101f20166561800115890086008800d000a03ec0cb808d0146008202bc011001a00140518d0b0c62018c0f38005002200340518d0b0c621f144b58bf30fca018c0ba8c41125a16442d1824700b218e402b405997e61f941ee8631000a173412380fb018201646fd828b0d46378439b8083084e007a031c0fb032e06bc046405997e61f940ba8c410d9604ac46880270306163c0ed88d480af38dc07840219a1618c40d740118e922b0c3a88a010e72091c006800501461ddc5d8843508862a540108aeb0021013e3368443100d00861d780fb01ca03440cb808d02d606740da844b0376140c2398063096e37f2009c1931761003602b805b0026003402b80670bc225ac5df804b0386016458980730be625c46a28021009e417c74a8f2680df2ac40008ab2801f2a940008aa6801b019c010800f00ae0014076806f1626342c318800d0b96130c090406f81da019c010800f00ae001407d81c9162618c44f485cb12d625c42518bf3180e1f941ee81b103f60e7c56191871e3e297a033c1a7000a03ec04c8021002605ec0b982e100ae0084860896b17e623bc00785f3014a2efc033896917a215fc8e490b918a63de4130402180420212007c013001e015c03785e112d62efc0258b130ea2070c027c01312d62efc0258bf300ae1b4402c80730be64694338857f009d01ce7528a9080b325ac5df804b153e2a942f18232801f003c02c406f834e016602c801300ae05ec33486d080b301640098057016a05ec0b985f305c243042bf91c9011225ac5f98a091b3e1d447bc83a480b3001407d80990d86004c02b811902f60b8486091c9086a25d41bc80a1100e20b45868079100a33d407f8183082a21c449c401380de004c010c1a70151004e002806f004202f402b80731626342c3e2863112d62fcc3f283dd002618d40e0401381f6))) (q (ReplayFast.packedGroup 5 0x7600480070dee00140c480d9002e02e40cc4019800e1bfc010400f8012001c009800f026a02a2007c009000e1bdc006800501f6003c0be40138012001c0028113015100260428007801a001c0a58013029217e40b18009000a051c04387c912e225a45a88b0f034606ac5d881930886044c09b82350662303c1e482230de5004e00381470026001c0048005022604dc0a381a3003241640ad4019800a044c14f801f048201d4013814f00920622003c0070012006400680648033001400681131c09003e07380ef0365001e004800d000a03ec003846b190e003c21580010cce02e403780e50cd204340a8801900c2022c200815880330f2c014400f800e1f144b58bf3177e002400283b308d610ac00084510226008c00e8025001e18d42c088c5209a00641db874f024900960048041004d000641b800124a1008e002800d01ca04340a8815301e6018409d81590a2a01c420d80ac80171ad407d806b01b203d41428de11e11001e004800501f6001c05c8d5f002e002c368866900e5002e002800901f6001c05c8d5f002e1f1400680c912d62fcc5df83b308a2044c00f800b029a012c462904d054e027a00bc0fb0116053c1468241047e00d408981211f6d001e3e28975105a008c01286d10cda19ac00b80c9000e04247bc802d176202c45a140078f8a1b4433689711a8a25ac5f9800d151e3a5452089a91ab630ac00c8006805b20dc4d18e3e804b008c3e2896b11a62fcc5df8009000a0ecc2288113002e002c31a8581118a41341db82a711de2bac092809f02e2059c01085b719262ec46158443015d002e55289ad0bc62bac5d88c2b0886002c0ec4017802e0022011c7c512ea20b44b98c3d185e002400680050762009401886d10cce00dc011803f005e10ac4898bb10066309c7bc8a4b005a077201fc6b507721d64281871903ea14040ac40378b4600340488b83004100960188025038100d635a875902bd00c6002806b0011002e52c800d14861f144b48b0f12e22d449318c0f1bca1bcc357800b01fa1baa017c12101f604441e9815124c900b6006800501f6351c08083dd019606ca014c3af038a36c435b80ea804f16440bc8092804b0114004401f800a044c05c80be803b25c45a8800d149606dc52640198b0217e406a4009801205040a386a5001a052c00c81490bf2058c0d581a317621f0c5d581a112d625c42aa8b51014e318a00cc0190012016a00cc0090282051c35280050346015c6078136802303ec6fd807d089900260048005076600445008d8100b2006400e82d513d205d44b5897118822fcc6a2892d02562344096813f08d610e421b807e8033) (q (ReplayFast.packedGroup 4 0x19b42208cf302620762002c003000202dc0b786b5001a001c3bb87390ea21d3c0048067001e01344028005085612fc2bd802b1dce13b2002c00501f61ddc6158e4d100a013c21581dd00362f1c096400f81ca1ad406180cd0316026c2ce850903d5003600080d102a9002e2608075032a3e5485380ef0b95001e0008003016e1ddc0b78389018e002c06d800f001a03a472983130226045c2478d59127e33cc5f989550fc630ac7938006801b000405b816f00160032007c003000202dc0b7800b095e003605c8009002e0662005c00107120f5c1d88145001a002c074800f01a6069c38880d1023e05a401c400f8002000c3568777022e123c6ac81e3127d002e000800b0245003600180010eee12bc005800109f900260008122800f00240038ddc8013000c002863d0c7e04b2003c6710cde0772002c0010229000e0718001800e000437f814680030024003800f002602a412580d30032000c2c08635000a00042354005800e1bdc006800515e242d445381288007003c00c8009000e02a4069824b00260034002801d002218c41e683d1024204a400180cb00d218742518b288023001406980070dee003407d8015024204a40798dfb0222004403e84970f6607dc6be86e2802b001400386f7097e066c1a980690f661adc0ac85390029) (ReplayFast.packedGroup 2 0x200f40008003016e1ddc0b78007000a03a43568009022e123c6ac880319e6169a004c001000612bc08981350076043c06340058002001c05b87770a22000400180b702de1ad40068117046a123c003800b018e1ddc2e68005209a200c40289810cd6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2465318 : (runProg 6 (evenMask 217) (s2465318,get4 s2465318 0) p2465318).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h56 h58 h59 h61 h63 h64 h91 h100 h108 h112 h115 h120 h122 h125 h127 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2465318 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R u63 Z3231 63),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z856,Z3974,Z856,Z856⟩,Z1505,Z2277⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3509,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1035,Z4080,Z1035,Z1035⟩,Z1640,Z2421⟩,⟨⟨(R u27 Z480 27),Z3708,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1200,Z1879,(R u56 Z2654 56)⟩,⟨⟨(R u70 Z673 70),Z3876,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1386,(R u57 Z2070 57),(R u63 Z2817 63)⟩⟩,⟨⟨⟨Z35,Z3321,Z35,Z35⟩,⟨Z892,Z3996,Z892,Z892⟩,Z1526,Z2315⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3564,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1073 6),Z4114,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1687,(R u112 (R Z2487 u108 108) 112)⟩,⟨⟨Z548,Z3746,Z548,Z548⟩,(R u121 Z1251 121),(R u6 Z1912 6),(R Z2724 u61 61)⟩,⟨⟨(R u7 Z706 7),Z3907,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1418,(R u121 Z2109 121),(R (R u56 Z2884 56) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3380,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z948 u91 91) u115 115),Z4019,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,(R u63 (R u27 Z1552 27) 63),(R Z2351 u48 48)⟩,⟨⟨(R u65 Z408 65),Z3599,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1113 7),Z4138,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u100 Z1733 100),Z2541⟩,⟨⟨Z580,Z3787,Z580,Z580⟩,Z1296,(R u70 Z1950 70),(R u56 Z2757 56)⟩,⟨⟨(R Z763 u48 48),Z3929,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1456,(R (R Z2164 u108 108) u122 122),Z3072⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3437,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z996,(R Z4042 u115 115),Z996,Z996⟩,Z1617,Z2372⟩,⟨⟨Z451,Z3641,Z451,Z451⟩,(R u71 Z1150 71),(R u100 Z1831 100),(R Z2589 u122 122)⟩,⟨⟨Z633,Z3839,Z633,Z633⟩,(R (R u27 Z1344 27) u59 59),(R u71 Z1994 71),Z2796⟩,⟨⟨(R u1 Z806 1),Z3952,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1483,(R Z2196 u59 59),Z3178⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z866,Z3980,Z866,Z866⟩,Z1511,Z2287⟩,⟨⟨(R u71 Z308 71),Z3517,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1043,Z4085,Z1043,Z1043⟩,(R u1 Z1650 1),(R u112 Z2469 112)⟩,⟨⟨(R u27 Z493 27),Z3716,(R u27 Z493 27),(R u27 Z493 27)⟩,(R Z1215 u120 120),Z1884,Z2662⟩,⟨⟨(R u70 Z679 70),Z3895,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1390,(R u57 Z2080 57),(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3335,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z897,Z4002,Z897,Z897⟩,Z1533,(R Z2325 u125 125)⟩,⟨⟨Z368,Z3570,Z368,Z368⟩,⟨(R u70 Z1086 70),Z4120,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1701,(R u57 Z2496 57)⟩,⟨⟨Z553,Z3754,Z553,Z553⟩,(R Z1263 u91 91),(R u6 Z1920 6),Z2736⟩,⟨⟨(R u71 Z721 71),Z3913,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1422 u91 91),Z2126,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3386,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z952,Z4025,Z952,Z952⟩,(R (R Z1582 u91 91) u127 127),(R u112 Z2358 112)⟩,⟨⟨Z417,Z3614,Z417,Z417⟩,⟨(R u7 Z1122 7),Z4151,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1760,(R Z2562 u58 58)⟩,⟨⟨Z609,Z3803,Z609,Z609⟩,Z1312,(R u7 Z1962 7),(R u56 Z2764 56)⟩,⟨⟨(R u112 Z775 112),Z3935,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1462,(R Z2168 u122 122),(R (R Z3076 u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3445,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1001,Z4049,Z1001,Z1001⟩,Z1625,(R u63 Z2394 63)⟩,⟨⟨Z459,Z3651,Z459,Z459⟩,(R u71 Z1156 71),(R u100 Z1844 100),Z2607⟩,⟨⟨(R u6 Z642 6),Z3858,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R u27 Z1348 27) u59 59),(R u71 Z2002 71),(R Z2802 u120 120)⟩,⟨⟨(R u65 Z821 65),Z3958,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1487,(R Z2218 u108 108),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3303,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z875,Z3984,Z875,Z875⟩,Z1516,(R Z2302 u61 61)⟩,⟨⟨(R u71 Z312 71),Z3524,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1053 u69 69),Z4092,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1661,(R u112 Z2476 112)⟩,⟨⟨(R Z521 u91 91),Z3724,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u57 Z1225 57),Z1892,(R u100 Z2689 100)⟩,⟨⟨(R u7 Z691 7),Z3899,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1394,(R u121 Z2093 121),(R (R (R Z2854 u115 115) u120 120) u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3351,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u27 Z903 27),Z4006,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u27 Z1539 27),Z2329⟩,⟨⟨(R u1 Z383 1),Z3577,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1095 70),(R Z4126 u115 115),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1720 100),(R u57 Z2503 57)⟩,⟨⟨Z559,Z3775,Z559,Z559⟩,Z1275,(R u6 Z1925 6),(R Z2748 u125 125)⟩,⟨⟨(R u71 Z729 71),Z3919,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1426 u91 91),(R Z2138 u58 58),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3408,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z976,Z4030,Z976,Z976⟩,Z1587,Z2362⟩,⟨⟨Z431,Z3619,Z431,Z431⟩,⟨(R u7 Z1129 7),Z4159,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1771 u36 36),Z2568⟩,⟨⟨Z616,Z3826,Z616,Z616⟩,(R Z1320 u122 122),(R u7 Z1973 7),(R u56 Z2768 56)⟩,⟨⟨(R u112 Z784 112),Z3942,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1471,Z2177,Z3087⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3472,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1019,Z4054,Z1019,Z1019⟩,Z1631,(R u63 Z2401 63)⟩,⟨⟨Z468,Z3668,Z468,Z468⟩,(R u56 Z1172 56),(R (R u100 Z1849 100) u108 108),(R Z2618 u59 59)⟩,⟨⟨(R u6 Z650 6),Z3862,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u27 Z1378 27),Z2011,Z2806⟩,⟨⟨(R u65 Z830 65),Z3962,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1492,Z2222,Z3200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3317,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,Z3990,Z882,Z882⟩,Z1520,Z2307⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3547,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1065 6),Z4097,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1679 65),(R u112 (R Z2483 u108 108) 112)⟩,⟨⟨Z527,Z3735,Z527,Z527⟩,(R u57 (R u27 Z1232 27) 57),(R Z1902 u69 69),Z2707⟩,⟨⟨(R u7 Z700 7),Z3903,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1414,(R u121 Z2102 121),(R u56 Z2866 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3373,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u27 Z913 27),Z4012,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u63 Z1544 63),Z2337⟩,⟨⟨(R u65 Z399 65),Z3591,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1102 70),Z4133,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1725,(R u121 Z2523 121)⟩,⟨⟨(R Z576 u108 108),Z3782,(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1292 u58 58),(R u70 Z1941 70),Z2753⟩,⟨⟨Z739,Z3925,Z739,Z739⟩,(R Z1450 u61 61),(R Z2143 u58 58),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3425,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z986,Z4037,Z986,Z986⟩,(R Z1612 u64 64),(R u112 Z2367 112)⟩,⟨⟨Z440,Z3633,Z440,Z440⟩,(R u71 Z1142 71),(R Z1798 u115 115),Z2580⟩,⟨⟨Z625,Z3830,Z625,Z625⟩,(R u27 Z1333 27),(R u7 Z1978 7),Z2785⟩,⟨⟨(R u1 Z798 1),Z3946,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1479 u125 125),(R Z2191 u59 59),(R (R Z3101 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3491,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z1028 u5 5),Z4060,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1636,(R u112 Z2412 112)⟩,⟨⟨Z473,Z3691,Z473,Z473⟩,Z1184,Z1860,(R u56 Z2648 56)⟩,⟨⟨(R u70 Z664 70),Z3868,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u27 Z1382 27),(R u112 (R u100 Z2042 100) 112),(R u56 Z2812 56)⟩,⟨⟨Z840,(R Z3968 u115 115),Z840,Z840⟩,Z1497,Z2239,(R (R Z3207 u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z858,Z3975,Z858,Z858⟩,Z1508,Z2278⟩,⟨⟨(R u71 Z301 71),Z3510,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1037,Z4081,Z1037,Z1037⟩,(R u1 Z1644 1),(R Z2434 u127 127)⟩,⟨⟨Z481,Z3710,Z481,Z481⟩,(R Z1212 u120 120),Z1880,Z2656⟩,⟨⟨(R u70 Z674 70),Z3877,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1387,(R u57 Z2072 57),Z2818⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3328,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z894,Z3997,Z894,Z894⟩,Z1528,Z2317⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3566,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1074 6),Z4116,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1693,Z2488⟩,⟨⟨Z550,Z3749,Z550,Z550⟩,(R u121 Z1252 121),(R u6 Z1914 6),Z2727⟩,⟨⟨(R u71 Z714 71),Z3908,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1419,Z2117,(R (R u56 Z2885 56) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3382,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z949 u91 91) u115 115),Z4021,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,(R u63 (R u27 Z1553 27) 63),(R Z2353 u48 48)⟩,⟨⟨(R u65 Z409 65),Z3602,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1116 7),(R Z4147 u115 115),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1736,Z2548⟩,⟨⟨(R Z601 u5 5),Z3789,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1301,(R u70 Z1951 70),Z2758⟩,⟨⟨(R u112 Z769 112),Z3930,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1457,(R Z2165 u108 108),(R (R (R Z3073 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3439,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z998,Z4043,Z998,Z998⟩,Z1619,Z2374⟩,⟨⟨Z453,Z3642,Z453,Z453⟩,(R u71 Z1152 71),(R u100 Z1832 100),(R Z2591 u122 122)⟩,⟨⟨(R u6 Z635 6),Z3840,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R u27 Z1345 27) u59 59),(R u71 Z1997 71),Z2797⟩,⟨⟨(R u1 Z808 1),Z3953,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1484,Z2215,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z868,Z3981,Z868,Z868⟩,Z1512,(R Z2297 u61 61)⟩,⟨⟨(R u71 Z309 71),Z3519,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1045,Z4087,Z1045,Z1045⟩,(R u1 Z1653 1),(R u112 Z2470 112)⟩,⟨⟨Z496,Z3718,Z496,Z496⟩,Z1216,Z1886,(R u56 Z2665 56)⟩,⟨⟨Z682,Z3896,Z682,Z682⟩,Z1391,(R u57 Z2081 57),(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3337,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z898,(R Z4003 u115 115),Z898,Z898⟩,Z1534,(R Z2326 u125 125)⟩,⟨⟨(R u1 Z370 1),Z3572,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1089 70),Z4121,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1710,(R u57 Z2497 57)⟩,⟨⟨Z554,Z3756,Z554,Z554⟩,Z1269,(R u6 Z1921 6),Z2739⟩,⟨⟨(R u71 Z723 71),Z3914,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1423 u91 91),Z2128,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3388,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z957,(R Z4026 u115 115),Z957,Z957⟩,(R (R Z1583 u91 91) u127 127),(R u112 Z2359 112)⟩,⟨⟨Z421,Z3615,Z421,Z421⟩,⟨(R u7 Z1124 7),(R Z4153 u115 115),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1763,(R Z2563 u58 58)⟩,⟨⟨Z610,Z3805,Z610,Z610⟩,(R Z1317 u122 122),(R u7 Z1965 7),(R u56 Z2765 56)⟩,⟨⟨Z777,Z3936,Z777,Z777⟩,Z1465,(R (R Z2169 u108 108) u122 122),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3446,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1002,Z4050,Z1002,Z1002⟩,Z1627,(R u63 Z2396 63)⟩,⟨⟨Z460,Z3661,Z460,Z460⟩,Z1158,(R (R u100 Z1846 100) u108 108),Z2610⟩,⟨⟨(R u6 Z644 6),Z3859,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1375,(R u71 Z2003 71),(R Z2803 u120 120)⟩,⟨⟨(R u65 Z824 65),Z3959,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1488,(R Z2219 u108 108),(R (R Z3183 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u112 Z3306 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z876,Z3987,Z876,Z876⟩,Z1517,Z2303⟩,⟨⟨(R u71 Z313 71),Z3543,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1057,Z4093,Z1057,Z1057⟩,(R u65 Z1670 65),(R u112 Z2477 112)⟩,⟨⟨(R Z524 u91 91),Z3727,(R Z524 u91 91),(R Z524 u91 91)⟩,(R u57 Z1226 57),Z1895,(R u100 Z2693 100)⟩,⟨⟨(R u7 Z694 7),Z3900,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1395,(R u121 Z2096 121),(R (R (R Z2857 u115 115) u120 120) u127 127)⟩⟩,⟨⟨⟨Z88,Z3352,Z88,Z88⟩,⟨Z905,Z4009,Z905,Z905⟩,(R u27 Z1540 27),Z2334⟩,⟨⟨(R u1 Z386 1),Z3578,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1097 70),Z4127,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1721 100),(R u57 Z2505 57)⟩,⟨⟨Z565,Z3776,Z565,Z565⟩,Z1277,(R u70 Z1935 70),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z730 71),Z3920,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1428,(R Z2140 u58 58),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3410,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z977,Z4032,Z977,Z977⟩,Z1589,Z2363⟩,⟨⟨Z433,Z3620,Z433,Z433⟩,⟨(R u7 Z1130 7),Z4160,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1773 100),Z2570⟩,⟨⟨Z618,Z3827,Z618,Z618⟩,(R Z1321 u122 122),(R u7 Z1974 7),Z2770⟩,⟨⟨Z786,Z3943,Z786,Z786⟩,(R Z1476 u125 125),Z2181,Z3096⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3477,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1022,Z4056,Z1022,Z1022⟩,Z1633,(R Z2404 u48 48)⟩,⟨⟨Z469,Z3670,Z469,Z469⟩,(R u56 Z1176 56),(R (R u100 Z1850 100) u108 108),(R Z2619 u59 59)⟩,⟨⟨(R u6 Z651 6),Z3863,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u27 Z1379 27),(R (R Z2033 u36 36) u48 48),(R u56 Z2807 56)⟩,⟨⟨(R u65 Z832 65),Z3965,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1493,Z2226,Z3204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3318,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z884,Z3993,Z884,Z884⟩,Z1522,Z2309⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3550,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1067 6),Z4099,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1681 65),(R u112 (R Z2484 u108 108) 112)⟩,⟨⟨Z528,Z3737,Z528,Z528⟩,(R u57 Z1234 57),(R Z1904 u69 69),Z2713⟩,⟨⟨(R u7 Z701 7),Z3904,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1415,(R u121 Z2104 121),(R (R u56 Z2880 56) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3375,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u27 Z916 27),Z4015,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u63 (R u27 Z1547 27) 63),Z2339⟩,⟨⟨(R u65 Z402 65),Z3593,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1103 70),(R Z4134 u115 115),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1727,(R u121 Z2531 121)⟩,⟨⟨(R Z577 u108 108),Z3783,(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1293 u58 58),(R u70 Z1944 70),(R u56 Z2754 56)⟩,⟨⟨Z745,Z3926,Z745,Z745⟩,(R Z1451 u61 61),Z2148,(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3427,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z988,Z4038,Z988,Z988⟩,(R Z1613 u64 64),(R u112 Z2368 112)⟩,⟨⟨Z443,Z3635,Z443,Z443⟩,(R u71 Z1144 71),(R u100 Z1826 100),Z2583⟩,⟨⟨(R Z627 u69 69),Z3833,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1334 27),(R u71 Z1988 71),Z2786⟩,⟨⟨(R u1 Z800 1),Z3947,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1480 u125 125),(R Z2193 u59 59),(R (R Z3102 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3495,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1029 u5 5),Z4061,(R Z1029 u5 5),(R Z1029 u5 5)⟩,Z1637,(R u112 Z2413 112)⟩,⟨⟨Z474,Z3696,Z474,Z474⟩,Z1190,Z1866,Z2649⟩,⟨⟨(R u70 Z667 70),Z3873,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u27 Z1383 27),(R u112 (R u100 Z2048 100) 112),(R u56 Z2813 56)⟩,⟨⟨Z845,Z3969,Z845,Z845⟩,Z1499,(R (R Z2245 u36 36) u48 48),(R Z3208 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z860,Z3976,Z860,Z860⟩,Z1509,Z2280⟩,⟨⟨(R u71 Z302 71),Z3512,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1039,Z4083,Z1039,Z1039⟩,(R u1 Z1647 1),(R u112 Z2463 112)⟩,⟨⟨(R u27 Z484 27),Z3712,(R u27 Z484 27),(R u27 Z484 27)⟩,(R Z1213 u120 120),Z1881,(R u56 Z2658 56)⟩,⟨⟨(R u70 Z676 70),Z3879,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1388,(R u57 Z2074 57),Z2819⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3331,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z895,Z3998,Z895,Z895⟩,Z1531,Z2320⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3568,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1076 6),(R Z4117 u115 115),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1698,(R u57 Z2490 57)⟩,⟨⟨Z551,Z3750,Z551,Z551⟩,(R u121 Z1260 121),(R u6 Z1915 6),Z2729⟩,⟨⟨(R u71 Z717 71),Z3911,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1420,Z2122,(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z141,Z3384,Z141,Z141⟩,⟨(R (R Z950 u91 91) u115 115),Z4022,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,Z1562,(R u112 Z2356 112)⟩,⟨⟨(R u65 Z411 65),Z3603,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1118 7),Z4148,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1744,Z2551⟩,⟨⟨(R Z602 u5 5),Z3792,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1307,Z1952,Z2759⟩,⟨⟨Z771,Z3933,Z771,Z771⟩,Z1459,(R (R Z2166 u108 108) u122 122),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3441,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z999,Z4045,Z999,Z999⟩,Z1620,Z2380⟩,⟨⟨Z454,Z3644,Z454,Z454⟩,(R u71 Z1153 71),(R u100 Z1837 100),(R Z2592 u122 122)⟩,⟨⟨(R u6 Z638 6),Z3841,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R u27 Z1346 27) u59 59),(R u71 Z1999 71),(R Z2800 u120 120)⟩,⟨⟨(R u1 Z811 1),Z3954,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1485,Z2216,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z872,Z3982,Z872,Z872⟩,Z1513,(R Z2299 u61 61)⟩,⟨⟨(R u71 Z310 71),Z3521,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1048,Z4088,Z1048,Z1048⟩,(R u1 Z1656 1),(R u112 Z2471 112)⟩,⟨⟨Z504,Z3719,Z504,Z504⟩,(R u57 (R u27 Z1220 27) 57),Z1889,(R u100 Z2687 100)⟩,⟨⟨Z686,Z3897,Z686,Z686⟩,Z1392,(R u57 Z2083 57),(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3339,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u27 Z900 27),(R Z4004 u115 115),(R u27 Z900 27),(R u27 Z900 27)⟩,(R u27 Z1535 27),(R Z2327 u125 125)⟩,⟨⟨(R u1 Z373 1),Z3574,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1091 70),Z4123,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1715 u36 36),(R u57 Z2499 57)⟩,⟨⟨Z555,Z3757,Z555,Z555⟩,Z1271,(R u6 Z1923 6),Z2745⟩,⟨⟨(R u71 Z726 71),Z3917,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1424 u91 91),Z2130,(R u121 Z2936 121)⟩⟩,⟨⟨⟨Z188,Z3390,Z188,Z188⟩,⟨Z973,Z4027,Z973,Z973⟩,(R (R Z1585 u91 91) u127 127),Z2360⟩,⟨⟨Z424,Z3616,Z424,Z424⟩,⟨(R u7 Z1126 7),(R Z4155 u115 115),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1768 u36 36),(R Z2565 u58 58)⟩,⟨⟨Z612,Z3806,Z612,Z612⟩,(R Z1318 u122 122),(R u7 Z1967 7),(R u56 Z2766 56)⟩,⟨⟨(R u112 Z778 112),Z3940,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1466,Z2170,Z3083⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3469,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1003,Z4052,Z1003,Z1003⟩,Z1628,(R u63 Z2398 63)⟩,⟨⟨Z463,Z3663,Z463,Z463⟩,Z1163,(R (R u100 Z1847 100) u108 108),(R Z2615 u59 59)⟩,⟨⟨(R u6 Z647 6),Z3860,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u27 Z1376 27),(R u71 Z2004 71),Z2804⟩,⟨⟨(R u65 Z826 65),Z3960,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1490,(R Z2220 u108 108),Z3198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u112 Z3309 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z878,Z3988,Z878,Z878⟩,Z1518,Z2304⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3545,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1060 6),Z4095,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1673 65),(R u112 Z2481 112)⟩,⟨⟨(R Z525 u91 91),Z3732,(R Z525 u91 91),(R Z525 u91 91)⟩,(R u57 (R u27 Z1229 27) 57),(R Z1900 u69 69),(R (R Z2695 u115 115) u120 120)⟩,⟨⟨(R u7 Z695 7),Z3901,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1412,(R u121 Z2098 121),(R u56 Z2860 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3353,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u27 Z907 27),Z4010,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u63 (R u27 Z1541 27) 63),Z2335⟩,⟨⟨Z391,Z3579,Z391,Z391⟩,⟨(R u70 Z1099 70),Z4129,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1722 100),(R u121 Z2519 121)⟩,⟨⟨Z570,Z3778,Z570,Z570⟩,Z1286,(R u70 Z1938 70),(R Z2751 u125 125)⟩,⟨⟨(R u71 Z732 71),Z3921,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1430,(R Z2141 u58 58),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3415,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z981,Z4034,Z981,Z981⟩,(R Z1609 u64 64),Z2365⟩,⟨⟨Z434,Z3623,Z434,Z434⟩,⟨Z1132,Z4165,Z1132,Z1132⟩,(R u100 Z1774 100),Z2571⟩,⟨⟨Z619,Z3828,Z619,Z619⟩,(R u27 Z1327 27),(R u7 Z1976 7),Z2771⟩,⟨⟨Z792,Z3944,Z792,Z792⟩,(R Z1477 u125 125),Z2183,(R (R Z3099 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3483,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1025 u5 5),(R Z4057 u115 115),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1634,(R u112 Z2409 112)⟩,⟨⟨Z471,Z3689,Z471,Z471⟩,(R u56 Z1178 56),(R (R u100 Z1851 100) u108 108),(R Z2620 u59 59)⟩,⟨⟨(R u6 Z653 6),Z3864,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u27 Z1380 27),(R u100 Z2038 100),(R u63 (R u56 Z2808 56) 63)⟩,⟨⟨(R u65 Z834 65),Z3966,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1494,Z2227,(R (R Z3205 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3319,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z886,Z3994,Z886,Z886⟩,Z1523,Z2311⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3551,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1069 6),Z4100,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1682 65),(R u112 Z2485 112)⟩,⟨⟨Z529,Z3742,Z529,Z529⟩,(R u57 Z1235 57),Z1905,(R Z2721 u61 61)⟩,⟨⟨(R u7 Z703 7),Z3905,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1416,(R u121 Z2106 121),(R (R u56 Z2881 56) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3376,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z921,Z4016,Z921,Z921⟩,(R u63 Z1549 63),Z2346⟩,⟨⟨(R u65 Z403 65),Z3596,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1105,Z4135,Z1105,Z1105⟩,(R u100 Z1730 100),(R u121 Z2532 121)⟩,⟨⟨(R Z578 u108 108),Z3784,(R Z578 u108 108),(R Z578 u108 108)⟩,(R Z1294 u58 58),(R u70 Z1947 70),(R u56 Z2755 56)⟩,⟨⟨Z751,(R Z3927 u115 115),Z751,Z751⟩,(R Z1453 u61 61),Z2150,(R (R (R Z3050 u91 91) u115 115) u127 127)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3433,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z990,Z4039,Z990,Z990⟩,Z1614,(R u112 Z2369 112)⟩,⟨⟨Z448,Z3637,Z448,Z448⟩,(R u71 Z1146 71),(R u100 Z1828 100),Z2586⟩,⟨⟨(R Z628 u69 69),Z3835,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1336 27),(R u71 Z1991 71),Z2787⟩,⟨⟨(R u1 Z802 1),Z3948,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1481,(R Z2194 u59 59),(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3501,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1032,Z4077,Z1032,Z1032⟩,Z1638,(R u112 Z2415 112)⟩,⟨⟨(R u27 Z477 27),Z3703,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1191,(R Z1874 u5 5),Z2651⟩,⟨⟨(R u70 Z668 70),Z3874,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u27 Z1384 27),Z2064,(R u63 (R u56 Z2814 56) 63)⟩,⟨⟨Z847,Z3970,Z847,Z847⟩,Z1500,(R (R Z2248 u36 36) u48 48),(R (R Z3209 u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z863,Z3979,Z863,Z863⟩,Z1510,Z2283⟩,⟨⟨(R u71 Z303 71),Z3515,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1041,(R Z4084 u115 115),Z1041,Z1041⟩,(R u1 Z1649 1),(R u112 Z2464 112)⟩,⟨⟨(R u27 Z490 27),Z3713,(R u27 Z490 27),(R u27 Z490 27)⟩,(R Z1214 u120 120),Z1883,(R u56 Z2660 56)⟩,⟨⟨(R u70 Z677 70),Z3881,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1389,(R u57 Z2076 57),(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3333,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z896,Z4001,Z896,Z896⟩,Z1532,(R Z2323 u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3569,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1077 6),Z4118,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1699,(R u57 Z2493 57)⟩,⟨⟨Z552,Z3752,Z552,Z552⟩,(R u121 Z1261 121),(R u6 Z1918 6),Z2730⟩,⟨⟨(R u71 Z720 71),Z3912,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1421,Z2124,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3385,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z951,Z4023,Z951,Z951⟩,Z1563,(R u112 Z2357 112)⟩,⟨⟨(R u65 Z412 65),Z3613,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1120 7),Z4150,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1746,Z2560⟩,⟨⟨(R Z604 u5 5),Z3801,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1309,Z1958,Z2760⟩,⟨⟨(R u112 Z772 112),Z3934,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1460,(R (R Z2167 u108 108) u122 122),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3443,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1000,Z4046,Z1000,Z1000⟩,Z1623,Z2382⟩,⟨⟨Z457,Z3645,Z457,Z457⟩,(R u71 Z1155 71),(R u100 Z1841 100),(R Z2593 u122 122)⟩,⟨⟨(R u6 Z641 6),Z3854,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R u27 Z1347 27) u59 59),(R u71 Z2000 71),(R Z2801 u120 120)⟩,⟨⟨Z814,Z3957,Z814,Z814⟩,Z1486,(R Z2217 u108 108),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u112 Z3302 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,Z3983,Z873,Z873⟩,Z1514,(R Z2301 u61 61)⟩,⟨⟨(R u71 Z311 71),Z3522,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1051 u69 69),Z4091,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1659 1),(R u112 Z2475 112)⟩,⟨⟨Z507,Z3722,Z507,Z507⟩,(R u57 Z1223 57),Z1890,Z2688⟩,⟨⟨(R u7 Z688 7),Z3898,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1393,Z2086,(R (R (R Z2853 u115 115) u120 120) u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3341,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z902,Z4005,Z902,Z902⟩,(R u63 Z1538 63),(R Z2328 u125 125)⟩,⟨⟨(R u1 Z379 1),Z3575,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1093 70),Z4125,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1716 u36 36),(R u57 Z2502 57)⟩,⟨⟨Z556,Z3763,Z556,Z556⟩,Z1274,(R u6 Z1924 6),(R Z2747 u125 125)⟩,⟨⟨(R u71 Z727 71),Z3918,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1425 u91 91),Z2135,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3401,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z975,Z4029,Z975,Z975⟩,(R (R Z1586 u91 91) u127 127),Z2361⟩,⟨⟨Z425,Z3617,Z425,Z425⟩,⟨(R u7 Z1127 7),(R Z4156 u115 115),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1769 u36 36),(R Z2567 u58 58)⟩,⟨⟨Z613,Z3823,Z613,Z613⟩,(R Z1319 u122 122),(R u7 Z1968 7),(R u56 Z2767 56)⟩,⟨⟨(R u112 Z781 112),Z3941,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1468,Z2175,Z3085⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3470,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1004,Z4053,Z1004,Z1004⟩,Z1629,(R u63 Z2399 63)⟩,⟨⟨Z466,Z3665,Z466,Z466⟩,(R u56 Z1170 56),(R u100 Z1848 100),(R Z2616 u59 59)⟩,⟨⟨(R u6 Z648 6),Z3861,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u27 Z1377 27),Z2005,(R Z2805 u120 120)⟩,⟨⟨(R u65 Z828 65),Z3961,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1491,(R Z2221 u108 108),Z3199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3312 u120 120) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z880,Z3989,Z880,Z880⟩,Z1519,Z2306⟩,⟨⟨Z315,Z3546,Z315,Z315⟩,⟨(R u6 Z1063 6),(R Z4096 u115 115),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1676 65),(R u112 (R Z2482 u108 108) 112)⟩,⟨⟨(R Z526 u91 91),Z3733,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u57 (R u27 Z1231 27) 57),(R Z1901 u69 69),Z2700⟩,⟨⟨(R u7 Z697 7),Z3902,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1413,(R u121 Z2100 121),(R u56 Z2863 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3372,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z911,Z4011,Z911,Z911⟩,(R u63 Z1543 63),Z2336⟩,⟨⟨(R u65 Z396 65),Z3589,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1100 70),Z4130,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1724,(R u121 Z2522 121)⟩,⟨⟨(R Z575 u108 108),Z3780,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1291 u58 58),(R u70 Z1940 70),(R Z2752 u125 125)⟩,⟨⟨Z735,Z3922,Z735,Z735⟩,Z1439,(R Z2142 u58 58),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3417,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z984,Z4035,Z984,Z984⟩,(R Z1610 u64 64),(R u112 Z2366 112)⟩,⟨⟨Z437,Z3632,Z437,Z437⟩,(R u71 Z1139 71),(R u100 Z1777 100),Z2579⟩,⟨⟨Z622,Z3829,Z622,Z622⟩,(R u27 Z1328 27),(R u7 Z1977 7),Z2784⟩,⟨⟨(R u1 Z795 1),Z3945,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1478 u125 125),Z2188,(R Z3100 u122 122)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3489,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1027 u5 5),Z4058,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1635,(R u112 Z2410 112)⟩,⟨⟨Z472,Z3690,Z472,Z472⟩,(R u56 Z1181 56),Z1852,Z2647⟩,⟨⟨(R u70 Z661 70),Z3866,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u27 Z1381 27),(R u112 Z2039 112),(R u63 (R u56 Z2811 56) 63)⟩,⟨⟨(R u65 Z837 65),(R Z3967 u115 115),(R u65 Z837 65),(R u65 Z837 65)⟩,Z1496,Z2233,(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3320,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z889,Z3995,Z889,Z889⟩,Z1525,Z2313⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3563,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1071 6),Z4113,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1684 65),(R u112 (R Z2486 u108 108) 112)⟩,⟨⟨Z537,Z3743,Z537,Z537⟩,(R u121 Z1249 121),(R u6 Z1909 6),(R Z2722 u61 61)⟩,⟨⟨(R u7 Z704 7),Z3906,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1417,(R u121 Z2107 121),(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3378,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z925,Z4018,Z925,Z925⟩,(R u63 Z1550 63),Z2348⟩,⟨⟨(R u65 Z405 65),Z3598,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1110,Z4137,Z1110,Z1110⟩,(R u100 Z1731 100),(R Z2537 u115 115)⟩,⟨⟨(R Z579 u108 108),Z3786,(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1295 u58 58),(R u70 Z1949 70),(R u56 Z2756 56)⟩,⟨⟨(R Z761 u48 48),(R Z3928 u115 115),(R Z761 u48 48),(R Z761 u48 48)⟩,(R Z1454 u61 61),Z2161,Z3052⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3434,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z992,Z4041,Z992,Z992⟩,Z1616,(R u112 Z2371 112)⟩,⟨⟨Z450,Z3639,Z450,Z450⟩,(R u71 Z1148 71),(R u100 Z1829 100),(R Z2588 u122 122)⟩,⟨⟨(R Z631 u69 69),Z3837,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u27 Z1339 27),(R u71 Z1993 71),Z2788⟩,⟨⟨(R u1 Z804 1),Z3951,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1482,(R Z2195 u59 59),Z3158⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3505,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1034,Z4079,Z1034,Z1034⟩,Z1639,Z2419⟩,⟨⟨Z478,Z3707,Z478,Z478⟩,Z1194,(R Z1875 u5 5),(R u56 Z2652 56)⟩,⟨⟨(R u70 Z670 70),Z3875,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u27 Z1385 27),(R u57 Z2067 57),(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨Z854,Z3973,Z854,Z854⟩,Z1502,Z2276,(R Z3210 u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2465318 ok2465318)
