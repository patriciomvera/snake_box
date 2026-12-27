import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2457754 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211559) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 126459138850916) (lf 15235113123) (lf 15235113123)) (lf 12685025441) (lf 999920078253801626)) (node (node (lf 253959) (lf 57349) (lf 253959) (lf 253959)) (lf 10994520702001000833058) (lf 118211393167559) (lf 106993846205060452603936802)) (node (node (lf 117108525703317) (lf 15704342535) (lf 117108525703317) (lf 117108525703317)) (lf 1466419) (lf 7315497029) (lf 61030211084331)) (node (node (lf 4093911069) (lf 11275321384) (lf 4093911069) (lf 4093911069)) (lf 12416622745) (lf 1744981) (lf 1908913))) (node (node (node (lf 1597603) (lf 3277113) (lf 1597603) (lf 1597603)) (lf 99517413499043) (lf 15235326147) (lf 68725718556749)) (node (node (lf 927837191354318982) (lf 13422362629) (lf 927837191354318982) (lf 927837191354318982)) (lf 1053944579064422562) (lf 43985364631620) (lf 59380406698052)) (node (node (lf 10671546515) (lf 13422362641) (lf 10671546515) (lf 10671546515)) (lf 1482805) (lf 7449747535) (lf 1071986469458690250)) (node (node (lf 8117414157133615939732) (lf 119859250413626) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105016045559987) (lf 8117540287063797563540) (lf 8523726910))) (node (node (node (lf 1122439) (lf 3227975) (lf 1122439) (lf 1122439)) (lf 10847144907794593103878) (lf 97926681079912863791333380) (lf 69825498701855)) (node (node (lf 3422740499) (lf 983045) (lf 3422740499) (lf 3422740499)) (lf 15906218149) (lf 8560226109437932765320) (lf 1062977070777794724)) (node (node (lf 88520954929301) (lf 983057) (lf 88520954929301) (lf 88520954929301)) (lf 103915996881045) (lf 8781650092566125297862) (lf 15906726093)) (node (node (lf 12819095707) (lf 13422788680) (lf 12819095707) (lf 12819095707)) (lf 68723570860077) (lf 122609976533143) (lf 3195149))) (node (node (node (lf 237573) (lf 3342687) (lf 237573) (lf 237573)) (lf 252224121671548936) (lf 8412670172896167501956) (lf 53332555735073)) (node (node (lf 46731190509587) (lf 12482723847) (lf 46731190509587) (lf 46731190509587)) (lf 12819226795) (lf 129207314784459) (lf 1071984270166769830)) (node (node (lf 87421711769747) (lf 128653061865496) (lf 87421711769747) (lf 87421711769747)) (lf 104465954029718) (lf 5704933395) (lf 13503584176538449985582)) (node (node (lf 2617548835) (lf 14362280022) (lf 2617548835) (lf 2617548835)) (lf 69823216705567) (lf 51133398278171) (lf 3211543)))) (node (node (node (node (lf 286739) (lf 3195179) (lf 286739) (lf 286739)) (node (lf 55528088969251) (lf 15301853284) (lf 55528088969251) (lf 55528088969251)) (lf 1597507) (lf 53332555817045)) (node (node (lf 647199) (lf 139269) (lf 647199) (lf 647199)) (lf 129204361732267) (lf 127007486173379) (lf 15369789603)) (node (node (lf 7822122132367603810436) (lf 1015815) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3959840803) (lf 14832738507) (lf 495455339820105802)) (node (node (lf 6241624093) (lf 117659824472116) (lf 6241624093) (lf 6241624093)) (lf 34638710399027) (lf 50583239802948) (lf 679987))) (node (node (node (lf 172037) (lf 3309885) (lf 172037) (lf 172037)) (lf 125905692598437) (lf 8338874188302428700867) (lf 121510733455565)) (node (node (lf 401425) (lf 14362001413) (lf 401425) (lf 401425)) (lf 7315234859) (lf 43985364631560) (lf 130307766132963)) (node (node (lf 7895918115861830975622) (lf 14362001425) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 33538661834773) (lf 6375989319) (lf 1071985919098699946)) (node (node (lf 4228128799) (lf 128655343566906) (lf 4228128799) (lf 4228128799)) (lf 105015911276715) (lf 990910679573102740) (lf 3195139))) (node (node (node (lf 1122313) (lf 3195211) (lf 1122313) (lf 1122313)) (lf 11745435815) (lf 125907571876035) (lf 69825364418639)) (node (node (lf 3025491222364862709779) (lf 1032197) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3288719399) (lf 1663051) (lf 60480052543558)) (node (node (lf 119307817394325) (lf 1032209) (lf 119307817394325) (lf 119307817394325)) (lf 828761849185206420) (lf 53331750395977) (lf 15906676941)) (node (node (lf 14966841503) (lf 14227865684) (lf 14966841503) (lf 14966841503)) (lf 11658617006051033448476) (lf 999917878962077846) (lf 3326221))) (node (node (node (lf 9887797121271134814212) (lf 3195245) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 92919941079177) (lf 47834058006599) (lf 53332622835744)) (node (node (lf 46732801155093) (lf 14227767303) (lf 46732801155093) (lf 46732801155093)) (lf 16040583343) (lf 129207314768067) (lf 128108608659625)) (node (node (lf 120407060603027) (lf 98967321215016) (lf 120407060603027) (lf 120407060603027)) (lf 66524279119913) (lf 6107586627) (lf 16040911055)) (node (node (lf 2886000675) (lf 125358956118106) (lf 2886000675) (lf 2886000675)) (lf 12819325087) (lf 414381199000682522) (lf 3195163)))) (node (node (node (node (lf 1204357) (lf 3211569) (lf 1204357) (lf 1204357)) (node (lf 55528894308389) (lf 15436071014) (lf 55528894308389) (lf 55528894308389)) (lf 6644342851) (lf 68725718605909)) (node (node (lf 1433745) (lf 10200743941) (lf 1433745) (lf 1433745)) (lf 102816082649251) (lf 8486430125394151096454) (lf 15772442819)) (node (node (lf 47830836387863) (lf 10200743953) (lf 47830836387863) (lf 47830836387863)) (lf 12550840499) (lf 15906513101) (lf 495454789460115498)) (node (node (lf 12684861595) (lf 126455917625396) (lf 12684861595) (lf 12684861595)) (lf 33539064487963) (lf 50583239688212) (lf 1728691))) (node (node (node (lf 1220741) (lf 3350935) (lf 1220741) (lf 1220741)) (lf 8412490009117514285188) (lf 46734412128323) (lf 1826911)) (node (node (lf 1450129) (lf 786437) (lf 1450129) (lf 1450129)) (lf 4094009381) (lf 119311039013063) (lf 125909316706469)) (node (node (lf 18143619768329) (lf 786449) (lf 18143619768329) (lf 18143619768329)) (lf 33538661720085) (lf 14027448519) (lf 59930565189677)) (node (node (lf 6375596059) (lf 116561655005256) (lf 6375596059) (lf 6375596059)) (lf 855787295844221082) (lf 51682885648454) (lf 3260675))) (node (node (node (lf 79791760605864921497911300) (lf 3293521) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 127005338427555) (lf 117111747322053) (lf 122610245099679)) (node (node (lf 14161191059) (lf 1105937) (lf 14161191059) (lf 14161191059)) (lf 4228243499) (lf 12175256455500821782594) (lf 495452590436827174)) (node (node (lf 7969822190145161576596) (lf 102264782405656) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12416606359) (lf 14027448525) (lf 69826438324327)) (node (node (lf 53328528777241) (lf 14228062292) (lf 53328528777241) (lf 53328528777241)) (lf 12685107357) (lf 119311441666201) (lf 3260687))) (node (node (node (lf 1286277) (lf 3162479) (lf 1286277) (lf 1286277)) (lf 8560118009301034123428) (lf 56630687883331) (lf 7181475939)) (node (node (lf 83418980840616371454885892) (lf 14630469639) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11879702701) (lf 1679437) (lf 15638241481)) (node (node (lf 120409073901723) (lf 117659019165736) (lf 120409073901723) (lf 120409073901723)) (lf 1405189058262794264) (lf 14698586323) (lf 1076488969238724782)) (node (node (lf 11208532131) (lf 14630748250) (lf 11208532131) (lf 11208532131)) (lf 12819325087) (lf 122610379350171) (lf 3211553)))) (node (node (node (node (lf 1335431) (lf 3277107) (lf 1335431) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 1015928) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 3615931174303144902723) (lf 68725987057749)) (node (node (lf 1695879) (lf 12080021509) (lf 1695879) (lf 1695879)) (lf 837765199746654370) (lf 44535120453701) (lf 59930162520133)) (node (node (lf 118207768879251) (lf 12080021521) (lf 118207768879251) (lf 118207768879251)) (lf 1466531) (lf 8707854109071898132676) (lf 130307900137643)) (node (node (lf 14832378013) (lf 12080627764) (lf 14832378013) (lf 14832378013)) (lf 279256166205636634) (lf 121510599237781) (lf 8389492796))) (node (node (node (lf 73735) (lf 3260741) (lf 73735) (lf 73735)) (lf 1368103) (lf 55530505183301) (lf 53332690001999)) (node (node (lf 1812111379) (lf 15435874309) (lf 1812111379) (lf 1812111379)) (lf 12684992683) (lf 128107668906181) (lf 1062977070778040516)) (node (node (lf 252219172996694036) (lf 15435874321) (lf 252219172996694036) (lf 252219172996694036)) (lf 270245118056103956) (lf 16040714443) (lf 68726792429613)) (node (node (lf 10805829787) (lf 125357748158536) (lf 10805829787) (lf 10805829787)) (lf 1548349) (lf 119311441748167) (lf 3178761))) (node (node (node (lf 7379454313395251101828) (lf 3277139) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1384489) (lf 7822338331541218279556) (lf 122609909481630)) (node (node (lf 7748434236364146507923) (lf 11274616839) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449600047) (lf 120410416455883) (lf 131407143297191)) (node (node (lf 1269787) (lf 119856968712216) (lf 1269787) (lf 1269787)) (lf 12819161239) (lf 1728595) (lf 69826438324271)) (node (node (lf 10805829785) (lf 14362083414) (lf 10805829785) (lf 10805829785)) (lf 12685058205) (lf 119311374549144) (lf 3195157))) (node (node (node (lf 918828892453732484) (lf 3342703) (lf 918828892453732484) (lf 918828892453732484)) (lf 8560118009301034107016) (lf 98531217821735768159698950) (lf 6913024067)) (node (node (lf 99516339626131) (lf 15301640199) (lf 99516339626131) (lf 99516339626131)) (lf 11879686313) (lf 5436448837) (lf 1049465172316979368)) (node (node (lf 1286173) (lf 126455112319016) (lf 1286173) (lf 1286173)) (lf 1515689) (lf 14430134467) (lf 1941737)) (node (node (lf 11476983971) (lf 15704342624) (lf 11476983971) (lf 11476983971)) (lf 1564857) (lf 122610245001371) (lf 3195173))))) (node (node (node (node (node (lf 286725) (lf 3227943) (lf 286725) (lf 286725)) (node (lf 8338730055520019054755) (lf 128658162139236) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1548465) (lf 990912328639266970)) (node (node (lf 385031) (lf 1105925) (lf 385031) (lf 385031)) (lf 10994736874783114616866) (lf 127007486189767) (lf 15504023779)) (node (node (lf 117110136316053) (lf 15704580202) (lf 117110136316053) (lf 117110136316053)) (lf 3959857203) (lf 7315628109) (lf 59930565173323)) (node (node (lf 6241394717) (lf 102266661453876) (lf 6241394717) (lf 6241394717)) (lf 101716973658265) (lf 51132995625029) (lf 1071986469257216176))) (node (node (node (lf 873787397950718084) (lf 3309881) (lf 873787397950718084) (lf 873787397950718084)) (lf 125905692565667) (lf 13624729795) (lf 68725718556701)) (node (node (lf 1187857) (lf 13422862408) (lf 1187857) (lf 1187857)) (lf 1417261) (lf 360328107062231048) (lf 59380406698020)) (node (node (lf 118208171532435) (lf 13422960712) (lf 118208171532435) (lf 118208171532435)) (lf 31339638579237) (lf 5302214727) (lf 1071986469458690218)) (node (node (lf 1302559) (lf 12483035194) (lf 1302559) (lf 1302559)) (lf 105016045559963) (lf 990910679573217428) (lf 8523595838))) (node (node (node (lf 1237127) (lf 3260743) (lf 1237127) (lf 1237127)) (lf 96218610196643) (lf 97926681115943859833552900) (lf 69825364451415)) (node (node (lf 5570224147) (lf 1089656) (lf 5570224147) (lf 5570224147)) (lf 15906349229) (lf 8560262138234951729288) (lf 1892455)) (node (node (lf 101715094462613) (lf 1187960) (lf 101715094462613) (lf 101715094462613)) (lf 6936804533563976614036) (lf 1712209) (lf 15906726061)) (node (node (lf 14966579355) (lf 13422805064) (lf 14966579355) (lf 14966579355)) (lf 68723570860061) (lf 999917878962176198) (lf 3244301))) (node (node (node (lf 368669) (lf 3228003) (lf 368669) (lf 368669)) (lf 252227970163589128) (lf 1630279) (lf 53332622934096)) (node (node (lf 46732801122323) (lf 12483354682) (lf 46732801122323) (lf 46732801122323)) (lf 16040452267) (lf 120410416439491) (lf 1071983720075411622)) (node (node (lf 102815008792731) (lf 10201530392) (lf 102815008792731) (lf 102815008792731)) (lf 104465551376534) (lf 6107619411) (lf 16040943847)) (node (node (lf 2885984291) (lf 14362312790) (lf 2885984291) (lf 2885984291)) (lf 1432179320012783646) (lf 423388948615282762) (lf 3227927)))) (node (node (node (node (lf 548883) (lf 3244331) (lf 548883) (lf 548883)) (node (lf 55528894275619) (lf 128658296356966) (lf 55528894275619) (lf 55528894275619)) (lf 4765294659) (lf 53332555817037)) (node (node (lf 647215) (lf 1187845) (lf 647215) (lf 647215)) (lf 102815948431523) (lf 127008023044291) (lf 15772475619)) (node (node (lf 7822230220957683957892) (lf 1106044) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3959840787) (lf 15906480331) (lf 495455339820105770)) (node (node (lf 3394471143134332141588) (lf 119858847760436) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 34638710399019) (lf 50583239802900) (lf 6577340466))) (node (node (node (lf 303109) (lf 3162431) (lf 303109) (lf 303109)) (lf 125906229469349) (lf 1613893) (lf 121510733455517)) (node (node (lf 663569) (lf 14362386518) (lf 663569) (lf 663569)) (lf 3288703013) (lf 43985364615176) (lf 128108474425541)) (node (node (lf 1253401) (lf 14362484822) (lf 1253401) (lf 1253401)) (lf 29140480991253) (lf 7449731143) (lf 1941613)) (node (node (lf 6375612447) (lf 12483231802) (lf 6375612447) (lf 6375612447)) (lf 105015911276699) (lf 1761367) (lf 3219847))) (node (node (node (lf 40134926082057) (lf 3342667) (lf 40134926082057) (lf 40134926082057)) (lf 127005338443943) (lf 117111747289283) (lf 69825364418591)) (node (node (lf 10134659219) (lf 1089662) (lf 10134659219) (lf 10134659219)) (lf 4228259887) (lf 58829040083011) (lf 60480052543526)) (node (node (lf 119309428007061) (lf 1187966) (lf 119309428007061) (lf 119309428007061)) (lf 846776247694688404) (lf 12396576851988690042896) (lf 15906676909)) (node (node (lf 8191210140627843104918) (lf 125358553464916) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11658900734477227884572) (lf 999917328870719638) (lf 3162383))) (node (node (node (lf 1286289) (lf 3244397) (lf 1286289) (lf 1286289)) (lf 128104447402149) (lf 56630151028807) (lf 53332488618016)) (node (node (lf 46732801187861) (lf 14228185172) (lf 46732801187861) (lf 46732801187861)) (lf 8781505959783715651750) (lf 981897982156300482) (lf 15638257865)) (node (node (lf 120409073885339) (lf 102265856147496) (lf 120409073885339) (lf 120409073885339)) (lf 66524279119897) (lf 6107586579) (lf 16040911023)) (node (node (lf 3422871587) (lf 126458467762266) (lf 3422871587) (lf 3422871587)) (lf 1564847) (lf 423388398255423514) (lf 3244315)))) (node (node (node (node (lf 1335429) (lf 3244337) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 15704457322) (lf 55528894341157) (lf 55528894341157)) (lf 5033746499) (lf 68725718605901)) (node (node (lf 1695889) (lf 10201636888) (lf 1695889) (lf 1695889)) (lf 129204361715875) (lf 8486466157489772093574) (lf 15772442787)) (node (node (lf 10256524826167014998022) (lf 10201735192) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12148170915) (lf 14832738501) (lf 131407546245323)) (node (node (lf 14832345243) (lf 128654940913716) (lf 14832345243) (lf 14832345243)) (lf 34638576115755) (lf 121510330785989) (lf 15168323762))) (node (node (node (lf 1351813) (lf 3178821) (lf 1351813) (lf 1351813)) (lf 8412526037914533249156) (lf 55530505150531) (lf 53332690034775)) (node (node (lf 1712273) (lf 1089632) (lf 1712273) (lf 1712273)) (lf 7315234853) (lf 114912455614601) (lf 130307766132933)) (node (node (lf 18143619751945) (lf 1187936) (lf 18143619751945) (lf 18143619751945)) (lf 270246767524986916) (lf 14966989007) (lf 68726792478797)) (node (node (lf 4228112407) (lf 117661166649416) (lf 4228112407) (lf 4228112407)) (lf 855787295844155546) (lf 51682885648406) (lf 3293443))) (node (node (node (lf 110512261243017) (lf 3342673) (lf 110512261243017) (lf 110512261243017)) (lf 15503515811) (lf 125907840344261) (lf 122610177982670)) (node (node (lf 10403111059) (lf 1187975) (lf 10403111059) (lf 10403111059)) (lf 7449468971) (lf 12175328513094859710530) (lf 128108608643239)) (node (node (lf 7969822186296669536392) (lf 109961363914776) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12416508055) (lf 14027448521) (lf 61030076833871)) (node (node (lf 10625473221738958618640) (lf 14228095060) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 103916399665325) (lf 119311307448473) (lf 3293455))) (node (node (node (lf 1417373) (lf 3211631) (lf 1417373) (lf 1417373)) (lf 8560081976655523119240) (lf 56630687948871) (lf 6778806339)) (node (node (lf 86321931657363) (lf 14630838362) (lf 86321931657363) (lf 86321931657363)) (lf 11879702697) (lf 5167996997) (lf 15638241449)) (node (node (lf 120409073868947) (lf 119858042454056) (lf 120409073868947) (lf 120409073868947)) (lf 1515701) (lf 14295916739) (lf 1958125)) (node (node (lf 11476967587) (lf 14630764634) (lf 11476967587) (lf 11476967587)) (lf 12819341497) (lf 121510733439131) (lf 3277089)))) (node (node (node (node (lf 1597575) (lf 3178809) (lf 1597575) (lf 1597575)) (node (lf 95119098552483) (lf 1032312) (lf 95119098552483) (lf 95119098552483)) (lf 13356277955) (lf 53332555767837)) (node (node (lf 1433759) (lf 12080685108) (lf 1433759) (lf 1433759)) (lf 1053937981860438178) (lf 40136939708425) (lf 59930162520101)) (node (node (lf 10671562903) (lf 12080783412) (lf 10671562903) (lf 10671562903)) (lf 1466515) (lf 1695823) (lf 131407411962059)) (node (node (lf 12684861589) (lf 109963645616186) (lf 12684861589) (lf 12684861589)) (lf 279256166205571098) (lf 119311307415701) (lf 8389361724))) (node (node (node (lf 188423) (lf 3342661) (lf 188423) (lf 188423)) (lf 56627600613411) (lf 55531042054213) (lf 69825498701911)) (node (node (lf 3422724115) (lf 15436128358) (lf 3422724115) (lf 3422724115)) (lf 15906218155) (lf 128107668971721) (lf 1062977070778040484)) (node (node (lf 252215324504653832) (lf 15436226662) (lf 252215324504653832) (lf 252215324504653832)) (lf 270246767524872212) (lf 14966972615) (lf 13429720636300764741676)) (node (node (lf 10805829783) (lf 126457259802696) (lf 10805829783) (lf 10805829783)) (lf 33539064504365) (lf 122610110881991) (lf 3211529))) (node (node (node (lf 237585) (lf 3277149) (lf 237585) (lf 237585)) (lf 2066251531580122365960) (lf 8412634141899923931268) (lf 53332690051153)) (node (node (lf 1220629) (lf 11275395112) (lf 1220629) (lf 1220629)) (lf 11879702695) (lf 129206509478091) (lf 1071984270166999238)) (node (node (lf 50031738724379) (lf 10201333784) (lf 50031738724379) (lf 50031738724379)) (lf 104465954128038) (lf 5839167571) (lf 69826438291535)) (node (node (lf 10805813401) (lf 125358687682646) (lf 10805813401) (lf 10805813401)) (lf 851282596235411612) (lf 119311240331416) (lf 3227925))) (node (node (node (lf 253969) (lf 3252619) (lf 253969) (lf 253969)) (lf 1400875) (lf 113812943986883) (lf 6913024035)) (node (node (lf 117108525670547) (lf 15301927012) (lf 117108525670547) (lf 117108525670547)) (lf 11879686313) (lf 6241787981) (lf 1925227)) (node (node (lf 4093878299) (lf 128654135607336) (lf 4093878299) (lf 4093878299)) (lf 1515673) (lf 14430134419) (lf 1941681)) (node (node (lf 12013854883) (lf 983136) (lf 12013854883) (lf 12013854883)) (lf 1564849) (lf 120410684874907) (lf 3227941))))) (node (node (node (node (node (lf 155655) (lf 3309863) (lf 155655) (lf 155655)) (node (lf 1351717) (lf 15301804132) (lf 1351717) (lf 1351717)) (lf 1515697) (lf 999919527894007962)) (node (node (lf 647175) (lf 1089543) (lf 647175) (lf 647175)) (lf 10994736881380318609451) (lf 127008023060679) (lf 15772459235)) (node (node (lf 117110136348821) (lf 983047) (lf 117110136348821) (lf 117110136348821)) (lf 3557187619) (lf 14027432139) (lf 59930565173291)) (node (node (lf 4093878293) (lf 109963242962996) (lf 4093878293) (lf 4093878293)) (lf 12416524441) (lf 51132995624981) (lf 811091))) (node (node (node (lf 1089541) (lf 3178813) (lf 1089541) (lf 1089541)) (lf 125906229436579) (lf 14161600707) (lf 105180088500219139439820828)) (node (node (lf 139273) (lf 14227767301) (lf 139273) (lf 139273)) (lf 3020251173) (lf 360328107062231048) (lf 55531914428452)) (node (node (lf 14429642899) (lf 14227767313) (lf 14429642899) (lf 14429642899)) (lf 31339638579221) (lf 6375989323) (lf 1071986469458493610)) (node (node (lf 2214846491) (lf 125356808634426) (lf 2214846491) (lf 2214846491)) (lf 103916399648923) (lf 972894631594852500) (lf 3162371))) (node (node (node (lf 1368199) (lf 3342663) (lf 1368199) (lf 1368199)) (lf 11342766243) (lf 112713432342723) (lf 69825364451407)) (node (node (lf 3422773267) (lf 1015813) (lf 3422773267) (lf 3422773267)) (lf 8707709976289488486564) (lf 8560262142083443769480) (lf 61029808365639)) (node (node (lf 119307280507029) (lf 1015825) (lf 119307280507029) (lf 119307280507029)) (lf 846777897163571364) (lf 53331750412365) (lf 130307900350669)) (node (node (lf 12819095703) (lf 117661971955796) (lf 12819095703) (lf 12819095703)) (lf 68723570810925) (lf 999917878962176150) (lf 3260685))) (node (node (node (lf 630813) (lf 3309923) (lf 630813) (lf 630813)) (lf 252227970163572744) (lf 47833655337027) (lf 53332622934048)) (node (node (lf 29139004497941) (lf 13422362631) (lf 29139004497941) (lf 29139004497941)) (lf 12819226791) (lf 129206509461699) (lf 15638257893)) (node (node (lf 120407194837147) (lf 10201563160) (lf 120407194837147) (lf 120407194837147)) (lf 1515577) (lf 5839151171) (lf 16040943823)) (node (node (lf 3422855203) (lf 14362329174) (lf 3422855203) (lf 3422855203)) (lf 1564859) (lf 423388948615282714) (lf 3277079)))) (node (node (node (node (lf 548899) (lf 3309867) (lf 548899) (lf 548899)) (node (lf 29140078370853) (lf 15436021862) (lf 29140078370853) (lf 29140078370853)) (lf 5033730115) (lf 68725987057755)) (node (node (lf 9961593105864873607174) (lf 1089553) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129204227498147) (lf 127008023109831) (lf 15504007363)) (node (node (lf 1237015) (lf 1032199) (lf 1237015) (lf 1237015)) (lf 11289668610479358230546) (lf 14027432133) (lf 495455339819909162)) (node (node (lf 10805813403) (lf 12080382004) (lf 10805813403) (lf 10805813403)) (lf 34638710399003) (lf 46734747664404) (lf 1859795))) (node (node (node (lf 565253) (lf 3277119) (lf 565253) (lf 565253)) (lf 125906229502117) (lf 46734143692867) (lf 121510666272924)) (node (node (lf 1187977) (lf 14630469637) (lf 1187977) (lf 1187977)) (lf 4094042157) (lf 114912455614661) (lf 128108474425509)) (node (node (lf 18143619768341) (lf 14630469649) (lf 18143619768341) (lf 18143619768341)) (lf 33538930286629) (lf 7449862223) (lf 68726792478821)) (node (node (lf 2080595991) (lf 12483264570) (lf 2080595991) (lf 2080595991)) (lf 105015911211163) (lf 52232641470535) (lf 3227907))) (node (node (node (lf 79790579942186610048679940) (lf 3178833) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 15503532199) (lf 125907840311491) (lf 105784551419033653416149022)) (node (node (lf 10403094675) (lf 139271) (lf 10403094675) (lf 10403094675)) (lf 7449485359) (lf 58829979623499) (lf 56631426072614)) (node (node (lf 6789122479188201341064) (lf 92369177608216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 846777897163456660) (lf 12396644407632502292496) (lf 1067481769849749676)) (node (node (lf 1318945) (lf 126458065109076) (lf 1318945) (lf 1318945)) (lf 12685107381) (lf 119311441764553) (lf 3211535))) (node (node (node (lf 1417361) (lf 3309933) (lf 1417361) (lf 1417361)) (lf 128105521160357) (lf 56630687899719) (lf 1859683)) (node (node (lf 83417800140907063963435012) (lf 14362001415) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1450033) (lf 1053955576194228418) (lf 15638257833)) (node (node (lf 102815008776339) (lf 109962437656616) (lf 102815008776339) (lf 102815008776339)) (lf 66524279021593) (lf 102157552558725185994768402) (lf 131407411994831)) (node (node (lf 6644129827) (lf 128657491050586) (lf 6644129827) (lf 6644129827)) (lf 1564831) (lf 122610379350227) (lf 3277083)))) (node (node (node (node (lf 1597573) (lf 3309873) (lf 1597573) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 15704490090) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 5570617411) (lf 68725718605853)) (node (node (lf 1302663) (lf 11274616837) (lf 1302663) (lf 1302663)) (lf 129205167055019) (lf 8486466157489704943750) (lf 8634112179769926238370)) (node (node (lf 10256777031044682629126) (lf 11274616849) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12148170899) (lf 15906480325) (lf 130307900334283)) (node (node (lf 10805813397) (lf 12080578612) (lf 10805813397) (lf 10805813397)) (lf 34638576115739) (lf 117112149942421) (lf 68726792364093))) (node (node (node (lf 1613957) (lf 3195205) (lf 1613957) (lf 1613957)) (lf 8412526040113556504708) (lf 55531042021443) (lf 53332690034767)) (node (node (lf 1204243) (lf 15301640197) (lf 1204243) (lf 1204243)) (lf 7315365933) (lf 128107668906183) (lf 128108474179749)) (node (node (lf 31338296188937) (lf 15301640209) (lf 31338296188937) (lf 31338296188937)) (lf 270246767524986900) (lf 13893198023) (lf 68726792478765)) (node (node (lf 6375596055) (lf 119860189937736) (lf 6375596055) (lf 6375596055)) (lf 846779546229620890) (lf 47834259308566) (lf 3326211))) (node (node (node (lf 6198790635083801870468) (lf 3162451) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 15503581351) (lf 125908377215173) (lf 122610177982622)) (node (node (lf 14161207443) (lf 10200743943) (lf 14161207443) (lf 14161207443)) (lf 4228243495) (lf 12175328519692063703115) (lf 128108608413863)) (node (node (lf 7969822190145161576584) (lf 116558433779736) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12819259559) (lf 14027432137) (lf 61030076833839)) (node (node (lf 10625756950164884652048) (lf 14228111444) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 103916399665309) (lf 119311374647496) (lf 3326223))) (node (node (node (lf 1679517) (lf 3285391) (lf 1679517) (lf 1679517)) (lf 8560118005452542083208) (lf 98530627489893313900199942) (lf 6778806307)) (node (node (lf 99516071190675) (lf 786439) (lf 99516071190675) (lf 99516071190675)) (lf 11879702697) (lf 6241755211) (lf 128108474212521)) (node (node (lf 837756402579759250) (lf 11275075624) (lf 837756402579759250) (lf 837756402579759250)) (lf 12416622761) (lf 14295916691) (lf 1958121)) (node (node (lf 12013838499) (lf 15301640288) (lf 12013838499) (lf 12013838499)) (lf 12819341473) (lf 121510733373595) (lf 3293473)))) (node (node (node (node (lf 1335443) (lf 3211577) (lf 1335443) (lf 1335443)) (node (lf 99517145063587) (lf 1032316) (lf 99517145063587) (lf 99517145063587)) (lf 13624713411) (lf 68725987057741)) (node (node (lf 1695903) (lf 12482723845) (lf 1695903) (lf 1695903)) (lf 1053944579064430763) (lf 44535120453641) (lf 55531981545509)) (node (node (lf 118208171548823) (lf 12482723857) (lf 118208171548823) (lf 118208171548823)) (lf 12550824099) (lf 5436465223) (lf 131407411765419)) (node (node (lf 14832345237) (lf 116560715481146) (lf 14832345237) (lf 14832345237)) (lf 270248416591036442) (lf 121510330671253) (lf 69826438225983))) (node (node (node (lf 319495) (lf 3162439) (lf 319495) (lf 319495)) (lf 56628003282983) (lf 55531042086981) (lf 53332690001951)) (node (node (lf 5570207763) (lf 15704342533) (lf 5570207763) (lf 5570207763)) (lf 11879686309) (lf 8560262142083443769540) (lf 1044961022799544484)) (node (node (lf 252219172996694024) (lf 15704342545) (lf 252219172996694024) (lf 252219172996694024)) (lf 99517816152213) (lf 16040714439) (lf 13429788191944845393964)) (node (node (lf 14966595743) (lf 128656283091016) (lf 14966595743) (lf 14966595743)) (lf 33539064504349) (lf 122610110881943) (lf 3227913))) (node (node (node (lf 368657) (lf 3342685) (lf 368657) (lf 368657)) (lf 252227970163589156) (lf 8412670170696942895236) (lf 53332690051105)) (node (node (lf 29138736029715) (lf 12080021511) (lf 29138736029715) (lf 29138736029715)) (lf 12819243183) (lf 120410282221763) (lf 1071984270166999206)) (node (node (lf 10404224882845128286226) (lf 125354526933016) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 104465954128022) (lf 6107603027) (lf 69826438291503)) (node (node (lf 725166411895472272) (lf 126458199326806) (lf 725166411895472272) (lf 725166411895472272)) (lf 1564735) (lf 1794139) (lf 3277077))) (node (node (node (lf 385041) (lf 3187075) (lf 385041) (lf 385041)) (lf 58827831877675) (lf 118210990497987) (lf 7181459523)) (node (node (lf 117110136283283) (lf 15435874311) (lf 117110136283283) (lf 117110136283283)) (lf 1450157) (lf 7315529805) (lf 61030211084387)) (node (node (lf 6241361947) (lf 11275272232) (lf 6241361947) (lf 6241361947)) (lf 12416524441) (lf 14698569923) (lf 15906513073)) (node (node (lf 15235080355) (lf 1015904) (lf 15235080355) (lf 15235080355)) (lf 1564833) (lf 999920078253867210) (lf 3309861))))) (node (node (node (node (node (lf 286727) (lf 3162411) (lf 286727) (lf 286727)) (node (lf 29139809902627) (lf 15301836900) (lf 29139809902627) (lf 29139809902627)) (lf 855787295642878112) (lf 1810525)) (node (node (lf 385055) (lf 1106053) (lf 385055) (lf 385055)) (lf 102816082665643) (lf 118211393151171) (lf 15369789635)) (node (node (lf 6641530511650192507012) (lf 1106040) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3557187603) (lf 13758980293) (lf 61030076801099)) (node (node (lf 6241361941) (lf 116560312827956) (lf 6241361941) (lf 6241361941)) (lf 1531963) (lf 46734814781461) (lf 811059))) (node (node (node (lf 73733) (lf 3277117) (lf 73733) (lf 73733)) (lf 99517413531813) (lf 15235342531) (lf 105181121517887267174711324)) (node (node (lf 270353) (lf 14228168788) (lf 270353) (lf 270353)) (lf 4094009387) (lf 40136872591368) (lf 59380406452260)) (node (node (lf 14429708439) (lf 14228267092) (lf 14429708439) (lf 14429708439)) (lf 33538661834789) (lf 7449731147) (lf 1062978719843958954)) (node (node (lf 2214846487) (lf 126456320278586) (lf 2214846487) (lf 2214846487)) (lf 103916399583387) (lf 990909030104334484) (lf 3187075))) (node (node (node (lf 1630343) (lf 3162443) (lf 1630343) (lf 1630343)) (lf 127004935774371) (lf 117111478853827) (lf 69825364451359)) (node (node (lf 5570256915) (lf 1089660) (lf 5570256915) (lf 5570256915)) (lf 1433647) (lf 8560262142083443753096) (lf 61029808136231)) (node (node (lf 119307817394327) (lf 1187964) (lf 119307817394327) (lf 119307817394327)) (lf 846777897163571348) (lf 53331750412361) (lf 130307900350637)) (node (node (lf 14966579351) (lf 119860995244116) (lf 14966579351) (lf 14966579351)) (lf 68723570810909) (lf 972895731106496662) (lf 3293453))) (node (node (node (lf 630829) (lf 3178861) (lf 630829) (lf 630829)) (lf 97318121824421) (lf 56629748359235) (lf 436900847076114464)) (node (node (lf 46731190542357) (lf 13422878792) (lf 46731190542357) (lf 46731190542357)) (lf 16040452263) (lf 129207314800843) (lf 128108608659657)) (node (node (lf 102814874558611) (lf 10201579544) (lf 102814874558611) (lf 102814874558611)) (lf 31339638497305) (lf 5839151123) (lf 16040943791)) (node (node (lf 6644080675) (lf 14630518874) (lf 6644080675) (lf 6644080675)) (lf 12819325103) (lf 423388948615217178) (lf 3162395)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178801) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528357437477) (lf 15436054630) (lf 55528357437477) (lf 55528357437477)) (lf 5570601027) (lf 53332555816989)) (node (node (lf 1302673) (lf 1187973) (lf 1302673) (lf 1302673)) (lf 129205167038635) (lf 7896134315035445444742) (lf 15504007331)) (node (node (lf 47830433718291) (lf 1106046) (lf 47830433718291) (lf 47830433718291)) (lf 1482931) (lf 14832771277) (lf 486447590205374506)) (node (node (lf 10537361557) (lf 125356405981236) (lf 10537361557) (lf 10537361557)) (lf 33539064487979) (lf 414377900465750036) (lf 1859763))) (node (node (node (lf 1122437) (lf 3309887) (lf 1122437) (lf 1122437)) (lf 6641602578041397330052) (lf 55530236715075) (lf 121510263619740)) (node (node (lf 1319057) (lf 14630821978) (lf 1319057) (lf 1319057)) (lf 7315267629) (lf 128106595147973) (lf 130307497681093)) (node (node (lf 13745439023113) (lf 14630920282) (lf 13745439023113) (lf 13745439023113)) (lf 33538930286613) (lf 14027448523) (lf 59930565189709)) (node (node (lf 4228112411) (lf 12483280954) (lf 4228112411) (lf 4228112411)) (lf 855787295844221098) (lf 47834326425623) (lf 3252619))) (node (node (node (lf 79791760533807327459983364) (lf 3211601) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11745419427) (lf 125908377182403) (lf 122610245099727)) (node (node (lf 12013707411) (lf 1187847) (lf 12013707411) (lf 12013707411)) (lf 3154468903) (lf 58829979607107) (lf 60480052314150)) (node (node (lf 7969714099905612644488) (lf 98966247473176) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12416606375) (lf 114912858317001) (lf 1957999)) (node (node (lf 53328528793625) (lf 128657088397396) (lf 53328528793625) (lf 53328528793625)) (lf 12685107373) (lf 119311441764505) (lf 3244303))) (node (node (node (lf 1679505) (lf 3342701) (lf 1679505) (lf 1679505)) (lf 6789194545579406164104) (lf 56630151012419) (lf 6913040483)) (node (node (lf 83418980732527781374738436) (lf 14362402902) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1369121227842879504) (lf 1053962173398221003) (lf 128108608430249)) (node (node (lf 120407194820755) (lf 116559507521576) (lf 120407194820755) (lf 120407194820755)) (lf 1405154423310975000) (lf 14430150867) (lf 131407411994799)) (node (node (lf 3615787041520735256611) (lf 14630715482) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 12819325103) (lf 122610379350219) (lf 3178785)))) (node (node (node (node (lf 1204359) (lf 3195187) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 15704506474) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 6644359235) (lf 53332555767885)) (node (node (lf 1433735) (lf 11275378728) (lf 1433735) (lf 1433735)) (lf 129205167022243) (lf 1646665) (lf 1876069)) (node (node (lf 10268893331) (lf 11275477032) (lf 10268893331) (lf 10268893331)) (lf 1532083) (lf 15906611405) (lf 130307900334251)) (node (node (lf 12684894365) (lf 12080611380) (lf 12684894365) (lf 12684894365)) (lf 279256166205636650) (lf 121510599237829) (lf 8389492828))) (node (node (node (lf 1105927) (lf 3227973) (lf 1105927) (lf 1105927)) (lf 8412526040113757855876) (lf 46734412161093) (lf 69825498701915)) (node (node (lf 1543675923) (lf 15301910628) (lf 1543675923) (lf 1543675923)) (lf 11611234469) (lf 128107132035269) (lf 130307497435301)) (node (node (lf 2066179465188917542920) (lf 15302008932) (lf 2066179465188917542920) (lf 2066179465188917542920)) (lf 252230719546621972) (lf 14966972619) (lf 68726792429645)) (node (node (lf 6375858207) (lf 13422559304) (lf 6375858207) (lf 6375858207)) (lf 855786745484361882) (lf 51682885550102) (lf 3350935))) (node (node (node (lf 7379382255801213173892) (lf 3195219) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8486285992611741450374) (lf 125908377247941) (lf 122610177917086)) (node (node (lf 12013756563) (lf 10201653272) (lf 12013756563) (lf 12013756563)) (lf 7449468967) (lf 113813212455107) (lf 127008828350631)) (node (node (lf 7969822190145161560200) (lf 117657945423896) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12013854871) (lf 941365585509941392) (lf 69826438324303)) (node (node (lf 10805829789) (lf 119861129461846) (lf 10805829789) (lf 10805829789)) (lf 12685058221) (lf 119311374647448) (lf 3178773))) (node (node (node (lf 1679533) (lf 3309935) (lf 1679533) (lf 1679533)) (lf 8560118009301034123400) (lf 98531217785703672605851654) (lf 7181492323)) (node (node (lf 117108257235091) (lf 1106016) (lf 117108257235091) (lf 117108257235091)) (lf 1450159) (lf 7315497035) (lf 15638012073)) (node (node (lf 981871590655615122) (lf 125355600674856) (lf 981871590655615122) (lf 981871590655615122)) (lf 12416622745) (lf 14698602707) (lf 16040927409)) (node (node (lf 15235063971) (lf 15435874400) (lf 15235063971) (lf 15235063971)) (lf 1564861) (lf 122610245066907) (lf 3178789)))) (node (node (node (node (lf 1597587) (lf 3227961) (lf 1597587) (lf 1597587)) (lf 125905424130211) (lf 14161584323) (lf 68725987057693)) (node (node (lf 1695919) (lf 12483338298) (lf 1695919) (lf 1695919)) (lf 1053944578930204834) (lf 44535120437257) (lf 59930162274341)) (node (node (lf 14429659287) (lf 12483436602) (lf 14429659287) (lf 14429659287)) (lf 12550824083) (lf 6376005711) (lf 129207851638955)) (node (node (lf 14832607389) (lf 117660227125306) (lf 14832607389) (lf 14832607389)) (lf 279255615845777434) (lf 990910679573217476) (lf 8523726942))) (node (node (node (lf 581639) (lf 3211591) (lf 581639) (lf 581639)) (lf 10846892702916925472774) (lf 97926090784102505085681668) (lf 69825498701903)) (node (node (lf 1812127763) (lf 15704563818) (lf 1812127763) (lf 1812127763)) (lf 12684992677) (lf 7969930299079227113608) (lf 1062975421309026468)) (node (node (lf 252219172996677640) (lf 15704662122) (lf 252219172996677640) (lf 252219172996677640)) (lf 103916265447589) (lf 16040845519) (lf 15906726117)) (node (node (lf 10671579287) (lf 13422755912) (lf 10671579287) (lf 10671579287)) (lf 68723570860085) (lf 118211661586583) (lf 3178765))) (node (node (node (lf 630801) (lf 3318163) (lf 630801) (lf 630801)) (lf 216195324652584968) (lf 8412670172895966150788) (lf 53332689952801)) (node (node (lf 46730922074131) (lf 12080701492) (lf 46730922074131) (lf 46730922074131)) (lf 11745452199) (lf 129206375243971) (lf 1044962122311188646)) (node (node (lf 10404368998033204142098) (lf 126454038577176) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101167016493206) (lf 5704933443) (lf 13503516619794991923246)) (node (node (lf 1335331) (lf 128657222615126) (lf 1335331) (lf 1335331)) (lf 69823216705583) (lf 52233044189211) (lf 3162391))) (node (node (node (lf 647185) (lf 3219847) (lf 647185) (lf 647185)) (lf 58827831861283) (lf 127007083520195) (lf 7181459491)) (node (node (lf 99516339658901) (lf 15436144742) (lf 99516339658901) (lf 99516339658901)) (lf 1450153) (lf 6241755205) (lf 61030211084363)) (node (node (lf 2214830101) (lf 11275305000) (lf 2214830101) (lf 2214830101)) (lf 12416622761) (lf 14698569875) (lf 1908945)) (node (node (lf 12013887651) (lf 1032288) (lf 12013887651) (lf 12013887651)) (lf 1548473) (lf 999920078253867162) (lf 3162407))))))
set_option maxRecDepth 524288 in
private def p2457754 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x101c2f8837312360efc5c94ba187ca247a5cfc6770d912e7618b83ae9737118c5ba4b9781b62e5a5ccc11f15612e5e21585a4972b084453b4b93956e247a5c8c72b0d412a16542808c971f03a419b4b8d815e02b45c5c11f06f605525c4c68b0e412e1e036888f03ea08ba5c2c55b165d299e469888f0d1a299a5c1c30f17031a0c3c94b7f84220cea5bec55b0b652dee06d8b6a96f31d3c3c14b778ab616225bac74f0d912dce3a7879e96e319c45b7c72d0d452db630c879696d7156c2c54b69839e19a25b3c0b1015a0d9458f4b6584a61b8a5b1c2530dbd2d86276860496bf19c43514b5d8ea21b225adc63b0f3d2d6623686cc96af02c4056824d04dd2d563a886ca96a7181c2d34b4f88721a825a5c5650f491ebe3d7891704222d3c5a54b518e5a1e625a7c37312352d2e3d789170422246c102893f128e1cb43cc83b916952d362af856114812d2e187834496930c4c18a8022968f19c4397843d0d412d1606d83489687233c44580a301be039c5204b3f87720d12525c74f0db51ea643f87a89007292c04647af840a1ebc49d80b1015a1bb412682728f5f081449f8671167e246c105894b0ea2096446780b1015a028c36586c9047209cc37b892308d61e7c3d082d5036e02343e787af100608fa5a0c7110e1613dc2684b3f927e0dd433880b1015a09bc11c86cb0ea2252a59ec0e506692cee139874f04721b2a59cc6f712452cde3df8068966b0f942034b338ab62cc6074858a8f4f0db448b47a58f4e1e92597c46d0b612cb60748334965710ec3504ab98aee2ae2594c08d0ebe1f4c42f8876908f21f44234b27883a141c22f4b2583e20d4c1a44b238ae217fa590c379163f093413b45118a22143435c4b1d8ed6094436e4b1b86f20d6a583c48d160d2c662898458962f15e424586db0b961dac3b4812701412c56289845e96271a0c35e4b1186ce2c3e025813e8963171425885ca961b120c36d4ab18b9e2ac2585c24506bd2c261878348960f1da436d4b058e561ae2581c2390dc52b0645e872d11692aa611c835e8cbf2aa445c4001821a2304000836d06d6225444c865f11912aa654e88b48cbf2a7c556824d07ba197a416c08d07c61f4443a882c954708e4367406184561bcc35d40018002044408688c9005600a4013813f00c22aa444c406180c22224015802711020c3c556837307ba0d7c3d187a1159208e432481d50fde1e9c3e58aa3011a22e4166824d15812b46342879280030434460800106d600ac0148aa995220cdc44e8301157e0f941bc8363112a08e455440019182043444c8aad11920c3c1b9835f07ba00041b68895049a197e45c87a1153a1d4445a88bd04561bcc342873f0d750006086889911522ab446483dd00c222240148027000222043d1813f036a197c08a81d50fbe21f43f74aab8a3e2b42551c30f15460f741b1835d04720dd45554ab3805a00a45594b0186220f341a24adb86fe0bfc203465f805a00a401386310cbe197431b8591115a22942bb85c50b9617342318ada8fab21843dbc08d0f6e1f5257fc3dd15912bf61df839895f72a4444e4af98ac618cc2f24af78f1e1c8a57ac1730c092bce3c4858c95e3106c24846d78dae1e4a577c75b0f3d2bb631887a295d71d2403c4ae98e7e1e0a573c4550d712b961f283b095c719bc3644ae18cde1b3256fcabb11492afe1f28abe95bb093436e4adb8946228256cc4850db52b5e17280a095ab00a4013813e95a718fc3348ad18a421e7a567c41b0b3d1b463a886d08fcf21f43f34acd8f4614b43d04acb86220ec23f4c87f0fd12b2631d87a2958f1e7c16c83e2958b0f743d14ac38b6214ac3cf4ac184b6225255fc31706b92aee016802915752af622b80789577156c2c64ab98c9e139c3024ab7862e0ec255ac44b0b3d2ace30c859094ff2294016802914fd2ac62b785c6955f18dc3d14aad861e0dcc1ae4aab912a2aa6015802704c12a9e32885ca9547222444087a30f4214b45514aa584560d12551c75d01192a8617f8276953f0c3c1ba835e953b19bc016802b0d492a6e306879a953311ac3644a978cde1a9254ac883004a0c6c18c8022952721ec4014a9186062a3e0158029066d2a362428a7c951711542634a8988e616c429686c8950f121436f4a858f9e210643d8840950719dc3c54a8188c61b2253fc55d0b1929f62b785cd0b8d29ee18183bf066529e621d86a494ef19bc3514a7587ae01e2539c55d0f1529c635e86bb0a2a1d2c03c4a6f8d7a1aec28a845894d314f45344a6d852e1ca2535c6710e5a1c22534c2e90141299e347802294cb19c438843a58f220e942ff4a63885610a2530c6890f25297e4ad80e9131928b6516800e94bb036c2c54a5b81b60cda52cc1730bfd0fa61f483b094af118c2a04a5588761622529c68b0f2528fe0078213147d29462bf857d0045293e18e831f0045293639187290586142c03c4a4b8f9a292603487ab8f561f023d2c7a5001d291e34884e90e4d291634886930045290e0758a41801e28fe03487a510fa1efa51ec7cb10fa213251dc6cd13ed28e618883cd076128de3c78a22946b14ec2e08658946712142e14a31887626da517c4e3085128b604687a910fe1f32515c7cd011928a6210841d0e41289e2bc857b0045289612386de9447093436f4a218206169250fc031019a063c0ba808f00f1) (q (ReplayFast.packedGroup 6 0x11c2494491808e124222ec03508b9016602080588aaf02cc2ab41078062041a084c0310211042e018810a80ab010402a40578082015a0eec0af03b929a60238a68946b071c51a4129808604a222cc03508b108de019823684af011412b445f806a117a22dc03508b5118601a8460846b00cc11a4231806608c2119c033046508be019822e987702bc61d4c578062315a604c50718112c9e01a8b26992b0c5c6164a2787ca289a649c05302a9324627385fc991f139c3934c8d89ce1502638c05302ad1f3642384d08f8331d43ab808d0f9a21fc3e08c710e6a1ccc0344c8b889210a2644c4530d81321e0e183b0990b158c4e24c8381ba04e2640c7410e8601e263fc28f075d31f60c3879a8f971f2c0464c7b85760a6a527c46d149d31e624e85b6973f11b45cf4c77895212ac205844298eb187c639c3c70f3531c63cc8797078e0f1430e806898df19043d14c6d81ca0f1c19a4c6b830e0cd23e3c06910be1f1a634c6430ac616c2633c7850d41319630689c698c710ac25047a98f52003a3d5c0690f562042630c66f0d921e2c20a847495ef2bdc1d74c5f80d210fc3e1883790f620da62ec3b9075d316e06d8334906b21fc41a4c5988c616da62bc0cd031e042a62ac1f30469314e029814c98a307ec0fc83ae989f1e3c342868905360eba626c4630db5312e30687969893181c3324c47856e0eba622c2df076d28f62a58a3d0119310e14b83ae988318c43cf4c3f840a0cca61ec5770f2530ee0dc818d03b9293e52786c897e3150c25f4a27944e2742522c4870b85289e52289c506f20c5c1ad8239049a273447589d5114e09145138bf10d9619bc33b89cb15a2273a61cc4e508512fc64758379062e0d6c55f8125114e0914513824d139a1d445f889ce948b29144ea4c378ac6271a522c379062e0d6c12689cd04722afc0868a45136211b43668a4f8f0a16d2522c8a7124e23ac18b8379157e0d6c1248245149e1d3c12689cd0ea2273c17f8c37130e16ac08686f7148a25544e485d706d618ec2db84631872073409e86690092150c2624c39924e229c20383b907a20f3c4e9879900f21cac2aa8782948b1bdc18b8379157e0d6c124824505fe30dc08b8053183a008c5228279014211ec526855309820a3c2248234986f0f3451c8407075e034c0df818d051e29140508c3700f21d043904a4f86f20c5c1ad824d139a09145274aa586f20c5c1e68aa4949f0c5c1ad823911d6229c3cf8643138e1b2c3368a4e986f136c272807900460f440b383b0986b114c35c4c33847204341b04a4d876e0ebc0c88a4c98630f342034aeb8e962baa41ec87d107930be35186a70ce610fa616c24d06b530ae1298362985311b42db4bf58c3e2fd43cd4b638d1e2d8a613c48f0a62309629e878298470fc45344c2187fe0fdc1ad4c1f86920d140cd8108983b0fb408d835c94df29bc01a86bc983719bc5954c19843e1aea60bc55d16612b5e0228ad6982b15742c44c138aba2952539c67714e530460e285ca981f19bc3388a0a981b084435147cb90fa1f2a605c3030f15302620e84ec980f18cc2d84c05806200d42d347bf92961efc4994bd78dd62f5a3dfc947126e1e9c051888b0c0e18ec3cd87970cc619945ad8ac903020ad4396873715560b64034875f0f7e21c643e887098071bac2634c0186060cca5ffc75116b52ff649f8bfb8e5a1e5a5fcc2390d992ebe05980ad08c611b45d74bed861e0d1a5e7c31706c52d2644788d316912ba605980b10ec62ba2528c3170f25293e52887928f4f250c3d3892a9467173451947a7949e252c4a38bbd00d601bc303862f0f360ee43cb872b06ca15dc05980b1015e101c1ee83e50f42247c3a78ba90f06246c1878bcf068e24ec08186ed0f4e244a527c9470c0e252c3cd83b90f2e1cac5de857700d601bc3178a4f12762f3c48d8ba9123e0c5c1f283b1075e05cc3c9809100da223c4698bec979f02c4057809100da223c469830f06e6101c1a383dd01fa1e843a78751127e29145e74a4f8c0e252c3cd83b90f2e1cac5de8577172602cc05880af149e247c5d4891b061e0dcc203834707ba036c2cc81030f42171451989130e9e0434491813b0f06012c5fbc6ed122d293e3958bbd062e0f9452783b1126e17d40b9872d17ae299c49f87750e41293e44788d30d061b943c986b9089e293a5fac1810cc92fce07e8346979f1e4c390872309d207fc5e74bf1948a1e4a5f7c71f076d2fb61008a4505352fae047806b17d30c6c0ba4be784722c6a5f2c74f0e452f8e44788d316921e4a5f0c385080d2f7e108833697bb02cc05688d301261314263844709292f6e49d8751127d2f660a7891297af02cc058872b0e5a1e0c3b1893e97ab0fdc1a24bd38096129a5e8c3dd06b52a2e05980ad15152f3e5278298979b024c037802103e613ac3934bcb8de22b9a5e4c6370f3d2f1e2b785c28f9f1f3c0464bc588da16d25e1c6e50d712f06086814c977f19fc3c54bbd80d601bc3164bbb811a1f4443a87e502252ee63798916976f02343e888750fe6074a5dac5630b652ece187879297631d443cf4b6786da2d9c48b4a338ade28ca5b0c01f02e62d825d7c4bf12452eb608685b6975715643c94ba9877e1e6a5d3c6f7122d2e961dc879a97470ee42034b93928e252c3188607016202bc049808f0f461e6c1ee83b90cae) (ReplayFast.packedGroup 6 0x171424584870cae026c12b4c178c12305a6a2c55f0ac21e926a1c6171a3935062ae860914a934fe695878b1a7b15ac3d64d3b842219bc5ca8aef1a731a94515850114912e5e19b80db0b462e5c30387850bc934de39e806910dd11e620584789a6b09fc0f74d3387c21e8a698c93911fa200a5cbc6a5172e0cda697c56f0b9e34b608f85c49a5719f42b4878a9a53074c3354d27847a08ec5164d25839e1f2c4194d23976227da690c7511791347e3058d1d8a92198a68dca33151a2b6429f81c70cad346635e86b9058208ba68bc5110aad345608f835c9a270eec10683329a23099413181e10481292e3cf84631495343e304858a9a0707c45b186dd0e0f14f424746818ae6113c214415b86d22a443d183df07c21e7c3c285b10b6633fc01f84170d8a14ac0ad87cf040e1a043d687071a0534363518a2b0e5e2922685c3e107be200a684c78f06b9341607787b10fb91eae3d582ee8c1f1f6c3e1415b836633fc01f83df0f3e14ac3e287cb0fba1fcc30785e50cca056c682460f8606183c3058b3707760ce460080b706ce03ba683c52b165134161c681d306ce3002681c0bf0bd5340643b875e950b00fc1ef879f0a562a1423b4cff8156029c334492f925e006c00b801910b133c6678815c99fb0c6412b4cfb83a61ed43f94cf988ee003c4224cf78c2e33d621e858899e71fbc0e94cf18fd228aa677c66515a6185c4014ceb99d633b44f3864313b133b631b863b13ad33ae4ff89e50c6627ca674c2890e49339e2d2841b0b8d33964fd860d13dd338e299853b0989338614b8a4c99bf04141ec834699bb0db4025826499b727fc30689f299b3024c047865699af06f40ee4cd595d601e422b86be99a70b8c173820284a309443714cd1852e32043914ccf99021c82666c44f002a332c2d28b930c56176457586f10d71332e2d185a7088e1762664c09f0a6e331e39488e70531331637586da998714ec29b84289983011c02185c6997f14ec24a4b558cee2d5265ec9f90c1a27b265bccb71977285c3968a089973070c0ba4cb7942e32c45044cb5981e1cb43504cb390fe2194658c6710d4132be04d8658995b00cc01883488cab1a4c18987928ca7195404e86529957026404a865899531dd43bc8720994f15cc3488792994b071c0944ca38d1a1b6a64bc347069a0c4c1184059815a016250fc5710d0a113c27485a70e42239c3018745143d237e46f8c970f2d328664e862d0b3d327e01a844f162d32762d2819d0b3d326e18a85750f2523ee5c9862911f53266092835c992f1e641df898d0c1a262a62ac8590c1a22ba47bc01d062a23da58bc043008a0d82487c07502e9242e02380450dc5241e0fc835a819f1e4c2d1859f0602033c06d844f066a0c6443d49038d7e238e0f988e291ff084453d48fb8bde18ac473807891ef03f4479c349068e0afc11848ef834e1f2a46fc8df0f2d23ae274842891cf1c8415d872891c70adc11748df934618344d048db841e29da46bc68d162d008e455802291a7229c46d48d1918e235a457c8b311a5223e46188d09107232c441487f917e21fa43ec8a310f921ee44d887a90eb224c43a4869917621a2432c8b710c9218e44b886290bf227c42f4859915e2162050c88f0141215e447885690ab223442a4041805e010201bc885006d20c60128830910f00cc62a4059805e016202ac02f00a9015e0178056809f0294027404d814a0132028c0a500a1013e01c804e809b00e4026405180720142050c8870141006e00d80a0803300640504017802e0282011c8ef0045236e475802291af242c01148d391ee008a468c9070045220e487802290ff240c011487d91ce008a43dc8df004521d646b802290d323fc011486591f6008a431c8db0045217e471802290b323cc011485791a6008a42ac8d10045025e04b8022812b02540114047808e008a022c045004501060208022806f00dc01148319106008a04cc0990045010e021802280d320c4034400f9062003a046c85f01191ece42f87b290a3217c42847f590be1fd23e2c8750f891ed643a87b48f6321d43d8484390ea210a41cc87510711a0643d86808f5b21ec3d6481f90f6207a3fdc87b0ff51f8e43d87e28fb721ec3ed47bd90f61ef23e9c87f0fa51f2643f87c8909321fc434482b90fe2122404c87f10111fe643f87f88fb321fc3ec47d190fa1f4240cc87d1055201e43e88068fff21f43ff47df90fa1f7a340c8630d01205e43286808adb21642b647d390ae15b23e8c8550ad90c3640c830c8f93205c186408d8fa602323e2c7d1011901a63e480688f871f0c03447b58f8a01a2007c7b5001d1ece3d9800e8f631ec400747ad8f5a003a536c69314d92c5e00d8b16984f011c6134b618afe2d825e6c1f717992c9618c8b248da319dc3684c23808e308a615c319185530761bd8c1c963b1a3c58e42ef81520bba0e9c0a703a5075605381d481df00a407740f1805203c210cc02b043108560158214842f00ac10b411580760452089c03b022508fe01e823e848300f41204475807e11d223cc03f08f111de01f8476888300b4220443f805a10fa221c02d0885013e013804e809b009c026454d815615322a5c0ab0a950146013805081db00a40764c55856e3152574c6e515d12bc60238af0963300d458c4b15806a2c5224ac0470929123e023848e8927))) (q (ReplayFast.packedGroup 6 0xa401380010275320e1ef83e1060618fc31d865d0f8a28ac56a87ed0fca2924154839d02be36846414ddb88aa1b026ecc11f02a52a565d48607152a375e18183bf124a35742b88935014a02ac19a80db0b4e10ac22a8dd58956248254ac303151e2a545d4861d077e1e6463a83df07c217741818dd50076001c01c8d131b9604f43e3839d0cba20343cf8701050537562ee8dc79752187463a83df07c20c0c1df8c011a26372c1038a490f8e0e74515880d0c7e0a0c3e0879e952b2ea430e8c751b8e2a5446a8891193f0f7c1f08c9e9b8f0c0c31d8dd5151e371a6eac03f007616da6e3cba90c3a31d46e34dd388aa167a6e8cc011a26373e1038a409b8f18ec1ef83e11b8d37162b380bf0b652a565d4861d18ea0f7c1f08a95115223b464fcd13149228ac31f87f0952b2ea430383dd077e15dc54a8dc511d235741bd85cf023e23e41ae83190636327c2cf4a95914a35742e7837b023e22d41ae8a951b9b113c2cf4dcb8606344c19a87b5017237263f6815e9b8b0f841ef8c75175218746e28dc78fe2344c5244dc1801200342b647f18fe237045154dc587be0f84318863f1a5e28ac4e88d4d1491370e3f687e70f8a1fbc31f8dc19556074c3344dbf835219926d3c97506060efc4fd83691aba27d43cc83970f421cac380827b0e9e369c39189f8958719245614dbd8c922bba6ddc36906060efc5d487991a9a30046b483350a06081c0718585166e1f0c3d6878b0fce201c33e815f05060e726dcc619175135ee31f8d7a88631f2c2188a2a81c31f2c5158d4f1b46162c2c4843d086a2cdc07087a89b6f10ec2534db58dd62b626d9cda30b1136c63378a789b5f17446964dad8f9628ac6a78dad1b46162a6d6c0e701be10c659b84310f5136ae33a86730f5136a631d8b7c9b4f1a0c34289f71b4b1d444fc4da38abe15843d44da1817e04526cfc1f90531360e6898d69040e361c6c183e107be1e746774d9d81d6038c59b87c30f4a1ef411d804f04c1366e2ad89e49b330c6418d88829b2f047c6c94d958aee360412985cb0c9e2c0a6c9c5d1090a171a6c0c253091a2c0a6bec43b0b1933be6be81d319dd096e181833701d2038c6898d69151e1e843d186410c7e362c6c087cb14561ee43f7880f166e1fa46a781d302be19ac1cf854903d2013c177825a9b2300e401e82609b1f029405482649b1b10ec2c4878514f1362e16682d704b9205e169880288231e2c2c68411102d361e3d1863f0c821e846b4820700560c0c6c3820d040e084401583030c2e353c6a487c714561e2c3ac875d05a6205c2088397066216326c3cd7f1b0e157c2c48d8988221e2a6c3c7b10f5a1fb43e7815f05a60e7a6c2c7cb14562cdc6a7843d0b21360e6b4879f0f42190431f83df1b031f2c3e78a2b166e353c21887ad1aff1584071858a8863157c21885889afb1fbc3f887cb1a9e35ee5558662893312643344d79887616426bbc693051a1c8a6b4c303077a03ac19a44a58e9e337402582cd04c228ac11c8a490dc610e42a4846309492c0e00d80170089132e4e9897f14322c0c31d863f0c8218c46a683030996278c4bf8a1906d2274c6bb87d3866e1d3c4f189d30ae21774697896501ba1f4c50a86850f260c6418d88d109d21cfc39047d393c6251448489d30eb235a4515800d0cfe1f4c3c54d7792fe28641b482051aeb081c2b8897f1aea35a66978965128a24243a88759141e1f2c0468a33101e20144e082ef0482354e02582628997278c4bf8a1913a60da46a685dd118a251448483030f420f7c51587cb011a34bc407880512ca354c1998335040e03740728d690f522924265867d0f161c2420a850309fa1b24177866b048235ce09982629aa7278c4e98d2f12ca251448487a107be28ac1ee897f143235341b48571118a0c0c2ee83bd071a0e2c5248d73066e03746a98a150d0a1e4c18c831b11a2102427486810f521f4c245878b0cf6283a6a9cc610cfa354a6b9c571060608141988d731aeb2854342879306320c6c468844f1ad935ce46288c7128a242463087850cfa19dc6a98a0f016a032408685cb1856122c0234c618e1613dc3884b038c76278c31f86410c6225fc50c857106d23534462894512120c0c50382111aba0ef4630874f1a1a34e450a8a0f0d161e4c51989c11a5e0c6418d896511a2012c2458b0304c131864f1894512121e841ef87cb0f6e203c4228d2f05de259466e89c118c228cc5074d698fd22024141839d0172057a6b1c9d30ae223144a289090bba1d5c6b18a2b0f9618ac52487ef1ad135c63a7857112fe251c4638205066e036c6b88a150d0a238c394872309c21d1c35b80790c56169a6b8c74f128a24243a88757141e1f2c3728683101e1b741778d6f847209726afc6830e7e357a6b6c73f0d7d359e6b389d29ad71d3c46387511ac6283c07d86830dca1b7435e8253089e01126b4c5a71acf10ac22a86271382074c2a48d65809612aa6b1c947118e1d445078aeb1ac31a0c6afc6e50d7534e6108866f172a1d7469c4d0d8ce21d646864d5d842230026adc2110d4d189e46289450cca19a427d806910ba189a6acc53718110e561ca85e49aaf21342a54d558e9e31026a9c67f0f5228ac1ef87590f4135463b186da9a9f186c30b8a489a9b0da4689c3031a25352e19b85878f0a161c3524d49840e08345a64d478b8e) (q (ReplayFast.packedGroup 6 0x351e2e78d46993f0da43d183df07c20ef464f860b0cca35ec5db4d878cd213ec3324d4f8096385a689c2550dc5343608787a90aca1e2c20b85b0950b093c1ad415b99fe1e8c1f0879f0606158c3c585b102b619cc3628a8499e7063c066810699df385c68543bd8f460f7c1f08303077a096c6798334899718dc0418581099627c223cc04b095211e42554a919a5e2562208cd2f12510b4e077833684b70c0c169418b84223432041c08313f902163738ad88107020c0c5897f1a26274c60b8e1f13de186c30b8084831718dc4f840838316020c4bf825b13a6186c30b8a19010b03a41b387a307be0f843cf83031a9a2a4419b8cff0422081c70e87c7010a2bbc3ab8d490821096e12d89d285a70ef4635425b8c3628643d183df07c20da46a68a9119fe33ba041c607060618c4320863f0c76020c48a889511b225f44b789710aee17f42ff815918ae0b4c4a6836b01d20cd41dd8d4f1c32096c3d042d38c7625c444b89170c62361a12dc39f07320a9c1698d4f1455020e12d89d306ce19740748083014a04fa041c5dd0105096e12d89d29b0f15dc08f85c51b0e172a12dc65b0c7618c43038e2304b6029448889290aee047c2e285cb0ba2389623184a91241388e461894312c627842bb811f0bfa17fc2e285cb18ae361e2e884230a6a0164248811f06f605341fe8d6884b718ec31f86310c0e17741b48d4d1522353c12d83dd1c32221446a88ed06f615dc08f85fd06ba172c18c831b0846011a0c5c18b1b0e25fc4e98e1f8f460f7c1f08e1f1431388610383369c3f360c6bd8e1c9b0f25fc6c389d2967b0c0c1de8b3c9b0f17746c180839c3e286407483670c7e19041818e1d0106361c19b4e1f87be18fc3208a191c3b03a41b383031a9a2a4419b82071b5a00ec01c813a831725fc0c58d1393a633fc6898a189ad315dc08f835d06c230ac18d8255162e36542458aa69a271e8c1ef83e106d235346b48a9119df2424677418b93a6062c6c18d128317062c6c1c0ab014e19aa689c5dd1432096e1b48a9112120da46c1825a8317344c31d8d6912c6062c4f04d6986d235a20c5c57701d60ef41ee8631023e17142e8805906f615dc08f85cb02f20d7418c831b021605340e6818b02b2181421188d09a27387468983691431387631d89e31c3a00b401485909c3b24241ef863f0c8218c470c87cb14921fbc0e9866b0a9225942bb811f0b8a17444e04e1b87821e6415483969c330f841ef8a2a9c2f2aac29584a89c2b1ce446d4e1387d637e2708c7a307be0f843cd87970cc635ec1e084fd1005033e1b685711232237444c83df145629241e087990e721cd415782b3131e264c66e8685130a17340674bc197822642707c3c10f35155e28285569c1b1e6c3cb83c1078634a26fcc91b002e006c00c887a9ae7186451587cb011a36b4524880f10ee0024006873309fa1404177875f0cd616446938d729a5335ec3e58cfb0fde13f46944d478ade047c1b0835d06320c6c6a38b1698cb18646324dd199ca2ea246fce0312e5177e46f89e7077e0c0c5d483990bbe1e8a695c68315cd237e1df8c01040e0c0c19a8d131aba279c49888b111ea0e1c46f8ba90a0618543e3880d10da37e46e88d2b0e75370e456892d1b8533ce67f8d7b0cca1f2c0bf8cf29c17380c6e34e098ade1692703c37b1a29371e49688f1115a371a702cdb9138e380e3068ba89b9706b405f815e834b2ea41df8303066a036c68989d51aba282463a89491192181c30e85a70f8611543ed83991386372c05c81ad034a03bc025813c9c030b2c1314dff8a8e11a42544dfd836606a409e4639836e18e45154dfb877e2ea463a87990c0e18741df89d51aba28241818949121a23246008d13066a081c3e187c701b61f6c40685a7085611544e18df901de374402584a7082e10543c54df9817202f41ce878b05a237726fbc6250f6a216a6fac3bf126222c41818ba90f3231ac281862510ba35340344df38032218a6f2c36b1bca253240bc3bf17521e6430e830318020e5c3d082b3102d37c600c888e9bbf377c4b14def9222375e086813c95ab17745d486071bae1e8c5d486310c7619746e18ad5115234bc4484ded8c1e03ba6f5c925114a17744e883691b870c0c1df8ba918ea0e643d1861d0c82372a68ec61d1a391fc64a68de5077e2ea43cc861d0fe21e7a558c5cf15611fc63958c75129a379446c8897112a245c48a874f0f8225ec6e189710fe22924151873912ee1a14390872309c2238c03c86bb03b6040437286f112f201644b68bc1978230a26f4c52b1bcf16dc2d880c302253796318863b1a5e25c2641c8d9112a24541ef83e106060efc6f28ba918ea1e6460083350c3a0acc06e8c830f6a2cdc3e3879f0fda201c43687c102be1cec1ce820b0505379646c8895122a0efc5d48c750f32300430e82b319f5378e05b85670b6533ee5248cfb145537863a88a0c9563047c1ae8ab106c20c6418d859f083601126e1cd2f023e1944327835d06c21e3c18c872305be2c0a50fc9631bbe15c44a08905128623041ef83e107ba177418183bf070e2fd43f88ba90f321e7c6e186070c3a1cac3a787c11492284c1548739073a28140ac815f0d0a287c5918603016a1c8c29b888f03f20a4c1b0811b0031377e318863b1a5e278267dc63f1af62aac30e8cfb0cd1377638282829b43) (ReplayFast.packedGroup 6 0x265448c88dd123622644c6896907c20f7c06786310c6e18fc31d879d131638643e587cf131215dc3fc880f15262a8c4a7805506da1eac4c2804b10f23374688826319962b64337821907820acc3cc4ad980961b2423184670b96349c086830b027602f43c5487985de0abc3f7c3c10f311eae4b4891911ba2264221899119961eac4c386191c1e36b23d5c5cd178e118c364866f0cee263c4c986f10e7e1fba221c91b0dd6121446b8b630b96049443d40cf87be0f841ee89951232237448d8899113626344b487ab092e01645fa8e110f3e347430386190c1a1d3c4c3898b0ae2033c4a78cfb06f60a8c1e08ab10f32262439587350e72264c4c786850e46238c35d8cd50dca04040ed8bc0819f226448c88dd17ea3844306898b0c32261c3038d1d0f3e0f840258d4f019e386443c8d0b131220d41e0846d0f3216c425387390aca110a3d5c9690f3e26141ef83e1132a246446e8899131a1eac1b6894f17ea3844303861d0c32183467d898713160f042e985710f32374c39c898e90f32fd4708861d10f11eae4c283df07c20f7448c88dd131a1eac4a7837b15b21d6c3e587cf0f72203c3f1804f1a0a34ae131826105560bba682c94f04721b1c1b0811f1bce262256cc94f130a0f7c1f0891911ba22644c88ad90f961f3c3dc880f1526013c68882ef00c6019c43c4ad98dd61d3c48d889b0a361d5c4c9868b0dba3314129825508fe242c581831b18391eae48c88dd11322fd4708861d0c32261c3d587510eb6264c68583c10f321cac39c898f0de21a1457347ab9132246446e8bf51c2218743a783df13221bac43c8ad30eae14ac68289930d162b6436e8989047216dc098826105561eaa43cc3df07c21edc685887907821d7c686c7350f3134163a78ad30eae14ac4c9868b15b21b744c482390b6e04c41314cef823e33bc24685ca99df246c44d837b1ad20fb47094aa38aee18c448d889b07ba1e741bd811f1ad2172c1b0899108c62a8a66dc5771b5d33360d28996999719ec11d86ca9943107464fc50708b5320e3738d2a834b020c641898114362ea44ff83691b72275466d860d0ae237ec0d24c83810628725cbc465118d2b566f18d04952b036c2d34a818ade17342cf41ed83da377251ac0db02a5287e2b7857119d5237e22a85a4918f15942d84817877e2ea463a87990c3a1ce459b47f18ab616c23f7c4550d72130c3368a808fa732e430145df9c3a17f2041c0830bbe1f4c4e88db913f51f4e2ef80830fa637423efc73f0d711f4e2ef808312fa1f4c1b3836513f6377c50f87a28fa727ec3e98db913a11f4e4fd897d0fa6380c4f746278f5238622efc0830c4e23d4458893112ea0da42ef85dd0fbe27246d383e107be36ea3efc58106d217746fa46278106189c1b487df1b7225ba3efc62706d2020c46f83691bca0dac1b287a307be0f841ee87f08c4f020c31388df11b2225448a85dd19061e8c566864118ea205a313c0831b72189c3ef8e031bd6271a3efce051b722a52313c0830c4e18dc3e98dc71b851f4e2c08a9515a9189e2c087a3152a382a265c57f094b0c6c3c94083810627f21dec31903171a4c3c9415b86322982042c5e509ea17aa041ca190996020c2c08909128a23144bf808512ca0dec0c58d2f13c6327c0ad418b92ca25fc46387a307ba351c4b28947118e1e7c3a787a307ba16042ee857102b6278c08f8ab11ad20d7431585ef141e1e3c66787511429056e1b4894512121e8c1ef83e10f3e35341de862703a61fbc3ef8de90f9502164bf8369118a251448484cb010616046a68b3d094a062c4f887d302b602144f147d38f3e1e8c0258d1f19dd062e4bf8369167a35343d183df07c20c0c51a89e312fe0da4462894512121e7c2c0818b141e2bbc69d8a070fa635c46ba418b8ae225fc1b488c5118e2514484874f0b02333450a8d6b0316281c6b88d62946b25fc1b48b3d0b0235342ee8627118a251448487a307be0f843cf830319960da459e8947118a231c4a289090e9e0f841818a35142a1d5c0c58e19140e1b9434186db08c616dc0968e211a1928d62b8868b0f260c6c18c890b09d217f43158cce894b25fc2658083146a194c042c56f13e20da459e8d4d118a251448487a307be0f840428a0f15de34ec70c8a07149213c468f89c10b9a1154650408586d22cf46a688c5128a24243cf874f0f460f842528a150eae062c70c8a0714921a0c0428d1f138112962b78369167a3534462894512121e7c3a787a307c20c0c3458d67140e08446ae838d172e17344e0804b1c2e12926b3c68b0e7e1b9404286b90db62704215846317a528d64bf8369167a353426588c5128a24243cf87a307be0f840418581060617742b88a350ca2193c6658947118a231c4a289090e9e333450a818b140e1b9434186dd04a609545814ccd8d161e4c18d8319121613a42458ca9194528d62ee897f06d22cf46a6812b099623144a289090f460f7c1f0879f010616041818a351997283c57787511a7638643e28a15140e29243f9873f0d0a359c6b886be946b15c41b48947118a231c4a289090e9e332c50a8d6b0316281c3728683199a1b7436d825304aa14ec6558a3516060c6c0e180d883171d5c0c54d6b81b60cdc10282111ad6281a665c571118e1a2c47d879306360c6446884e9199633cc3014d479a8e194a70ec1c30c05)))) (q (q (ReplayFast.packedGroup 6 0x15325f8c7371bed230e32187a2806b158c31985b2805f005400980111186234c4478365195a21ec1b5889306d2225c29188b7005e00cc75e88690cde0bfc13782390d9a00d42e985cf114611b445540358a4622dc00a80130022230c469888f1d7a21a41b28cad10f60da444b866f005e00cc1b5889305fe09bc11c86cd08c622cc01a803102ae37646f281cd1156181c236866b17e221f275ec365002a004c008888f195a21ec1b4889706d6224c7258c2d1c7f0f9444f88b30026004400a887b1c7e0692461cebd11853afe30c8b76995b392c6564ebd91663af44498ebf06ca004c00880150066392c018834310f60da444b8e3f1d861e24192858b1d8b18644684e3f9c7e392c0388015002600441ee83e507d6232c0ba80a10f462b243d086370046216408f8ab906be22fc126875110d13b0e29188b71c9600540098011185a0d74434811f0cde22ac760c55b0f153afe1dc80150026004475c88d09d7b0d947258031002a004c008803306d6226c1a188d11d770ee475cc6190f353ade1a4889a9d6b156c2da4eb38bfa14fc3904eb1835206ac3d14eaf86f63ab608f8abe9d270b9412b4523918600d401985231d2539be11c83629adb0c1c3c54d3f84ae0d8a291c0150026004475688631cde00d40198eaf10f63ac46658d6d0cda1a1436486cb117e148c36086f11146119c2358d3f07ba1e844654d3f8472004c00880151d5e21ec725888d110a00941ad836306f6043443a804b027604f406e8d27039e22ca291c0150026004439588d10f2e1e641df8709078a0f1c29184131a7d35b600a801300223ab44318eaf10f63ac4665803500661afc35e8d6d0e561bc445f88d1114619dc3cb8799077e1b243658709078a0f1c233846b1a7f13d469f4eb1806a00cc75886bf0ef21af2758c685117e1d444654eaf9c9600c40198373069139be725836506d239ba756c3790de6393a69fc88d110a00943e18b37100e211c167871109a21eb41838d3e9d57140c3314ea98a3a153228fc66b0a3e152a6b6c035006635b2753c6110f35183e30780ec9d4b1574308858a9c13173c7044ea3852a0eda750c5290d913a7e16f87229d3b0a543944e9b85360ed26e7c20d1b9d3a6632484690b613a5e33987ac996722dc00a8013002222fc3968cb29d2b1d5c3e54e9391761b945894e918022004c00a88d09d1f1cdc6ad8e8d89fe1e5a745c0b902b93a2619885869d0f15c42d34e858c6e1e8c2f283dd02b20ec2741c0e9111a0094598858d031213fc740c3cb0f6a209a1f9c34907e60d2a73fc5271cfb10342684e7b974a0ec273cc63d1b7d39de4598015002600446dc8ba911a639d63038c55180b15c46024e738f6a209c1e44e718b9617342484e6f995a226a736c3cd075d39ae00a80130022181c2fe8c5498df0f846374e69831206145b54e67877e1e62730c24907d60d82725c0150026004446888b31cc21e6c18b889f077e392a72acd7b0f3e1e8c4468885004a1e7416c8bf51caa1992732c4e70141398e14a87229cc31e4400a80130022181c30c8c0511a5396e72d87969cbf1a742c64e5d8ec636d272dc78b0d32162272cc3370d3e164272bc54b03a219aa72ac1a91005393e01780331c9d394e6a287f70429394633986750f493766018802f1bb1393e17f82789c9b19bc3504e4b861e226a724c6cd0222349a723c43d1c8b10d45204e438992178a720c5370c0538fe018802f03b2046c0a64b5f84262d7a67cc78b0b6a16cc1838305081614a467c47478e8e1d1403c4e3d82060d1a3a6c07500e61d3271dc4250a62125271cc47108e628b271bc16b0c0538d6074858c9c67106c24a4e3187620ae41db42cf859e07a41404e2f84561aea716c66d0f1a37543504e2b8d4638a63c383329c4f13cc21f4e239266006400b88ae947f082c51f4d518d16354270fc3c50e721e6270ec675060a1e2a709c03f1492382a707c3bf066938361c08b009c1714a40db8a2a9c0b159423285b49bf703741838334957b168c2d2819f157929d666f8a74998f1e3c6634df58032006c021462788ca11a43134deb8c8a2bba6aec3691ab937a63b186dc9bcb00c401a85a89bbb181c5d44dd58856167a6e8c4571785371e05580a51ba9370e1778d109b7715742f24da78196041a6bac2411ae70bbc12e42a583c60a941414d7183ce085a6b5c0e9027535a61cb87010f41359e2ad896e9ac712bc20d845a8fab1f543264d4d8856036c2c64d47807200f447c821104c134ee6c78211126934a601f803b0b6934161328cef84c20b241774ccd80d2214a5e0c7f303a92b662368aa38d921e142d84a858c3e21e61e1879a8f570c645424443906e1f0a10ccbf51a3a2cda067cccd034a26644c68969132a033c10c86310c6e190431f863b131626242bb8443130a1e8431d89890c6e262c31f86410c62246446e88990f561d443ae8a2b0f96212440788791546253c69789870c323832551c36d0096337413186c7094e12a427c865b0f361e5c1e0869f0e751eae2bb891911ba26443d58cef129d1eae1b6804b0f560b3416b82628f571f2c3e7880f152621e46884443932a26343d0874f1232237444c8969088626443a8875d13261eac4c386190f361e5c1e083c31a520db46b947ab8b9a2f1c2e2847d09020494093887b1bf2093c17b83eb05260baa10cc7a3019f) (q (ReplayFast.packedGroup 6 0x24ba008c01114e933460088df48e8f00443a34abd80222af2558c0111561333e0088d80960700445814cc180223652656c01119a932ae0088cd0992b004467040978022025a640c011195531560088cce91f7004447d409580220252021c01100852c5e0088b168133004404c40458022011260fc0111981011e0088046921700444854aeb80222baa526c0111499301e0088c8094e3004460f4a41802229c203cc01100f128fe0cf81930765232e28a845a917f190c3cf48bb8ba6053a45bc19102e922ae15b8298913706640ee4893887a10d451f44d588e2106626a84188a4719bc4428523111a224a291ca7711b6148a449cd27145609741578a48911b08f46c586ca910b083c291c20914810d0e1bc83e5192902861058305066d01c61bc8360806303a444b402f824e0d72008c03100220dec44940258d161dbc7314011806200441b9889a80230d0c0084015837e04a2009c6ed15b9004600880150026148c45b8071117600c4017888d110a00941bc88630422028419d833301ca1e1c3c486a30d4a140459b8ec31d8e21f47488b5110fe1a2c3b186eb1b6a1b74455823919f204bc13040a1805e005400980110062223c29188b706f2218c10888bf111a0094050833701ca037446587850d461a94280840f180b29243e18811106e10fc0258cef19b9232e748802f002a004c00880310a4622dc1bc8863042201c445d888d110a009447f885f07ca232c35186750ce63a3c52048cb802200540098523116e23fc42f83b91c961cac3ca872d10fe0ec41d787630d16056414a8721099217a442c81711cc902861dc8015002600440188523116e0de4431821100e222ec725888d004a1e1c3c483030d461a9442f850107ca3a443ca872d078e21fc1d883af166e1d8c3458159052a3b0c763840d10fa17a46628859090605c405048bf8a4622dc018802f002a004c00880e906f2218c108833706761e1c3c483030d46162c15a87951d0522ce23688a78ac6301a221c4910b950b4e21d8bd280e31b0c0188e4b00e20054009801106e60de4221802305a6033c42f83e5114e05dc1d888d1077231543cd48a79c96004c04d81271a7d192632387a285a73a440088015002600c41b9887b06f2218c29188b7005e23fc42f83e50cde3034396887f0886008c465837b10ea08441a18577152e140472583ff11660ebc1d8829502e2028428d864f09ce0b4c73586411ca9110e4658523116e0054009801100620dcc43d837b10ea0de443182110cde00bc6068dbd0c922a5c280888d004a0b4c1a181111d6230a42db8b7d027211c421f80e50885192600a8013002200c41b9802f06f20dec43a86490c960b4e29188b7002a004c008866f10f6218c606888d110a033c1a182d30d961e8444fc23d10590d0e29188b7002a004c00888be85a72234442875d145621243a88523116e084454b8501004a34e439e82cd878e039419d403191960b4c01886f71c9d00c600a8013002200c44314033980a095a018ce91005e392c00a80130022227c42f83e506b608e4018887b059a22ca018ce4b006200cc1e68342859b148c45b888d004a08447478e1f18ea09743e3881505de0b3416587a091471864599489f9d22148c45b802f11fe32b444d42d38a4622dc00a80130022228c16988a70876227c4558b771d8a22ca44fc8a305a6229c00a80130022227c6ec887511660054009801111a2148c45b8e4b0062005400980110066186475d8d79068603a443d489f85a6392c44f835d1967047c2ed4c0585ce3a7a44fc523116e228c453843b002a004c008807107ca0fac1f68175014223442918015002600446598ab910b2157424dc6110b110b4e24d801500260044656887b05a630141f2889f1cee2342602c0150022004c7668e4b00e20d7409381dd11a20054009801117e20ee473a879a97e31e0420342d3995a392c5f882d3021a38fc1ae42d397e200540098011115632b443d88a3119638140958581005e148c45b888d110a005400980250022234470f88b30c7631d42d982191a3a1ed43c485670f4a1f7410582d297e3005400980111156392c43a8ecb17e204340948359037e377446888cb1d7a216460286071cf537760098011002a32b443d889f1196005400980111d7a21646028ddd11a13af62b18ebc97e300540098011195a21ec2c0802f0a4622dc725888d004a2afc1ae889f07ba2cf446588c31592234470f83bf0f362fc47334ecb9c96004475bc35b06be0fb4094489784222f7c3c38a788937126c72788968937392c01880331d6e228c0178523116e0054009801104223b1c765843b0872234c24d86a31d9e22fe70f88d08937148c45b82110642005400980110e56126c45f872d11a13b463a887a08937004400a80130a4622dc451843b11a609647258ed110d23b4c1ad823915c2126c1304ed387ca033c44f4ed1914600543b1868b1aa21b7411c825d04c20bb40258c271d9a224a767c523116e223444280150026009400887850f0e19d4337867106660cdc45d887f030a354459b84630f4a037405b88930b6a008c766c5cf1bb13b2e29188b70422005400980111ab61a9454b872b0cda19c445d887f0ec6354436e84630472128412e8ec98a860bb43c14ec7885e19cc3524ec3910a009418383050f492aa60868aa89d7b190c2d94de59556) (ReplayFast.packedGroup 6 0x1e8c577874f0ea20f7449f87170f0619642de88bb0df229d63c7837906b922ee058894b0b761dc449b893b016618c43cf874f0f462bbc3a8893f0e2e024c04786590b7a1e0c34983dd0f1e024437b8d3e8e2f0f743c7866d119e028c445872b0e2e1e5c3cc86a10d460ee40c482b109fe0ebc685891e8ee3252c31887710f3d16ee2dd89231286252c097892b0c621e3433680930f3e1d3c38a859f124e1dc449b8b2b0e5a24fc34588ba8ee31a0c3428bda8e2b02cc058806f0b2a1aac35787828b771c5405980b10122024c53a89370d061bc42dd877094eb24cc38a893f0e5a38b453a471b8bc61bfc3cf471592961a443498857128604bc49586310f1a02cc058893319b22e842cf85a3019a032c3018a7d0e2a1c6c257878297431a2c49d8685126e1a443498857016a19b446780b3015a028c445806f124e16bc30c84bf098e118c37b8bf50d921b3448b8aef0f4619943ae823b1c2a06a421845bb816602b434386f10d5e130426385bb197d2d9e666854a959f213c2a54a8b8c221e5a53acb6d124d1dc63b8878291771a4c3488857092204942e345af8842117a2d0c1730c051656210845a88cb0c0c5d041e58bfe24ba097c595127604bc37281e4861b0c1471041e5977207942d785650ace1e243c285590b2a24ec09789370f7e22ec5458923061a249c3d1879f05b206cc048808f012629d46fc84650a42128421586ed0b42245c06d8bde88cb233c051888b14561f3c3d487e30416379c352836b0856028406d85a083cb165449d893711762a2c0f2892317721e8c3cf82d90e9e06cc46780a30122023c44580931d3216c43e7846308ca29d43718df9049a387448b87ad06d2084405b8307066d29d645d8bb90f460f74313c10d15590c36086843b17b2246c3d183dd155907965dc810d1516248c2ca893b119e028c445806f0cda1e34341868d14ce24dc3df845b016a22ec2cf89270ab610ec2d8878b17b21a943d1846503ca189c3d8830c825f2a2c4918595127602cc058806f025e19b43c686830d1a24dc3df845b1176167c3cf89270e9e2d9c595412f9516248c2ca893b1772043453a85ab01262fdc49b87bf117604bc493879f0e9e1b6c2478573159d04be08688cf015e02b4051888b0ab610ec2d885890b1a118c23280db030e378c0a78913025e12ac27d86df0472093448b888504c12fde545859512762fdc45d879f0e9e3734493855b189a16c26e6cdd50ae637326eac5ab0126123c36d4bf7928e02cc05886070f2e1cac45d8b790f3d2f6605780ad0ab6163406d80e917b129d605780ad14e92ee65dc89270ab622ec2d94b0588562c143cb4bb997ee2a2c2ca893b117616cc2db85590f0a159c231879f0e9e375412686db122e1a0c5dc4dd58e9e1b825fbc59512761b945458595127622ec2db85b316fa15643c28567124e2fdc5dcc5950f7e22ec3d18bb90b3d2f7e1b48bde9773248c49b88cf0146222c037842b08b61a9421082110412246c313891f06221e4a545c59512761bac54588bb126e02cc05880ad098a131c231842b0b621e143cf874f0d422d9e39587829517165449d80b3015a1b9c54584c5124e118c2ad88bb0b6129d61b2815516ce244a2cac0b3015a22ec2ca8baf124629d4493855b0b62118c37884c4975f233c05980b10146222c2368b2f0b6e2a8c3c285670aca1d3c3a8875b0f461b3449f81b30e7e349c5dc87828b2b24dc2ca860712663b3c4a34a758d8616ac3788bdc917718ec4994595926618ec49b89330b56024c04786591da6244c76b8dd5015e02b42ac8a75165e16cc5d78923021a165445d4dd58cde37543528ecd126619bc36185ab0416084448b8edd08da248c37b8bdc9dbb233c051888b0b6216dc3668aa30ace159416b875b15921eb476dc1b30f9d3b4e49b85ab011e024c49986591dae3b4c6ea866f119e028c44586a10d4a0acc4a38b5b17ea1cdc6de8ac90eba01a45248853145606cc7588c291db3152c3344ed78122023c049806f124e156c2d88baf0856117c5938589083e182476ac5fd125d3b4e46780a30122023c44580930ab215d42b8857314ea16cc42b892f0222043c0ef88c317920b6471c4ecf8c76233c051888b17ea1e5c5ad8dbd15921ce439b875d1cf2200a766c91b1d97040c2d14ec58d4a1e1c19b4e33898a38cc2634ec388562eba59ccae108da2ce2618c0b1015e30c23a2c745089a1c8429e84289d6f0f9474f818f14713a7e1b98346993f28a464f4e9186be3a4c1ae4e83803e042273dc2970e4d39961a483450336399273bc311068a39d61e983d500f139ae189868906920d1435d86bd03361454732c2c300f1341e16c863b1b52156c0d98d070b61392655185b10b6e1d6c3c285650ace39220f3c2b3065601a459b878b10de1a6c0f3873b0cfa1e9272ac6890d7d393e2bd86030bfa03342dd85a09c97145c0cf80789a7b15a469e4dbb8c6e2f242c4843d087636ec3d18d7b0cc606bc16c8a3c99e317ac2f181af02fa33c2720ce290d4938fe376824b0db92d3e39b8b4e9c770efc1e2881987c6206459b4df59a3a198c33285470302200a6eec02d00561a9a6ecc06910de1cea6cac69b1c5136062b88e41164533e630d866499df1e4475b4ce1898e38ec2614cd589722c62068c34901a229c2463c40b118d29d6048808f012615642b885b10c66))) (q (ReplayFast.packedGroup 6 0x2fec542872b127e38443c1863b0c6e24ac49785770e4636746544ed7803e041a633cc670b113b560f287929da718ec3f84d9d9266024404780930c6218dc4978d9d0bfd3b3e28184fd0cd53b3611883449b3b13a46ce4ec38cde1b2a738c571125d3916396867116a238b635183b9040a0d12710c60d17f5383e0f882309bab24bc4958dcd862e30f26cec08f00d6367400e829702e93676048806d10ae05cc14c4d3f88461242687c0b301621cac39687830dca24da67ec5630c862cba66cc1731645333646780a3105932fe00e817498af1e8c618c1b30b65300e1f28c3097fb1d3c1ee87a097ef188c3cd4beb8c4210dc2c44bdd86ba33f41b04bdb9cb611025ecc57d0f252ef61bc8c2c94b315fc52c4bb9844a0d2a5d3c1e50bfe1e4c1888bea9727035c5f5831d10ad2d86084834a96770c441a54af389d217f2511c6e91445299e20f879291771c8c49f47bf8692032c538471786d62cb40748af28e2b15746874695839e1992307c427092116ee213849487ff0dd413741e5928e07942dd83ff00de01ac31745bb8d861a0c3df43ff83ca2ef449987a70b562e4c303878f0f1a024c037893b07fe24dc34286870d1213b442b860516c2033448f85bb0f362ea438a83b9123616941a383810bb116ee0f287a70b56024c499893b07fe24dc3438495016602b422a86f109810ffe0f287a70c0e3b3c4a541e782e60ed20f2c06f0f1a07941ff89270b3e16ec3078595126e108421581e70cda024404780930d4a1a84396893f0d161a4c42b80cb01fa17146fc8bdd04222e9a307c78d0b3e108404986831ba612445e3871512550ffe0f380db0b761e34048808f012601bc1ff86850d0e13b42fe88ba87ff24cc30c81e701b6162c0f385bb126618642c089370f1a024404780930aba1e5c497872d0bfe24fc1ff8c5683cf183c48985bb03ca24cc3c685a3124e1864048808f012601bc533892b0ab6162c074891b0b121c5c59d86950d0a079c2768ed48d2b07944938b3b085602cc056893708760ffc4918c030d292cee21580b3015a1a1c2138937097e10ec4914a678b7607943c685c3084e171430789131266168c49386190122023c049871710ae034c2ff892f0aba079c3cb8b31126e1cb448d83ff127d183e2dd80af03ca24cc3c685a3124e1864056814f021a045c533893b0c1e24ac2e1842710ae1c5e344869317fa24da307c55b0b6a3b0c5bb41e58b761e34048808f012601bc0f286850d0e1a2427688570bfa24bc38b892b1676244c307892701ee1c542d3460f8ac61a1c3448857016a1a1449f86831276028c44586110b162a0c5bb8ea70f2e140473483290e6a183a5a1c0db1d492cee047809101261e342dd806f03ca1a1434384ed0bfa24bc38b892b0ac61a0c49d868910ae01b414d893f0f1e079c4938a830e2a169c06680fd1bf20c0c48f83e5076d1c56341893b0cda1154491846d0d921d3c38a4717811e0244049878d0b7601bc0f286850d0e13b42fe892f0d061a2442b806d05361e3c5fb891303ce249c2e68933092218342e5879b0196034c1dc85a7076a1ac448f834b175237e20f3c55d0c221a0c49d878f0cda02cc058858b01b603a448d85891d4e1e5c28083b9056a1cac1a586ad04561e0c48b874f19961b242058b4283cb16ec048808f00da024c49b87170d161a4c348893b10ae02d40f28365177237e411a8b3b17b6249c65f81e712562fdc48980e91d4a24bc5ec891f0606383a5fbc78d0ba2046422141e79c3e2fdc07481e6997f18843d7c7370f2d079e70f8bf701d6156c46780a31116079c21d843511261ebc6ce891683cf03ac33688cf0146222c35081e70d492fde2ad88cf0146222c0508b6b0b1a188c3108e4497b7024c048808f177237e403687170d2608d459d89370d1624ec0f283651c3e1a4442b80b50b761e342d380db019a032c0508b23125e2fdc4958bdb0e6e31f6309879697ef1a44345878d1ce12f6e2b18bdb0b62190c4a54bdb919e028c44584710f4a2cdc63a8932967724dc38b868b127619b405980b1015a01bc21585950d421a9425c872b0422245c59d878297731c5c1ffc6910d26215c5dc81e50f1e01b41bf823107fe0d2a5ecc78d14b11ebe33680b3016202b43518a790e562f620f2c9370d1624ec348869310ae1e3c3c6866d016602c405687af03ca2ee41a482050d461a94395842b0b4e249c53c8bd992461bdc2608b9b0f052ee62dd878d0122023c04980db019a03f42ff892711773a9449741e58b761e3c3c68091011e024c47b88f3124e036c0668ea503c91ebe49b89430d1624ec348869310ae02d437d85bb0f1e1e343368091011e01b40498df9046a1ebc39b87391176245c12b836911fe0844352888d08562e845b78435124e169c065835e96df222c05187c3119e2dbc11d87ac97430f1c63e833a96df233c051888b0f862cdc3d68807060a0a140f748bb9276215c3c6866d016202b4049827904de1bdc11c892309221b34236892b024a172a3d7c68b12761a443498857016a16ec3c6866d119e02c405680a30122023c44580930f2e1a8c3508b950426082c21584ff122e09bc11c86cd08161e9459b86230c2a249c49787718b4e03342ff4717926e19b438b45bb8cda1dc449b85bb0d161c5e49f87af16dd16ee4a585bb0ee224dc31880b30162023c049893b0f3e) (q (ReplayFast.packedGroup 6 0x24dc035892303ca02cc2248b490f26032449b81e5034a089403640b380d6248c0f280b3015a16e2445c0db068d16e626384c10b7211f45f147a7819224dc03586f1124502c6064893703ca1af46a68348814700741128a7080df0c743c9406d9db61aea035cedb1296250c499806d0122023c0498947014624fc604806b00de2d6c3cf892b0c6218dc49785770bf901be40c874f0ea2343c49d406b80d601bc3d3862f0b2e04ba051c9331296032449b8ae91276028c5e687a68147032449b8ae9127624cc40c80b1123601b446780a30122023c4458093174e1e7c5d7874f0eba24ac6ce892f0c1a3b563cd8665056a37567588df49b3b07942bb8a2917c52e9e4998091011e024c318863b0c6e24ac4978577174d2e4e31b860d0cc502c64a3894b06422e4c041891f1baa0c844a58083123e2064395806d019224dc0f280b301621e0c372893b1daa24ac3d38d9d0ea224fc3918297034a29426cec8190e5624cc0f28091011e024c3cf8bc90c6224bc2bb85fd181236743914dd592660794048808f01261d3c5ad8bc91ba92e4e499894b10321cac03680c9126e079405980b10122023c04986f30f061d3c5ad879f179224ac3d38631125e15dc2fe85ff083a2e4a76fc1f10dbd01b60368edd819224dc0f28edb0d7101b606489370dca01b4495893b12963b5649980c9126e2f3631d8bae917718ec2db406d80da22ec48d4913861e047c1bb835e9177032449b81e51db61afc11281a5117501b676d80c9126e1b94379806c88cb047c1bd8bdc80db0c8476e8927126624ec064893703ca0244047806d01261afc5c3822f1daa15642bb892f179a182449f8b310cee244c232878a9dbb16ac3d380c9126e0794036806b0ade1afc2cf85a7045e173c083c01d020d3b6e3958eda8f7f0c3c53887bf003a3a4276dc819128d3a5e0f886bc9ce304346d44dc58c7e2bba683c10307060d22666c37f06892e4e5c98792980b0ac4156825c903320640f287930122023c0498317061e247c7338df8903320643cb4c03862e2b425ebc1f304612e8e21d82050b22036c1a64b6f852e1c8a5abc24506b52b5600e810a917707945d948199266024404780930c3218347388926902f00740f88a70834b15ec2bc8856819303244a540e58dda09da064c0930122023c45d8df91286028c44580c912260dac40b8917042206943c28789181a1a941998337171e0ad4280840f01ca30120d2c1a51276024c048808f117637e440b8917042224cc46780a31116251c63a8e1f1d1e38743e188190f0e0c1c60687ad1d8e2f5c49148199116028c4a180930122023c45d8df912660324489836b128e387c63a8817122e3a3c3e18e1d0422233c19b878b01ba3a5a0d2c947034a024c048808f117637e440b8917172a084454b85010cde03244898933119e028c4458c751c3e38743c58b3700d20c1c3d2885308163b1c364875b1a72152c0e786410cd106960498091011e22ec6fc8817122e2e541088943152e1404064891306d619bc44681a50f12103c1998337056a039406e8b6f0e5a251a40bc0930122023c45d8df91266233c051888b103231bc5ab8ad5128e205c5c6cb350f952b5649d80b1015a2b525abc933016202b431f8aef12762b563768b209033024c048808f117637e449980a31116247c4a38c751c3e2b54044808b159a35ec30e8818967320bc1f14ad59286024c048808f117637e449980c912260dac4a38e1f18ea096446780a311162b5439b80690f8e2924429880506f20f9418b81f5185a0ee449d8d95166a28ac0e786410cd21e8c2a5849f9bfa127c24e86a50d9a082c11f4b358eba1e8416a8ec295ab1e641dc81f5816202bc1bc8b34819303240fa892b124e24cc05780ad06f62e3408f814d0ba2036c491843b0b2218644a344658602119470341f5924e024c048808f117637e4499863b0ab62df4564879f158607d40d982d9060633320fac55b126618ec46780a315921e7c3c5866f0ce2341a064c0930122023c45d8df9128624cc34b80b1015a01b460185cf0ba624ac491863b172e2ce456a836506d2245c0648ba303be19d411a8b5704de24ec11c8b58819301b42b38de31b8a2cbc064893b021a09345ab835f03ea08d25d1c9331806173c495863b0ba6248c5cb88cf11161e944a380930122023c45d8df91266028c4458e1f04312b5649980930122023c45d8df91806173c495863b0ba6248c5cb8b390b0204ac1bd8ad4967324cc31d88cf0146222c3c48307060a2b243cf8ac30b661eb416c8eda95ab24cc31d80930122023c45d8df90d2e02c40578ad51672245c0d28211123e0ccc1f28ba295ab024c048808f1bf2233c036888b040a08d4199833703be061456a4b39816202b45ab827904de24ec11c8b389807250c05780ad025e2e2c49548bb9806249c4a3893303ca02440478093117618344978571176522ee4a3879b07720dcc6018927128e24cc05880af0122023c0358093080e0f741878ac90f460d1c3d386310c6e287c07e88bb125e05d42ff4c0398063b7245dc9330122023c04983dd0f422b243d1874f125618c431b892f0aee17fc1d681e50f2e2fec39588ba98070dcc6014edd80de01ac2c0862f128e24cc30c80b1015e247c1b98edd0e9e1e841ee8ba5080d3b7649981e5119e02cc05880a30122023c44580930f2e) (ReplayFast.packedGroup 6 0x316c2d34f658eca1d9c5d74f6396ee16242ae89d69e1301e47818f089ec3144c7814f5f86161e2a7aec78f06913d6e32285cf1d953d66113834c9c13040c7044f578d061ba436e4f55863202527a9c7e702b93d4608f8f4f86f60d82693c5cd1a4d3d361248362828b169c0a2859e9e971bbc23f8a369e930bcc1374f4782360d827a2c4e90e41288e3418a229e871a3c37187690ed600627a0c12707da0d8a797c48d07da0fac7974f3f89161b8a79ec3791e0d3cee12683790dda3cda79cca8d024a3c6279bcb0d17793cd600b801b11053cce092857b0b953cc61f680ad061e0dcc1f58baf06bd3cbe00c8f229e5b1dbc3b68bae9e571da43b58bae9e531fec3e14f2789d239ea792c30f06ea30b2791c48b091a005c0234f218036005c00c80229e3f0c3c1ba8f069e3b095466785ca89af135c2a0850d08513aa62538ea909553c6e187837516b93c66347868d008529c6538810900e608c278bc36d009604ea78ac36d00960982059c6dd04aa02ca789c531091d3c4611283489e1f0c5418988829e1b1c94390820105313a563ac8e949e170dec55f4f0981fe0d1a783c24d06bd3c1630885e88f031e043bc82c49e070f641eb80789e0308e44894efd9dfa17fa77fc57116463bf62fe816b1df7138403c4cef8afa15fc43442b999de0914022429d85720a7277cc21f0d793bde10e83448e0f1b7438386de9deb115c742c2250d7d19162b789e513c63a144cf85750ae6008c2b889d70f221e3477a81f903e209144b8893b13120dcc1a28cdf07720f5c3228cad13b53bd62b789e50ae2275c742899f0f223bd41ee8aaf13b13bd61ad8b1b06e625c449d898885270a4c00c4e858ade3a141dc857113ae278c3cd860d13b13a162b78e8513c93bce1f780189d0b15bc2b889d713c627643c885590c1a3a125c6c3d1079e01e2322c92911da22a45a887990f36277c39587390e6e18543918b370e9e1d8c3d0879f13ba06dc3228b8c96531e845668b289de31d943b380169c97392c348869310c5392e390872705c61d94692406b80d6392a732c06b1cc939de0358e769cd701ac735401180d600423a3c06b0e8d2af60358abc999f01ac6674cc180d63302656c06b195932ae0358caa992b01ac64a4c5580d6315200cc06b0031005e0358016803701ac00d4aeb80d62baa611c06b184529360358a4c980f01ac60348d780d6235a520c06b14810156035805480af01ac02b4a6980d629a203cc06b00f13bbe15a8e729ddb14043e14eeb842629dc15a83329dd31bac3b484830dc13b9e035862b0c5201e276ec3771db93b9615f82349dc70df468a4ee18d0e1a244474df180d6006c6f84e2f80d608ac71786bd0a2a399273ac06b1ce93b7603580111c79325e07f8381192d3b6e31d855b0c322d6c63a8665166235ec3d18eb105b2249a6f9c61917f53496035801b1be52c36035835f0dbe2c3436e4c878392321a63bcc771a4a19a22a3c46b0a8e12a2745c6290c0539ee393872105c60a62738c06b0032005c00d885e9c7f1c8471f87249cc31f643f04e3f8d260b8414c4e3b833a0d1a71cc06b08aa374c35c86bd193a145c16080789c4f14d421184ea9c170084272829a950f1bbc5434dd1824a0d8a669c21f19a536ee304855d1b752ede0df8bb69b3f0ad46ec4d9d8dca1b726a6c43b094135260c28a4890b719c45a8872d17f61d643518b4f03120ac43da8a4910b628ac32086470c4934fe37386dc9a6305ac1da4d278902170a687c75113252ba637b8ae8836317a42f181b11d15048e09180948aaf071406c452f8a5e155a673c0cf130533461248b1a9993095436e4cb5857e0eba64ccb37100e0a02632c7a30f3e178c16c8527165113b628484ec97c72694108896a979b01cc3174bb781a605d25d7c06b002e33425d5cc65139218444f34a438abe082c5214ba7964e18142fe8b8783262d7e289862e96bb09241ad4b4980d6006400d801711a12cb626184c50a1a117a586c1c514d12c0e029827895d3014c13b42e785ce024e035809295af0114021836292770c8449d4ab186d62cb2041c32101051d163488744952b1bec65a494b8e622d7a4a3c31b1931250e035818f00f124fe1e38e3a92770964067488580562212449c02b112524de01f8e38926700ac6a4492b807a349a3a2c4d70e89249e0538bb6924715cc673491f917234c248dc7491ba1245e2b78ab0921714fc66448cf8cee2d72455c76b1c7d215e01f8e0a84a31a3c12848198d2639ea3d3c3791cc11a062068e2683db0aa40f645b98d0e1a020fac2df1b3d079629a8d3e834b07cc455412f898614c426340c980d6006400b801b10d102ce58680b2802b034c00a40b380d6005c00d8019121502c64be824d141902be07b80d8815b01ac56b409380322c0a048c9d3143a36a44f1408f952a0cda036c619166101ae0358923019224dc05789170dea01b44938edb015901b60578917128e24cc30c80930122023c0368df91752247c5d281f4815f1e9c4a3893310321cac05689270c3201b412c80c9126e079435d86b9170e10ac5d58588815b01ac49180c9126e0794573406d819224dc03589230de2250c0358923019224dc036892b129604bc76e84550892249c05685d71692156c42b8381044a02c2056c943124e24ac49980af015a04bc2eb838101ea39c40a6406d8192))))) (q (q (q (ReplayFast.packedGroup 6 0xa8464f83a30d563f1c5fe844f1fae0eac57e809920190eae2b88b2307562b425fec2a107461aac7e38c9f04a20f747e881c915fa2ff42248aec97fb3f440e48c9f05420e8c3558fc704a20f748028bfc9fa30a841d18c9f1ff2401a3c0ce7506950e8e7e88fd7193e0e8c3c08afd054209441ee900f088e2bb2807cfd707ba32845fed00f0a7e006c806478187de327a1d1cfd1193e0a84128842b15e6296477f8b2310ca0a3c1d18bfd0e4619b43c04bfd97fa220a805c74f0f411e0635282050f013f4664f82a104a20f745938fd10b42401c805900f0a7e006c576500f8e421c943c683ad0c05402e1748a29012d401e2fe86010f1a0eb43934c9f993e401c22782511fae0a843558fc70d6a115c805890b07ba403600b8aec835b06b4401500b8ae23f1c1ee8b230bfa32440ac84e710be23440088fb11bf1401e1508c9f0d563f1c128900b0392242c00d9006a0170a8464f86ab04a22bcc803c6f11fe532462bf8c91002d3fce8028ff308b13fe63789004993f0fac12882a1200e3f5c2b890091ff2007c00b8d810a7e3e747e28c9e9ff318c412882a1200e3f5c2b883dd1ff2111c6b44ff99942180c0ba807500e6165473d4c9f993e3fe422d50098ae217f42ff8ca11f3a3f12803cb271fa233a44878fdb0bfa242c29f85af1ff301dc71f490f964e243c00d860308be1e347f9c0771cf533a61748ce91c7d2bb6576888285430f941504d698f46220a5ecca591fe217f257ec0170a6e16823e9c31717b116862bf85a085431f4c3798afd08ae1ad41ee82a10c6200443d18ff680230c3c1b9801106890a8612883eb05421f4c57e84570ae21ad42fe8f671fe205a403c82fd07ee0b12677ced1134e0c0c1df8d691ccd2bf63e986b51fe609447fc9003200e18c435586f10de61b9457e85590afa15fc6778023165e21f257ed0050c620f743c983010c0605640678afd1359401e187837317a9400e1f5864f1e6a006c00b8e711e6221ec37980829fe73fe43e986b504a23fcc3c8857d0afe400c42f888f11a62344022804310f60efc181835f15620dec43a4ff38fa61aac1288ff2a00b141c20e8458a0073eec1b9850716123e7430050019e060d2a252c4a5012d3bce7798bb29fff36844484ffd8d562eca7fdc8d111a63e1c4574ff9813a30247e84ff7819e26ba7f9c7930bfe17f406b8ff09fbb18c47f947d39fba15c43e982511ece05cc7f885fd1feb18c41ee8ff388563eb27f8cc09083a02627f7cbe31305343e68789909fdb0dcc47947d39fba0f742158fd90fa53fae327801b002e307a7f4c5c5178e3f9e5d78125090e011a7f2c41b091d3f8e50a8751141d1f4e7b381c11f3a15c42fe8507083a1f4a7f0c23305893f7e60f8c809fbb0f9412883eb164e3f441ee842b1fba243c7ed8fd90bf93f7659386030c0215f42bb857f19013f6e2be857f0131243e00d8017121e117a7ecc6311f593ebe102826e9f3b03347e54ef38afa15fc04b42519f3a3ebc1288fd71de53f5611082c49f3b3ebc1288fd700320b840568fd50d121ad47ce4afd8f4626bc57e89989faf07240e08b229fab3f543498fc69fab026c1288571004200747b381751f9601d43e9cfc508b509467d7802104a21f4c34486b51faa00640b881c90c0230242708fb29fab0c741728fd38522080a3e9c2511f5e2c9c3e981c91de51f4e30081711de50946010801d04a21e34355845f164e01d43e985fc84a33ebc7e986f104a13f1e17482e10e453e7618c820284a33ebc7e984af004210ac22f8b271fa201d47e3801905d21c84128820507ba303c3528f9d14113f4e010845d08b21a2435a80750a0e3f1e7e38fd1839207043004fc7803a0064056817505c2180c3c882029f5f0f947d78fc7097202742b8801d1b023f2c2d14fcf810626b44b589a51f4226a27e6c3191f76041411080789f97063c0ba4fc79f5e3f1c2b8815a9f93033c4d64fc7813a0f947d78021003a116c03a81751b012d664f28a1116b2270a7e2c4b90b453ec61818afc9f5f00847d88faf09b23eca7e1c6770d953f062bb85c29f7f273c7decb5513993eee7818fb986e60d127dbc99f0ab626727dac4b9095e170a7d7c09d07ca3ec4010801d07ba10ac378845900ea05d47d74fb38de211627becf7d13953ec61f2809d003a008422f807502ea2c9c1ee842b1f5f180430186310ab21e8c7cc4fad8f463e7a7d5cc0f1f493ea650189db140226e47d3c46d119d3e963528a95132608444bd4fa3870238f27d0c72d18193e7e65b8a1c9f3b303c3d086a51f3537866f08a129f37280c3a88a009f3328744ea8f8713fd3e567ca89989f233e445074f8f9f1e28727cbc6a514113e564c08a091f2708443524f9191fa27dc4e689911db627727c7c981141232ec60689989f1b28744f1863b13f93dfe7bf89da9f1727dc31d89dc981f303c501867714013e264f289ff1d7e27527c3c6190b113e164f0863b13f53e0e34787929f0309141014f7f8c7627d27bec61913e93dee1a2834b070604227bcc6710d493dde347806e9eeb143422c4dd38c8a374a7b9c07909c23152698ce751a613dc60e281bf076d0f6e03a807707b52bce2be8af29edf0dfc1a64f6d839e19940da813c9ed708f43aa86ca9ed308ec6b94f3580323cd2072c2ff01c9290e53c8d7f0b22290c2c44f678ae23604604860298b7) (q (ReplayFast.packedGroup 6 0x12de04e8c091ce21244553842b096d2a9e2bb8aa6896f39c455680cf096e40464d689a30c3226727f9cd9b1f313e162b885de9ce3071c7384ef19f0a286a738c1bf0c01366e6cd89d4894b035c3558ff30ae23acc22b86f30d6a40441fc80cf1de239c480e84a49de31d9c7788e711a4a24ec6fc501181ae1aac7f9857120653fce06b86f10d5609448028ff30e421c9c0fc8765052607fc808903d06c53ace2738eb2a07b071c300503b934618ec4cf5039861e333281bc1af02bd093e3c883630126093c0225035873a0e641688282a0672c543c94a8f951e226258bc379162d093e3c8824f06c540c64e689c5165e26c2817ccff126140b64ec8619138940ae2c681870b1140a60658042a04f18644fb502586fe0d22811c72105c61c9a80dc24905d53d5610d82029e9b05bc04a4b1586363d52487c2270689116e1a3826d0695035e06b845b0f1a15c45938ca888b710ac487851308b623ec3758fe90a2623ec06b87750a262c54773859d1aee3d34391878f1fd93d3615b83f8921f035c215890f0bbe13845938ca111f612e43758f4d0eee1c747f485a3020a03f478180791faa02527a6c0d7121e177c65086eb0972138447d8b270856168c7f4810501fa3d327f4c0cf134a3fbc54b89a6921f035c128890f11f61bdc03a80770a0e3fa43018cb901a6007453a8e7a98830efc1ce490f81ae406c3a787670eca006479a890f18824022810c36506c1406e06b8b89095e12e480d90090b463efc273901d0cb2407e2e380cb183d407634982930e45406e22f8b2700ea01dc2fe86030e421c9465c80d30d260a642e3809f0cb14066349828d0e4d405e0b2816f1e9b3d3403c5011837e05bc1b181f901293efe2fe8ca50c052e2665086f90ec62e227a6cd7701293a6e4f18a0f165e270206bc2510856035c3c885710aee15fc58a845f08ba2c9c37586f700ea3a6c7a68f9e9f770d741ad8043049e2eba7a6c6311902401c808835d06b608e45928fbf01b6400a74dc601176e2ab48034ca583863e7264fcc9f0df20dd47ec826b06c1327e3c986d306c5035e74d825101ae12e425786eb0dee18c42158f4d08a23eec8088ca5193e3b748035011981e3f3c8084ca58856405c64f900711ee3204652836103e20d242ce810519723d9a80bc64f0ca2171c4a38baf0f56307a808c79f06e6343a7ddc42b1f3d3d3658a845f164e180c03a8cb9176e070c00e85c70cb2027c12b836119370dcc80340d78c6210ac650845b08ba3e7c03a84f11d1632e45db81c301ae326c3768feb0c9e3d347dd4c9b8df20d8c3698c9b200d400e2c6855b13b6278c54a89de9fd7303c6e387a30f3e3e6c35286a100560acc7f18a95120226a44ef8a0b13f236f45fa8d0a9d373fa437b8fe9174e11442158c9f200e3c0c1b98e9b0b3a0d1a7f4cca108b6144c2fe4fc78422265a7ddc01702e93a6e2fe9009013a302264fcc9f06320c6c04b80951fae234266ac9cb13b63df45bb4c8f84223de2150c2a107470c441d14a7d87de0c5c74d490b851e1c9a3e9c4210fa523ee37986f708b51e064ef85af8c7627e21d4c6ab0f2509461f2825087470c7411943a186221e021aac5af16290a861d483a10589094612883a30d563eec7e3835500420a8448581c900350d561d1825106aa15c42d7435584a22fb47dd83a30d563f1c53e8ee706aa072447d8c8f0a7e3fac32c4bed8b2e33521aacfbb07461aac35a82510b5e16742cb8ee71f8e2ecc7f48bed191e0de417c879306360d54020826e9fd30f7406789a3135e2b243d0899f0e9e0fb46bb8fe89fa326ac5d48994854315f400f84e905413eee1d18fbb089e094435a842b202e3f4400f83dd0de633a4303830f201e40427e8c3a31fa2072480150178dca0e8a801d00307d6193c00c501593a6156c4f1501386260c5460f4fd184a23eec00f857d1fa14046808810906ee0d145d289d316ee278a808c34b174a28545078ed11439403e0ce819f06953f661ba8b089f77094453e83a30d6a1bcc37283dd19d2144c0084ce9819e26a44d38ed1135d29f61d182510b5f1bc458c44b7819e26747db858887f30c3c7dd43ab86ee2c221d1c25107560e8c0e485ef19d20fe4514853f00350fe61d58251074617bc67481c907f23b9c2ce8a7d0a2610ac22d81c9191e1bdc32c890b193e19b47f680cf134a3fbc35243f98a262c542d780211216006a1d1c3ab04a2144c6b18fd9096e0e8c2ce844707f1323e14680190d26323a1fccee70ae21bdc1fc87670eca0fb47388019019e3fe61878fec97db0ef47fc43f9991a35dc7fc83eb07f239c41fb8bed019d3fe60e281c1012a0c6c06c4fd98a263fe42304a7d875609442898d631fb207242f7864f19d2006c5d7845f14fa116a7ecc2510a26358c7ec84b91f813f662bb851308c2328431585971fb13fd6781834687573fd41d54bfd9ac6171c3758f2b0b2a1b8a1d5c3ab201e111c128857107d6167437b90070a263c0c5fe8c9f1d3d403e128851307563fe62b88ca11ff2116a806c24d0dc5401e06789a9134a26b47f78b709ff3007c1504fd98b922edc3024fd78036006400b887f10ca1cb46584fd1883a0a8264fc319063602625fecbfd1812005c150c2a10c092ff604e81c1181218121d5c3dd08563f6412883a3964e2c5400f82a10afa1812150c193038205d2128c3dd04a2) (ReplayFast.packedGroup 6 0x27e2100c2011962264a100ccb11ab625ea0c6c201083a15f40c685fc88bb10ac7cf86311fba3fac7d390250f36140c3cc434f85ea406a0c6c42b04a2080422e857d083a177c21083a50c06007c45b8cb9031a0d3c64dcbf1188e1bac37b83731fd1311e5f88c470dda326a623c6f918870bfc1bc8406869f113c010801f083a15f43018cb900e60a7c0c685df116e10ac3728fab00360bae17b84070eea0bac1a783a897df261c108896e96e72a4c11f46b58d6a26f256bc75f10e208623e9cf9b0f3d1ad64e78a0b170a277a2fcc7950b2112be108897c88bb1f4c10043a58afa177c759902300350806257825101ae08041d285f908ba1ad22fcc8190bf20d5235ac6b50f1e2dcc2d08ad696e71e3c2fc8bee8d6b1ad428386b50bf20c5c1db828f07a201e2257c3a50c62080422e80d704a212e425788fb00ea01dc28385a10bbe0114021809701321c7c593c78f06c51c7e7b98b731e6912e618e8c42895f3a2c1d2820101ae0a1c128842b095e19b43c783af0762321c38f81731c9621ec7c98864895f311c74586f9095e12e41d2820108ba035c12886311eee17e459383b10b460c7c80f8c809eef16843908b7311053a2e100845d1806035a35ac603074e1c9a1aac31d06a90e9622e85fd0a0e23ec1d2820101ae117477e828f04a20f3c1d78af707463a2a1d2c0d70402117477e828f0d561c8c35a83a51d171ddc16243a58402035c22e83a515a1080622e80d71eee35642ef8631188e3a2c18e81df1f8e094421582010dee40841d782910032193c7cf8fad1f4e4114812cc0f1b8e3ea43cf86a10d4a2a5416c87390f2a00ac48089df137a40fc4fc502184023f1c37b80d708ba3ddc6ac86030bbe18c46238e8b03be094421583b9074e0bfc812904d0c9e00641219020a09b40947d390458f32371c7d4872d0e72240450588bd13be26f44fc8c29172e2cbc10c80c30f4940965048a17152a2872100cfc7050e035c22e8f771ab2180c0b585df0c62311c745831d181e094421586f91f1e40941d78c5111c60a2c1008fd300f2193c2289046a04b356430183a7181e3e3c0b585df063a10ac1e7807908a218c43c981fd208e193c00c82f720432dcc1754f7781ae3a2c18e845d04a23ddc14583cf075d3fee2ad8a829faf09141ad826d04053d561228f549f8f117406b86ab00de3a2a7d5c6310c9e3e0e8238ff29eef17f42ff850702d601e2745cc4708ba035c5ec86311ab21684434887f1762220a66ac043008a40825c4c6eb0dda2e22623c45d188e035c647c68b14a1311e22e8c4701ae1bac65082870dda16847bb842b10c5311e06b845d11df1aac528486390f621944318c8f10fd11762b888ef164e1e3465488ef188e15c4143845d0dee15dc2158c0f19aa41547d58c9f9f8e25fa623c57111de1bac22e48ef8dca15fc2b8855908563fec2bb8571050e1bc4802855901ae10ac40c8ff31f2241143a88ffd16b62714813858890eb0a2c03c4355852e0eda143c0d704a20c441aa82870a2616747738e75188e0e82143c0d706aa15c4188825108560a1c25c859b10ea32842d088ef1d16010c64f4e8b8ae20c447c14b6186220f347d148ef8df223bc6078b61040a0874352886496c33f6437c48ef8622206443288690cde1a94102902490eb1ad42a3c45707410a1e06b83550ae2094421585a3020a03f42a38b83050e32842ef86ed17122944347809710e90a1e188842b08a239d403c83af15960a2c147828702e221d646880991fad151e06b83550ae210ac1288ecb0b46041407e80db0a8e21d42838e8b1876114437c83cd15b521d61888e7500f20ebc145828f20a221922a3c57106221aac35a845508ae1bcc6568e771cea0a8c1b283af05160a3c447887d006e20c442a88d1115e2f6443a886910c621fc318867700963c5c10c85471ed623bc09f435586aa2d827d3ca1d141e278c50a8fa713813fc630c89ce96c3413406b845d04a23fc437b85a108be01dc03a905316c141563528cd599aa281a829c3110462383c0f983af067e0d6a828c87f152a2342827cb351005400e80189ca9fa73f4c00c504d8d6a035c1288ff10b421bc422c807516c30c441e68e0d16c13fc61888507164e39d435a83af15960e840b98943051e0a2c7f84caf813e32ba825c25506b53d9e8148e90981315c47df8f67181202747ce5049983e2732813d02d13c5307e8138a0e894b1e4430185df17d1035e06b86e5094a2fb428980d70d6a1aac21586f10de62c643038ee7209215c43c983190636307a824c2a31b8e0fe40678ff7113a23844cd89ad1346269c4cf879b16b62b2431d875d207f39e46fa4ffd936e27644fb8b9f13f133a608d8bae896f24ac36644a581ae1b9437984a5096e033c67488e1123a26a44b589a3134e26bc3a886770f3e06dc31f8f6b105912de06b84b70aee3ff225bc0d70dca1bcc37884a50d6a12dc22b83f9019e26a44cd89a3134e26bc4cf846d0c761d44551414386b6050c1b144b781ae1b9437884b7094a10ac802845900ea3fcc82386310c0240fc0ba50478f3e41143a88a0f13ba273475f89f6a08b28544ef89f91d7e273a821c9ab208325f449d8994a07f15fc2fe503d81262ebc1b050338a7612427c2c9a916aa269a069c0d3008512de25280d704a2027460486f10dca1bcc7c284b69ce3285c508867716b1))) (q (ReplayFast.packedGroup 6 0x18c41c3825082972adc0a286f10de6035c31886b50ae23e9c56c893911fa22e44dd8a0b13221e7c3d182d907ba27dc3e08c470346167c2d386590bb2052c2998537029214645c68bf095b31e7c3d18aef0ea224f445e89bd13be25ec5cb846d1852392c59746b595b21e7c3d186b5141e26ec4e6899113ba0b643ab855b16fa2fac0d98c510c46247c63bc3c51a1931465b5879b01d60f1448f4ad98f3e1d4435a4ab781ae1bcc37881450c62193c3288ad90aee2ada128c79f205e09443a888b9141e26ec4e689f717ea307c5b68d4316233bbc3cd4ad995b228345098b5504720c5c6e68ee11ba20fbc00b4ad995b215dc588893911fa22e450789791376282c4c889f701920b1c3cf87c10f46311c0d9859f0b4e173c06d8f1712bd2c4656c86970b0215dc3cf87a315de40bc16c8d0f0ea2240445e8a15137a25ec4fc8bf51a3a311c2cf85a70b9e036c4b08f1700962c440d98c77145619845248c4f878a1e6a623c7a30f3e0b643038ee70f3619941518dd4974f28345d88a1295b31e7c3d1902f05b2343c128875111fa22e450789cd13ee1f0460f8dbe84a31e8c3cf82d9205e240445e8a15137a273c4fc86191daa2db20a2c6f101ae094456c8a1d189e39c411c83170ae22e9c2cf85a70bb2052c0a2835e974f0c5c2b886070f360ee41f283b10f260d8c0b9845895b309442b886f10de6035c6288c47174e316c773822d0d7e1a1c344886910fe1d4456c4c5b8b3e169c08185d895b33b9c11686bf0d0e1a2443e8023115e18ec56c4c47988e283450989e117fe27ea623cfa70ae2311c49c88fd117225e450589911f1627744fb83690f461e7c1ee87590f8206cc73c85b30c0e1e242cf85a718b617640a583b902922fc2623c571188e17f42648d63127a22f44de89df12f627e4564863b08da36f46148b2f172e392e0d987850ace12da6b1c6770ea21c2439a8d62988f181c77387970546358c49e8901117a26f44ef89f9159218ec6238e791b7a08643ae87ca9ac71d444678b551da21ccc7fe8c470f3e0b5449488a9131231d47094ba7862215c400e817314b203f45d38629045a0e82628c6f104a2313e2b888ef9b9a1a1c34488ef17fb3ccc5fe480f8f96203c1774bed96460ecc15f8ee684a31bc4379825117da0f3418883e506e63adc51c83af16020d1c5f88173045a0894084814105360b7c1b04bed9f4e2fb450889d513fe39c44e189e51332366c30c83e5047211b42da8b31021a3d3c4b34bed9f222fb44ef89f90c761ad25f6c751119e2d547fe8c470f3e14a48138929115225c44e289b3131219046bf8467125509462bb8251156f0dcc5d986ad1601094637886f304a22524464890d1422275450b89ff1302270c50e89990cee18646bf8c750f361e5c1dc82b50e661f0c59b831707ca0ebc13d82910f5a35142168f988523081c0f7c305047607ba128c6f105220f945098a0d04a22d5423182391f823d442ed42918aee1bc437980d705222fb247dc4e300350a463038bcd062e0f9447d879b07720ec41488173189d23ee462894513fa274c5078a1512fe27044cb8d7b0ea2233c5aa8d7f0f3e119c320892a85230f9418b857707620ebc0b985f5156e0a44628846506c6176c08688fb0b852ade14d82df012e0d8c7a88429021a23ee23188fb119e2ada5e6c0771799313e3438689012e313a659c023193718ec4574c4796b63ff25f6c5fd03ca2fb25fec4590b952fb62e58cb30b852e9e30285091cea2e2656583b505c20a6a55bcab7132123ee4de897b139e23ec4c94b879586247a47dc8fb12c12ade4bc89bb139a257c47dc0e91e2d23be0f28af5008d117e15f83b288b31a1c344804284a328344678a1283333c0c162418d8afa006c0b8860481af0a1c0cc818d04a2116422f80d71712144c2be841d0c0a064c00f8175037223bc22386ed200e3c0c623445f88be15c4143818d0a261164375859514a1117e22c818d0a26117a477c6eb08c111663728287831a144c143845908bf117c2be8199174d116614386f1200a0634289819908b215f45c3860490c72ddc4e745ef9f861b3c23689bc8bdb27345bb89dc88bb19dc3664287831a165c0cc8513050e11746b18fc088bb0a1c355844f1b9a035a210c04700861722143c18d08ba181c2158287083a10842238ca91f3e3e9c3cb8fa90e5a27e44ef863b1c962b22143c45d031a3b9c28982510856035c14388fb171a08cc18b83b1075e05cc145886284672e3414784b904660d4222ec571089e23bc06b435185fa2e3416242f1971a0eca175c30f187906660c6851305e218bc0cf81990bde17c4128842b05d62adc64d42eb86a217bc5f68cb9031a144c178862f033e06640398421004217b41288dcd053e0baa1abc1a91be90d460c6851305e217bc318842b1fe60d4423086eb208d0d4621586e51f050bc6745818d1dce18ac2cb8bed088e113c210841b0bda144c128845d0ca232e41788bb30856171c08f879306a20d5c02b8cd717fa3fa413782bf188511762f7818d1d162fb4315851304a2111c227845d0dda401c7818c4719ae3ace1878fa29d1709440c685f11dce0c5c7184e4b9f3e3e9c812879a8bdf2fb40c685ef084232a25f6c18d04a2035c2898bed1f66117a5f6c5f117da17b47738e4b1c620c7c7ef4e4b863a0a2c1db4cb98c9e194400d48b79fe2) (q (ReplayFast.packedGroup 6 0x33c56c8b7116a21cb47f783b90e160c5c1f2814495b31d4445a897713ea3df43cf86411ed62b647684be584222dc25e2c5cd1f812b2e5fd8acb14d52b663cb879b17f61ccc49a893f131d293e23e804694433cc41ae4903934e1d444d4489f81fa3a1a175c5d305d51c0608b80428d670c3c35f83490d0e1a247b344658cf21b22175c571144106d62e584b50b8906b61df8e670e561192064c0c90d661bc40d686850e7e06d450889c30e021afc11682251cf6138427480791e1e220c2f7857f02d203e44ea80d9021a0bac65a89e490c3012c4b34701943a26bc379873f0d0a1acc4cc8303077e1afc50d898113320da461f41b58d6606d40d6873f0d0a1afc064870090bb1a145d947018d0a08b439f82250e021e843a787231de60692380c6850e7e39ec274814b07ba1c042bf8bb28e03025404b8373207917be2b881051a1906d606486f3036a410a1cdc7b710a60e6a232c3970f4209ec5f241b5819206b439f86f10de61acc23241ab836a06aa232c465019e17ba367c3bf06060e5a2f7c68511c224744cd89a712d6267c2f78dbd08da293c3d0879f0d9e06d444f446588ca193606789a688cb033c232462586d20db44a744658d0a17bc4c1896b1336247447085770f3e1e8431883dd134618944a8811f0b96079481184648c4b18fc0db8369009620b411e8e008bdf1d3c4818722896f0db402581110b6e06ae0d5813c8737129c25484f90a9906b667780c90de21bcc25b8949119224345088a1b135e287450b8981138617bc73889e5047a2e7c3a986250c9a1e6c3cc85030e6a1c041cb839b0f1205f40d68bc48c9b2794236830f07720f041e18373068a0d1c102822d01b6193442e89671c7a27546cd8eb5036a2cba42ec1111e2d193648688c9129228ac0468a49102a13c41778f0919ba259a312c9e5047a08e44d7890d119225241ee86250f361e6428187350c9a04340d9836114560d941bb8a4912ce061c0c18b0e8c9b11b42da8e051852159c0db892a8c4b0f7411c89e5061e23244a483b907122a0c1b98d9b0aca159c1b083471c7a24ac06581a3025117be3798624896f33bc37886f3096e0dcc2f78fa6896f33bc06486f10de612dc5068a13137e1d443128b9f13c10e2e1e083c307163184685462586e617ba25bc6f10de612dc4bc897b12da1d44467879f173e118c3188bfd12e112de3788d690de612dc4dd8a0b06e617bc4ee86250eae1d64326879b0f32140c39a870110ba1e8c1cd864b02fa247a42ec757117223f449c8d0b0c3e27da326c64d1f161e8a326c3c3078222e447e89390f3a342c68e89f68c4b3e2c3cf45ef861e15dc5d986870d121ab47b38f5c896f35a434b85dd0c9a24f448088bd137a21844ef846d1b7a2b6431d864b18661e6c3cc85030bde1d743ce87b710a621744378de50e7612840318e1b0c4a1e1c185842d096d17be4de83730bdd30ce4de88bd120224f418783b907820f0c1b98345040a08b42f7875d011a28ac40a8a4905de13c466e8f0912c117be3d085ef149e0f746194861861e15dc5d986870d1221fc09283731d2119362ee87510cee233c5aa8ed11ed61e7c01f84630a520f843188bfd1cf21e6c3cc85030e6a19345cf85ad08e222844908a83061624aa326c3e1125222a43db8d0b10c2187c3264e798a5200fc33b875107120e2c541871118c216b420a84d1125220ac70c4d699336269c4d48751119e2e7c3cf8463133e18c45fec57717fa2eca359c6b3050d33be06486f30de23fdc7e4904319ce033c44e891d1336269c4b589a91f0a1d4467788cf0f3e2e7c231852908ce18c40db899f125615dc18385cb1506043408f80bd1e2e254238cc3b50e32168430187910afa0ed41d8829707ba35a2731cefd0c021e4438c83b485770f3c15d83ae819303243a48aeb02d6392e5c68ae5862e2b926f8cee7164537564e08dcd936218644db4afd95fa29626dfc9c108da278a3c0c7a31f163b443c041e7863e079a6b1c3170769343677385a697db11f42144aed8bfe17f40b584dd00f12b2e30384c90bf91c7e0b98a591c620ec43028ee7033e117e284862e828b09ec1d740c981ae1bcc0a280c90d0a052c6288f3517da1a140a58c511e6a05c41f883550d7e0cfe471845f045d032606481450d0a314437980d71a1a0c4435f822d044a095c38f81c9038e321c19f83608e3f18c43428c510296006c00b8aed07ba1c7c0b583d5159535561c08f089a1b1a144818d550e452fb618886bf044a3432477c0171be103260a286850de2035c5f686bf044a0c4447780c91a1b2b442be857f012903263428c510622052c064801b002e3c8443e8ad10ab22cbc31d8e22996b156c5e24bed828a1a14628814b0de6035c34286bf11c61c8c393874f0f420f7465a8bed02e21e441db4bed89c2238c65a81710bfe2fb451f862e996b238c00c822f057e2e72628c7671cc523be2bb88ee956f32d4117444383ca172a1abc01b175e110a0a5c4e70eca1c820a2c14b0de2270c3798981142e28444648949028a18c41ab89e51ce211b46148239021a2a8c5cb8b2f0ea6159c495811112ce1ad61f28f4e86af193c3288f35062e37341f786870d12220c0b98c451ba109463038ee70f36199415183568297051437886f301ae2adc0a5863104a215c456c893911fa22e450789bb13ee311c62d42518642) (ReplayFast.packedGroup 6 0x226c2ff4e578f460f743378d73153a36b470a8d6d0726263465a8d8b9346336e68588798c4621e265ace75062212ee1d883af02d637921c4c2a30e79018e1c4863101921be424b8063127223f445c8979139a283c4fb8c1f1f162db431f86410f361cdc39c84bb18660b2c1b68cdb12bd0b2e6c587a105960b5412e4c3384121a7c2c88589030a2d3225dc8fd12721f2c56c891e80c70e2406486f9092e018c44a88d9122a25bc4bf89750c7e190430c8dad16da2cd439c8a2b0f9630cc524884d1cad018e1c4866f0c6203240a286f91722018c1b68cb509763e3466d8964897708f470a84bb0156029c7384cb58c6227244aa863b19b6271225dcdad0cde35cc54e8631092e17746198d6909762b3465a89d8986718fc32086190f9633ec3cd8ad9909a0604291c54b0cd512ee66d895a80c708f43378d73153a1bec24b84bb128a3e344e989fd0b5618fc3208c3314561f2c3e7806300ce236c10782af0f722104352826504ba2b6421a804f0472368c4198523132e037c18783730b160d7c32e88eb821a04e225dce791c2a36b411e866f1ae62a7424b84bb139218fc3208a2b0f962924426861f0a961e6c365c1810cd512ee70a8dad047a19bc6b98a9d0c62125c2ee8c331ad21e84566874f196a1b2c4ec8d6d034626347458fc1097623aa745c373061e120423e8f31128e3eea475c373061e15dc6468f331e623eec34888ea9a7315dc7e085c5090211f4092901d084130ce11e866f1ae62a7431d863f0c8230cc69c87ce9cf302ac05389251ce324c430c866a847b08f43ae8ec29c0b140c3504e019e060c3c1f28eb7075e379614780789b670a3c6bb8a47004536b639b8e8d1c9935ce01f803d0d9935b633788631c2a2a7410884310d4a292459b87c3086a20fc56c8d451ada1eb26b4c66f10c62cd454e879d036e3b0c364803d0a521b2a6a4c91906d234ea365ccb50fa90e2606481450df228044bb8a070712272c47c8935116a1b2c33687851ad227d47be863f0c822db43cd85890b1628ac15a85011a9135a6163875d0f420f741ef89a506220f3451c8eb706e605c4603814b20791b2e4e588f9126a22d437d849713ea3df47bf863b0c7e19045b6879b056a1b2c3ae808d0f9e28ac43688410e762b642808db28d9723e449a88b519961b2c11e8f011b5a25725fbc5010f2d0e2650389cb11f224d445a898f07121e1433c867b086227d47be8b6d1afe1e6c2c487ad078a3bb2218c3c717ed0e264e588f9126a22d424b89f51efa31d431d863f0c8235fc3cd83c507121d743e784311a73210456c438999961b2c11e8430828b032437c8389140625ec0a28a1514161e7c3ae8aef117a240449e84971c2a27e45fa8d0d0f5f18743d74d0d80d229244298a2b0a963ac43344b9188562e441434bd7856e2f5a588cb7d1d82156c0d980c10b62023449b882f06120f8a1c9cb6d0c322fd47088b10828b0e2450580c91406051460786f9142a25ec1c9863113f218ec4ef85710b9a2f147da85c508fa167c2d28125008618a47e64393966a385431888bd120224f44e7886307260d941b68961061e34345668cb519b6277a686c8bd120224f41ee879d1a2a1b244ef852919690e4e4e78b351c2a22f4480893d0bba0e4c56689f90c8230cc0468209047620546b94cb58c9628ac61f8a48986719040704393939e385445e8901127a1e741c98c33187f188c734879a95b3003411d84750d99218e21e87370d410e4e4e788bd120224f43ce86c91866384c21e862110c50e260a280c9071225e45008393141e22e447e893906422dc454a8bfb16a2083c27f8189104f1ed4413879f0f461d5c68583c8872728042ee8a0f117223f449c8b71152a2fec5a882b109fe06240348b3710960e4c5358e950c8227da1c9c5251cf90e260a280c90df21d441c483930f3e245444a883512fd29967228791159520d65b88a9517f62d444678b351da20ac427f81891c250e4e60784971da2233c54e87511d861e7c41a81b70a5208f401e808d0f9e20bc42083e30b5a0e4c3c545ad8a5216b420a8474906b25143e4c30f06e639121c9c30b072624ac2098a64871303244bb8751028a303c37c85dd07121e7c56c8f7e87130c8424b89cb140e23e449a88b50ea2303c3cf88cf1ed6332c768852910ae06dc41a8da30f9e1e2c4208c3f0f9224dc1c48eb90fa930fe4e58a07001602ec23a85ab16d6400c310844090670da43e588670e7a018c77583070a4516be1678710828b03240a28909128a283c5038a1512fe3f8c4cb879f1d8608f461f88ce828b032460786f9092e05142c08833127a22f45018a0b132625ec60687390e6e3e9465a89df0b5e27e463a8069118e33be41d843e996b303439b8739117a240449e849715b21d6c4fc8c7517fa01a4758864118c3214c76c4ad98f3e32d43644833981e2b642c08c0f092e17743a88c611f4a2dc454e8bfb16a229ac27f82b103121a04419883b108e01a403f8e7c996b118c3188bc498c31d4449a88f912ee263c3cf88cf1ed630fe7688529036e24ec4164145981e051449e8901117a280c505899312f6273c1b48c0d04221ce439b8fa511fe223421a89f903df186463a8d7f0f8e1f0c40687ad050a07ba619c79f0d92332c3d08529036e03843ea4bfd8eb634e20a2cc0f028a2b664bc89911f4228020a2cc0f0ea2)))) (q (q (ReplayFast.packedGroup 6 0x29243ae88531456152c7588666828b035c31880cf1de226ac2bb8a5b0466051411e888f103212e42708b8c847b0c7c38f40638022032406b86f900c6293c175823d071112ee0348a4910a612ea239c75b08e61b2225dca2b0a962da21c4cf030f460f74187837319be2fc41a381dd03763f3404d8a46847b15c43188ef10b9a296c2d280fd0caa1082031c0111432032406b8a05141a25f437c89d100c626ac11e8aef1c2a19bc4fd88631282241446084bf0f4508f60088a0d019228144be8a1913a21be433789fb1c2a035c03189ab10c6250448288c10c7e190411e82a194562a14524406386220f341508ac5196a28e41d784e100c605c414a86910296006a150c6311de215dc52d8233028a32d451c84e100c508ce3b28553090232320a2c3f107de23ba031c81902e6223a008c0c90df20514031838900221cac3a18c07140e12ec4c78e670b5a2692008c0d701920e2403181450df2004406789a5035203241c48011028a018c06789a501ae1be4527863105421d3c3d083dd04662fb67738efe80230e24064814500c627d450380d7140223e449a88b50df2293c5f68bf515de1e8c1ee8cb5134a3844303861d1d0e12fc0088fcd054608c25f6ca4f1e0615c43188f7f0b9a2a042d28ee701fa0bf452d8421178b0a347ea4a5b8d2213a45f64a4784ae0d821c4c779071116b60b583d115c912ee77385710bde04147e243898b5a032437c814500c6293c06b83890976033c0d489a68977283c4fb88b911fa24e406b82eb0f3e1d3c5fa87a307ba32d44d38e11061e0dcc781860717e2337c66b8c9a8713032437c814500c6293c2d680d7071225fc4ba84bb019e25ac5c683e5147906a63cf87a30e9e0f740d444bb922a236444a849717ea36b459a8aef1a1a0a8c2f780788713032437c814500c6293c2d680d70712033c52784971a921e7c3d1874f07ba291c0d48fc9047a19bc6b98a9d178906a65278b8d097606a411984b90f1e0c7c5408eff0e4213a46404a47931a268c1088369171a12ec0d4830114b63a1a1c4c4971e0619bc37d8a9d1ae608f457787a307ba32d4523894513fa26b470c830f06e600444248bf119be08140e6807914ee361c1c44a478f462bbc6d68e15148e40bc5e2ce151b5a2bbc5fa8d0c948f0f7465a89311346342c0bc8373002201e447b82b70442291c4574af798ea200a56cc6071dce1e6c14783b915ed16b606486f9028a018c52785710c6216b47c585cd15b21d0c7738df11286168a56cc0c90df205140318a4f0b5a25e47c585cd13ee190431f8a0f0ae2035c56c89a7019e2a141758c9d0b3e257c03c860706da0a8c3cb8737123e0b2c102801095b3035c52787750541293e3a084e10aaa114431485188b5b051403186310b5a1d0c7738df1128619bc5c88e868b5b035c06486f9028a018c2d6897f12ea18ec4b885cd0c8218fc48a88d9112a15c46d68b35145602344178a4f12d62a145248c9d054601e2527c38705421d3c1f187a08b5b035c33780c90df205140318631092e177454e8d73047a3364527879d19961b242318c491c2a36b42d689310c762f1449445ad8a5206dc04687cf105e21041f185ad097e1e2c3ea830b126d293e3378d73153a1e8452780cf1f9235244c189a31c2a31d43208bfc949f1e843a7823d0cde35cc54e86311936181c77382a31aee293c56c8d258156029c3358930949f15c47c685cd0b4a312407e8a4e95b31e843a78acd092e36b43cd8d250c8228ac3e58ad91491349631889a30786292451581a30c9627642e68d3899b32e34150874f0f420f7451ec31709750a865c68631147a06a477f82fd051e35dc7f041a9971a3b9c0d4823305fa0a8264dcb2315e6227c74390171f9531263188bc51f1928f63188e75062206a45798cd91dfe2a046bb8c9b1b6506a6773828f147a1c92031c0c90df2018c0d48a01141e273445c88fd1272125c4fb8c1f17ea2db43cf87a31af61cdc39c82d91a192c4600b8d24947b17d41da443d8cca198c75887cb109a152c21e84fd0d4120ce2aa85188353018c06486f9092e06a445a893511f2272c50389f51efa2fd45b6879b0f3e2bbc33182b50eba13f468641a980c6032437c84970352225446c891512de25fc4ba8bf51b5a2db459a8aef0e7234320d4c063205e018c06486f9092e06a447489d3114a27246d68bf51c2a08f45778d0c8be32bbc68587a2897f2a1468541a98cde018c06481450df2125c3cf874f0eb61d7454e8b911ae61e8c58881a9097e01d403b84f10e8213842aa8f730a321e3c30385f1106627f433286631d6228f2419c7a307ba19bc6b98a9d1c2a35b43cd839307720ec42dec9a30786342a25fc7a307ba19bc5c884971cae278c3278651169212fc4cb8fc9172a2e3414a872b15ed12fe32883dd06e60c3c7458d15155a01542de877f097d06a606486f9092e018c3d183dd0cde2e443cf874f028a06a403a807709e21d0427085551ee614643c6878f0d261a443038605046220cc468871f019a3fb47e448338cde2a746b9879f0eba1d6c3d18b111ada1e6c1c983b9131a22bc066834a8353032437c849700c619bc54e8d730f3e1d743ad87a316220f740a286fb1cae27f44f185771ce2265c7e48c9f172a2a5c3958501086a08cc4198efd03523122738c57707ba3c0c1b9830f17e2345455681bb1876) (q (ReplayFast.packedGroup 6 0x1d741cf83970f8a05ec6e4416f8ae23b9c6f885fd09c2250c743403780460104418863100221bdc12c803708b6181c808816f0bf61a4c0a581a3035a18fc54286190c3a27344748925114a261c59a87cb0ccf387c59b41ad8bba27dc4e4893110aa0c0c70f8d690359116e3cd8797056a199a01bc041004618c4008845b006e05be2bf85ff0bfa05a477d40378dee0c8422188310c62096442a863b0c7e190401b90270bf615dc0a585ff0bfa07040dc84e11e062b6a01bc2590dee20c41908855150a1e6c3cb83b9056a1cdc01b821d062633320a5c693029605bc00c485593ee26dc45889c9126223d4457866f1b5a10ec0ef8b2b14f21ce410a8e530ffa166681587c68887266c4ce9011134e306c221879a88b700440118041106218c430385990f360c541dc826d88b6138403c819d04da403a22dc3150afe1814066845a84db09b41a3483180421a4479345998046181c3cd80110dee0c843cb844307861cdc15a83b90b3218fc3208037043a0c4c807871f862608747bd403790d200dc42a8831209d16664db88b1139224c447a88af08762cdc0ef8d450b11110e39b899b133a227448e843b0b220a260c28eee82df1d9c80e404181ae008c37d863101920044151816f116a24d450389a513ea18fc54280410512263c5d48e670c3a3762144c9a511f224d445a807705460a24303861d193612fc8054289844e0a22020c0c9134a281c7be80411752263a0b7c07301ae008c31880110dee05bc2b88443141e3e344d6866f0eea1c7c4cb830310f62344092831b0b8a172c0f284910eca393c2b8859901b226b40ac85f5176e1c9462a827b073e0f7453a487b8d260a346bb814b0e9e1d9c3d08b4907ba2c547eb471f844e1c7c46880fd1fb11dd634884e908522e6c62a471f8ae21952221c631004605bc06b8443164605d40668e8682eb2c8c579807300ee05d43ba90168887008c15180110c0e110c333c79b0f2e1cdc333863f0c8203845d483c31322246444c88dd209d038644e80e08ccf268c5d4898c81c3260c470891d01c2269a221c2270c0e0a265d2903882df01cc011863100221bdc5e6816f1f1a15dc2ff85fd03332edc221416f80222f3457980730082066438f857f0bfe2edc0b787a719210666349828d1aee052c3b38019162a3d52020cbcd15e6004417d8077044e01042bf85ff02de32441448198808301042fd8693051a0c4c7aa4041844e2e9433380408e3f21ec04a885f10d20c0c0ba866f0f1615642ff466784360a3416241b5918a242450789c113a6265c337843b14f2162410585610abe1eb46a28c6710d61ee42c8873d01d206d22d6c04d09550106020804507fd008e31880c900221bdc011872b0e86301c5f6816b06ae06a450343578e561e5c3cc86070772398a0d4ca0f1382306c4e940238c620324008818d0046281c0d4857117da0d5c3038a59164617f42d68864835303240118a0700221bdc47c8631031a06a47be8f7f0f3615dc1dc83571dfa199c14b829510ca1c7c0b9862f09c21812333ca6503ce18bc432855789c220621abc077051e1e6c1dc835103ce086c43241a9940e18c40c681451efa3dfc3cd857707723bf44778297052a21940b986051572155c270819d00f1008e318818d0022008c2b88bed051e06a450783570c0e296459185fd10d216b60b884e70b590d5e03b879b07720d440f3821b10d106a63188bed051e199c3188bed028a0a3c151818d03520f3c0f341a9915e21ec01b883110aa234431f86411b5a038663a904e8047004437b8023137627345078c1f08761e6c2c485910772036c2c3820506622cec4c8402380221bdc31881a9031a19bc6b98a4701c23bf41ab8297004517ee4698619115d0d5e3c8878d0e461c9c3a785fb0f420f741db40e18cde35cc54e8631031a0d5c14b829500461c7c31784e10c0a05cc43d88d3115e21f442a88d10c7e190453c8b351c3e082c07040238aee15fc7c6802310f6234c76d88ae8e3f06740b5860509ce07942ab887b11a622bc468809500863b6c2e58f208aaf0c7c38f8557002d0d5e3378d730c620634532862f09c2206439287270eca1d9c3c6860502e605c443d88d3115e23441ab8edb1e4129960b5819f1ac5291e00886f70c6206a40c68a4714b23bf43c6857714ca0a5c6594a658e321384393418d8d2213a40a58c510319291e00882ff0cde004437b863103520dfc51383cd11de0a5c52384e114ca15fc57a4a6590fa01040228a5b9f5e29e2523c3cd062238ec03c48ef86221c641d784e107ba402c3924719862234c403c41a9979a0bec0a28af3035226ec4e68a0f183e264421d85890f363a242c841a9851e01dc33781a88ccf1a4c10d831d1f0116b63498c51003106a65c681a9144d06d602684fd095506a616281e7040a086c53c887c828b0f4c17d828f044e0b12008c7790021018e1888e750e3100460088063174e03245028a1914261cb44be8a0d028a2e544ca41458c622834509875106e62992031c01100c6410c06486f90022018c0a281b501ae06a2119c2eb111e1a447a241b58ae218c477885cd036a049c7b28d38828b00440318995143203245028a0d0cde25f44a0890511821be424b89d1028a27ec30c88631c2a08ca1c4c57702e60c7c38f8ab9076e194414a801685d71a4c18e8c94846731d4577879f00d2) (ReplayFast.packedGroup 6 0x19bc5c883930f3e1e8c3a783dd05d623440b9831f071238c47738288872715c4274877502d618ac3014287806e15c401180c900221bdc3cf87a30e9e0f7414381a907250a2637b82ff051209b42ec8385171a101c0a48e86875b1a442748af31d3a32e21c9c7a307ba1e7c3a7828707fe0a263a084e10efe1462143cee70e862b620dac0ab014a24a423684a883530a1c6508e37180d018e01180110dee270403186f7133626ec49088e511420a8457787a3136e2a1425f861d1c21018e00886f7138226ec01b802300c626144db8dad1c3e31d44508921136e2394577879f0eba3432031c5710dee0c440a28ee700c61d0427080d71032168462d887d0d2230f2031cee7196a1c6403c83ad0bde018c14340378df6008c06480110dee096414481b5006e06a450385fb134906a637d81b50cde0e4c46289091382274c0d489ad132e29e4159845a87271bec1c98aef0b3223a449288a5133a261c2f6c303077e36b45d482a10f4638646858809030e05f419c820b206916663378aef087629e40158dad1656371c6b987a30e7217b466d8982872722844728921133626c44c28dad054210c42f841b5927222e44dd8a01139a283c4c88e1f08621e7c3d182d9036a2cdc438875f06af14ac2908d4c836b2d3c3c28bea806f1bdc01b89b9140e272c3cf87a30e9e0f741758b8513b60e24432869109d2239c62a87210e5205ac14a8cb906ad00de37d86f704b219bc01b88c5121225144e089d30352265c21d8a790426082c0da85030e7a219c4368d450b3100de33786f7153a2cd46b98aef205e00dc5138dad0cde10ec53c8b2b056617b41c9898c806f00dc4d845ed8862082c59b85af9a8a1e2c21ec32b0b190ffe5c68a3c85131bec01180c900221bdc14483ff121225145078a071382274c0d489ad0cde2bbc53c82b30f46386442489fd1a861cf21ffc2890046032400886f7087a0ffc49c88fd117226ec4e689a705421e7c3d182d907c2307c4fb8df50f3510f619086f7116a24d447c89b9139627d46a1839287ff0a2419080230cde0ffc5778dad153a35cc3d1902f087a27244ce8529854212fa21ec7a31b5a19bc59587390726362a1ffc66f0642008c00886f71362248447288a1136e218c1c942898192004437b82891382274c50381a9141e19bc53c82b3128a242446286fb00462bbc3cf875d13fa350c39e886710da1f2c3e38eb119f10a2600881450046032437b83ff051226ec4e6843b0f3e1e8c3a783dd05d632d403a8f730d2221a460f83890bd90ffe19088b5126a23e44e587a307ba32d4278839313e90a260088289144e19bc1888a79040a0f3466642898022008c37b89b1124223943378b3515de00de6ea843d136d008e06480110dee00dc50289bf1432008c1ff89d10512284a221c30f06b50ffe5098a05143210ec54a43d38876290a0d6c5910b1203ac5a641458e86051201bc0c900221bdc12c85dd0046303c01b893511f228047cd89b9035a280a01bc0230192303c00886f704b2177401b8909128a283c50a89c11fc606b65aa88cf1da20b54294885708ce06dc3e7882b15262d040f4823e806f00dc01180c9035a0042136c5710b3d06b66078b910dee06b437b8289135209b4150c7390fdd09b649e8901117a282c4d48dad166a20c431f8641054106b62b88631051224f448088bd141636b459a826d1dce37c452c85fd15da05ac0b8887f00f2136400c82f504860f4c4c98e1f03590f4e10e8e870206015c1ff426d8512010413642898ae21604318872d159637743a88757127223f442d89ba84db0a8c49e8901117a282c4c98dad166a06b6418863f0c822bda020c3d3044e40e201bc0230192303c00886f70bba00dc45a893511f228047cd89b91406281c4e58b55119e2e7c76882d50a52119c0db88570faa2024415861916da1e6c39a8733071613442d740378192008c60780110dee010401b88c5121225145078a151382274c4d681a916aa233c7688a7908762d1c39881ac806f303c12c871f006e303c38f88630642110c418863f0c822a146f98b6d156624f44808a0b0e72413a020c0230192303c00886f704b201044628909128a283c50a89c113a606a45aa88cf1da229e421d8b470e6209b2020c71f051200de01b87790c3226f44c98b2b1c3e0102144c71f10c60e1c19088311be618645b68ab3127a26f43cd843b051217e2418c9f713f222c449888348ef31cb46ee8b2b124220d44dd41ad85aa07842948e13035a386238fc9cd139e2494452883484db0b540f08e1310ae06b66d1902a80831cb439b8795127a22f44de89cf0876188c38b8a490f76213c0268ea8806f2fec3cd89bd139e264c53c843b06621642011c779004618c40648041106200dc0d685711dce09b46f841ad8046032401b89a5140e06b42fdc98f1efa2ea20d6c03700460104418863101923dfc2bb81ad0bfe09b62fe84e100f205940b4814b10c906b600880c9140e3df41bf879b077206b418a826c835b20c4432821d069a067438f40378082035c01186fb0c62004437b825902de00dc4628909141e27044e989ad0cde29e40d482b3035a0c8422dc303041606d43c58d450a06219c39e41ad93a62704507866f14f206a4159843b135a251448488c50df617744fe863f0c8206b467b902b1a6d06b63c485611ca607840f18ec30f3a))) (q (ReplayFast.packedGroup 6 0x12fc37b8b91074615c40c68a1d06fe14847438c5b020a06647228a17093e0f5c0b74199894a06642ff452186fe15c433786070c563b9c5fd83d7121e285c3ba8f0e897f00441d18581031a26bc50e80c91412284433786f91302033c24b83d3172238547438105071e293c781849e871f27fc50e8a851192252465d8a171f3e1e643cb861d0f8620dc340843f0e1e103c1c7878a893f301c25f43ff8ba63b2a1e9c0c90022033c2b88a1d1412284433786070c563b9c17e83d717222fec3cb8a170e561dd41d68bc511050eb61b988f6874700440c689af143a03245048a110cde27544ff861917521e6c4cc83b906a21bdc1bf859886a327fc4ea8a85141228443378863119225241e08b37107a1e5c48686f91302125c6198f97086a08cc11d830919962b8472d852b0ab611d2119cd451ebe1e9210dc43b0465079e2318ae0831b00440648a09142219bc2a48999031a086c7c781e70dee27542b885fd0992270c5048a1d142e252c65d83870cde23244a489ff1f3e10e4351820b159631d438787551931086e52c83ff15e62e3444187410aad079e50e8a091976127c7c7418d80222874064860707a627547738629075a0f3c3a1828f031a079c1a885211106086c1d183b487a7181c0088a1d174a181c0088549070e28740648a09142219bc4ff8b9117f6285c0f783e515ca12e42f9819302e61dd466a41ef94122fec33788631332243446489491c3e0f4c4e186f713023e541088435111a07ba2a4c387002228740648a09142219bc464894906420c441e685490b420ffc65d8a1713fe1e6435182b11f3e2fec27f861f1ce51686508866f0c0e18ac7738b9117f6285c1c98c07051e14841da4549879a0c841c38011143a03245048a110cde23244a489d50a920ffc65d8a1710c61a8c5fd8b510562188c7394549802228740648a090c0e2fec2a48a168b33270c5d18a788a930f341f28e0115ca12e428b8173031a220a290c5f502e6406444144bf8ae217f42708b2315e6035c64d87770e3a3a1c44f89431faa220a24fc6f71656270a22dc2810e161c3c3a984d087ff29645798883052e0c7425c83b5038205ac603814a875b32ec3cb42e182963cd4441829503cd0b3e18e83b485130b841d8428799e63a1a136c01b1c4509466a5878a847b0074084423381d216420d4c80910560b3c5a041358f7616b2031c379006f03844a38b1680471a94280873c802300dc01180c90fa6008c01b80630192004437b8023006e06a409a8c0f046624e447e88b91376282c4d3872d169e02bc5a88e670786209a119c0c900221bdc0118037035204d46078aef1b5a2a746b9879f0f461d44481893d0a5227e20d4cfa71f52303c0d4893911fa22e44dd8a0b13ba1cb43518b4f015e2fec5a88b970312209c59b820b064e1e942b3878a835306a4119846d1852043457087a304720f7403842339762277a0d4cbb1137904d601b802300221bdc06487d30192018c1c38c0f0bba04d449c88fd117226ec50589f70e5a1a8c5fa8b4f152a02bc5a8879f104e10bc10c87590eae082c40388470502134438741358192018c607879f0f462bbc3a787510eba0f7449e8901117a26f44fc80af04321f2c0d18eb10cd20c5c1bc89470a862c6c070823904920114570809311f632e452b40af8e721a8c158879880c73f8c3cf403780c600dc4d58011004628640648a0513f61bdc4df8a0d0cde2bbc4a08905118202bc3d140e186322d5a057cb4f0a5100de03180370ae2008c00886f701921e7c3d1874f07ba03840b9831f047a0e247188caf1dce2bf40d481c7015e176413640e185d615c4119888f0e86301c2748ee71c6d018e01b85710046032400886f70bba018c45a893511f228044dc8a0713ea2fd43cf87a315de3474623874f07ba03844d28e191a161fa41e087990e560acc15480d7026a276c62d8b2f1852263c3c48dcb188104d61bc89a5122e12fc4ae898f06d629ea070c0c900c6281c01180110dee26e401b89f50f460f743cf874f11f224d445a8c470ae206a414482eb07120eb44324063850e018c01b86fb0046004437b879f0f460b6409a902f04a2038447e88b9141e269c4ee89f718de2a141508d1d123e33ec2958dff15a604c42db40e1a05e1e8c1ee85710cde2e4462d845b15de19bc6b98a9d0f4636b42cc85291306267c70f8c2903660382128d02f0f3e1e8c16c82510f3e1e8c16c83dd0cde2a746b98aef07fe116e4f1846d18522b84086823900e104d614380230f3e1e8c16c83dd0e9e018c01b8011205e0bfc22d849f11fa22e450789a713ee31bc54282a106f2347448f8cfb0a4214ac5698e170942073409a81330856101c25f83b913220c0c19a449fa05e1e8c1ee879f0e9e1bec3378a9d1ae62bbc5c884bf093e265c4d689fd06060de448b896506d62cf47758d0b0872152475586a0893f2bbc3378d73153a40bc3cf87a305b20f7412c8dad0b3214a44c18e1f043203843ff8eb10cd20de448b895106d6127a2ccc9a30bda263225fc5ab0ae23d6c74381051f7e301c2708c9b1e06335c56d445ba05e1e7c3d182d91dce1d0c06b845b04a323f445c8a0f04a227da22dcee70e861e7c3a78d770c561e8c16c83dd0ae219bc54e8d7315de1dd41ff88d106f2251a1ffcee70546181c8178dad04a216f43cd4287806e008c0088287141e) (q (ReplayFast.packedGroup 6 0x26dc5c289d897c3154c3c14bc586fa014c5274bb7923234ec48a4ba3952e281a5d0ca0715c6283a5cdc6f51df12e46114827094db1b9c3418a6c850f0e1464941998ae206641434b89844a395227cc4ff09f2198a5bcca150ce2281a5b4c6ef04e12d963038c5a850f15c414385fe85f740dc1ce422785f6089c13c4b5d8a862de2111c68904461aea5acc10306992d5e17d827905821e0a5a6ca07132e30344bf4a2f8d1a28bc00d4b4b83b22f825a4ca13140a1cb450c4af584961b82247c48f05cd108e57a842305cd29c653888f28edf1dbc3944b3b84aa1b82591c09b012a0c7c1714b15963a0062457c53b0a7e1b6a171c8af076d0b7e16f82e30db92c2e108896c8e870a3c3a18722960b011402386de945f12245174b038a7214d440c4afd939e27e476989de91f7027c04e857d11f617f257bc9cb13b628247bf87f085cf1b7c17386da95eb14e429a86da95db1b7429e86de95b33d946038724959719dc3854ac5858208d255cc0211a312a76342828f0e8e1c9a537ca6d0d72142c03c424f8afa3f6c021824e94db1af416086b894cb1a1c5d94a5d81d20ce22ccc5991399200e45e8901127a200a52cc8b511f224d44014a57808e010c2e54a4f85ea092413b4a47941e36c4503406f8d1201ba144c2890769290e3968992947b1e6c3cc83a50e5a3df20c5c31d0315251e57586b889db181427685fe92870c5c1f78b5c9273047c585491b8a2a118247bc749186923be16f827091cf01cc1168a4091a70c4473a8e77068e08b407f807891a31afc06b86ba915f38c414d48a1862e0d6a232c47108c908363dc8b37009e0834132489f8f461e7c1ee874f05d5224e30c8b051d7d1f7e34287de911f1e2c441cba50bed0b866bf82e090ff0be411486f88f8303ac30d858a894b1e1425246ab8eb21f022f9c6ab0be5216e1ec885a90fb15747824779863637421eac3d50ef121ee67f8e10897733fc25d486d99fe37d2434cddd185d17ce34185f28bdb0dcc2f6480f8152203a432c3111711216e0398c9690ab16746044849863a3f4a41ac6771ed520c612a8cc0831b15bc0c642918cf60a42413c303188120663478b64901315bc69348078d0634fa3e9c5ab1eb51dfe3448cd2861b0da41864779861e3ada3bbc255199d1dd63498caa8ee30c4c788471f813e382a38ec4f31cf91c66341891a80d70b0c03546f9870a2c0a359c0b92069063e35c818f0d751ab62b38b4a8d53089473546818a261ae231cc4710da117ee102834c8bf30894537418fa00a042681181a50e4d00c61b38030819b03340c781088bef0c043c48a5d068d17ce35686a90d65028e18980a28be310ec4e145ef9ace25c22f6c30f1e623eea2dec9e50ea2277a2d6cd0f133116867cd8a088b33273c3a889d4858b08a4162455784563f622a4c19100f114de0938bae8a4313fc70244bf931e19bc4c844a58cf219ec3d489370c7216c224fc37f1fe9116e1878edc836b24e40da892087a72fec54a8b510e5a2dc401684ff0772062415883af166e09ec423870b1cfe1c3a1d6ce8711e60d241108ee6874b22dc50a4393a0120e4a1d1c3bf1ab90e4e2b885ff1f3a169a1c7c69109d20e921c4c11900850d467df8e8685c319bc53b88930d41090e4c1836b12a106662e9859e832f1e242c5418d8ba238240c684472025063670483ff1ec23e8a0bac2431e9105be14b8202819306540cb8346802305bc31880c900222824508866f1436243446489490bba28740ba86f7138627fc5c882e113aa06644d78bf5031a26641df83031752387c5a8878b0c0e08643f3880706a227945ac8c29172e159c6e587a503d231021a8c9990bba193c3288f35058e0d441b2836b07d6245c4b3435186060efc53d833504160a9405e9035206e1b3a0c6c57105fe2824337837f0a42316c7048e870c9e194402b810519ae063465d86a30f3208141dc826f015a2b6a0c6ce87020a301c0c64199941228443378a1d138627fc17089d50c6206644cc835113ca2d646148239021a0de41f2836086a30e1c4e18a09143a19bc4ff8b4f0c6223244a485dd0c9e194479a82c707ce0d4465d8a171f3e387c351842f0432082c403884708b50d461c9876707120bac44141998ae219bc1bf852106222c04722889f19be08740cc8a1685c3186421d8a790f36164410283b901b60cc47b7899883df02f4077418d8ae2316c743889f0ca204140c641998eea220a0bac011143a05bc0648a09142219bc37c8981092e05d44d780cf033216042b883d3172238541d68a811d0e0e3c0828a4f180e1dd4781807919020bf45e2419993fe26bc4ea861906a21e6a0bac0c90df2125c0088981143a05bc3188a09142219bc50d88c9129227fc0ba8581033226647c7821106d23034527872b0e6e1ce45c680d70d4a0e4c0f789e5118e2e8462f41ef8c9e1944170419993fe0e1c3188a09142219bc464894906420c441e68c870b422e4470a889f1502196429b853f033232ec5fa87990f2e18747394199872629b44414175870e05bc0648011141228443378a1b13aa18645c88bfb142e05d44cc836903dd05d618883cd190e05d42fb816b02e6301c0c6c7750296220a0bac3cd15c905be0648011141228443378a1d031a26bc1d18571172206644cc8e6717521cac65d860702de1dc40ba4199819200445048a110cde) (ReplayFast.packedGroup 6 0x1b7c23f86dd186600845764d3b86fa3d1a576c24d0dda0bfc1bc814907da32cc02b8ee516951c1e010868f0e0d03c609e813f016e03c255ccaed0dbe1c1c7f28ab89a731d943b380169a6315e45c044338f5210cc5244d2787da005a686c78d0af71c8c29c87268af315ec2bc809499f30de455f4cdb87de3a8a51bca371e0d29f653e83b081f703ec04a4cd9971a0ec228ac11706b907763418b130d76145473240c981920772167c297059d335e3ae83df0f41334e2ba8573012a1e345cdc4551735333e35d86b9045a115c03c4ccd858208c265dc8af05cd12d637484b481a31e440684cb98f2e28722bfcddd116909ae36d826b0dc515f62bf857d012932462e585c5090a176a608c1c9182112d63418e2e85730c3c04c85150a2e32441bf84b5004208743478d070f2615bc15c4cb38dda0bfc1384c9181fa15d42d344b5861e026428a850b012a1a342b984290912025e7988f24812b025404b409986fe337c78184b4812f026404b80168b5316a42d3856f0bb1314e2f88f888a0b1d8c34587410f0614143904c37849a1bb45df4c338ed61da400b4bdb890633125e7cfcf1fed2efe3458de897770ddc68a4baf9dce0ffa050c20b0012028419981851bd92cb63d48da308161632590c60d0f0a1e5c381c7030bc50d467738350962f1e7c16c87a2962314542cf4a6794ce1ae242fc707084a1b7a2f6c62101271ccc3cb401b866e0ccc0c282b51d01006627c8588802f006c00b801904da2c445d780930bda37e4582893b10bd2c161f28bce90b32ab406744138826134a136c26d1e6a006c00c8017162e0f7442c4af79af6249c33240478dda011a52bc72b1c99216600d8019002e1e8c5648aaf0c623c8442c857714ad2a864ea8619143929c61878e2e91f7047408c8b15008517062e081c705cd21f6073858a8eff0ee475347798f120dac19a442d9446122c12686e90d062bb46198779160a0c64615877f0a6d0fd632285a285e715cc22785a700d61afa05dc53311f5002e2ae8ea70f2e162415a81850a022cdc3da80690fba20ec437842d001603b419482f307ea1e2a005c00b01762f6a216c55d0b12140421d842d0e760bcc07680bb01721e2c381887c85e716242808d7f05e61e92065c8f3019629c2543c9d90ab62722286c50d028e2712534ccbb1439243e4f489f10e5a27b22e4c9c10876281a286c147186d12d6487807888ef08b403c4445849a2a1a210c40b08e910065d589f113fa18244e943f59ca219f439d42f39c3a0c145df873a82eb1edc422855b16fa16c45dd800b08ed052613b827505f208d20a0c68315ba288c1f68a68808f0bfc590404582823c7c1c2804701b6011418a8175068d011637b8385008e036c0298149043a01145504227888a0bcc00d404582820e1402380db18a607642868cb500a601142228227015a0bce23d8cb2844f05045564175808e036c0a0838518a60fd4556414982820e14629834d08021be2023c1750ba2174c1c2822708c6011c2ab82ff15d208e40a489dd15c2276a0a4c14913962b844e641498ab6162c57b8ae12091011e0ba8227096a0e1402980f502920bcc2e4821d0682011c23d801b1542099c21045c985fe1be2113c5c901ea14341c280530dee0bfc13b86f903e2089a2e4c141070a314c556830f07ea0d1a286c141070a03fc0ed8c5288430fb45a542f38282014c1c2814d05e633041a086f8844f0e14029822700f20e1402982ff0aaa2ba42608445008905d60a0838500a6054c65c828701ea07646678cd702ea10842e4850d0b92335c0a0828703b2014c1c2815302061bbc6488cd300362cb2286c6f71c66130c286822700f117260a0828700a60e140a980f519ae07640ba8ccd008d10862e4847d0841335e0a08053070a054c07a86f7070a014c17f855304ee1be426281f108f60112667c053199e1bdc6714ccf80a60e140a0828703b205d432c8ccd199d05d610e81750031333e02983850282054c07a8045122533363d3801a99730e1407f8c7183b631c20a0c6f7028132ae0a38ccf0b15051e2ae855b13ad050608d8147070a014c0a08cb9178a2ebc23d8117195505060a3838500a603d407f814119ae40a466684c308f6293c5d74cd7804232aa666d029088a3c0c03c82f91999334e12582f304ed32ce2a784c0828f051c1c2805305fe1bdc37c8ccd1e06087408b8043088a014c37b855519661302667cbab0c1227c2666c27706b2101a660c09f01360bcc13b80ad080d32e61c2805318e2131426181db0a1a32d67818f5900f132ce1c2805305fe09dc1878c1d022e09245d7847b1957010c10e824504e9326e1b5830701ba0cda64ccb710416252c3388bfb16a2148419383c70f161f0c69e8df6992f0814084866d0d4932563c7900c99271c74140870e99231a0c37482e68be327542f88a08981330244e84c8d82be40d2643c7330e6a1f0a640c74b0f05317e34186e50db52bc621585908c1f183c57886b898a3057c0f1839c91170dcc187888a9893057c1ce4c4780221ae2620c68f11e530f62a18782986b0adc14d438384560e0c1a24c33849a3d5a617c03f00763ad44764c09937e10ec5024a31939228c44fa4bfd8d0636725f8ca41045201e25f6c03b1775147630c855b17ea2dac3f88b7d1a52198c332851d034e04b44934af58dde2bd25f5c9f71392)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xeb44cb8a2186d22d221d6ca15037e0d943958a6913fa0eb41ee8ac9155e1e844f189f1049e3f8a1d6c9fd061e15cc4f18f8d17fe1e7c507874f06ba0d6c08682531d7a02442db870113e2040c2318ca301ae0eb2323c3eb1a4d17ae1878a2088273cc42b941bf882605dc0df8d4a89f7290c4c7441392fe25940dfc36d169105de4b0872d12b904d609a81bf003904d606981bf02ed019e03389a919621cb44d64067935e26b470f813500ce267434b8321113a24744708413078e1f0c59b8a93108213ec4d3866f166a1a9421982051fde0844105832705fe1e2c3568d3d047e267c4d0837915c20044231841504f22e6423a849700ad13ee44e89ad1356387c09a891d08260f1c3e388150f862a4c34b83210d8630dc4b58fef06d21a9433a82cb1ae9104e2098c370d2e0c844d5896b1fde0da47204413935a1e6c70f813500ce1a5c190889d123a23844d3866f0d4a3fbc108820b0866104c3d18a351b2a191c3208df68827269c337843305fe2cd43cc872b0f36387c37d889d123a238427d81a31d6206dc0d78d39146a1f0c59b8a93108e08fc5708c3d1a7a104c2f54c3d913a24744d08df7002230f43344a3598ea268a27dc66f08662cd4416443395de1d6c7504135826a1a8439b89ac826b19bc33889a7135230dc4b58e8f1359019e219813500ce03a471a85910f0a1482033c433026a227448e88e112a213ec2c4858d0a0614840718e4d1ab619b403389a712d6266c12686ef06360df42d7cb0d06b513ee21981350b021a5c190889d123a23843c28fb71bea1a94290811f13363fbc2c880530ba20df451a443381d6164430d89a2826b26ac44e891d0866084c4a586a50d4e26a4336866f0e7204d2219c89d123a238459b84330f0a362c7284433923a227459b88e10d4a082c2d74135934e35a43b1801312d5019e033850309f610cc6ad81349beb10ec3c286a516560844109820b1a8a1ee459b850309fa164425580e9009937c637480109bdb1d6c54c4de9852604926eac6ed05fe374629787829b970f742164dc9838a04a26d9c1f1045d36c60928127162929c653885570d5236963438094968b08145a24d9d8416358c70e4d998a4233d25fbc62117ee2dda6cacdad209d362e071858c9aef190475886648d2b190434a4d6d8dd205045de400b80163a926b4c3691ab61a947bc8d37056a36526b3c30701c60cda6b1c7850f120942219cdab0d461a8410584329abb1a3434790289a9b173471c4cdb8086058406c4cab8b0232aa08bc57d022d24e618c8938964705b45914bd98af2407a5ddc57d17b1080e189820296af0c3c5ab4baf8ae22eba2bac31719b515ce1878bba86373d2c07e410b8ae60c6a07ec3190215025607e809482cf059c04a416182c202520b6c16d01290496092809481e703cc04a40f781ee025207ac0f5012905ce0b98094863715d404a410b8636025206ac0d5012902d605a8094803f007c0854177803e05da00ec01d02ed04a600e81289a9325fc78a89c09a8725944bf8f17138134d610f826f04e21bd402b4203844a080a265caa113fd0d461a884cb077a025266ac6ed028210b20b4c1690129311e35480f9068d0d462b884e9089e0d425f9c55b15850c7e18e831e810b17ac04284d28b071e143cb85830d4114763c7835f03fa3a4228ccb170a39045e08d81170a312f0e0c081890cc90eae08183aa947f18743cb4a2f821a3af247bc08701121d7a08cc1191e311b7e79783ed0dbe32ec1ac8f1c906327dc6d289fe88471e3c5f984228bbf30cc3704519945e025228ac24d0dc1108e346868f01290f4e2458ca2874f005c08d83ed17b90aee11d8d3483ff1a3421140d981b20252090c193147e0ec40ff829a80870484021424f861e244c08f8c1d106102ee37888f6806b00d4067896a806b25d41f2836512d20dac4a683171a2a25c405d89731e16043401a40bb92d20dac4a68365019e25ac18b83e50a2a25d44c08969019e25ac1f2836506d6253418b8d1512e218ec2ee8d43074e2b941d7816b02e20aec5e1897b07a6412c28c82fd0516005c6198cd5049e28bc06b80bb0f050f4e4c08bb112f10aee1f28317122a0aec6038aeb12fe25ec4bb867107a61466825835b04a60a6a1d3cd4312ea25a4067896b07ca0d941b5894d062e34541dc8b8d12fe35241d387988a0f100c3c143a78e560e9c270850709ba25ec04a872d12ee1c643448c46874f1cac2b885fd0c06177c32c85330a7e0e9c28c872508ae352e4bd872d12ed352675c896e9a87181c4bf8ba512d2033c4b5831707ca25fc1b2836b129a34544b8898112ea23646a186291db625ba6a1c969019e25ac1f2831715ca05ac303897513020d941b5894d1a2a25c431d807905fa101c0e686649a7f113c35f4bc389720e3c66a4af195e21302533c9890c7626622fcc0210d1217e222cc11708b2299c04a4b698d062f0a18ac313062a02525abc0ff06ee0d1a07cc0f9012912b62568f7495db14fc32c431f863e025236ec6dd1b322bb41bc8235849a1bb46168f07038a2c347958f190d1e1b84092811716d23c4c02b8b57046a09d25b4c24d0dda1b84774801705ea293c5b484b3158a1e0a576c6dd1b32093437683751e3e3c940e28b0d1e563c64370811701ca025c24180568dbb0934376868d0dba0dd41878b0d1e491b76376824d0d1a) (q (ReplayFast.packedGroup 6 0x24d41638067181e2b040d58ded1f362d544678bb11da22f2416a84671c26215c54281a8893703dc0a9446986f217440298939178a2e2c2bc81d91a5a338c00b41a794d204c41638067181e2b040d58d731b8a069c50189350e6a2ec45aa8ed1119e190416a8e1307232a1441641a7826229a41638dc5092e2b040d5872d0e7224f40d38eb11b2a187c0c0879a834f2cd46e281a70c8236543e5861f109a148a0d3cbf516ce19a2060c6330c1a1e6c15a85630b662f0c3328d830f1617940d380c1166e0e447a943fd8e6a2ec47688e13119d0d4e30a8c72858f019c47d41138f06154c00b40d38876126a056c9a90e5a2692033c72b015a125c0698067187a29a40e080d70225073e1ee86271d790706376801305fe045c3468c2683571cdc3998a0282ff14ec29a85fc80cf29a4033848b01fa07040bf812706c609346a586d508c6034c05680fd024e0d8c11c835d06ca1cac0d58c1d02ed06ae02582631d9212a20bfc1ab0382019c24580fd091a118c0568777002e0d8c1ad82c7021a0ff408f83650dda05dc5a48d4b00963c5c254813d1bfa13f4555817e83570704033848b01fa123423180ad039e1ddc00b836306b60b1c08683fd023e0d9437681771692352c0258f1709522b343d1813d09fa06ac0bfc17f0715073e03381c1024e30ac2bc853283833cbc03341bf903204941ac868d0dc5045e376851480cf034c40c80ad00ce0434093811f024a05dc34680130dc6344c6a580d704720d4c1ac80170096146c131813b027a0bb40e6817f080e0ee40988a690f36073c281865d162e0e2a033c0d3103215e42e5813100ce0f74323864f14d22abc487406781a620642bc85cb026218c455684fb022e28844878067002e29a40df8c95062e020c5e78b21135106fe0d18aad09f602b479e8c1d1e82352c0bb823916923c543cf821117ea353c5018b17037d019e06988190af2172c09881171442243c3068aad09f618c4056851b14d2019c79e835d06c6352c06b837b04722d240bb804b1e2a08445fa8a03162e3db40dfcd1f037d019e3c78c9501fa0c5c661842b0106019c4d2411784aa2c9c68940d3826229a461980d3187a1d3c0e0812701fa122c08b41c19866034c61e812714d21d3c7a086d9022f2a9c5e4890e81a7070453440ad8e5628d437580ad187a034c08b876917b6154c3c1813114d22b241ee84051a11045e51a811708fe1bac6518a69015a30f40e0c74f08d1045e51a86eb022e07046198b3b002d07062e38177038213ec27680ad0966035c6a586d30e5a23fc4d446d3826230f436986d689db1bac5b183f1164507061b986eb16c603f406980ad187a0d741ee81c9038229a4461890f0afa13b208bca35022e171e1bd80fd01a6191c1ae411788c628d40568c3d0966035c6a5817702623ffc53481170fe22fd42db85b10b8e40bc01d80c30f0a159439c8737110a01a467786a481a7034c23180ad021a30f453481170b6d034e05686eb16c6034c0218ca30e9e30f45348469822e1e7a069c6eb16c612cc6198cc50dc2328c336878f1aba09541a9835901a631041718bcf09f502b6375848516c602b40938468815b1cac05684b30dd612145b185791b2e01540bb8a8d0b96290c31881310c322ab433184fb0a8603a457840ad8dd612145b18579182230cc37080ad0aa60fec3c144b38e560de416ec24d1dd20c6c3758c2d1e0e071400b8c3305ba293c57a84b30f0528be1f68d3a81cb015c0724a258e5a1cdc480893d117a14a44d4449f8132127c0ce862e94431944327801691f728043968a0a8daf04c42e3811314d11b4e31d8a688b8f280c3998735126a22d45fa8069166e214c2e3854b155629a22e3c93511f2280c33481cf14d23a545ad453389163cbc07e86d706c511a661983d302490ff6245848d1b6104661fe85c70b86047408c8cba87fb1e34512857887ef122c24688fa875b015c58f4113822e04c48178bf51a3a044c6bd83ac826328bc4fa4113822e140c817879f0c3e0eb4044875715862b4c23488bd1406159c2db87390f8637fc3f1813102250eb63cf8b170f460e2c6378eb1036619a42db8c29093a0eb450188b51402269439a8c8714920d0c54988111b86352a1d6c72d0e7222f456b438b837e280c39c8802837f1cd43968a58822f16ac31d83fc81af1cac1b281bf075a2884187838b183a30cc1fb8573155a412c1ad8c3d021a005c12987010912328c5348ebd121e035c08b43fd945e3dfa1fbc3ad14d228841c58f3107ba06fc1878c1d18660d9439583f707fa0fec71e85330da61bac5f046d3948630f42ad80590baa055c06d8ac914621632299c3ad037e28841b2830f07ee38f452183fb07fa0e2c7988c1d18661cac489811f049e094c48785790aba364c78e80590a6605343c180db01ea1634369842b19850e2e510830f037e0d941c58adf8ae6244c74981f117a928be39689f887170eb461e8c0f14420c845348a2f14862b7c617855b17e6315c51e87951cd22ddc6938501140624d450085a11dde0e2c7684a2f875a30f45348365037e288418783ab1c7a08141dc83d71aea383c2b8835f145e243a6bac103181e1e6c30383ff0b4e3ea46b4c42b0d49349e3968739127a36545054c578c96315a61ec9df0e5a276a510c3ad1a96288427d4a43939e1cb44e54a35937a1cb44dc43ad92fe) (ReplayFast.packedGroup 6 0x37618183bf067200a460083a31cce1e6c281818701ba1a5c0f681590f6a37643f687dd01ca0dac3c58705072e0e740d780b910aa057a072c30303da0e8c1df879b1cce140c19c802901ba1a5c0c381591bb228d4361872b18020d94154896301d20d9c4e8897d0162320c07242a982560efc3cd8e670a060c0c19c8029030e0e8c0ac8a49103a13b4600415986060efc19c879b030e399c60082a91c360e740d780b902b2184452e815f0fd6207c2768303077e0ce43cd81871cce0aa41ce80b91c3606bc0ac861102be1fa452e86190e6a1cac60083a306420da401a895b0c3216041ee860713fe10044fc88f5071e30dc70c80fd183e3b8c6de902c82b30c0c1df83391cce0aa41ce80b902b2386c0d781ed01ba1e6c0c3872b01b630041b2832106a20da41b5878b006a03bc33687d70fce057c2ee8a9b08021bcc48786bb0d72087c22780fd01b21c044ad435186060efc19c8e6705520e7405c879b030e30044e8835101de1f6440e84ed92760dc21a8ce670e56037439a8a130d0a2f2c1818e1b14360f7c1df833905520e7405c8159035e07b406d8c0106ca0e8c095836700ae25f451886f3186e243c10f86b9149e2834227878b0cf619e407e8a2d01b2146c136c043002d07b606e8303077e0ce43cd81871cce30041d183870ab2161405e81ed05461cd41548e1b073a06bc2f0815f0fd61f6c077836b142627444f7868506a107b605e85850ab2061c303850301b600a41b287b50fba03bc095836b06ce27444be82ff0de6169c2d1844f08ae115407e805704f208a410f807919ca17640b4812501b1037618183bf06721e6c0c38e670a061cac0148c01074602b406e8585017a07b4077836b06ce241450d8a0512fa387c61b8a0d02960e64685826d0bba3392136cdc51bed052e3da87ed13a2156430381590bc2057c4f781a3071e17fc6c0814b0cb209b409287a683db0efc3cd8e670a060e8c18187d70fba1f9c3da8e1f0552386c504839d07c217840af40dd86060efc19c879b030e399c281802918020e8c3c581ed06d603744828a051ca2199a0f6c3030f16399c05686fb077e0ce43cd81870a0600a460083a3064213b450288f9141237641b482a91c3600d461b839d140202e433d86790f621ecc3f687dd101a07b442acea701dd13b61df879b030e399c281802907460c0c70f8e1d0f6a1f1c3f687dd101a13b481a861110a9243e3c687910216087c4878f8090ab10c41df879b1cce0c0c2c280e30f16057c0d7885483db0f7c1f081ed189121563678fb110aa07b2512c3bf0f361854733850307460c0c5128a42854b0a943674a43920e1e2a516c905118228b251aca83141928c637982ff06f209e2512c5e11a7a078c413490785663ca4483490f84f607e45e8839690ab021c0af480b8d1613ea1d1c941077e0c0c51280db066a0dac488805f00b601f403f805d00f6215452c8339041608141b283a3122a243c49288cd1112399c3cd8b510e5602b434d86070f160bfc518892d0bc234f4405903494630e3c36980f7048a09c2512c3bf144a28c44964a25921e24941df857112921e6c30385a31d0e10ac4988dc719fe173431d892890ab243c49283bf06060e1c51a892d129215c4733879b0e56181c0418df110aa28942d348d18c7619a242ac0db0672081446886c10d0a215251ac3bf14632a6c4984a25885611546e3490f9752186449849078d3635c247fc40f1b1123ee30a879a91430c3c4898e931a29215e1878e9e8e97329c04a46d98b3a165c17946d78afa2eec6ac860280231b9400846d58652065a1f4c17107d11b4e37680108d670c3c7dc46958dce0042335c6750c6b0c243c54627a09633a41ae460b8302061409f45c781ee16921fec73307f916ce07e879282ff0de43d3835d1442191c0bf85ca8a8b114c2634539863e1e4a29ac10305e513ae39187270a7213aa299c3f107de005a088c111021e28b2296c095068d148e3c7868f0d1a0254620451588c631a227dc7630e450bce179822d157a16941a3844f06290bce1a482f3069913b607780090d6512ce18f8b8085e71e3c179831488d73c5c5548f1487231a246d2438b8c1a313a17ec6350c16151433142d78d7a1b04344868715d61d2c1e8816714f9041e76b810717b10b1e18a879283a318543e141ab92b203a44e341a98d1a04920d3c3e51141002e308800a82ef187c3cd415381ea1c040a941318d9a0b5c36440ad85fa06a429681d102ee0b1c0d38131146a019c0d58a690b422cd4320838b0c3e31d4542879b09f602b40c28b611af2290a0d4c2fd00ce303c16381a7026228d46b981ab0d9211ac53481a9166a19043d0872d071624f41c842fd858e069c51a8067181e29a46f682c7034e04c451a8bf514d206a40338c0f1ae62b0469381d102ee0b1c0d38131146a06a43d183dd144a06cc18b8c2906f6345461e41d180ce303c16381a7026228d46b98ac10e5612cc39684ed14d207443cf8bf50f461d3c69383dd144a3ac434a83170cd232f42a180110a0e1e0c1d782fd05ee1014483829a83a30b1c0d38131146a12cc5348b350e5a13b449e8067181e35cc560872b0c6e19044878d270022187c0e88a850f3619ac0c285430a2a1d3c3c182ff1a96035c58745159ae620b43d044ed858e019c6078ded14d112ce0d38131146a29a40d4ca030e6a))) (q (ReplayFast.packedGroup 6 0xdd437a8a70836b244402480a9122a029405381b51bae3c7a159c0a9122a005c3238f1a80932514024891906d624444988365129240bc31d82b312522494756861917522472159c6310c761042024c0a9122a0d944a2830f126201fc03e807b00be029c02d80ab00ba3494303860d0c3224b449286d314e22964722893d0cd218c4024425f8ed2025a0eec31b1ad9052e683821d021502a605481379252252405380ab11a224c2054c94101520db4488836912320d944a4807b00fa017403f805b00be077448f82591226047c11c851d128a2d54159893c81530cd448889411b1e081409b82c701b602a41b98b088153252403d807d00ba01fc02d805f03ba247c4a0892901520294131825f0d8e0cd44888c69125a0b1c0da8751127a096448c8bb701d2052c4924137929201ec03e805d00fe016c02f81dd123e097c3a8893d0e9e02a4052894504c608e412c813706e624645db80070e7e1a1448e831707ca0bac52687211e820d8c092829509ca005a09bc335122202a4052894504c608e46c78205014e069c48e800712320c3c1ad835f021a04dc06d83f2866b02a4052894504c608e41bd83351252244c7568919000e247219ac949066a1e8c31d8930866b01ec03e805d00fe016c02f81dd123e02a4052894904c6097c363823907ba1e747a8892906f62eb41b0425f9292097c5ad893084bf25243d083dd0152029413182391252097c4928f51122202a4052894104c608e405382c7027a03a40868919061e0d8a12fc0a9014a252413189290f3e18c43d083dd047209640538d2f122204f40868363062e0c3c067891c83bb097c48c81dd0f221e3c4a2800714a2247212fc30f03bb251402e805f00f601f403f805b066a29640ee820504be2dc4401433592820cd40ee82051b1d0cd637281dd0d060d941b4836d123224441168225183a355461985110e921b6c28386b9068e106c07a41dd80ba01fc02f807d00b601ec12f880303ba24644a28be5126a1a0c3728a411ac22c4c215872b0d06097c4a081dd12320da44a280a9014a098c11c8335124211547748925074624743cb87990c0e0ee4308892d07d205ac42486d6866b029405584aa858f0294053836d027d077602e805f00f601f403f805b03ba296412f8945058e200c5a883b9068a036c05280a706ca04fc1bb891083bb0b1c06d80a5014e1a0c37281dd06ca290409f80ff12210b1e4a2825f06960ee43cc872b1ac202b212fc94504be1a2c159c931205e360c31886070c1a186449689250ae22bcc163425f866a246403f807d00f6017c02d805d1abe29641598239042202a4052825e85670acc5df43358d1609644718335046e0b0427d43518e7e202a19ac25911c60acc3ef86b710150ace15986e512820db41b4891112320c3c60e8945126240bc6c186310c0e183430c892d124a2d841c942fb887612aa159c0a9014a098c11c868b014a02ac3b186eb1c4a1b8a154c4470b490a9634586e31e5a0d7a12dca1d1fc62e8211dc5a70856325a0f6cf0310ad0746665823b15c214ac23a417f8d1639720bec51f0cc905661bf8b0082971a1439f869515cd039633b8a16809315c457985fd062a138404c40078642033c0728259000a037401583a3077e0c0c4ff8a9b1cce1e6c15985030f6a241c3f6878b0092001c00481e305f503960028a8513fd01261df879b01ba1b3c7d881e30bc2001a002c0dd0056399c1df879b0a060acc1d180e5000a01243da88210fba04ac181893b120e0dc419a878b0b0a07ba024c61f13f5001607280dd040a0efc18183211cce1e6c39582b30c0e140c002861f086218540be825b12760e644138365006a0f740f182ff11ea279c4e486d3122e09e437c89d9009226dc0a589f5042e1b043fe842b10a23aa2002ce67077e1e6c28180dd056600ac1d183030f6a1f0c3e387ed0ff620340418259120e1e2c0028159000e00240f18397073a0f840af400781ba399c15983bf0f36140c1d1802b0f8e20343e187fb0f6a1fb4181821716a240d4063815f010e06bc1524005800a020400388f5042e2a6c5a88c8c82970acc0158b510d3640d43c5880d0ace15943d940e5877e0394041825902fe052c54d88f502b1052e1df879b0802160404182591cce140c06e82b300560e8c181895913ce0dac6368dfb0f6a1f0c0a587ed0ff62d44154417f81ca020c1df879b1cce1cac06e82050bba1b4c0bf86970d8210ac0f681d11bb60ce602b8a3083a3020c12c8e67077e1e6c28180dd056600ac1d18303139225540e88c7506d637ec64387b50ff61fb4154c21718de31420bfc5dd01ca0efc3cd8e6701ba02b437d817f1efa1a7c0e881ed8c321c5c4ad41d1877e25541b58dfb029505fe2b885811cce1cac1df879b0c0e02b41c786fb01ca020c36985dd05fe140c06e82b3005608141d1830306f203f41388245016a052c46a895b12ba31d4105869b0f861eb43c5856512ae04940bf414b9cce0efc3cd850301ba0acc01583a306060dac63687b50f8e37dc6ec87ed101a082c81a8c6f02bd039673383bf0f36140c30380dd05661cac015820507460c0c67289fb01ca36e463a89d10f8e203449d897d120e0bfc3c5837904f209c402b82451bb628145a4820b16a20e3c81a80b50295056606e8e6705660efc3cd850300560e8c51281d081cb004436984af1409) (q (ReplayFast.packedGroup 6 0xd6a06ec6f709790206346868f024500ee18a803a807f076408e8150807b07dc07a8687046100ee07a83468073001458b8bf515ed00462e98fa3062a1e4408182a8800b020401e803906ca0044482800511fa00ec46a836d11b20ae416e403b807a0c3c0408011007600fc0c683ab1f4623b415f8baf11e2158c2da403d80720d940088905000a23f446e836906d6236446a86ef00a60c6c0ee824d177a0acc0a4403985f600e400883a311da242400288fd02fe02b201cc081000a23f400882fb11da28cc31883a3090a242447a803d0072312c4788a21121a1e643cf83b90e9e2bd446c8d4704c2237410286b28023241400288fd0022020406e88dd05722364484816106ca0db446a830f0756337c1028aeb180e23e45b8890082c3001447e80110102037446e82b911b200f401c8261040a020406e88dd007200ec1b983ab071e2c2206ec909000a23f40b080dd11b105860b088d5120a0da400889090102001447e803d0072001c47082631a8e0bb438c8aeb07ca0dec5c681db080d058648288e5000a23f401e803f1e2a081410888f917a61a0c1ce40dd800e0d0c470401191ca037447a88f9121a24140408909066a19144768039007e12a42a184a7085600f40b08011073223640eb86070f2e1a7c78a82ab11aa382446e41d78102241401d859f0b4e173c06d8f1711a90586484800511fa1d3c3b1879f1202196c5fd4011920a00f401c878305da0fec17f88d904c60da400888dc81bb239400288fd007200fc34186e51ac21ae4215816118660fa406e854309450376040800511fa1a0c37286b9089e358438c80dd0f060fcc17f840500f208bc0e2c315188d05860e28081000a23f434186e50d72113c6b0871901ba0fa40eb88dd02c2333a0ebc20501020fa415588d9045201e40b0c1d702c1037600288fd01023584102871912123c0c5c688dd01ba23821f4c205043e089446c82ab11b9058607d816103410aae1f48904838b020400288fd0d061b9435c85930b3a165c1558d61040a24341f988f51dce071447842ab810224141b282f311ba0da41b588d9055623520e2c637000a23f46c887a3038a23641ee842d11d90fce4828205000a23f4372868311ce08a446e88d907d30da46c843a381021914476800511fa1a0c3738d4c873b10ac37286bc85671a3c58641a9890a1bbc1bc8445146e2d8c0d44081800a23f404088f511f223a41598c2f11ca05fc4808df31211020604088d911d2001447e8cd5185d0ace01c803f1b6d0aae00288fd00271a0c376824d0026050469d8c32849f3074059cc33016502064748c2f121a241400288fd01020db41b488d511ba093c2b988f107ba2abc47a408191d2020446e82b311aa3abc4708007121102060248039007a09841028263055623a400288fd010200ec440837312120e74478824f11aa04ec09e80e701b60d341dc8f030f3613c430c87b517810e7618788e9167e3a9a1ccc0050dda23f219ac03b007e16dc31d890c856700e401d8d6a845b0df449c401186da0cd2002c03d007e0acc00288dd007a00e413c88d900220e744728399040a08b41d183e90892114c18a8079188e0d9413043e9921a00fc3ef88cf12010e8e00288dd073a239401f8f0308061d242aa80bb0f0619b45ba4399873a239400288dd07320e8a008c0490d2e242448688f5007a2204378801111ca23c431b860d16aa2fd43cb879b1a3e367a1d1c00511ba0e7447283a308a60fe21d1c6bd0d821e3c344868715d603e41a5439d921a00f401c803f094e1b4421587df120109e6115903906fe1bcc11582ff04f21aa478183d90e92290436086871eba114c07a805687333c0c3a48c88872f173446f438f81b604ec46a4005921a0bec476803d007e2b8447c88f51212001447086d1062e24041c78ad087272b443ef844f01f90e3e2bc8577113e18dc47843358ae623520bdc0490c1a312c3cd85e30bca0ad427b817b1bb10bee01d803f121a22ec47a42b395c223e20e2c5631a5106d634486870b8d04de187824d1e4a0dd478f8b0d1aba0d1a078ca67131902ae14b828f02da058c26f80788153221c5628722814f188467a404980922502052c5cd08aa334c64e407f8f1a15e40f886ba80fb1e3442f407b85fe0e14574405f82ce01e202dc61116ed012609b80a9122a0de402d89190092029405389450746247455f8ead1bdd017629d864680b702a448a80a500fe01f403d805f00b602ac02e8375061e03c40228921095610ac0da8a5905f624940a58e3d0206169c1dc86070f3625120dac0a9122a03c4498822b20720eac1dc89251d722512078c0a9122a012405280a712220cd448883210092029403d80a700b6071449081b505f616ac09f813d01e202dc7308114838b244418780a9122a0dd402480a500fe01f403d805f014e016c02e84970726071448f8397125204fc09e80b7071d07160548915049a3c9478f81c51dd20aca1cbc321009202a4052807d00be029c02d866f027e03c406d87d70fba0d243ff8839040a1a9421f800d08e208fc57043939262244402480a5014e04fc09e80df071e24a467f863b12910e3e03d807d00ba01fc02d805f015224540868f1f123e0c8446688890b56045454f87e10fca08e43fc8dab10862b8423a800d0816085435242fb814a02ac17d4335926a155c06d813e858f) (ReplayFast.packedGroup 6 0x161a0dcc1b908821f644f482c7136a279c1b2830f1c8a27b461b89eb0cde2d3c12c8321115a04ac5b08e3d06de26841dc8821150a1e6439c82b283730d9422087d913d20c3c4f987e313420f341f28c43147206e406442c78882011418782c713d227cc3f189a1079a0f9448cc3b1122b30ec62147e388820c3c4f38365115a391454282a113da31bc61b89eb093719bc219870488830d944f7898b06d20dac4b989590882262c48a82758ba61f8c24d85d30dee09d224dc1d90935245648a89e7136a001c4d08ead13ae27cc6758ac91b8a30a458b88cc865b1a8c1968798888327bc1b5895906ca1104756867a922b27ac1a1867b800e2682220c9c70802275c3cd832f16d5078e0c286bc828f160419383311756001c4d084310b0222b43cb8d7f028e162c2c88e590abe140475782a912b220dc0f184408357246400389a10b02359c48a8795028e3abc0d58197066d051e21888ad13ae051c7b18bf716d60aa4194878b11fe19ec1d149158b02245248cc581078a24565d5879a91ab163481580ec8f4b2b0c5fb87a4829b0e14079814c82df0c740b74807890a15e42e5431b8d062354403831b0f2506663188ceb1dce066246ac6e70d06115446a830f0632346246ac6830f26201e669845514da1b9c58988d51b66201c341877315cd235622a810b044a2c4a440c6891735202e085880a90ab35dc6bd8716807335dc01c477987221afa38ecf6d11a91c0e3068c4b0e060302333c66f15c204c442a43f397ea198c3cb879b07e613f433346d7861e294a19cc5d31101099653989d083c722b44e389ef01d209944f4836b0f0a1e242af85610ef231b419b83c5067210dc0f186d70de625ca0f1c205115a10ac21b86c1055201a4395873f0746212c4f681e30e161c3c293871c867327bc1b589c701d222b42c685910f12157c2b086210c460cdc36b897301d227bc1b58337040a22b413289e9092e04ac19c4265887616346bc86230009009e013802b04c924461b68d52921f090454982a884eb09d45e280168ef71dec203490d8b9a374a484c979176225ea049c61d0125241e70f81d6920b032c2f54901932603a44b048fd8d1e1a3407a8c40803f007c1c4458f805a00a42c748f990b631522f2c6370f462c5c6e285e5035e1c5a47ac3c3082123c60b683b091db378c34a48e993a61004609480f9556203a472c6950d49155e2ab8e9091c307c412b48df8f56032a20ec687083a1ae2189c31317711a063a4868091bb038c07587a891b314bc39248d5866a1ed2468c38116b123360d987169113121c61c47e382021f8a443ca33090a194465d488586f20c6c1268f36801f1e1c18283070d4a003c677488188aa2f2c0dac78d036921ee3c685a28fc70e14638454f85de0aac40a44c58fc60e3a241c4830aa6131224dc11b050d09d6029837d0a9e01e4097844704ea0914380849a84eb09d415e82768a9f11442a784c690db18dc3188ced1522271a28ec6890d061472357c8e3156d01ae34386890f1a2bac35780fb02ce169c03583b090bf0c44736485596e60e3a428c6831a061aea2e0cdb514662a3437587690b812126318860119d5210e0f88122907301a441d41238632048a2ddc0fd024a3a42261c4550986131c29885bb19c238e23fcc7f909a520b642381d6904f042c2d3481f8ade2eca28ec6870e021472407c3351aad202e04a85a290071a2c4014535820614d43b8810a90071db439447ff813e026c24747fb8b4e115c781414b8f22052a3fcc82b073101f6085856f04a601f22dcc48b0b711c1e383810a8f97115c3e54707848e1c1a3f4c07319020af452047e18ade040c1bb85cf05e51f66379837514e111de23b83f88faf1e34742810a8fab2c1c6198cc9002d1f3e343868901e91f2e3a486c08f8f08740ac47c5831210123e1c0ad0f2d1ede5048ec314211ed639a873303ad1ece1128e0c851b0a3403c47b197ae1c8a3d6c3a3071d1ea61ce81d68f4b0cd40eb404980923762002c005009237d2005c0050092002a088c005009204421fec04907f91c5e002804910591c1602480051b291b8e0028b2c85c3001402482e08143012405046d7809200146e74175800a01240ba46d3800a012472346d18092001464c401b8092006a367c04917d91ab600286ac8d8f012469b420d80920832119c005046514a602480050a511af60248e72894b012400284a48d57001440744bb800a12ea34fc049000a1f521cdc049000a0e6a0d6c049000a06b234dc049000a2ca234ac0051ca119e600280491d29199e0248eee8cb300140248c648bc3001476d45c7809200146dd459d800a01246784597800a34f22c2c049127d147e02480051c911446002886c89f7001402488848433012410c44ed809224da25ec0051b4512be0028d44895301240028d84894700140248e18888b00140248932882301240028d0a880b01246fb4403800a012467d43fb800a249a1f9c00510f5003e002800e87d300143d443a3800a1eb21cec0050f490e66002804914550e3e00280490f9d0cd602480050f950bee00280490f6d0afe00280490f890236002804901190ace02487b4855701243e34069809201a2154c0490f85098e0248a4883af012459b418d809224aa0b0c049000a1aaa0a4cb710291019e03387968293281c4e98b790b921a92091c35f1b92)))) (q (q (ReplayFast.packedGroup 6 0x11543ef8a8113da33ac5d84181828e271c4f389f30c0e060432080c9131631d431f88ad0f360f1438289e90772287c6758631070e0f9418b8d2f15a227b41688973188633e40dd889a830327cc1c389e70f4605f658b8854828f279c064898b007618643cb879b078a051c01d80c90356262a09ac2b5104a213443383c900ca06140c081350e7504ee1e6831106960d1c1bf8230826b164421d817c819303244f9830f13e206fc4f68321186e04ec11082610c6233ac0bf81b90582176c12a85c281930c3c1b989f10642279c45689eb026a275c4f98ceb063a36f413083f3162e0f7409d861d04f227a429489a10e2e0f3429281a301922b6a09ac9f3037227ac1b989f1026a0f741f283eb134206444f482790276088447087be826b27c44f589e71b8a06e41b988ad0ae604d44d08a8518de14344f4827902761efc47089c7013e0b6c75d8440816f02dc1f441bf837e27a43e489f0837f27cc0df832113ce33b44f882610fb204ea292c3cd06220e045b08347138e10045bd42a58e6a1fba12ac373091a122c12982551e46010c2f541bf83721bec0df8253049a15e415242d3861e0dcc2b98aad080e049c06442a593e204ec5d58b830f8506fe4f581b904722d544f941b986e627cc221864707ba0c3c1af87a10e9e06e44f68ed113d612340df41b993e6279c22183dd06e6069c48987a30c6226846378647061e3d041af82a513d60b4c4f8819113d206e4342830f06e6096409d82c10b86028c2ed812508922222169c51b12b2118c2438481024a26d40ef801d138e028c4f482d30ccd0a9624682a488870dcc22143198af20a5c686421f93da19e43cf401d803a0f7418c89eb0d26279c45689f3043e0a5c4f887a1113e2b343a786410eea1c8c0bc872b0e7e1e644f48705056229da18ec9e71592275a10fc31913d600741ee89f3134214944f489f10323279c45687a30c8218fc542850c803b00744f4831913d627c44f388ad13e636b46e28191131619543228a1f1592227c29489a08323279c6e288ad1c3e001c63a89a10e0a190444f401d86321a4c01089e713e614944d0831d05d612e41aa874f032200743a38447013601dc656821f11c22d6c7a089d68a4b27c434980071316089439f86bf08ae0fe2286c2a10e090c664f9831907ba1e843d1874f19d63cbc40c4319863230ac129835b13e214944d082eb052e1432292c00706e6262a286cf711e5913ae1bd83170c4d111e6f284ea85d30ba40e4853f002d0b4641a867708663b445d881b70e2d02ae3d082d1088d017e14a828f0156005c26d871f00bd13d614a828f0346005c26d871f00be392a23dc30d095d111e385870d0cfa13d4292882d09a10bb639b82628593033457242c18af20dcc06880a3102e08140f989e906be0d6c7a08b710b7e191c4f682a51a1a27ac3958a7684c322b44f3840107e504d655683d5026a28e2110c13b061e08842ac87850a1a244c08f8573047230741ee89f30f4618c42e58f1d08c61b344f5422184422e9409d89c70442222c2c54221880204ee1b9830f19be04ec4ac85fb07563e8c29a87e1044a11dc1dc85d30216115c5b2879a8277279c1b9830f19be25cc22389b508f608141308f0308ee01e442b89e917ae0b0411080db02760252130c9ef0076279c4b98447136a012c23d820504c205dc4f98cdd059204ac1b988ad09e2153c176879b0c0e115c095830f0b52036c23542ed85da0c841dc82ad08821af4131851b18de0e622a7c4f100ee0b2410288ad13d208c40ef854f0f3229dc156890e8a9f0abc2a741778c1605da23dc04b13de00ec1b9830f115a0d145808b0907f20ee44d080db09e21e643cd8f17027e1cac08686610cba35944f9842b0f461e7c1ee8d4f1a1214a435f89e8888f0dcc1878447068a2c241fc83b908a21e643cd872b0c0e2a0423d80950ef21cac05684df106511ee4eb89e706e62c044d08a8507f213c4095812303be1cac456823904a607f44f586bf13d21ce4570866f03ae0aa423886ad1ebe0e8a223c12b06e6111c42b83b91e061e6c22886070b4e2a04421810a888f279c1b9830f088e07c44f9835b07ba191c56487a313ae18c4404444786820dcc1878cdf012a111c1c880bb08ed111e223810b040a04ac4f4823116e20af44f68691088211ec61c444186e60c3c3238407019206ec2f5413b93de0dcc01d804b1e2a2dc411c89ed0d2204ec08683610c8e139439342c79612210c0858ab5101506e613c8972807711041b289ef13ce06e44b9836d12b200ec2fd89c7058e3ab44f98ceb0a32275a163c03b13d211040dc89ef12e60db42fd89c706ca10044f38ebb058e10ec4da87970d3210d439b80ad0e72256445689a1150a075c11981df0cd614340bf88a08bf727a4187895913ce22b45b081031f460eac7fc89a11e0607c4278891313e633ac5fa82a118de2c5c201403b93de06e44b9836d12b2279c220836500760ee47818eb9138e040c22b877102162d4c3cd403b888227bc0dc8973061e0db44ac89e706ca0d1c1a28b571f46036c3e7822508ee271c01d844d1956228408f84130ae63cbc2bc8cc30b9506e622081b904f227a20dcc9e70372271c5b687370e72279c0dc89c71be627b4200844106ca22b43cd83b9058e1a6421d8c3713d627cc59a84331aee203c3658704858f16242c880db0bf6) (q (ReplayFast.packedGroup 6 0x158c381873318951946190836b0486001c4b243e38d060f8a2d7c68f04a616ba2efc24b0bbd0b9648982e50ae5028637d80a080070c1400145198c761462090c0730241017e110805e8b7f1e3c2df41818d0e0602316c073153917762ee862c8c07177432b44ef8bba13ba00ec603003917fe2ff801c8c9f3d3400e417382e600720b4c1690039138e271801c8c5318a400e462b8c5600722fac5f5003905960b2801c82d705ac00e417182e2007226ec4dd003915f6328801c89cf139c00e45778c9e007226cc4d9003913a6274801c89c3138400e45718afa0072106c577003907462b8801c804f009c1064149801a0742050c6970291000e00180a08cbb1a0c55c465b8042214216bc7df05ad194e2ee88e88c8b0f0447a460b910e346a035c78f00d5093e375824e8c0b352450c43a786f60e9a0cfcd43143104860cf8120846b03f411a43898af20e22300c6f317e117f61b68b0e8bf700a446e45eb81fa336a088c37711410006000811088d31bdc23445d3805a1b4a2dfc68318810fae1f58cd083030c540c045b18b562432275c64709d5164e34888888aaf15bc38344838dd6120a2a7c6ef1109152e2c986d88a8f15bc6a6453f86e617aa291c6830a4514d63b48bda8a5f1bd443f452986fe32d20a0c6e90281149637b8bc486fb1a2c3b742e986fa0ba21cbc56f072d080e34482028487090c4d544ad883612b201ac03512f9045e619811685d3047c116857905d1145e2fe801c8917180400e42e9849a3c1c1b0878f01fa122c79f82e90b951316302801c884f11b45518de70eb61d7426241178dda093408b8f5715ba109c3c7823489630ce422a85d319a6327457544918b9614c425884908a131a1c344812488f30bdc3c14389871211e2282c35b06e60de4067427384e60e1402b44f98f4e0fac42c44f5805a22945bb88a8899f265c306898c89571cdc625446588e212ac23244cd8b9e0404491415d82ba179a261ccaf1e1912ae0988760867b087419e412986f604a2253c31f11e1017e391805f0e4111e607980d8888f278c7c685b087df0a541f7834e81cf16242c580e70da510b62e984c2880318341f9433d867a1d2a1f1c78f11f90f263488e7a869707cc61a433f8a2e2c4218ec5170a121c9216dc6070f8505be349816e831715bc18b8ca703160492160c68314a10a5e26784cd0f510986187835f102e3a4212ac263159d08863498b6e83d308fc0f4800d1681087e7678a3e84270e44358854683031a2434187cf0e020ddc2ab413d8f0a397a064c2a90da61f6c46a409d89f210fa045c6871a7d00ee18383a2803b27cc4f8801d13da03244c5813d13d6027400389a100761d6458b87a119d60f741a1897317ca27a434186e50faa235c0938c2b164500ee4f389f1007604f44f580c91316007463a88ad13da024c63b806910a60aac40a82a91526098c00389a105de022c0d180890c823ac43d1866903660d0c2a5897317ca34444f4849d0d061b942db87d513ad022e0d6863f07310076064898b13e204f44f388ad0df627cc63a8181003a1e641e282ab10ee06e404585850d35022e09e89eb0192262c4f88007134222b40c089e718ea27cc00e8799078a0aa442082130c32022c58b8ceb0c76196c0bf89b510da0d0c23c89728373190447b879e803b084c200801d0192262c4f8813d13d6001c4d087630d161d0c3958721043e387c4f486e5063614bc0dc421f8192262c4f8813d13d6001c4d089f30d161d8c39587210426100400e872309ea279c0c08c750df622b41558049105e087c1f1869a843f03244c589f1007604f44f5868b0ec61c844f98b1719d605fc6ea897304220b2a109c13d13d603244c589f1000e26843b1868b0f2e06ee3cd872b077206463908723052e017c5724181827a27ac4f887630d16279c278861d0f5e1e5c4f4872b0dca1c8471386da813b27cc04e8191039204f44f580c91316194c0c089a1085a020a0c0c6530322068c31889f10192262c4f388ad030227b40d6c1610f3d060604e813d13d61b9434181910392070c064873f06aa06ec3b1817f0e4240146ea833f0d8102760c881a30c6227c401d80c91316279c45689e9000e027410889f30f5e1e8c1658e1f18ea0aac59c409d92e627cc064898b13e2001c4d089e9032207240d1809d0c6204f44f589e7115a1ebc3298e1f18ea1e7c0eb874f043e0bfc376850507a62e340c041918c6227cc32b851b032227a409e89eb13e203244c589e7115a1e8c3cf82d9000e387c3d78c7513420aac43b834312e62f943af41918cae14fc329813d13d6123462f418189720c7c1d883af02da0a54497413d827a27c20a3c66f14f2084421d8147009a0dac71a8b3d0009051e3378a790416084c595843b0956129c27e8467035a237430d80050b1904f6064898b0cf600ec064898b13ce22b44f98c751b8a051c4f487af1c3e1c1413186411d62213c3d183dd03660c5c334854b1852275c7578959027a12740258ae117ce25ca0a3c9f313ce051c4e38dc5070e06042b781910c820c5c56889ed1da22d540dfc2d50e2d06ee00e86850e7e1f7c2278457063e111c0b38cd883731aec3c182ff045d06ae6e887208323051c4e381810ade27cc5d88c0313d906060a389c7030206444da89f313ce37141c389d7063a33ac5ad8c2905b223320c8c9f30de2) (ReplayFast.packedGroup 6 0xf3c14782c48587009434582210e42139c27484e10a66005c5c684a685271a2c3b68706850f1c843a184e100f106863cf8b5d0cc5046608c83f70b89066e00b829306f903ce0b582cf034215c407984e90039047657581db07a21dea00fc5d100a60a1c08e8157002e007c0cd8cc0823b0474143c5d1050d072e0ec8b4b023a0b0c2a481ca8e0f139c39046fd89b2145a37ac683160d1ba631b860d00711b862708516803f2b5400f46c186420da401a442d8dea0c6c029842c8cff14cc1d8435da09614dc1ae467d82e617fa32dc4590b6518d600b8c331a2512b631a8232892b1a0c37287d4891f15e43a94479800e28621bbc007135509ce33e867f0bf5099605d88e71e1105060a08a1a83db2e648198d2e82db0ddc354811082831c1c502872b03da05044ca826502da08946b0426582820c3c4ca416d8e0e05b44e881ed02822654132872b140a1a0c37286b9085609ca173c2e7052f049c29f42739a622ddc4f04265940a27ec39586091ac20894109414183da1c1c50286e50d06284c14b816d028226ac13989d104ca15642ae82f50a710ade18f8017162a0b7c15b43b78c6215f438186631866150c23c42f591ae15f43ea4265940a1b94341827313f60994318863711ae083429c427393a22784778855b04cb1e2c37e879e82830504041414d83b605320a0c707140a07b40b689d10282372c4f0855b140a1cac374868313f61ae42158f871431088e17f8273196505063958a0504461ba43418265160e005c0a0824d024e01c2132cef10f45088e37486830ed6092c17a86e10f0612b435c41f38de61a220f6c707140a0a5c0b681ed0446284c4e88a0d03e60834132831707ca0de41ae894301c2142409381250e060b8c00b84e302d6121c28b8b5f085109963838a0502da07b44e889fb1432186413c8fd08447284c1328a0c83db07b44d58a13141a05b44e882970e0e0f9418b81f315062d542ac8a0504720d8c284879283e73fec4f041ed94261c1c50280cf06e6283418789fb1a422ec4778820d14c21d4a0b6c707140a27ec395816d135607b46f081f304461bcc5ad80cf103e27820f9ca1903e6033c3c7878d03021254386422388b228640f980cf062a333c1b98cde83e709e4003899483db1a0c18d87190dca11640f6855705fe180434480fb03e6309c51141f38dca1a243418b07115617ac00b41ed9ac226ac0f68225019d07b637284590e3226ac067809503d905b63838a050e560edc34187190dca35845c6845908b6058e583853302c605b43ea41639ac21b9411181f3162a01e40b183b282db026c0b6834b0765116e18d87190dca11645c68d610dca1a0c1f287ff0cb60d2c1d9816d02ce30cc247807918be14c43f443b78e0e28144fd8a13141a116c1db8bff13c10ede1db8a0c8d1f14cc35746898d1230621dbc1d116aa08e41f28317076e294222dca0d1a4227ea22cc687089e1ae21dbc50906c501863798060842715c45c140618456018410986c0856f05cc1db4297856e0a5c22c845b1355152e1ee8aae88b728644e889fb0c320c0c4ca837b1105116615b8707140a27ec509872b14363abc4f083e506f60c045ff8a0d09d61a0c372853506ba196c22c4297856e1e243838a0513f6284c460845b0a961a3c5b08995060a0c1c7578ef114321cd430682968d1f0c044d5830306f6265471e81031e061dc422b88268a97116c3838a05056e0c040e8854b13560c0c1bd89951c7a040c3fd454b9436074422d82b71d5e0f94347445b856e0c043838a050e56152c314828b1356116c18189948a970adc3838a050e561c944d5830306f626542a581810fae2eca392c607056e1e2450988c116c2265418283071d5e3bc450c8735052d143e31b83f2856f1e243c383010e0e28143958a19056e0dcc3928607092a223c4e8449586e61f6466f854b08ee143c38c87d717121d4c5d982f38fae1f6402a83730d0e0e442f9885705e6141c2ec84c10a7a1252392c37314320c0439587250f1a1cec66f810b1dea11da39dc78d143227ec4e880a30af2278477885d70e761b94449473b814615e44f0872b0f1a018402a8a0d04c21cec06a89bf08921bc467047258e560c0439283731706283413c80550e1a274405187530e963c0c2fb4753970629942dd474b93c23bc42eb873b137e1bc42a2c5550a891cee3c48b2e8e1b0dcc386472586e627ec306861913a20744386ccdf08ee115c2d3859f07222f2c40f85d8856f28643838a0513f6284c4ca83031356286c15b870d0c1a18644e881d10e3e392c2ff87190c622ec4506470d856e265418189ab1436258c3c48707140a27ec509870d166227440e8871f1c9617fc38c8631174d1c7e0e88cf30b4e113c0378172856f265450c89630f121c1c50289fb14260adc03689d0856f181c4ca830313560c044fd872b0e1a0a2e1f286290c562e347258079075e0adc145808b02e51c3650d8307060a286439a8789118218dc14bc70d052e178a386c35314311c1e34b8b488e0715f42bb80168ddf186c43e46e78a2e329400e46db94262ffc506468f862e27ec50989e117fe2834528868f0d1a05cc36cc2e3195e17fa369c0df0ba51b2e2448c5e87c71a3c346830f06ee1c0478383e28c0b18144b2469b93c61fc44e946998dce1a0c2428edf1a6119ee33b87531531198651485928caf))) (q (ReplayFast.packedGroup 6 0x387c59a8dc5095108d600088850d820dac1b280a702ea065c30c84f5046a10c46bb82e10e72371438242358c3227742ad8e5a832f1864192819682eb22c44ad89f708d219bc54382cd13b104f650e8a0f12ca19bc2348f8d202a278c5f987a318162cd438940a78a9e1a3411a4001800227244e5849713aa274c4c38c750f5e229470f826310220aa454987bd03ae001c4ce8a2712de2fbc1658d0505de013c12e8c9b0d2a0da400682411b8a1c1432084ba8003221400088b5140e3df44fa8db9134a10c43cd87c30f2e0ee41e286fb0e56012427e8a09172617d2000c885092e0004013c0270057387c0158a8f014e20fa015c7870f120e6a013c8c5143a283c4fe866f1b3a2cd401382090f163bac3208eb11aee12bc6c3861b03ad009e50e89fd1b8a1e24181802b111226b437d85ab1d5e16344b24001910a225c0138001000e387c05381a90279029e3c28675014d04f6760878b204e267c2ae87970f861cac048c7630585000644b80270d86221424b81a913fa28747c6901513c6024434d8b171c3a1e2c5f98c57082e00040ba4027951e221424b8027027a05fc0568867112504f670f8d9d10fa2144053c673014e04f2013ca8f13fa25fc64f8d9d17be0ccc1288b8f1ac6359c075867319ee1a5401382ad0bf5225e442888902fe00aa449cb6d12e900ae3c4878700520e6c4fe802b1429222640487890f0e0e6c50e8f8d13fa278c443c7a317e604b2442c997131a2db44cb8619133235ec3cd898f0e721cb40568d77113214644c4817f13222cd43828335150a04d23dcc3e5135510f64f0855b141a19bc1cd8a1885ab233c5aa8ed105aa13b21cdcd9d0f16387c218843c831b289c360404d966a10cc70f846d059a15942b38ae10f1220ec3828335073606342da87b906d6013241dc64b0f4606cc61445f58bea2b923e7c4ed0ccd1b3e2b2856706d116d61e38c6b0f350da603481d710760e7421f87ce859b2cd42198e1f0f16387462b830709da1c142da86670d9e08441b482cc9107184427a800a90ff05ac435cc070be9038e43580e30cde10c432f887d1c3a156c00289b281c7277445c89bb0ab610ec2188a551afa188407187ef0d2a241a435d01513821724507866f0fdd20fe6ce887c8b1b0dac6ce866f01d223143c58d990b1a0c1c21a803b07d221ac400883f08422b8409881eb181a2dfc15a873c90fb387c218886303ae12bc21e878a90db2de460589ac90cf08446ce8e1f08623a3c6b381d70ba6239242cca07138217246ce897f193e225c6ad8a791b1a3b1c7148503056a17ea3d2cc570f4914563b1868b10b2145466248598ec61a2c3758cc5177e11fc12980fd0ae2294a0dfc9d3015a272c0df8c0d12de399c513899c8f832874504898117ca285a015c7c1005521462f782111ac5213e31f87570f3d213631b8b17155e182442a484393b227dc4ff8cfd136d20f631d8a4b0fe1051e0a384bd0f7520ce4e18d4113a9205e40b8992905b0bfc1d6c37905d20eb2415c16b05e1055e1c081db01fe055a413c2bd0af61102412c20d1b5d20861b58d6a8c5b191c1ae437d8d0a0df4273862c903f0b9447089128eeb1dd4313c6470c4d1dd63458bd70af61dd4666481786d62582407c95506d6261a405c6310c6e08342e147f9841a1c0c3fc47ff89d213123fcc35b0bfe05c400b46258c4a00d2398c55d190904f62fd813d066d12d6187837509691bbe37786d28c2f182400cc6370aba35dc32c80190b12178c58b8deb081a1fe2195c76317f908263378dc51b3a1e2c25e8398829305241048a788033185c00c402b8056252c3388d9d0655079e10681e705ca1c0a195c4af0f160c1c2e9858d06563de2371c5610abe075c27d883d095e29e40a4420f8ce21cc410743099a4627e2096cb170ab6315c6d487f10f1633dc1cc871706160c2405b86cf0dc6203c0968668841f083c35141e79226047c11c81e70b9500ae5a387fe805300b4014802b1d8a2262404cabb1151200e25681d6887b0c1c2e9843d0d491ffe4a581d6837f273c33889ca818b06dc0df408589da0e64062882b01091fee2ad87a118ae06fa0f5c1eb047d1eb621a87ac8fdf1e2c21e8a78816f156c5cb8b7d1afa19ac05b47e3842235ba34fc1b70d3d19f62b8867c83d307a45aa47d99166279201dc30500751f5667e89d88f9f082c35247c984aa19a23dfc08d1a011ea665086e68f231a4426f87208ef3138400e85f58bea05c469c459f82d61dbc2d3859f020217623bacb0310051dc645f879f0c6e27623b7c01d1ab217fa319c6330c6e27922d4caaf118627622d1c5d90b52168c20f88ca8edb138400e414b8ade042c0a58123848a048a058c23916aa02c23b5c1b718611d161298122872b1e241ca471398ae1c5a02ecd2f122e01745cc435b89ce145a094c021063e0f94129835b02520d8a277c021013e1d1414d441d8d0e29bc20e80750e2613ba3a5c0ad16da27ea39dc71513f91c3e34286931d991c2e387870b0eae1342137c26f04e21bdc02b4735862a3bdc04a452d8f1e1a4c348852c8e4f1e4477b810a8e4b138439341c3803a145c0e18be88e0f017c51c45f582d615243ba81728ba33754390454989d21a44390401f8dee14bc258807903b6007a0cdc29309c239ec00e85170386066a1bec28f121614cc2fa82f085f3139c29942c585f2) (q (ReplayFast.packedGroup 6 0x356c3c38b7908562f7c04880db180e18ac2d341b1935a27f4462872b01222854397801b03622704763820f918a00ec4098eaf12ca012c66e82af1a0906c637585cd0c1628cc5468d5d076e181c43d409d819e000c09e86c3000216040d88e1f041e1e5c3cc8189013a00a411b87c503ae0aac1108871102a25c41088be51a0a0b2c0dc804b080508de3d78e8f12e908863cc87970312387c3e281d7055218ec5cb803b04421a8c476833684432d6c56482d904161ab462b858484370c9c356878a813b1e643cb81891c3e00a404e897104223a3c41c8868813b1e643cb8e1f013a356c35089750f0a1ebc5648b5b18ae0b642c2409d831213fc3e282a90c7620dc463809c841f387c36180010b021cac05687370ec60b0c4d1903b12d62bec5fa82088363033c001813d0d86327c4f18f8d0f3e2c5c3d181b1169a1e143388c5715861efa0d8c74f135a231439582c3142a1cbc3ab801b0f121c4a0c2c5ab02fe17042e68a8d0f86357430383f482eb312c306872b034105be2b18643117e2b0c62b8b170f7d00962538016800700ac09e80031412009405cca070f2e18344fa404f8ac605d43b588c2804b281c056868b0e561d8c39084c906a61bec45a86c313ea183431b8bc907162abc2f38b17009206bc17e87be800704f40008025143a000c62589fe800728744c08be5142e1a2c3b1872b0e4213247478e1f11920d4c13187bb055620540eb82110b02341400189c3009e05fc64d89e513fe1a5406040039d1e387c1a982b30fda0aa400382111d8e012c01d800317be0ccc2cb87950361009609e8001004a02e436185810f2e18344ba87970c2a37743098e1f041102e6012813d12fe327c5a686a70f0a1e1c5bc8bdf1c5606144bf816f0171061627f84f30872178c4e0864302fe278a0b7c97f00020a8c1dd8c05046e26b411c816f0216323a05cc185118a0aac414893b0795019603285010a0613dc3528ec50f0a19d433981b10bd21fac05c83a284130aac40a82a9106e20140064025827a1b0c0008581005200941a9872d0e721cdc00382ab0552201440a882f10ee20dc00689750c6e2abc0dc8ac6801b084416582ef04ba090400680030cea337421f86a4804b009406789fd0c6e05f45574025993e25fc014872b0a06082406789fd135a006c31b8bc9155e1e241838b170e9e083c50a86c70d16088402f8025055e1c84725825d09b6137c11c801700862c12107c637109e1bfc2ce4209830e062419d41bf8c6e2fd20c6c2950ff105d60138679117d04f609e802b8056045a09ec98f1132265c4b480cf131a339c3d7831707ca04f43cb87991896187c1dc86bd0762083c0b5886b132504f64cb872b015a1a2c3b182c300be133c5d28ae4814f0624351852105621012013c563118622fc62b8e9905b21efa002ceaf12b900060008a1913a227ec30c8995140a286c0028a0d004e26fc0ba80a712c63abc7e840a79432186410d4027800a00045068a1b004e27ec4e8899502ea04f423480a6827b0d944ca896306ce25f460b820d031a11e409e418d943218643e14175943227ec77889e10ab636f46dc87a300632c5c389400580022744502800518120632002c0011436286400289d0804f00044e88027137e265450281bf141a10f450c89fb18361ce433788630c322304018843114aa05d40eb8963095e3abc1058a7b135506fe00089d1004e3024502818d93f626fc50c89951d7e2784018811786f2045a018ca1b12fa020c01889ab1d5e258a013c001004e2742053ceaf010626aa013c995004e029a0baca1913f61864095879b07720efc4d583e501c7245457240a7943228144fd8a0d01c625f41bc8619087a11a44b1879b1662029c1df8559027b26ac52883e50d2200da071c66f0c32385410882510f120c1418384310ba61622053c74b143100ae1bc80a6804f286c50c800593f618643e1817f0a2a2782000c005130e274c003899d031a00144c389cb139200044d881bf0df627544e989871c3e31d445287af04c621cc40882a9000e2674513896f17de34141658ec70096100c01d81b91aee0ccc3ca8b94800b009c0028a07131e0dac4ae8a09000e05d475789a4800b009c1b2800100561b0409e811706d6038c21880070cbe051c30c81971cb600144cd8eaf12a5051e4ad8eaf1345045e023811700ad04f6013800100560dac360836512ca045c507866f13820dac4b289fd118a038c5238eaf04160c8c4d681470f15045e1268a2f022d00ae4cb8899131a26644c28619087629546f98d770f0a264c63388630b221e6c39c8d7b030a1af438280cf186e2642013c027140e3df44fa898f1b7226943e1879b0f2e1bec1dc872b141200642fa4027800204f41568027087600a40158a1d141e27f43378b350fde1e2400282090c3635da156c001027a00ac000813d10b20bfc37683ad186e0d0c80a886c827b265c44c898d1332261430c8b6d087629546bb80ad0e721cdc3cd87850ac2157c53c85911af6061438284fb132230dc4b44001800204f44c389d30d82289c11ac007133904f6000813d131e1b041b5895d08d228240bac9db13ea1784503413d80020d9444286c1014e0dac09e817513fe28444b381970cde11a46cd878a82eb00041b288850d82029c1b581750c32065c11a846912be22443378d77086221f43c5820b0b0e) (ReplayFast.packedGroup 6 0x16040448a69142e32dc3518c4b081e10fc105867b19250226337878b0ade1f6c4d785810df60a140d8898100370f9467c81271a72006a032c3e50602197c33782a90556098c01d88770812018c4c087c1042222342048065073211bc5708ae304721d3c1b182eb0249019637d81a3011234e43b082eb0f6e0494737404d800e19bc05780030cbe00042c08dad08662cd40268c7509360aa415580690566075c3208eb10fb62a4c420880d10961e7c3d18bb1050a1d3c1ee81b3035e01942d5818b036202a40df8dc1016a08fc0568ae11c9a105424c8474837f15a430684d30bcd02d62b785ab0f460f742c08dc110fe07a411f8b8d15c20ec420a878f016a1f42054c9a9015225aa0d8c78917be06c40f740a986f200dc070840909a602a430685e681531a4417f800109d2329c0548729198e32a4477418b8002000c32f866f015e001c6d68433166a013463a849b0c823ac43d181b300ca0aa4549878b007606e40c5825903d62b8423387c883170c04000856f0f460f7432f818b037e21fc66c81e98c521d043bc41bf815a303448441b98c1a17920c5c2a900760c045f18e071d8e12ec4a8406597621e8c42a86690c1a09540e88c2913be01944cf404d966a36b4003866f015e160436889a313f201342b7818b0b6a1e2c24d82ab03ae068c4068d39050a051c1f281b112ea006e1bc83ef006e006c00b41b184220a4454b8c9b081e0e720c5c007134619bc057818b078e0d4c3cd887f0c0e15d43fc418b800e268c1f28301166a36b424d82a90556068c01d88151a72102417782eb024a33e41b187e312e90136337804d13b1008e002800d0006197c4cc898d018e008c542861f13061f0c3cd83b9037e057643f8ae481e318c426240c78cde10cc6d6898d015e03c44c48bf50936030e0348eb11076318205ec87f07620a242998703013b139c2624023931a266433780af09361904637879f130616b46d686bd0f36181c26787f910fe15d2006c0050006284400085810006264401189f7013a22e43d78e1f18ea0aa441b81d70fce098c439881110020acc00389a70b5600344bc80c306f20f94757803712be33e4204810d0ada02f46fd81390772073462140c38c6e2f24710856b0c1a2c5c3af852711ee057204ec0010b02000c4c8802313ee16042b788b9000e1ebc63a8e1f134e098c0eb82a910e602744bc80c3018e1e2c3368c0f0d2a21fc05a81858c6213142708e4a816b1e7c44f874f016a13a439484c5052a1c0a063c8b9007610241bc83e5006d030e31b8e210c1a06e432c409d8f5e387c63a8208804722e44fb8f8b13ba2fd43d78e1f162e003c3c48bf51c3e1ebc0eb86ad04160ccc2b18785055621dc58b86cf04422dc40dc87950a21003e62b8b86800b000c0008997141e2874002800f0046283c1bc81a7157e08e4761818b1fc5008e4d68a0f0cde10cc59a89fd18de023440682bf0ade02743c48eeb0b5609642c0813d0df6008c6e086670506118c20a8b990ada259405e80c7018637ec09c839f077207341ee8c42804715a4011413d941e10cc1c78a9305f6212c50a8fe31a4207a204eca0f0cde302c4d6837907ca00dc4a181a7157e08e40938ec3002e1d3c7f1801b8b2610ac52b8a28801f287459a89fd13c62ffc5648a15001e15642b185650ace006c4d6806590fe2154303876d1c95006e59a866f0866231463784a307d2082c53b86a50a020272007c66f0f163874183813c800b28740018a0f166a19bc21989fd132e2314000858112fe327c5a680cf1f922e8c395850100361e241828307027a15bc032800510fe392c3148778800b2314280801b060e1e2431b8aaf0b3a1034002800e827b287446289e3088e315c276404d809a16d43c482cc809b36b470f804c826703bc079c3c311f503be150866f086636b438284110c91008e33788c505f60e3c437803b0f163bac2cb820b004629da04ec8c505f60e3c437803b1dd61cf2026c66f009a1b3c16640918f120c2c62b84ed05f60e64634884b08320fa2032ca15141e2e543978a97118a096c205820f001d00164d688c5041e019400d4003827a00040018005143a27fc04889c3000e31d44d786dd143a282470f88c913021f041088e8f05562054682802910c1024600284970dba00144ff88c914122874001813d000216044c08ff70422387c63a8e8f055220dc0478868800b00ac00240818dda17045198485151a02042ef8702805302443a08c07171a18ac0ed80f2800b0004001813d005225dc06780051349021e79c85c0800b281c04789f5116a16043cb86070c3a187c3cc83c50556205404e818513720ab450180ab010e03bc177833119ba0012055ca070f320f143cb861f0c3a22d442781ad02c202ac52c40ef9d6217f4002409d916a0acc3ee82ab102a075c4fa89db1efe2c5c177809d0d5a159c103830d01de34140998ad319ba12ea04ecc5715862962047c72b012202b2014c0cf000604f404e81b10002061412887970c0e1e641e383c503a21604014823705560aa40348405101a20dc425825d05021a9c351842b0f0e023a140c21104162f8c14082ad81221fe43a08c0707ce0a544154281840225ec34e842f109e1c2c26882810eb229aa12ecb0b10d1094600081d10e5602b434587630a9216ca0d8c0cf0002000c0e8813d12fe327c4d681b1169a))))) (q (q (q (ReplayFast.packedGroup 6 0x24c0b3400581f6000c0838005142228744ff88c9133227944c08ff718ea06c450b8677012620d4060806f138611b433d845d047207dc19a816683ef11b431e84b71852259c08686b48183030462541b18d0a1cfc5e589c302f722cc0344005820e03ec067800302b605ec4fe8005035d05ee00180fb019e041c0ad817b036227dc4db81f10faa01a20d8c00302b600143c081b11312343c5ad41b1836231d445c8f8b137627745058979162e347463b81ad03ae098c0078eb103661ab440886690b6e081c24e8d048363022c16888bd137a277c236883b0c76147c213408b92f62ffc4b840058e7e022c0e8800503d20df4315807882f7000c07d80cf020e056c22a86f10fbe05ec0f8406f8de211540e8806f1a321e3c34382d702e6238c11783cf076905ee3788455062e0f940be82d7036207dc357415ba076269c4cf879f0f462c5c57789030d0a1cfc5e5899b10761c5a083c0fb019e041c4cc8997131a056c4c1410781f6000c0bd8a11143a27fc4c08ff7020e270c63a81eb142e19ec41a88c913fe28742b7800307ca3abc4b3804b00d606fe306871d189505ee07d80cf037e3f244fe8a0f1b8a05ec0f7c0c5142905ee0bd809c837f000c0df81ed03de07c64fb89f905a225d20f7c003037e056e2b7800307ca05f4035c15b00d629420adceaf07ca0c5c2b78a5102b60a2c34385090cfa1c7c5828c450e0507b600181eb8ade300a0bdc003011718dc39f8685155e1e7c02fc89f07ba1d3c3a1805f045e022c656831f07a20ec2083c56f08aa1bc42e6839702f6151c64e806f020e1e3c240868f05ad06fe4d181bb92d6269c16889a90e7e1a142b781bb037e1afc04580fd075106fe10282cb037e1e4c08484e901f906fe3068855155d06ee39f86850ade196a0d7ca0f1f1a2ec450a417d955e18dc306817c81f7000c37982ff01f626644c681af13122d6c3a78d0f0d0a1cfc5e581aa835f03ec4c889990ade26344cb889900061bcc0708983150a37146378cd7073206bc0dac393132506be152809304c502962b7845504ea17340528397035e041c240864681f70bfc00186f301f6287450781b51f1a2ec43cf8a150e9e1a1439f87df0f062f2c2158543138236fc25041b581f62874001856f13fa0bfc379837901c226b40da844f08aa018c0f6805707ba191c5188277155e15dc35b83590b96124461241b5941e1bcc12c87df0333285433b8c6f19ae04f20bdc56f0b9e06d464e894682cf31dc0eb40fb85fe000c3798379000e03ec1f2831701c2062c0d1816708aa334c44082d7045206647ff817b13fe285c4f2865703621a1c4a1817305c506c657380bb15d605ac72541678346062c07083e506f20bfc37980570bb209dc5278a3103e20d2c08581af0d62115c2278b8d0c02059c1d941af8de6169464e8aeb1b4e29d435c41a3862e0f941bc86f3023a1a2422c810b0e0203dc53a80d90d72059c22b860083171bcc342873f0fbe1a2422c84570c02059c72540e1862e0f941bc86f30ade3abc01b894301c22b4422c8c7b15d60f446218c3b076505ee18b87a3162e0c2442a801b0c0e1c7c36c40fb85fe1bcc00389a7134626bc6e280c513521a1439f87df0d12116422b8ae70216180407d85eb1a7206aa062ced1176203145aa408187ca2e72032ce1f0f5e31d41314003800602044f08ef1143627ec502800100ca02ac4d58a19140a265400089e1011202d4509802b17ca25f2044ca190e560504047868b0ec618342b18e430e4101964ca8a19141a019404480b502eb2ffc50940b58f2e312c3038004811328640a088c118ea0f94011406983a20222011c72d070e227c0858069004502a618b8cf907d614da034c6371b8a2c5c0344081800627ec5028001015228340ba8141142602d40018a05132a28640008bfb1896181c5b8856f040a08444be86ed0102088c12582470e0617fc28b867d02e207fa05ac003016905d60018001140a02a450689fb143205d404e8c4b13f6286430687630d1606ea0bac003000228140548a0d016b26ac055c02b019d02a62b78a1b13f6286436180a90282284c6f08c4b0cde2fec3038bb10c62145c2648708815315bc4fd8a1900ca02740548c4a80d318dc3d187370e721834034800d10960e640d781bf0bc902a650c872b13f61834361879b07720f9418b8eaf15ca12e41d78c3b052a310c12b83631e82049469c8661002d02762b7802310fe14cc2bb809c80cb2654026c3771431003639c82ec800b074443f802305f20072001c00513ea281c50480031402263c45a8001001a3dfc4ed8b5b1f361d4400389a50f46227c1ee810b0046158c0bd402383d221fc5c682f107620a3c18f807909d218ac00e400d800a00344fa401b8c6e05d2006c005140e28240018a01131e22d463a800d18960e2c690804909fa2e4a006c005140e000c4c78007134a00042b78089140e28242d08a03015a1e7c32080aa800b000c0008005001a19bc32f80af0046001c02689ff135e31d43d781d7003627940328a690d461e64105821a80cb0aac43b82a90cde1bec03285590ac6022643f81e91c9501963c58a8908ca00ea00dc7af18ea001c4d7866f015e197c2b78065011202a44c083e5062e006c58d8a1704721d5476140a98cde084444640898cde1e2c0578c750f5e01a442582ab101a0aa441b81d7000e) (q (ReplayFast.packedGroup 6 0x268a004c005000601b450e8997006200244e9871501d225944268013010500260368a1d006218dc00180050dca1a0c3cf874f001204a44f18c4d114d04a618d805912fe270438c86e50d062c1c5fe8c5f1a2e118c3f480791b662c4c2158bd312ca173c0ed810107ee053a018c06d143a000c00286e50d0604a44e98147019e26b40db812113c63e3480a8bf300622b220a3ca1d0dca0bfc4e98683028e20f44f1412980da00140018115019e06dc0ea89ac822b0024001406d800a1b0c0b1806d035a275446481b1133101b6001800500da07340db81630dca1a0c090811513aa2a844cc8a171b36162c3cd87970e660ca415a82730f1504560948115130d04a6094800282c3273c28c89de82531b94341831707ca05843cd83b915ca0ebc0b882df186604a400b8c5f091205ca0b0c619116e409c4528b5b0c762b243a7816118be06cc62c41ef87ca0c5c3728683058215c412985af185619741bd80150176392a090cb0705ea14cc15b809b0afa04820e6c16300da033c00180050dca1a0c3618ff7133a40445b680fb035a1cac17a820d076e125407e8127183a32420b1c06d0006001437286830e3206dc0e68b8d03aa312c395845b08b2058c6b041ad8c1a18dc374879f162e35dc6bd8da10f7e06b41f941d5863607440ea845b15d618ac2cf41d58dca1a0c17a84b2839b000c002806d036e033c18d86e51fee25ac673889d133631d44d4809318ee05f41318811039a40ec4cf865d035a1e8c58b82391d6206cc6958c790cd10736372831b00fa1a0c24a86df05ea049c2be80fd1856171468c864f0b3603620dbc35111c6357a036c00500da06dc550899917520d0c4d741b780060bfc3728343036d0486583820d0a66005c0b884c50bfe048422f41b7836e261c28c8147131106de00380fb028f07741d6406d80060014004c31b022d001600180050012033c0368a1b13a227ec50c81b7135627ec50c8619141a0096012855d0bc901b6004800500061a5c0368a1113aa28744ff88c9154226644c08ff708621e5c3cd82b507721b540a38a1701262a0c41a87b504c612bc22288111ed101b600480cf000a000c0e6806d131a27f445889a303e200940b3c6110aba2cc4005406d800a002406781cd000601b47e48a0f1b8a059c0f7406d800a002406781cd00061a5c30c8b6d156614643cd83b903aa01b44c8896907e6262416886310c6e264c106801e80db18643cd83b9056a1464559869718ea051c0fb89dd141625e475787b512be03a423d806c83ef31d430c879b056a35ec28c8ab303fe16242c881f71d5e17bc16889de83ff1a5c28080c5009107de074890103db0b444a641d58c321e6c5b682b51af635dc55980cf12d619344c182d118ea01242808ecf0b1216443c280e9066222341fd41cd8006274c4e489cd133a25bc16889cf031b05f40124009800a002450d89d113f62864001818d030a06de0a08b6c8363305c00541858e7e0bfc4fd8a190c321bcc0c28ef1034106364fd8a190c323f42004c00500061a5c0048a1113aa28744ff88c9154226646dc89af086232e43cd82b507721b540a38a171506041c6cd41478df6012427e85010cc6162431885590aba007a01dc23513a50026002800300120e1c5138147101206344fb898d13fa2764543843117ee2fcc0cc8025106227e463b8a830ff60aa431c803a804b1a1439f802483331844599800a804b0f94012418d800a00245138147070e000c0b381af0c3214646bd89dd018a277a0b3c3e50df61a1439f8617004b009443f874f1c960d543cf84e10ae203c20a3c009000a289c0b3818d13f220c445889fd131a0c243d081b7086217b463b82b30fe607541c38eaf19f2051c52f88ea831b0614001402590fe0d543918721050e152414a84e707a200920c2c73f058a1a141f280a9020e018c18c857b09de2e320b3c2ff00061bcc0b38a0f030a28546908ed107ba062e1068cf90152041c0318509171a138c243844d0851061637d86850e7e185c106887f030a1e7c0d0874f0c0e063439141678c321e6c1dc810787ca3abc071401f90fe131427484e7063e19fa004c005003e002407d810702bf261c4cb81158a322622083c303000e283c4f18f8d13a61fc43cf86c51d8103ee4ce89ad0a32267a00fc98d13fa001c4d14009800a002400f8899130e265c4c88983132618645b683f3054a1ccc31f8a8500d71044768401f84b2007c0038199141d007e80889ad113a269c4d48d77035a18fc062400985fe000c37980050d2e1bec342873f001222644c389971322260c30c8b6d003635dc542879b1b8a335c1dc83c1057e01243f685011d9e16240e687890ac2310c0af83dd0c8e0e7c13d857a8013000c39f86850df60bfc3798697003e001c50789d30c2e08346e28c6f19ae023415f838f0ffa1f943de800903561d943b38d390e06049c30785ca8013096424b8051060616ac12c846912ca2ac44108b8f077604540048216803f000c39f86850df61bcc4ce90110fbe1aec3448617085608a42c88e7b01d2401427384e112a20e1400f4005800a000c4ca804d019e26ac50689fb143601ac4f08ef100be05d2035c9ab141a07b45098141135627ec50c8c4b0ade000c76883dd00d5017e39f86850f3e017c3d1404d941a27ec50d804d01f627840c5817481f70384026406f98ea) (ReplayFast.packedGroup 6 0x203a011c989131a299c4cc812b004600bc4c24023933200244c7898d00060d94378815f0962115428e8d1919ce3a5c0d34009932e226406340058036000c1b58023000a255c4ad896712be18ec004802f12a50026001800900632ffc40b40098c76000c1b589650d821bcc17f86850e7e2f2c40786190341001601180030d820dac00d8009007600c402986c106d6001418b83e5144e02940378f8d13c6283c054c9c1202a2cba052c9d913ee26dc4fc8831173d01be03785e113b901be30c80c5016220243cd827b065e2dac2c5859113be26cc2de87850abe10dc03787111b8a1f32018c00306ca1b04011803b00360dac00485d500621cfc34286f305fe0f940d58d390236076469d815504d21aea018c0230076000c00d836b0d820024018403b8006006c1b586c100460024052803b00a7287450889ff13aa366c0548a168077000c00d8023014a06bc00186c10a4a01ec12280230a5e006c052829b00a60dac00486f300760c5c1f28a27018a0ebc1718b8d02e2089c0b940b198ba1e6a01dc01b0076001c4d3403b800600ec00389a313523edc054c19715050296360807b0de60bfc37c80530a5e0dac00486850e7e029450e89d501c2232450e824503ea002c05440a58e7e1a1436086f305fe1be4029807b0a5e0dac00480a513fa283c4e980e9070e02c4304802481d3274c37d824503ea185c05440a586d61b0400486c10de6029451380e1816203164048166816304543ef40a98e4a042403c84e90e020532052c007013b03ec4d14009834612c402e8009000b001404d405d8962068c37982ff0d0a1cfc3ef84590d7607cc22b870101ee08a408586010f4e0a642f58d3911b2072a011c0030d820dac00d800100ba09d44ab895b12ce25944af889112ba18ec33787a3065a0f743288bf5004602b202ec05d1412287450889ff13862794337800711660cb44d7806914d101761b5809b00ba3ea40568c0f0659026e7c689e3141e00bc4e0405d8df6001c02e89a713ba26ec013806880bb0174034817d01071f544db405d933e40ec4cd802f9076109a00dc00300362654017805d12c60d9c4be80830136038451380e9028d026e00d89fb005e01740808083800626544b1836712fa062c23c824280bb00bc00d8995000601744fd8a191d5e380c4d5405d86ca286c757805d135603f4041402f803627ec50d899500060d94000809b12c60d9c4be809d014a040418b80a9034e00bc05880c51425040650c860d1fa1029603184790f7102764ca800312c60d9c4be856f1432001c4d583e50152041c031857709c62e343148516813715bc50d8365023e34bc2e78b990a760274301809b037a07240aa8151122e34541b08d0917ba014c080831703f609640f285dd016201dc19f8e7b14250276697870300bb047c75784f91355006e001809d00ba189437982ff014a06644cc8997003626320ccc00300ba0672052c00306ca027402e862505fe0754379820d039a26644c880a50332015c2ed8a4f0e06170c2e281271fcd06660018625031608341b282ff03aa1bcc0db81990a12049c0da81250892053c2718647002e09245c886b9053e1dcc1a741d5848a34d20dac1270a121cfc69c81cb0a921c8c2a98de8833308340cc87030b95029610680030c4a0bfc3798365014a015c13b823916aa06d20e6c003013a017431281cd03170f940c541cd8ca2000a0e5c73f1a721e0a0dbc47d0902191c031405d813a000c1b2811f1d5e066402e8999132e263467386f305fe006c07e405d80063abc08f819900ba04ac04e83650d8203f40db89fd1162002c4e441b7836e287450789d3037f2f243a88616836f001c0be89ae81fb08b42bc82ff0de6047c38185cb036e191c29e84870a6203f43c18aeb02d20e220dbc469045a15e408f87030b96079417f86f300c634242438517002e183c34081ca813b02740db88991332265c4c684cf0a1d06de001800100ba0676312836506d6259c4af8651062e00bc1f280a9034e018c11c8b5512c203163488d3909ca31541e88106813b00040ce88991332263c4cb84bf131a26440578dc50362260c062809d132506c65428c6f09350676000805d00060dac4ae896512be19bc1968651013a02b202ec00306ca047c6978eaf00ba2e6429d86471a2a03f426681990e060e9c00b85dd05fe0f6c5a541998f4e13e43608982831f18344e4416b8de217341cb84550b62067426385550bb9058e02581be829f11f4645403b8076261a017c3f1005d051e7528a1882531e5c3cd83c319ae0ff2004c009143904860e882c0822b114c2248b8d1c9602040b5887502e501fe4b782d1139d01b621980c4809f0b444d440318de6004e39f8685031d002600389ae800b001c4d3899b133e240c5cf89a8800700140018009131a27f445889ff002600c406789a3036e27e402789c900da06644ec406d939215744fe86110dca2a2c395871b0c620c5c24a8eaf1e82049c03f8c90809f0024001800513fe004c01880cf036e27e445889fd131a1b9434186c3063626dc1a98c77022a013c4ec806d160e16e41e9844f083904563da8c7d03ad01b62b786830a72268a018c8b113fa263408a81671391004e00489fd131a000c00286e50d06004c00389a3006206dc09081ee806327f400383431345004e00480050006045406781b703aa))) (q (ReplayFast.packedGroup 6 0x2c5c0eb891f07ba003c29586ad0b6e301c0ef810d005e0d8468480990065006e01280ab001a19bc32f80af003627940588d9b13aa19ac3c5886310f20c2c0eb85d31512032442384ad152a01bc26a40b1801a006c4f2865f0cde0146000830f06e6391450b8cdf13fe301c3d780c1005e3c0c04c83f900f23acc2968bd7104d00be00081d10c521384373823b0691006e32f80ab001a00bc33780af166a06c44ec89c9150e006a017c65f026636b433780af036200bc056872b000204cc0e8866f08662cd46d6837313b2001c382838f05f60f0c3de88530f3615343038187030602d402889b718b611b463140518002125c1ff895b027204fc086810f00a20d846848259016102d61ee86470f4618c41ad40b1847200cc57081df09d902ae00689a7133e26bc3378dad015e2cd4239899f113a268c81d8ac917ea030c38b408f804a3a9c0f18ea480df15743088ea50cd6037c073402f8cde02bc3cb87991c9a0f0c3e2843503ae160c256400d805e00344d68a0f143a281c4fe89d319ae3714637838f10820e642e3866f118a16ac037874f1fc6018c4bf807b02921cac60384bd11b605e467b826280c700041b98a0f140e079c106866f13a60c3c2d583eb05fe1c0c03180ab0b861cac2ed86a31c9a2cac37b820508422fe4138406384b2281c507866f08c606dc366866713820784523400d804a0004006865f005e018c50489f5134a272c7be8b6d07e61f0c395863700f634e43b2829680c70094006865f005e16ac0318a1113aa27fc4d78981099638543378863150a0acc37187dd0cd61e2c2c5858906161bbc0764063801a197c01780630542023c4fb89cd16da18645428d7b0f5e37cc30b872b015a1044805807a811f0a846d6866f00de06c4099874f1062272403d872b180e39342c18179086a200a03dc00106e60c3c2a485bb0d261c8439184e703f2191c282400d80020c3c1f5802f0cbe01ec50889d513fe26bc50484cb05fe2a146f9866f0f2e1f0c057872b001a21cc04780ab0aba1c54005866b0dde1622055c001041a079c38185c30b96176c09386f71a72044a047c66f08c606dc364813113860d5c3b0407b800200bc031865f00f628044fa89cb1efa335c5b68a8518de37143cd839907720f0413185011116164203dc001005e018c32f830f07d60dd4150807b13ee27345b686190f5e2a146f9872b015a185c6bd8411041a1c0c3d0874f0a9200dc323835b09ce2f3471f407b80020a8417f830f07d601bc09981b10e9e20c410681e70e06272403d85c30b96176c09380170aa60226273854080f70004337837508c606dc3668057136e08e452d4063804a269c4ce89a32022269459a8b6d1b8a1e6c5fd81351aee0cd2017c56f005e283c4d68a1d140e27f43378b3500c628745078a0700de01347f1406f80020c3c76187a100d708e4034c3dd0a09018e50e89ad18de096409e800106ea2874187809919be0fac0348bc9155e1d3c1ee8c070f22018a034c6290e060012017c02f0ade014a032c025141227d402fc60d0a1d014e01a805280bb000440f83aa806b000432f830f06e601340568c0f0f8600d43cc8a01141227d450183c3078210cc30e806a809b0004187804c80a7000418789a7135e25ac16889a9009b0ef465380951ff100be000865f06ea0c3c01d8003005e0ee481c8347009a02b460780350171013619e80008007000c4d7403b8062000432f8375061e02641f584f10c521c0c00280ad181e00d43cc8a011412280c1e183c1086601aa01ac0011c8a282c50b89f9015e06c2018c00106ea0c3c4d2809907d639143148703000a26a2017c79b0c1a18544fb88b113fe03bc4fa402b854206c2014c0010b9a0c3c1f581b70e062f1a012c3210001008e1e78c7e803730fc3d2400998961e5c30889c8800f192c6994005841a1b82001c17d134500060048003000a001c01a899506ce258c1b280010dca006c4d5831709d63c2c2d787690d961c0200dc009000a001c82040018012286c0018005000e00d44ca836712c627ec50c8001140a377c10880ab13563abc4f08089016a2dc450940098006001400386c1131a265c01a836d0c4a0d940678983133213ac0d38f0b0ed2094c380868d0912317c000898f02161ba401484e3011e298c1004007822e077401540058036000c0028a19132a286c4fd89e10046258c1b3897d000e013445189d0800f265450680011432001c4d5800902e9008e011801b000a3bc44f089fb141a286c4ca8025137e00bc06786db1356017c5c289d0805f28344fd86db025627ec50c805d13a218645b58185159236f407589ab07c20f7c1fd8664804b008c00d80051de227ec5068a1b132a28640018365005e033c4d583e5023a0ce44e88ba70c320092017ca1b143210b403d89d104722d54509818506ed008e095801b000a27844fd8a0d143626544608a190002281401189bf0db600bc4fd800306e20964067817b135500be032881c80472784502866f000227ec50d89951432000c13a80cf1356002406b832c801301a42b181b8800b006c0018365000a22644cc898d1322299c4c48009131e008c312894f05fe1bcc0178057130a09dc236883b185208e43d1810f0d9a2c5c252402f8006006c002899100462664004898f0c4a1bcc4c4898d005e11543ef8030805f26244c689970a32) (q (ReplayFast.packedGroup 6 0x1e6430383b9004e108c0818fa311a2169c18a8ca10ede106c0e1851704d6059457640bf8002097c0e040758002000c05680fd0f861e6430383b90fa6009c02dc001061e0dcc3598857040a036c02d8b71137225dc235895c80b7000418789bd12c211ac4bd4051815a15fc3e18799031226a44d286710a4201d2013c0fd00ae011c00640038006003408d86fb01fa1b0c028873100b605bc01389b301a6276a02dc9d50be2016c4f240279362275401389c480a3000c07e800d02361bec3618131035a312c3068633119228244e189e50e722ed410c805115f202fc34a413193b226dc01389fe800704c408d800d0d86002400181350f360ad409c855d0b1e002c0378064827327540d689c8826b18440c74133820a215a098c00d000215bc36b411b81fa0034098811b026604d409bc0010e823c0c603872b00b20c3c1b985d518a61e5c0ab86070e8a15c41a380b5032a1dea09ac12f001904ce61b800c823700043b181330236301c082862b10b6168a08dc0010d16046c391854917ae0c548008105051a0252099c0010ec61a2c15c85d0826304a4006412f80020dcc18780430526189a094c20d0dae000208ec66b0616174a068c0010ae20874068411b83a21a2c03b86290335010e0008373061e0a4c323853f0886412c1ae801504a6005c2b88043038e1ffa026c1d10099045e2bb8824822b000434188e6822705a43b7410f800226a472289a481fb003407e8001061e04040848d6d0189042600080b301d604042eb86eb061e0dcc2d780ad0f320ee4083805509062412083c137000102ce00086eb061e0dcc2d7868b1aa214d4059847f008614fa080c0010dd60c3c1b985af01d612140bf81a9020202b400480cb100e15dc29f410180021a0c37a82e681fb0034000831b0dd603f41dc8f030f32155439580ad0ec6141a07ec00101d61bac18783730b5e0c6c09b84230d6614d411882bd088103ae000830f07c6093a064c00102062c947fc40a981920312048c67b106a058a03ac025134a01ae05786bc801f2f244fe400d801e283c035800d13a628740df89fc801b003c50e806b13fa18dc00680b113c603242b18e9a80d7003400789ad00260004507827900d603144f18f8d015101ae000830f143a283c0248fe3142a1e840358b548093083434280aa801f000400780751422003413c8981135e1a5c0244075801e28440068075016227fc4f280c90c66158c59789c280eb0004007800d04f226044d78a110d2e004c024c00113aa0dcc18788c909961e6c3cb83b907860f0442b83450bee036c10285910b16140447f878503ae012415d823280270244070400f80ea003c00680eb002503e640488a481d716a43b8879d01d6000413c80c50e622fac8188ab300bd03ae00087710b521e74187837319be2bac23b84f108ae1f5c0648c5b0c0e1e6c1dc838d1d66179c7ff85270c890326000830f06e6337c23b845715d6039c5e5855505e5004e0008373001a09e403a800f01c2031402c85d5002617cc075873f01ee028c064807307b239ec42b84e901f1032600080c908ed03de000815701f903ae075880901ed03f6000847715d60c3c2708721183a34e2009c00100ea00340708279018a175402c800f01da3ffc00980eb01ef029428c861902c204a44ee40ed80020dcc354818102ae2bac23b86b9089a054a062c6f101ce175c02a85450002039c02a86f106e63c0c23b81c50d0e1124263812f018a1ae2075c9c5139216645ad40e98ae22172073c00106e61bc4187818104c903860008373061e074466f8aeb08ee115c31485a718b60e445e540df8782075c02480cf8c8a030e33c87a080eb01d4061800d00020dcc13c80cf014616ec06f8fff07b2017c42b8b431391037e0008fff00be3a0c4e4877f10ad033e0008373061e2b7a064c0770d0a1d1c2708e7a80eb030c0068001018e08341b9827901921d2401080a30ea500860008075061e06041728413103e044460e870309b21afc0108cbf1632122a064c00106e608341fc82250ea5031e000837304f20834378816d0d52015413085bb0a12112423e814f01761ae426084e31e0603163be8440818702c4006405f804a017a058c00104f215bc187837319be11dc575845717121d4a048c001010a15bc187837319be2bac23b86290e19003e006800f02b60272007c00d001e0242055cbb300010246012889d134640441f98637000208344d3827912d60b4442e89a8801f003400789a2810b1f84000400f800209e40dd400d801e281c507866f001a278c50e89ad118a02144e990150f1619ac33784730616315c6cc8cd705aa1eb40484085801e281c507866f001a2874219801b8002278c4d68a1d000e283c66b830f06e6337c503866f118a27f47c681af17fe1e7c603874f0036158c634878b0cd611c4042401b80020dcc187802f1e0602641fc852d0f61003e006800f1412276c00d89cb0a3227d200dc00d001e006c504802513b6190c45a840113e9006e0008373061e337c00781d1004a22d400689db134a282450089f51efe2d6c3a7875b0eba3e6c6038bf507e6001c303861d14b20a8c03c84e10986145a007c00d0156006c50889dd001e273428c89f6801f003c00089dd06e60c3c722816e801f000418783731c8a282c4ee80070542337c45c89f71f162d6c54287af1592) (ReplayFast.packedGroup 6 0xc1b28279003a27dc4fa89ff134622c44ec82a1000e126c43c89c9009e01ea00ec00104f200140018365003a284450489af13ca19bc54280af00ca01ec4b38d9b099627547c4866b0da62daa032c001004a232412c812b008a0dbc4e1881d169e098a00ec00104f20014001836500ca01ec07d808d003a01dc3a084e100020c3c1f580a70eca3c3200ec0d101620072053c1230792029a058c4e909ce029e000830f07d6048c136853e811b02b40238b6d1b8a273200ec0f9003a022601286070c5e064c07883f2803b000405a801d002a2ab203dc001061e052c04c862900de176462d87a9058d01be000830f013218a40a582ff08a2169c03d834104de0914037809480f700040a5830f013218a422885a70e6a01be26e86e680cb009412c800306ca04ac1b7881b103a208c3fa865f009e03ec6378a8503a62b4c10f833504c6335c1508a00809f0004022830f02963acc1d5809907720874314879918b602b422580b50e022ab2010c79701be1e6a00ccc6f150a257c448895d1b8a143200bc4c50a2e064c62a400d841a027c2bb84e7098a0d6c5e68193180e3c32002c001001a000c1b28005002e006405881350042028c247402180020c3c0018365103e2e941a240198002197c00c812b00ba15cc00583dd13aa2abc4e440198cbe0194018801900be0db44c0401780020014006800306ca005c01880210026012405180c70b76176c01a864700ce110c17b823908820ee43cd84cb116e18647de4035841a15dc52240218002083418780350042083428d8577008e1d94273807b06b613140c98c06806325d41b6895a804314fc32388df00cd005e000820d000a003402e82e51226047c209881f0222045c381823903fa07e428d85cb08c6079429e872900620fe43a48020800b0004006800304f2005c32f800500ca03cc028805f009e20ca028c9f701de27fa027c001061e026403b83eb00ce09e430687c3009e1d9401dc4db1e1900de00085cf01323b2c2898e08800b000413c8003001a005c18783eb00ce0bfc1b2820d0e0600ec00285db0b8617142438037024a0d6410e826e800b000418783eb0e060834033851b1226047c11682390b96118c243853d01ea03640b4852900ee07d40028031981e011c51d4005863a001200bc001061e0fac033851b04f20bfc12c86f7036e11a400b8029026a00c402889c913ea22c4150806e80a31f0c027805080cf000429b853e80a3154c3b28782809f1cac62540298002173404c855508a2037200bc00108d206dc37b8279061e0fac10680290e06172c09380170a36154c01f804f0e9e16ac02389f713ea27fc1848b350d3e1e82027c001007e0bfc3c185410e9a142c2718529047a40a2023c0ad150a1f0c3cc8aa10c3222dc30e83c118de2294061403f8eca0222018c02512be259c4ae895b06de255440d86191aee2cd419a40199122257c4b3895b150a03ba006c9af0002268c4d3800d04f225ac0be8049009d0036000830f1346000c1b2817d041a01443c986550d2216ec092803707d600c429f80b50eca139c5e6849f0e823c32004c001143a011c00084b5143a00241ee80fc801300041b9830f155a110c2b9810d0472067c5a286048007000c50e800d00121b9400c803f0002000c0068683176601f42fc8579008f278c0e788c2807f00340048019019e000401f86e5022a1c640e88079020a18ac2d3844f0226094c1898b1d053a080a00cc009001a0004033830f06361a0c05d83f90d320312004c003140e26b400680090032270432989d313821724023805793fa281c50e88c513c63e3456480b717e6128a023c00106e627041068027021a047c093896500ae176c023897f033e2f4c06d84630b7e18d42bb85c28033000c00489d3143a26b4006808d0aba281c4fe86370c1200645578671072a1e2a046c9d313fa281c50e88c501662de404689e31f1a221a046c0010dd60c3c1b985af0ae2029c0d480271aba16fa004c003143a26b400680091382032407e80ed0002009450e8a07159a1e843d186c313fa3e346378129142a2de465886790eb21a8c2158439085e1fdc04682fb1c12201442589650e1609f413f86ab042a090448840fd955e27f2064c00107ba0c3c5de837308862ab4129810d019223cc06d819e81db000400481d10e5600341b980bf00b5030e0eb84110185009e27c8703004d02fe37682ff075a02fa004c001001a002415c837301d6021c069c0d30e8a042a069c00106e6016a004c00d00020dcc075808705ba148c3a2800880b7148c0554009821602aa001c05b01a60024006800301a61b9402d86830d861cac35c842b026a305409c40d380b6003407e8003019f000437285f90425029e0008373061e2c1c36f835c80eb00041b9830f00ce0164372868301da189c58385d480cf12d4000405b8002003400187191e061b9408a813300f100fe372811506a207d4195402780020dcc187835f155a172c1f687768007000c07e8051001a009c03380ad001202b43cc83c1078615fc2658f7d1b9a0e943388b2b014e14844278c6f019e075a013c0fd00b6000400680fd057202fc006807501fa009c00086ed0aae0dfc70487d30b9e040c2898119007e1654457860280eb01d407e805b800602b43cc83b900023acc02d407580020dfc03a81d1000602b407e800d0f86)))) (q (q (ReplayFast.packedGroup 6 0xd1c06d873b0035002e000838100060c441e6834701b62d84095801b00163a94452401b8002006c00183cd0622039c1c088d3068e1ecc07a844d0e922da4010402780060e1c4e1896d13760b444de402180021ecc2b8838106220f341a3838311a601dc1a2803d01ea113426e84291d5e02042778492803700040018b610702006c010897f140e274c01385c9000227044e98003079a27f43298029142a02845a38205069a036c6be85910abe158430d84fa8053000400183cd02b9009e000800316c2274c50e83871d5e03ac4f18f8d141e36f45be879f0f4606cc3ae8716804300040018b610256008400183870046007c53f800b801600d44ea4023804a02b43e18a3d0afe3df46e68189116e19c40578b4f0d790086000800300360e045b083cd06220f941ea80eb0042008c25c8c070e1e0d1c01981428043009432f8003070e02b43e18c0f0f323df4290818900d5007e0008003079a21fc00e8a39059e314c1ee85710f4618c400f401d800208341e683110179006e000800316c201141e68a2702563abc1a1801d11062b9443f80ad16da029200cc0011c5a1e6200bc001061e11dc0398d54800b1da42a8878280070014001801b0052005c50e89ff000e03ac00c807518a50066000830f06ca189c3b4809f07c63acc1d583b91e0606943cc8a9b0e32136439480d6802f0004002801b0052000c1b28027002e031403a8031019e2e0c2a580010dca1aa455680d5083e10945b4877318bd005e0138005003600a40018017135a274c00c80eb00ae270200bc027000a006c014800306ca005c3a28031021203ec010802b159a011c09b812e8057000418783dd01962ab200bc001004e001400d8029061e000c1b2812b01d60f8c31385d500b21da40ab80f9006a00ac3d18f7f002e15c472288191606118c62a8afc802f0004318802901d601642ea8157061e189c3b48c1d07c600ec5818cbf1092005c16d403b8002055c1878c1d0c4e0f8c7fc80010c6203d47ce848909c6135c317884880570004187800306ca189c1f183dd08862ab412987010ae200aa01ac00b005f017c4e4402b8002122428d830f00060d9427184291236118409784f1021e191451e402980020c3c376824d1842041a013c001061e0014001836519be009c38c8476804f0014008801b0006009c00c8f8d01d603243d1402780220d94069800100220c3c1b28cdf0c4e30740818eb307563fe41dc8bd704a62c0c1af8ad901ae1e62008c001049a025c7748010803700140018365003600a401a8769091a20642bc802b143a23244d78981000e27541b6811f0016009a015c00500060d94014802b005e006201ac001061e18b2017c0050052000c00d8365005600c401785db004200d41ee8f2f10161e8a01ac001061e0d742218aad006a094c092402f8006001400d8100805700041878d15183a244c08f83dd04a61e8c2bc86311e3900a637681a91059006e0008365010e15bc008805a803325fc1b689648023000415c80be800b000400280191382283c001801112ca0db44bf8279140e19bc50e89ad13fa371459a8c6f05f604f4422801b13a6194c0318056803700040028003002225941b6897f141e27f413c8a070cde287459a89ad18de04f46e2830f06ca026400d80770e8200bc1f58bc900ce1d3c01d4019800200145078003002225941b6897f04f2281c3378a1d135a23144fe8b351b8a31bc17d813d108a00a44e985c700c60062014c001000a283c4fe8a1d000600444b2836d12fe09e46e2830f003606dc01440118002001450789ad002204ac50e89fd0056026c4898573082608e41ee8b55155e1e8450a874f001900ae00e812b143a017404d401d800227f4507812b143a09e404d8a070ae60f7455781e68023039c0008a0f140e19bc50e88c513fa00444e985c703ce371400cc9e31f1a04b45644011800201141878a1d00ba00441d58f8d07ae383c03487a2800f26041b68966800b0014001800700320074054802b138628443ec89fe8057008404189f680431ba402f836d1129007632f801d0c661834625805f0cc628444f28a0909fa19bc060401d93ea268c079805080330004003800504f2006450888c913fe2794504866f0956030200cc001000a001c13c8259003227dc4fa89a31162276433785630c861e2c3d18dbd0cd60c2c1f083df0f9d006632f805e800f0004002800306ca001c00c8a1113020db44b3801d01c2039c28e8d9b0996275402c85d501ee0394447401d93fe26bc5088981150a282400e866f1c2a366c4ea8f89023a1e2a00cc001000e0014001836500321a5c070802b0062028c07d803902c2024c010836d011625e201cc0e9000100ae0008005000e006407080c50baa016434b800306ca04ac28e815701ee11dc278809d014a008607c8a8518de00ac31d863f205a0082015c0390f3e18642cc4019800e0014001865f009e00c402980fb00320db44bc802b12ed014e003801c809f001c002865f003a013c54389c913ee27d44d189d918ae21e4150849a809f001c002801d0cbe000c1b280fb011a013c27080010e8201dc1878c1d1a721e44786809f00a5013e02784e909ce014e0008647074e14fc3d58700809f00041878c1d1a72013c3c688f8809f000478180890dce02d428b834d088632bc470401d83a2014a003c001000a) (q (ReplayFast.packedGroup 5 0x36c2358026802b000400a89d50032272200ac001003e000c0328003005a00d400580b100c60f9457288e1002a0d8200fc00103d6000a00cc003070e0632002c00b00060e1c4b3895f03da2582000c0050002000c01a8343003100060008a0f003e28540008a070cde2874001838700d9007e37d8001143a00144e989fd0c2e00a2002c0050042000400f8a1d1fc6000400740218006013c0018035003e00ec01080bd007a02540208070803f000c02780cb00e10066005800315ca020403180cd17ae011a000c07f0032000400183870212008a00cc08f0016021402a800100fe000c00c85d710fe007c02984830a65023e03f800300320072045c68b006a0642042c07f010a000a03fc001000b01fc0018035001600ec376809905fe026c0028533123101fe0278002805f000c1c389d500fe273200cc019114a00bc4ea40018006000402740879302017c4ba404f806a02045eb80b0800300040018a27010e303c0568003070e1e6432f87c30c461884027408780060004042ca270052006630880190f2d013e04980af054e28045048a031f362b2a016c3e7052a02ea00cc55d0c22000c1c3879b0b120ad40168501011d00060278087000200846078003007600645008a0914063dfc5d8404f810a000401080030076022c3cc82050772013a045cc4b017229dc4fb40718006008405a803500160f94572801500e2099c61d8406810f000c17f808a8083000c020803b013202f401a856f001618a426e80871876145c62185770a65022e01a83e5017d0006056800301161cac005803b006a008405e80990182000406380c50896137c3c884291846038a065c56f000600d401080c714a102160e88003007607a404c406b813a021403582e904a608c2000c72700010186030800081931c1c00040c78a5a0002062c7350001030e1f18000818304ec0004025804a0fca05fc2d3000102f63e380008177217c00040b790ae000205ac159000102c63598000814f0e4400040a588260002051ceb30001028629f8000813f148c0004095812a000204ec3ab0001026e15c800081330264000404180820002022c0450001025e06580008127009435e408d9c8a0002045c1450001022662d8000810f2194000408396c2000203bcff9000101d61d0800080e7028c000406b92260002034c3d500010196552800080c70dcc000405d87b2000202dc10500010166081800080af03fc000405394720002028c30f0001013e1a28000808f0d34000403d868e000201dc311000100d61e6800080670f5c000402b84560002010c3750001006e1c0800080170004005800316c2274c1c08311079a) (ReplayFast.packedGroup 4 0x40018a1b13f6001c00489d10c320004005887f003a014c57f89e080171f0c0014009800e020c01a83e515ca245402740078006001400089fb1436001c4e8861900160004001800913f6001c4e886190f86018c028800d014a019c32380a10f56025a004c001000e27445028a0d001226fc60d8141001e27847788b84801f01441f58067001b1d9400640098002001400189fb13a2186450d800900173bc40124009800601440db83eb0e06019c2a9803f0f85001e0008a0d000e00040018a0500c60144026808d1425001e0e8806300a202643148007001201ec1f587030dfa019a004c001140a01443378037013a02241028d68800f018c022806e800b000446040039432000600a8005000e0004001812106360022003c007000a00040018035143a0f9403480b715d6003c053874f01923f8a003c0130001001600a80050002002c00183870032001c018817d0025001600a8001000a000c3728719022a01a403c401980561bcc03087cb15d6016c03a4005800a160400ac003006a002c16480b6800b000c0008065002a00bc00c8013000a002c7ff80a9010e210c00f8026803300040018065002a00bc0058fff0031007e025800b1ffe017c0bb8a110122285a00cc00300ca00140058055006a00ec00980b100c602dc043816b040a))) (q (ReplayFast.packedGroup 3 0x274400289fb001237cc50980430e562db2004c0030002001c4fd806300a228144e8800501863cec6f98a13025e301c3ba805700ba011a003c005000e1a0c372831b00fa02aa003c009000e001403180d3000a018c04f856f015500260088004800f00044fd801b00b2001402880a3013a004403b8c1d0066383c0358f4306be286c4f08463021a22ea002c0050006000450d80090002002c0078001000e1d3c0068a1b000227845ad89fa800f002c003873f0d0a1c8427080630072005c039400d8002002c006800f828227ec000800316da2742006c049000d002e0098007800e000400180051436002602f89fa800f) (q (ReplayFast.packedGroup 1 0x1cac0a083510ec60cac04581f48013000c000800b000e27445458008801700040038005028202cc4df8a0513a200246a089fa801300040018a05000e) (ReplayFast.packedGroup 0 0x8003000e27444fd8b6d0002001400486e5022a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457754 : (runProg 6 (evenMask 217) (s2457754,get4 s2457754 0) p2457754).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h44 h52 h56 h58 h59 h61 h64 h91 h96 h120 h122 h123 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R u120 (R u96 Z3299 96) 120) 128)
  have u126 := (R u128 (R u120 (R u96 Z3305 96) 120) 128)
  have u124 := (R u128 (R u120 (R u96 Z3308 96) 120) 128)
  have u112 := (R u128 (R u120 (R u96 Z3310 96) 120) 128)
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
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2457754 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3500,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z837 65),Z4147,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1627 96),(R Z2326 u125 125)⟩,⟨⟨(R u7 Z292 7),Z3895,(R u7 Z292 7),(R u7 Z292 7)⟩,(R Z1025 u5 5),Z1777,Z2511⟩,⟨⟨Z460,Z3969,Z460,Z460⟩,Z1216,(R u6 Z1924 6),Z2704⟩,⟨⟨(R u6 Z647 6),(R Z4047 u127 127),(R u6 Z647 6),(R u6 Z647 6)⟩,(R u96 Z1413 96),Z2117,(R u128 (R u120 Z2903 120) 128)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3585,(R u65 Z33 65),(R u65 Z33 65)⟩,Z876,(R u65 Z1676 65),Z2346⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3915,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1056 u69 69),(R (R (R Z1820 u44 44) u52 52) u164 164),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R u91 Z512 91),Z3991,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1269,(R u7 Z1968 7),(R Z2747 u125 125)⟩,⟨⟨Z682,Z4081,Z682,Z682⟩,Z1455,Z2165,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3645,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z924 u27 27),Z1716,Z2392⟩,⟨⟨(R u1 Z382 1),(R Z3933 u124 124),(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1102 70),Z1848,(R Z2593 u122 122)⟩,⟨⟨Z554,(R Z4009 u124 124),Z554,Z554⟩,Z1312,Z2005,(R u120 Z2782 120)⟩,⟨⟨(R u71 Z726 71),(R Z4111 u126 126),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1490,Z2214,Z3373⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3757,(R u6 Z258 6),(R u6 Z258 6)⟩,(R (R Z975 u52 52) u148 148),Z1745,Z2450⟩,⟨⟨Z428,Z3951,Z428,Z428⟩,(R u71 Z1150 71),Z1886,(R Z2645 u123 123)⟩,⟨⟨Z607,Z4027,Z607,Z607⟩,(R (R u91 Z1373 91) u123 123),(R u57 Z2074 57),(R Z2830 u56 56)⟩,⟨⟨(R u1 Z795 1),(R Z4129 u124 124),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1550,Z2283,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3519,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z849,(R Z4152 u127 127),Z849,Z849⟩,Z1640,Z2330⟩,⟨⟨(R u7 Z296 7),Z3899,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1034,Z1784,(R u121 Z2523 121)⟩,⟨⟨Z469,(R Z3975 u126 126),Z469,Z469⟩,(R u57 Z1234 57),(R u70 Z1940 70),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u6 Z653 6),Z4053,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1429,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3603,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z884,Z1687,Z2360⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3919,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u6 Z1067 6),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2568⟩,⟨⟨Z522,Z3995,Z522,Z522⟩,Z1275,(R u7 Z1976 7),(R Z2752 u125 125)⟩,⟨⟨(R u7 Z694 7),Z4085,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1465,(R Z2169 u122 122),Z3319⟩⟩,⟨⟨⟨Z141,Z3663,Z141,Z141⟩,(R u91 Z929 91),Z1722,Z2399⟩,⟨⟨(R Z391 u137 137),(R Z3937 u127 127),(R Z391 u137 137),(R Z391 u137 137)⟩,(R u7 Z1116 7),Z1852,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z566,(R Z4013 u127 127),Z566,Z566⟩,(R Z1319 u122 122),Z2022,(R u120 Z2791 120)⟩,⟨⟨(R u71 Z732 71),(R Z4115 u112 112),(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1502 u32 32),(R Z2221 u123 123),Z3380⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3811,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z980,Z1751,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z437,Z3957,Z437,Z437⟩,(R u71 Z1156 71),Z1895,Z2677⟩,⟨⟨Z613,Z4032,Z613,Z613⟩,Z1390,(R u57 Z2081 57),(R u120 Z2838 120)⟩,⟨⟨(R u1 Z804 1),Z4133,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1563 96),(R (R Z2301 u61 61) u173 173),Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3546,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z860,(R Z4157 u127 127),Z860,Z860⟩,(R u1 Z1650 1),Z2335⟩,⟨⟨(R u71 Z302 71),Z3903,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1041,Z1795,(R u121 Z2531 121)⟩,⟨⟨Z481,Z3979,Z481,Z481⟩,(R u121 Z1249 121),(R u70 Z1947 70),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u70 Z667 70),Z4057,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1434,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3613,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z894,Z1698,Z2382⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3923 u112 112),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u6 Z1074 6),Z1830,Z2577⟩,⟨⟨Z532,(R Z3999 u112 112),Z532,Z532⟩,Z1286,(R u71 Z1991 71),Z2760⟩,⟨⟨(R u7 Z701 7),Z4102,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1477 u125 125),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3323⟩⟩,⟨⟨⟨Z164,Z3694,Z164,Z164⟩,Z937,Z1730,Z2421⟩,⟨⟨(R u65 Z403 65),Z3941,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u7 Z1124 7),(R Z1874 u5 5),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z576,Z4018,Z576,Z576⟩,(R u91 Z1351 91),(R u120 Z2040 120),Z2817⟩,⟨⟨Z752,(R Z4120 u124 124),Z752,Z752⟩,(R u96 Z1510 96),Z2258,Z3386⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3818,(R u70 Z274 70),(R u70 Z274 70)⟩,Z999,Z1760,(R u57 Z2493 57)⟩,⟨⟨Z446,Z3961,Z446,Z446⟩,(R u120 Z1193 120),Z1905,(R u120 Z2685 120)⟩,⟨⟨Z622,Z4038,Z622,Z622⟩,(R (R Z1400 u27 27) u32 32),(R u121 Z2096 121),(R Z2858 u127 127)⟩,⟨⟨(R u65 Z821 65),(R Z4138 u126 126),(R u65 Z821 65),(R u65 Z821 65)⟩,(R u91 Z1572 91),Z2306,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3559,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z870,(R (R Z4165 u124 124) u126 126),Z870,Z870⟩,(R Z1661 u161 161),Z2341⟩,⟨⟨(R u71 Z310 71),Z3907,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1051 u69 69),Z1800,Z2547⟩,⟨⟨Z504,Z3983,Z504,Z504⟩,(R u121 (R u91 Z1257 91) 121),Z1952,Z2736⟩,⟨⟨(R u70 Z674 70),(R Z4062 u127 127),(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1451 u61 61) u157 157),Z2156,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3637,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z898,Z1705,Z2387⟩,⟨⟨(R u1 Z373 1),Z3927,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1091 70),Z1839,(R Z2588 u122 122)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4003,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R (R Z1294 u58 58) u154 154),(R u71 Z2000 71),Z2771⟩,⟨⟨(R u71 Z714 71),Z4106,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1481,Z2198,Z3351⟩⟩,⟨⟨⟨Z190,Z3703,Z190,Z190⟩,Z951,Z1741,(R (R Z2433 u112 112) u127 127)⟩,⟨⟨Z417,Z3945,Z417,Z417⟩,(R u7 Z1130 7),Z1880,Z2639⟩,⟨⟨Z580,Z4023,Z580,Z580⟩,(R u91 Z1365 91),Z2064,Z2821⟩,⟨⟨(R u96 Z771 96),(R Z4124 u112 112),(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1519 96),(R (R Z2274 u112 112) u124 124),Z3413⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3825,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1003,Z1772,(R u57 Z2502 57)⟩,⟨⟨Z453,Z3965,Z453,Z453⟩,(R u96 Z1200 96),(R u6 Z1918 6),(R Z2697 u124 124)⟩,⟨⟨Z633,Z4042,Z633,Z633⟩,(R u96 (R u91 Z1406 91) 96),(R u121 Z2104 121),(R u128 (R u120 Z2896 120) 128)⟩,⟨⟨(R u65 Z830 65),(R Z4142 u112 112),(R u65 Z830 65),(R u65 Z830 65)⟩,(R u128 (R u96 Z1620 96) 128),Z2317,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3501,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z840,Z4148,Z840,Z840⟩,(R u128 (R u96 Z1628 96) 128),(R Z2327 u125 125)⟩,⟨⟨(R u7 Z293 7),Z3896,(R u7 Z293 7),(R u7 Z293 7)⟩,(R Z1027 u5 5),Z1778,(R u121 Z2516 121)⟩,⟨⟨Z463,Z3970,Z463,Z463⟩,(R u57 Z1223 57),(R u6 Z1925 6),Z2706⟩,⟨⟨(R u6 Z648 6),Z4049,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1415,Z2122,(R u120 Z2908 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3586,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z878,(R u65 Z1679 65),Z2348⟩,⟨⟨Z315,Z3916,Z315,Z315⟩,Z1057,(R (R Z1821 u44 44) u164 164),(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z513,Z3992,Z513,Z513⟩,Z1271,(R u7 Z1971 7),(R Z2748 u125 125)⟩,⟨⟨Z686,(R Z4082 u112 112),Z686,Z686⟩,Z1457,(R Z2166 u122 122),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3647,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z925,Z1718,Z2394⟩,⟨⟨(R u1 Z383 1),(R Z3934 u124 124),(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1103 70),Z1849,Z2594⟩,⟨⟨Z556,(R Z4010 u124 124),Z556,Z556⟩,Z1316,Z2011,(R u120 Z2783 120)⟩,⟨⟨(R u71 Z727 71),(R Z4112 u127 127),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1491,(R Z2217 u123 123),Z3375⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3769,(R u6 Z261 6),(R u6 Z261 6)⟩,(R (R Z976 u52 52) u148 148),Z1746,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z431,Z3952,Z431,Z431⟩,(R u71 Z1152 71),Z1889,(R Z2646 u123 123)⟩,⟨⟨Z609,(R Z4029 u124 124),Z609,Z609⟩,(R (R u91 Z1374 91) u123 123),(R u57 Z2076 57),(R u120 Z2833 120)⟩,⟨⟨(R u1 Z798 1),(R Z4130 u126 126),(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1555 u27 27) u32 32),(R (R Z2297 u61 61) u173 173),Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3521,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z854,Z4153,Z854,Z854⟩,(R u1 Z1644 1),Z2331⟩,⟨⟨(R u7 Z297 7),Z3900,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1035,Z1786,(R u121 Z2525 121)⟩,⟨⟨Z472,(R Z3976 u126 126),Z472,Z472⟩,(R u57 Z1235 57),(R u70 Z1941 70),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R Z656 u142 142),Z4054,(R Z656 u142 142),(R Z656 u142 142)⟩,Z1430,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3606,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z886,Z1693,Z2362⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3920,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u6 Z1069 6),(R (R (R Z1825 u44 44) u52 52) u164 164),Z2570⟩,⟨⟨Z527,Z3996,Z527,Z527⟩,Z1277,(R u7 Z1977 7),Z2753⟩,⟨⟨(R u7 Z695 7),(R Z4087 u124 124),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1466,Z2170,Z3320⟩⟩,⟨⟨⟨Z161,Z3670,Z161,Z161⟩,Z931,Z1724,Z2401⟩,⟨⟨(R u65 Z396 65),(R Z3938 u127 127),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1118 7),Z1858,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z569,(R Z4014 u127 127),Z569,Z569⟩,(R Z1320 u122 122),(R Z2034 u56 56),(R u120 Z2792 120)⟩,⟨⟨Z735,Z4116,Z735,Z735⟩,(R Z1505 u32 32),(R Z2222 u123 123),Z3382⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3813,(R u70 Z271 70),(R u70 Z271 70)⟩,Z981,Z1752,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z440,Z3958,Z440,Z440⟩,Z1158,(R Z1900 u69 69),(R u120 Z2679 120)⟩,⟨⟨Z616,Z4034,Z616,Z616⟩,Z1391,(R u57 Z2083 57),(R u120 Z2839 120)⟩,⟨⟨(R u1 Z806 1),Z4134,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u96 (R u91 Z1565 91) 96),(R (R Z2302 u61 61) u173 173),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3547,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z863,(R Z4159 u124 124),Z863,Z863⟩,(R u1 Z1653 1),Z2337⟩,⟨⟨(R u71 Z303 71),Z3904,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1043,Z1797,(R u121 Z2532 121)⟩,⟨⟨(R Z495 u27 27),Z3980,(R Z495 u27 27),(R Z495 u27 27)⟩,(R u121 Z1251 121),(R u70 Z1949 70),Z2729⟩,⟨⟨(R u70 Z668 70),Z4058,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1439,Z2148,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3632,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z895,Z1699,Z2383⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3924 u112 112),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u6 Z1076 6),Z1832,Z2579⟩,⟨⟨Z538,(R Z4000 u112 112),Z538,Z538⟩,(R (R Z1291 u58 58) u154 154),(R u71 Z1993 71),Z2761⟩,⟨⟨(R u7 Z703 7),Z4103,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1478 u125 125),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3325⟩⟩,⟨⟨⟨Z187,Z3696,Z187,Z187⟩,(R u91 Z939 91),Z1731,(R (R Z2429 u112 112) u127 127)⟩,⟨⟨(R u65 Z405 65),Z3942,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1126 7),(R Z1875 u5 5),Z2624⟩,⟨⟨Z577,Z4020,Z577,Z577⟩,(R u91 Z1356 91),(R u120 Z2043 120),Z2818⟩,⟨⟨(R Z760 u32 32),(R Z4121 u126 126),(R Z760 u32 32),(R Z760 u32 32)⟩,Z1512,Z2264,Z3388⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3820,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1000,Z1763,(R u57 Z2496 57)⟩,⟨⟨Z448,Z3962,Z448,Z448⟩,(R u96 Z1194 96),(R u6 Z1912 6),(R u120 Z2686 120)⟩,⟨⟨Z625,Z4039,Z625,Z625⟩,(R u96 (R u91 Z1402 91) 96),(R u121 Z2098 121),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨(R u65 Z824 65),(R Z4139 u127 127),(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1614 96),Z2309,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3581,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z872,(R (R Z4166 u124 124) u127 127),Z872,Z872⟩,(R u65 Z1670 65),Z2342⟩,⟨⟨(R u71 Z311 71),Z3908,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1053 u69 69),Z1803,Z2548⟩,⟨⟨(R u91 Z506 91),Z3984,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u121 (R u91 Z1258 91) 121),Z1958,Z2738⟩,⟨⟨(R u70 Z676 70),Z4078,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1452 u61 61) u157 157),Z2158,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3641,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z902,Z1707,Z2388⟩,⟨⟨(R u1 Z376 1),Z3928,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1093 70),Z1842,(R Z2589 u122 122)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4004,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R (R Z1295 u58 58) u154 154),(R u71 Z2002 71),(R Z2776 u56 56)⟩,⟨⟨(R u71 Z717 71),Z4107,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1486,Z2201,Z3352⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3746,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z972 u148 148),Z1742,Z2437⟩,⟨⟨Z421,Z3946,Z421,Z421⟩,(R u71 Z1142 71),Z1881,(R Z2641 u123 123)⟩,⟨⟨Z590,(R Z4024 u112 112),Z590,Z590⟩,(R (R u91 Z1370 91) u123 123),(R u57 Z2067 57),Z2823⟩,⟨⟨(R u96 Z777 96),Z4125,(R u96 Z777 96),(R u96 Z777 96)⟩,(R Z1532 u126 126),(R (R Z2275 u112 112) u124 124),Z3415⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3854,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1004,Z1773,(R u57 Z2503 57)⟩,⟨⟨Z454,Z3966,Z454,Z454⟩,(R u120 Z1202 120),(R u6 Z1920 6),Z2700⟩,⟨⟨(R u6 Z641 6),Z4043,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u96 (R u91 Z1407 91) 96),(R u121 Z2106 121),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨(R u65 Z832 65),(R (R Z4144 u112 112) u124 124),(R u65 Z832 65),(R u65 Z832 65)⟩,(R u128 (R u96 Z1622 96) 128),Z2320,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3505,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z845,(R Z4150 u124 124),Z845,Z845⟩,(R u128 (R u96 Z1631 96) 128),(R Z2328 u125 125)⟩,⟨⟨(R u7 Z294 7),Z3897,(R u7 Z294 7),(R u7 Z294 7)⟩,(R Z1028 u5 5),Z1780,(R u121 Z2519 121)⟩,⟨⟨Z466,(R Z3973 u124 124),Z466,Z466⟩,(R u57 Z1225 57),(R u70 Z1935 70),Z2707⟩,⟨⟨(R u6 Z650 6),Z4051,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 Z1418 96),Z2124,(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z35,Z3598,Z35,Z35⟩,Z880,(R u65 Z1681 65),Z2351⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3917,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1063 6),(R (R Z1822 u52 52) u164 164),(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R u91 Z516 91),Z3993,(R u91 Z516 91),(R u91 Z516 91)⟩,Z1272,(R u7 Z1973 7),(R Z2750 u125 125)⟩,⟨⟨(R u7 Z688 7),Z4083,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1460,(R Z2167 u122 122),Z3317⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3651,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u91 Z926 91),Z1720,Z2396⟩,⟨⟨(R u1 Z385 1),(R Z3935 u126 126),(R u1 Z385 1),(R u1 Z385 1)⟩,Z1105,Z1850,Z2606⟩,⟨⟨Z557,(R Z4011 u126 126),Z557,Z557⟩,(R Z1317 u122 122),Z2013,Z2785⟩,⟨⟨(R u71 Z729 71),Z4113,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1499,(R Z2219 u123 123),Z3376⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3773,(R u6 Z262 6),(R u6 Z262 6)⟩,(R (R Z977 u52 52) u148 148),Z1748,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z433,Z3955,Z433,Z433⟩,(R u71 Z1153 71),Z1890,(R u120 Z2674 120)⟩,⟨⟨Z610,(R Z4030 u126 126),Z610,Z610⟩,Z1375,(R u57 Z2078 57),(R u120 Z2835 120)⟩,⟨⟨(R u1 Z800 1),(R Z4131 u127 127),(R u1 Z800 1),(R u1 Z800 1)⟩,(R u96 (R u91 Z1561 91) 96),(R (R Z2299 u61 61) u173 173),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3524,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z856,(R Z4155 u124 124),Z856,Z856⟩,(R u1 Z1647 1),Z2332⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3901,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1037,Z1789,(R u121 Z2528 121)⟩,⟨⟨Z474,(R Z3977 u127 127),Z474,Z474⟩,(R Z1237 u27 27),(R u70 Z1944 70),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u70 Z661 70),(R Z4055 u112 112),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1431,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3610,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z889,Z1695,(R (R Z2379 u112 112) u126 126)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3921,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u6 Z1071 6),Z1826,Z2571⟩,⟨⟨Z528,Z3997,Z528,Z528⟩,Z1280,(R u7 Z1978 7),Z2758⟩,⟨⟨(R u7 Z697 7),(R Z4088 u126 126),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1468,Z2181,Z3321⟩⟩,⟨⟨⟨Z162,Z3689,Z162,Z162⟩,(R u91 Z933 91),Z1725,Z2404⟩,⟨⟨(R u65 Z399 65),Z3939,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1120 7),Z1860,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z574,Z4015,Z574,Z574⟩,(R Z1321 u122 122),(R Z2035 u56 56),(R Z2804 u126 126)⟩,⟨⟨Z739,Z4117,Z739,Z739⟩,(R u96 Z1508 96),Z2251,Z3384⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3816,(R u70 Z272 70),(R u70 Z272 70)⟩,Z992,Z1754,Z2488⟩,⟨⟨Z442,Z3959,Z442,Z442⟩,Z1163,(R Z1901 u69 69),(R u120 Z2680 120)⟩,⟨⟨Z618,Z4036,Z618,Z618⟩,Z1395,Z2086,Z2844⟩,⟨⟨(R u1 Z811 1),Z4135,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 (R u91 Z1566 91) 96),Z2303,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3550,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z866,(R Z4160 u126 126),Z866,Z866⟩,(R u1 Z1655 1),Z2339⟩,⟨⟨(R u71 Z308 71),Z3905,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1045,Z1798,Z2537⟩,⟨⟨(R Z500 u27 27),Z3981,(R Z500 u27 27),(R Z500 u27 27)⟩,(R u121 Z1252 121),(R u70 Z1950 70),Z2732⟩,⟨⟨(R u70 Z670 70),(R Z4060 u124 124),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1440,Z2152,Z3178⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3633,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z896,Z1701,Z2384⟩,⟨⟨Z368,Z3925,Z368,Z368⟩,(R u6 Z1077 6),Z1833,Z2583⟩,⟨⟨Z544,Z4001,Z544,Z544⟩,(R (R Z1292 u58 58) u154 154),(R u71 Z1997 71),Z2762⟩,⟨⟨(R u7 Z704 7),Z4104,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1479 u125 125),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3327⟩⟩,⟨⟨⟨Z188,Z3697,Z188,Z188⟩,(R u91 Z942 91),Z1733,(R (R Z2431 u112 112) u127 127)⟩,⟨⟨(R u65 Z409 65),Z3943,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u7 Z1127 7),(R Z1876 u5 5),Z2630⟩,⟨⟨Z578,Z4021,Z578,Z578⟩,(R u91 Z1359 91),(R u120 Z2049 120),Z2819⟩,⟨⟨(R Z763 u32 32),(R Z4122 u127 127),(R Z763 u32 32),(R Z763 u32 32)⟩,Z1513,(R (R Z2270 u112 112) u124 124),Z3390⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3823,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1001,Z1768,(R u57 Z2497 57)⟩,⟨⟨Z450,(R Z3963 u112 112),Z450,Z450⟩,(R u120 Z1196 120),(R u6 Z1914 6),Z2689⟩,⟨⟨(R Z627 u69 69),(R Z4040 u112 112),(R Z627 u69 69),(R Z627 u69 69)⟩,(R u91 Z1403 91),(R u121 Z2100 121),(R u128 (R u120 Z2890 120) 128)⟩,⟨⟨(R u65 Z826 65),(R Z4140 u112 112),(R u65 Z826 65),(R u65 Z826 65)⟩,(R u96 Z1616 96),Z2311,Z3473⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3582,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,(R (R Z4167 u126 126) u127 127),Z873,Z873⟩,(R u65 Z1673 65),Z2343⟩,⟨⟨(R u71 Z312 71),Z3911,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1054 u69 69),Z1806,Z2551⟩,⟨⟨Z507,Z3987,Z507,Z507⟩,(R u121 Z1260 121),(R u7 Z1965 7),Z2742⟩,⟨⟨(R u70 Z677 70),Z4079,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1453 u61 61) u157 157),Z2161,Z3231⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3642,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z905,Z1710,Z2389⟩,⟨⟨(R u1 Z377 1),Z3929,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1095 70),Z1846,(R Z2591 u122 122)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4005,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1303,(R u71 Z2003 71),(R Z2777 u56 56)⟩,⟨⟨(R u71 Z721 71),Z4108,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1487,Z2203,Z3353⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3749,(R u6 Z256 6),(R u6 Z256 6)⟩,(R (R Z973 u52 52) u148 148),Z1743,Z2439⟩,⟨⟨Z424,Z3947,Z424,Z424⟩,(R u71 Z1144 71),Z1883,(R Z2642 u123 123)⟩,⟨⟨(R Z601 u5 5),Z4025,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R u91 Z1371 91) u123 123),(R u57 Z2070 57),Z2824⟩,⟨⟨(R Z787 u112 112),Z4126,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1534,Z2276,Z3417⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3866,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1013,Z1774,(R u57 Z2505 57)⟩,⟨⟨Z457,Z3967,Z457,Z457⟩,(R u120 (R u96 Z1204 96) 120),(R u6 Z1921 6),Z2701⟩,⟨⟨(R u6 Z642 6),(R Z4045 u124 124),(R u6 Z642 6),(R u6 Z642 6)⟩,(R u91 Z1409 91),(R u121 Z2107 121),(R u120 Z2901 120)⟩,⟨⟨(R u65 Z834 65),(R (R Z4145 u112 112) u126 126),(R u65 Z834 65),(R u65 Z834 65)⟩,(R u128 (R u96 Z1623 96) 128),(R Z2323 u125 125),Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3517,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z847,(R Z4151 u126 126),Z847,Z847⟩,(R u96 Z1634 96),Z2329⟩,⟨⟨(R u7 Z295 7),Z3898,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1032,Z1783,(R u121 Z2522 121)⟩,⟨⟨Z468,(R Z3974 u124 124),Z468,Z468⟩,(R u57 Z1226 57),(R u70 Z1938 70),Z2712⟩,⟨⟨(R u6 Z651 6),Z4052,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1428,Z2126,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3602,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z882,(R u65 Z1682 65),Z2354⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3918,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1065 6),(R (R (R Z1823 u44 44) u52 52) u164 164),(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u91 Z519 91),Z3994,(R u91 Z519 91),(R u91 Z519 91)⟩,Z1274,(R u7 Z1974 7),(R Z2751 u125 125)⟩,⟨⟨(R u7 Z691 7),Z4084,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1462,(R Z2168 u122 122),Z3318⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3661,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z928,Z1721,Z2398⟩,⟨⟨(R u1 Z386 1),(R Z3936 u126 126),(R u1 Z386 1),(R u1 Z386 1)⟩,Z1110,Z1851,Z2613⟩,⟨⟨Z560,(R Z4012 u126 126),Z560,Z560⟩,(R Z1318 u122 122),Z2016,Z2786⟩,⟨⟨(R u71 Z730 71),Z4114,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1500,(R Z2220 u123 123),Z3378⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3810,(R u6 Z263 6),(R u6 Z263 6)⟩,Z978,Z1749,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z434,Z3956,Z434,Z434⟩,(R u71 Z1155 71),Z1892,Z2676⟩,⟨⟨Z612,(R Z4031 u127 127),Z612,Z612⟩,Z1389,(R u57 Z2080 57),(R u120 Z2836 120)⟩,⟨⟨(R u1 Z802 1),(R Z4132 u112 112),(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1562 96),(R (R Z2300 u61 61) u173 173),Z3441⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3545,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z858,(R Z4156 u126 126),Z858,Z858⟩,(R u1 Z1649 1),Z2333⟩,⟨⟨(R u71 Z301 71),Z3902,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1039,Z1794,(R u121 Z2529 121)⟩,⟨⟨Z478,(R Z3978 u127 127),Z478,Z478⟩,(R u121 (R u91 Z1246 91) 121),(R u70 Z1946 70),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u70 Z664 70),Z4056,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1433,(R (R Z2142 u58 58) u170 170),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3611,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z892,Z1696,(R (R Z2381 u112 112) u126 126)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3922,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u6 Z1073 6),Z1828,Z2573⟩,⟨⟨Z529,Z3998,Z529,Z529⟩,Z1281,(R u71 Z1988 71),Z2759⟩,⟨⟨(R u7 Z700 7),(R Z4089 u127 127),(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1476 u125 125),Z2185,Z3322⟩⟩,⟨⟨⟨Z163,Z3690,Z163,Z163⟩,(R u91 Z935 91),Z1727,Z2419⟩,⟨⟨(R u65 Z402 65),Z3940,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1122 7),Z1869,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z575,Z4016,Z575,Z575⟩,(R u91 Z1350 91),Z2038,Z2806⟩,⟨⟨Z746,Z4118,Z746,Z746⟩,(R u96 Z1509 96),Z2253,Z3385⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3817,(R u70 Z273 70),(R u70 Z273 70)⟩,Z998,Z1758,(R u57 Z2490 57)⟩,⟨⟨Z443,Z3960,Z443,Z443⟩,(R (R Z1187 u32 32) u56 56),(R Z1902 u69 69),Z2683⟩,⟨⟨Z619,Z4037,Z619,Z619⟩,(R (R Z1396 u27 27) u32 32),(R u121 Z2093 121),Z2845⟩,⟨⟨(R Z814 u145 145),(R Z4137 u124 124),(R Z814 u145 145),(R Z814 u145 145)⟩,(R u91 Z1571 91),Z2304,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3555,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z868,(R Z4161 u127 127),Z868,Z868⟩,(R u1 Z1656 1),Z2340⟩,⟨⟨(R u71 Z309 71),Z3906,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1048,Z1799,Z2541⟩,⟨⟨(R u91 Z503 91),Z3982,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u121 (R u91 Z1255 91) 121),(R u70 Z1951 70),Z2733⟩,⟨⟨(R u70 Z673 70),(R Z4061 u126 126),(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1450 u61 61) u157 157),Z2154,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨Z88,Z3635,Z88,Z88⟩,Z897,Z1704,Z2385⟩,⟨⟨(R u1 Z370 1),Z3926,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1089 70),Z1837,Z2586⟩,⟨⟨(R Z548 u140 140),Z4002,(R Z548 u140 140),(R Z548 u140 140)⟩,(R (R Z1293 u58 58) u154 154),(R u71 Z1999 71),Z2770⟩,⟨⟨(R u7 Z706 7),(R Z4105 u112 112),(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1480 u125 125),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3328⟩⟩,⟨⟨⟨Z189,Z3699,Z189,Z189⟩,Z947,Z1736,(R (R Z2432 u112 112) u127 127)⟩,⟨⟨(R u65 Z411 65),Z3944,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1129 7),Z1879,Z2636⟩,⟨⟨Z579,Z4022,Z579,Z579⟩,(R u91 Z1362 91),(R Z2059 u112 112),Z2820⟩,⟨⟨(R u96 Z768 96),Z4123,(R u96 Z768 96),(R u96 Z768 96)⟩,(R u96 Z1518 96),(R (R Z2272 u112 112) u124 124),Z3412⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3824,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1002,Z1769,(R u57 Z2499 57)⟩,⟨⟨Z451,(R Z3964 u112 112),Z451,Z451⟩,(R u120 (R u96 Z1198 96) 120),(R u6 Z1915 6),(R u120 Z2692 120)⟩,⟨⟨(R Z628 u69 69),Z4041,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u91 Z1404 91),(R u121 Z2102 121),(R u120 Z2892 120)⟩,⟨⟨(R u65 Z828 65),(R Z4141 u112 112),(R u65 Z828 65),(R u65 Z828 65)⟩,(R u128 (R u96 Z1617 96) 128),Z2315,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3583,(R u65 Z32 65),(R u65 Z32 65)⟩,Z875,(R u65 Z1675 65),Z2345⟩,⟨⟨(R u71 Z313 71),Z3912,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1055 u69 69),Z1812,Z2560⟩,⟨⟨(R u91 Z510 91),Z3988,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u121 Z1261 121),(R u7 Z1967 7),Z2745⟩,⟨⟨(R u70 Z679 70),Z4080,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1454 u61 61) u157 157),(R Z2164 u122 122),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3644,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z919 u27 27),Z1715,Z2390⟩,⟨⟨(R u1 Z379 1),Z3930,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1100 70),Z1847,(R Z2592 u122 122)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4006,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1306,(R u71 Z2004 71),(R u120 Z2780 120)⟩,⟨⟨(R u71 Z723 71),(R Z4110 u124 124),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1488,Z2211,Z3372⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3756,(R u6 Z257 6),(R u6 Z257 6)⟩,(R (R Z974 u52 52) u148 148),Z1744,Z2444⟩,⟨⟨Z425,Z3948,Z425,Z425⟩,(R u71 Z1148 71),Z1884,(R Z2644 u123 123)⟩,⟨⟨(R Z602 u5 5),Z4026,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R u91 Z1372 91) u123 123),(R u57 Z2072 57),(R Z2829 u56 56)⟩,⟨⟨Z792,Z4127,Z792,Z792⟩,Z1549,Z2280,Z3422⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3868,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1022,Z1775,(R u57 Z2506 57)⟩,⟨⟨Z459,Z3968,Z459,Z459⟩,(R u120 (R u96 Z1207 96) 120),(R u6 Z1923 6),Z2703⟩,⟨⟨(R u6 Z644 6),(R Z4046 u126 126),(R u6 Z644 6),(R u6 Z644 6)⟩,(R u96 Z1412 96),(R u121 Z2109 121),(R u128 (R u120 Z2902 120) 128)⟩,⟨⟨(R u65 Z835 65),(R (R Z4146 u112 112) u127 127),(R u65 Z835 65),(R u65 Z835 65)⟩,(R u128 (R u96 Z1626 96) 128),(R Z2325 u125 125),Z3498⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457754 ok2457754)
