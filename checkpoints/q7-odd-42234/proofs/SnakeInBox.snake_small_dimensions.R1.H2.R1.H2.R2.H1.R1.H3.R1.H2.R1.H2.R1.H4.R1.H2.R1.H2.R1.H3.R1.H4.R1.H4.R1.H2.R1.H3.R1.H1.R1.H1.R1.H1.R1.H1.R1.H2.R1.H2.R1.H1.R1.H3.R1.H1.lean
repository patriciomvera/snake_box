import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s1846902 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3424615) (lf 286725) (lf 286725)) (lf 1053944579064422562) (lf 15906611405) (lf 68726792478821)) (node (node (lf 1695919) (lf 15301640197) (lf 1695919) (lf 1695919)) (lf 12819308723) (lf 122060287959190) (lf 1657386792661942320)) (node (node (lf 7969822190145161560200) (lf 16643981329) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8523341855) (lf 123710025195727) (lf 3162371)) (node (node (lf 12013887651) (lf 139652204838996) (lf 12013887651) (lf 12013887651)) (lf 127007083520195) (lf 1044961022799544484) (lf 3473717))) (node (node (node (lf 73733) (lf 3506545) (lf 73733) (lf 73733)) (lf 15906218149) (lf 16040714443) (lf 130307900350669)) (node (node (lf 12013707411) (lf 10201653272) (lf 12013707411) (lf 12013707411)) (lf 8120639529) (lf 136903762026697) (lf 1859763)) (node (node (lf 6241361941) (lf 136349643374616) (lf 6241361941) (lf 6241361941)) (lf 1441184869865881632) (lf 9371954918370892693662) (lf 3227913)) (node (node (lf 774711505958748292) (lf 1785980) (lf 774711505958748292) (lf 774711505958748292)) (lf 1477224663142154248) (lf 1044962122311188646) (lf 3227973))) (node (node (node (lf 1630343) (lf 3441021) (lf 1630343) (lf 1630343)) (lf 12819226795) (lf 132505178579145) (lf 69826572574799)) (node (node (lf 702645114753925252) (lf 15704580202) (lf 702645114753925252) (lf 702645114753925252)) (lf 103916399648923) (lf 122060556427418) (lf 1153058409375531192)) (node (node (lf 4228112407) (lf 109963645616186) (lf 4228112407) (lf 4228112407)) (lf 46734412161093) (lf 141302345474257) (lf 3227925)) (node (node (lf 15503515811) (lf 131956831289446) (lf 15503515811) (lf 15503515811)) (lf 8560226109437932765320) (lf 136904835899593) (lf 3342673))) (node (node (node (lf 1286277) (lf 1187973) (lf 1286277) (lf 1286277)) (lf 132503030833321) (lf 120960776315076) (lf 131407411994799)) (node (node (lf 13745439023113) (lf 14227767313) (lf 13745439023113) (lf 13745439023113)) (lf 8389107771) (lf 123709890977949) (lf 141304358887615)) (node (node (lf 6509830169) (lf 125357748158536) (lf 6509830169) (lf 6509830169)) (lf 8412634141899923931268) (lf 15772442787) (lf 3227943)) (node (lf 8560118009301034107016) (lf 5167996997) (lf 131407546245323) (lf 3342687)))) (node (node (node (node (lf 9518817198302440767492) (lf 3391851) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315267629) (lf 6376005711) (lf 62129722662989)) (node (node (lf 270353) (lf 15704563818) (lf 270353) (lf 270353)) (lf 12819259543) (lf 123709622509781) (lf 132507192074417)) (node (node (lf 120407060603027) (lf 17046683665) (lf 120407060603027) (lf 120407060603027)) (lf 17114325179) (lf 140202833862871) (lf 3227907)) (node (node (lf 2751766563) (lf 126458199326806) (lf 2751766563) (lf 2751766563)) (lf 127007486173379) (lf 196819964190790) (lf 3309887))) (node (node (node (lf 1122437) (lf 3408249) (lf 1122437) (lf 1122437)) (lf 3288719399) (lf 8781650092566125297862) (lf 1080994218402152652)) (node (node (lf 801725406134829203) (lf 13422878792) (lf 801725406134829203) (lf 801725406134829203)) (lf 8120639513) (lf 123709622395033) (lf 25233924152)) (node (node (lf 12684861595) (lf 109962437656616) (lf 12684861595) (lf 12684861595)) (lf 13356277955) (lf 53332689952801) (lf 3244301)) (node (node (lf 25841275035683) (lf 128657893703776) (lf 25841275035683) (lf 25841275035683)) (lf 119311039013063) (lf 136904835916005) (lf 3342663))) (node (node (node (lf 79791760533807327459983364) (lf 3359103) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16040583343) (lf 8855378520966094717072) (lf 69826438291503)) (node (node (lf 47830433718291) (lf 16644104312) (lf 47830433718291) (lf 47830433718291)) (lf 105015911211163) (lf 1810525) (lf 1024059)) (node (node (lf 12819112095) (lf 123157785346106) (lf 12819112095) (lf 12819112095)) (lf 97926090784102505085681668) (lf 9445746397716005191840) (lf 3408153)) (node (node (lf 10920724719606218145828) (lf 131957099724906) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1486230763086635074) (lf 136905372803241) (lf 3473749))) (node (node (node (lf 1679533) (lf 12482723845) (lf 1679533) (lf 1679533)) (lf 1532083) (lf 120960574849172) (lf 140203773452463)) (node (node (lf 10330428900450345582600) (lf 1785873) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 8389107757) (lf 123709890928797) (lf 140754603065534)) (node (node (lf 1008894837821472912) (lf 136352864600136) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1630279) (lf 195720318328900) (lf 3424553)) (node (lf 102816082665643) (lf 6241755205) (lf 131407411962027) (lf 3473761)))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (lf 11879686315) (lf 6375989319) (lf 68726792429645)) (node (node (lf 1319057) (lf 16644087928) (lf 1319057) (lf 1319057)) (lf 101167016493206) (lf 123709622509769) (lf 141303419314385)) (node (node (lf 120409073901723) (lf 116558433779736) (lf 120409073901723) (lf 120409073901723)) (lf 17114325151) (lf 122610245099727) (lf 3416479)) (node (node (lf 55528357437477) (lf 14362312790) (lf 55528357437477) (lf 55528357437477)) (lf 8486430125394151096454) (lf 1612349146650951718) (lf 3440961))) (node (node (node (lf 1105927) (lf 3506553) (lf 1105927) (lf 1105927)) (lf 4228243495) (lf 53331750395977) (lf 1080994217999302828)) (node (node (lf 5704425491) (lf 14362402902) (lf 5704425491) (lf 5704425491)) (lf 16711622809) (lf 8265118743802991411352) (lf 141303956185305)) (node (node (lf 12684861589) (lf 123156577386536) (lf 12684861589) (lf 12684861589)) (lf 15235342531) (lf 12986944728738600452128) (lf 3162383)) (node (node (lf 10846892702916925472774) (lf 139653010145376) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 119310502125705) (lf 132506789404873) (lf 3457353))) (node (node (node (lf 7379382255801213173892) (lf 3506559) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 62125695688745) (lf 51132995510293) (lf 132507192090831)) (node (node (lf 10268893331) (lf 17046757502) (lf 10268893331) (lf 10268893331)) (lf 855787295844155546) (lf 68725987057741) (lf 1702429936700964922)) (node (node (lf 14966579355) (lf 131953878499386) (lf 14966579355) (lf 14966579355)) (lf 117111747289283) (lf 15504023779) (lf 3522841)) (node (node (lf 128104447402149) (lf 136355548954736) (lf 128104447402149) (lf 128104447402149)) (lf 120410282221763) (lf 9150666052579048063144) (lf 3408215))) (node (node (node (lf 1302673) (lf 14227767301) (lf 1302673) (lf 1302673)) (lf 12550824083) (lf 1540282755446259734) (lf 9372026984762365821102)) (node (node (lf 119309428007063) (lf 15301640209) (lf 119309428007063) (lf 119309428007063)) (lf 12685099180) (lf 53332690001999) (lf 141304358969585)) (node (node (lf 1306066984232058915) (lf 14631469140) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 56630151028807) (lf 130307766132963) (lf 3162411)) (node (lf 129205167038635) (lf 13758980293) (lf 1071986469458690218) (lf 3375461)))) (node (node (node (node (lf 1597587) (lf 3408241) (lf 1597587) (lf 1597587)) (lf 11879686309) (lf 14027448519) (lf 110016824868412175078228012)) (node (node (lf 1543675923) (lf 17046741118) (lf 1543675923) (lf 1543675923)) (lf 466985) (lf 136903762043033) (lf 8892402629997261095088)) (node (node (lf 1286173) (lf 125354526933016) (lf 1286173) (lf 1286173)) (lf 1441185969646010416) (lf 140202699612319) (lf 3547567)) (node (node (lf 95119098552483) (lf 15436824678) (lf 95119098552483) (lf 95119098552483)) (lf 1646665) (lf 131407277777063) (lf 3547567))) (node (node (node (lf 581639) (lf 3219847) (lf 581639) (lf 581639)) (lf 11879702695) (lf 101553310987325458780586000) (lf 62129856929871)) (node (node (lf 83418980732527781374738436) (lf 15301640199) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 105016045559987) (lf 122610379350171) (lf 140754200363224)) (node (node (lf 1302559) (lf 131952670539816) (lf 1302559) (lf 1302559)) (lf 46734143692867) (lf 123710025179345) (lf 3293455)) (node (node (lf 127005338443943) (lf 136354743648356) (lf 127005338443943) (lf 127005338443943)) (lf 128107668906181) (lf 128108608430249) (lf 3195211))) (node (node (node (lf 9887797121271134814212) (lf 1106053) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 91882494582086001678942224) (lf 1531274456545656852) (lf 140203907735759)) (node (node (lf 14429642899) (lf 12482723857) (lf 14429642899) (lf 14429642899)) (lf 499771) (lf 12839366271999003951132) (lf 1711436585126035516)) (node (node (lf 1318945) (lf 116561655005256) (lf 1318945) (lf 1318945)) (lf 125907840344261) (lf 15772475619) (lf 3522851)) (node (node (lf 8560118009301034123428) (lf 139654620758136) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 129207314800843) (lf 9150666052578913616040) (lf 3539287))) (node (node (node (lf 1433735) (lf 1785861) (lf 1433735) (lf 1433735)) (lf 169328817668116) (lf 122610110881991) (lf 62129856946225)) (node (node (lf 7969714099905612644488) (lf 15704342545) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4228341807) (lf 69825498701855) (lf 141304291852528)) (node (node (lf 15235063971) (lf 128657088397396) (lf 15235063971) (lf 15235063971)) (lf 56630687948871) (lf 130307766132933) (lf 3211569)) (node (lf 129205167022243) (lf 14832771277) (lf 1941613) (lf 3506533))))) (node (node (node (node (node (lf 286739) (lf 3457383) (lf 286739) (lf 286739)) (lf 1417261) (lf 8707854109071898132676) (lf 59930565189709)) (node (node (lf 927837191354318982) (lf 15301910628) (lf 927837191354318982) (lf 927837191354318982)) (lf 12416606375) (lf 118761685827734) (lf 1657386792527724592)) (node (node (lf 1269787) (lf 16644186232) (lf 1269787) (lf 1269787)) (lf 11732696719070832476190) (lf 140202833862875) (lf 3187075)) (node (node (lf 15235113123) (lf 14631485526) (lf 15235113123) (lf 15235113123)) (lf 118211393167559) (lf 1062975421309026468) (lf 3506485))) (node (node (node (lf 172037) (lf 3539313) (lf 172037) (lf 172037)) (lf 15906349229) (lf 14966972615) (lf 130307900350637)) (node (node (lf 10403111059) (lf 11275395112) (lf 10403111059) (lf 10403111059)) (lf 8120639513) (lf 119311307448473) (lf 1851570)) (node (node (lf 6241624093) (lf 10201563160) (lf 6241624093) (lf 6241624093)) (lf 4765294659) (lf 1843297) (lf 3326217)) (node (node (lf 1026913085091496068) (lf 17047437438) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 1477224663142137864) (lf 1071984270166769830) (lf 3342661))) (node (node (node (lf 1122313) (lf 3473789) (lf 1122313) (lf 1122313)) (lf 16040452267) (lf 132506252353741) (lf 69826438324327)) (node (node (lf 954848892909928580) (lf 16107044871) (lf 954848892909928580) (lf 954848892909928580)) (lf 103916399583387) (lf 999920078253801626) (lf 1153058409375531192)) (node (node (lf 6375596055) (lf 116560715481146) (lf 6375596055) (lf 6375596055)) (lf 55530505183301) (lf 141302345474209) (lf 3211543)) (node (node (lf 15503581351) (lf 136354877866086) (lf 15503581351) (lf 15503581351)) (lf 8560262138234951729288) (lf 136904835899561) (lf 3375445))) (node (node (node (lf 1417349) (lf 10201636888) (lf 1417349) (lf 1417349)) (lf 797232803100295312) (lf 990910679573102740) (lf 140203773485263)) (node (node (lf 10330428900450345598996) (lf 14228267092) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 499757) (lf 121510733455565) (lf 141304358756543)) (node (node (lf 87046200935750735069642768) (lf 126457259802696) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 8412670170696942895236) (lf 8634112179769926238370) (lf 3309863)) (node (lf 10994520702001000833058) (lf 5436448837) (lf 130307900334283) (lf 3375457)))) (node (node (node (node (lf 1204357) (lf 3441003) (lf 1204357) (lf 1204357)) (lf 4094009381) (lf 7449747535) (lf 62129722662957)) (node (node (lf 401425) (lf 16107044869) (lf 401425) (lf 401425)) (lf 12819161239) (lf 119311441764553) (lf 141303419363537)) (node (node (lf 120409073885339) (lf 17046839422) (lf 120409073885339) (lf 120409073885339)) (lf 140200551866543) (lf 123710025162911) (lf 3260675)) (node (node (lf 55528088969251) (lf 128657222615126) (lf 55528088969251) (lf 55528088969251)) (lf 127008023044291) (lf 196819964190758) (lf 3350935))) (node (node (node (lf 1220741) (lf 3424633) (lf 1220741) (lf 1220741)) (lf 4228259887) (lf 1712209) (lf 1080994218402152620)) (node (node (lf 1220629) (lf 14227767303) (lf 1220629) (lf 1220629)) (lf 66524279021593) (lf 136904298930329) (lf 25233924152)) (node (node (lf 14832345243) (lf 116559507521576) (lf 14832345243) (lf 14832345243)) (lf 13624713411) (lf 53332555735073) (lf 3260685)) (node (node (lf 56627600613411) (lf 131956428636256) (lf 56627600613411) (lf 56627600613411)) (lf 128107132035271) (lf 128108608659657) (lf 3375433))) (node (node (node (lf 79791760605864921497911300) (lf 3383707) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8781505959783715651750) (lf 8855446076609906966672) (lf 110621361578709332567638062)) (node (node (lf 47830836387863) (lf 1015815) (lf 47830836387863) (lf 47830836387863)) (lf 102816351084699) (lf 53332555767885) (lf 1040491)) (node (node (lf 14966595743) (lf 125356808634426) (lf 14966595743) (lf 14966595743)) (lf 97926681079912863791333380) (lf 9445746397716005126304) (lf 3424537)) (node (node (lf 10920724715757726105608) (lf 136355146301546) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1486246156383649867) (lf 132506789159081) (lf 3490133))) (node (node (node (lf 918828892453732484) (lf 12483338298) (lf 918828892453732484) (lf 918828892453732484)) (lf 1466531) (lf 990910679573102740) (lf 9372026984762366017742)) (node (node (lf 101715094462613) (lf 1786001) (lf 101715094462613) (lf 101715094462613)) (lf 8389107741) (lf 1008927827197264028) (lf 140754602934462)) (node (node (lf 1335331) (lf 13422788680) (lf 1335331) (lf 1335331)) (lf 47833655337027) (lf 195720318328868) (lf 3457321)) (node (lf 129204361732267) (lf 7315497029) (lf 131407411765419) (lf 3490145)))) (node (node (node (node (lf 1335431) (lf 3309935) (lf 1335431) (lf 1335431)) (lf 11611234469) (lf 7449731143) (lf 68726792429613)) (node (node (lf 1450129) (lf 1015813) (lf 1450129) (lf 1450129)) (lf 104465954029718) (lf 136904298930391) (lf 141303419314353)) (node (node (lf 120409073868947) (lf 117657945423896) (lf 120409073868947) (lf 120409073868947)) (lf 1144019321196232862) (lf 140202699612375) (lf 3449251)) (node (node (lf 6778331173) (lf 139652339056726) (lf 6778331173) (lf 6778331173)) (lf 8486466154191170060422) (lf 131407277777123) (lf 3473729))) (node (node (node (lf 73735) (lf 3539321) (lf 73735) (lf 73735)) (lf 7449468967) (lf 62127843418185) (lf 1957999)) (node (node (lf 1946361877) (lf 1785863) (lf 1946361877) (lf 1946361877)) (lf 136901614182553) (lf 9150593986187843240088) (lf 141303956185273)) (node (node (lf 14832345237) (lf 125355600674856) (lf 14832345237) (lf 14832345237)) (lf 15235375299) (lf 1585320401457250336) (lf 3211535)) (node (node (lf 10847144907794593103878) (lf 126459138850916) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 128106595147913) (lf 132506789404841) (lf 3490121))) (node (node (node (lf 7379454313395251101828) (lf 57349) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7583703087) (lf 186923151433796) (lf 132507192090799)) (node (node (lf 10671562903) (lf 10200743953) (lf 10671562903) (lf 10671562903)) (lf 846779546229620890) (lf 68725987057693) (lf 8389501021)) (node (node (lf 12819095703) (lf 136351925076026) (lf 12819095703) (lf 12819095703)) (lf 125907840311491) (lf 15772459235) (lf 3211553)) (node (node (lf 128105521160359) (lf 16107143280) (lf 128105521160359) (lf 128105521160359)) (lf 129207314784459) (lf 8855486620552901755048) (lf 3424599))) (node (node (node (lf 1433745) (lf 14228168788) (lf 1433745) (lf 1433745)) (lf 3825508373) (lf 188022797295638) (lf 9372026984762097385646)) (node (node (lf 88520954912905) (lf 15302008932) (lf 88520954912905) (lf 88520954912905)) (lf 12685099164) (lf 69825498701911) (lf 141304358969569)) (node (node (lf 11208532131) (lf 123159530176596) (lf 11208532131) (lf 11208532131)) (lf 56630687899719) (lf 128108474425541) (lf 3195179)) (node (lf 102816082649251) (lf 14832738507) (lf 1071986469458493610) (lf 3391845)))) (node (node (node (node (lf 1597603) (lf 3441009) (lf 1597603) (lf 1597603)) (lf 12685025453) (lf 16040730831) (lf 132507057873125)) (node (node (lf 1234000593027235859) (lf 1187847) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 466969) (lf 123709622493385) (lf 9445818464107209818288)) (node (node (lf 2214830101) (lf 126454038577176) (lf 2214830101) (lf 2214830101)) (lf 1441185969646010400) (lf 140202699579599) (lf 3383707)) (node (node (lf 125905424130211) (lf 15705260138) (lf 125905424130211) (lf 125905424130211)) (lf 44535120453701) (lf 128108608413863) (lf 3490115))) (node (node (node (lf 1122439) (lf 3375485) (lf 1122439) (lf 1122439)) (lf 12819243183) (lf 101553901283135817486237712) (lf 69826572574823)) (node (node (lf 117108257235091) (lf 15301927012) (lf 117108257235091) (lf 117108257235091)) (lf 105016045559979) (lf 121510733373595) (lf 140754200363192)) (node (node (lf 2214846487) (lf 136350717116456) (lf 2214846487) (lf 2214846487)) (lf 55530236715075) (lf 141302345490649) (lf 3326223)) (node (node (lf 15503532199) (lf 15301836900) (lf 15503532199) (lf 15503532199)) (lf 128106595131529) (lf 136905372803301) (lf 3342667))) (node (node (node (lf 1286289) (lf 139269) (lf 1286289) (lf 1286289)) (lf 97318524526761) (lf 121510599237829) (lf 140203907735727)) (node (node (lf 14429708439) (lf 12483436602) (lf 14429708439) (lf 14429708439)) (lf 8389107771) (lf 12839492374438441746460) (lf 2089087)) (node (node (lf 53328528793625) (lf 117661166649416) (lf 53328528793625) (lf 53328528793625)) (lf 125908377215173) (lf 15504007363) (lf 3227941)) (node (node (lf 8560081976655523119240) (lf 17046683772) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 129207314768067) (lf 1925227) (lf 3277149))) (node (node (node (lf 1695879) (lf 1785989) (lf 1695879) (lf 1695879)) (lf 169328549068820) (lf 122610110881943) (lf 62129856716849)) (node (node (lf 7969822190145161576596) (lf 15704662122) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 4228341791) (lf 69825364418591) (lf 141304291852512)) (node (node (lf 11476983971) (lf 131955623329876) (lf 11476983971) (lf 11476983971)) (lf 98530627489893313900199942) (lf 128108474179749) (lf 3375413)) (node (lf 837765199746654370) (lf 15906513101) (lf 62129722712165) (lf 3539301))))) (node (node (node (node (node (lf 548883) (lf 3506535) (lf 548883) (lf 548883)) (lf 7315234859) (lf 1695823) (lf 59930565189677)) (node (node (lf 1187857) (lf 15436128358) (lf 1187857) (lf 1187857)) (lf 12416606359) (lf 999917878962077846) (lf 132507192107241)) (node (node (lf 120407194837147) (lf 1015825) (lf 120407194837147) (lf 120407194837147)) (lf 12819325103) (lf 123710025195679) (lf 3195139)) (node (node (lf 8338730055520019054755) (lf 123159664394326) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 127007486189767) (lf 1062977070777794724) (lf 3522869))) (node (node (node (lf 303109) (lf 3252619) (lf 303109) (lf 303109)) (lf 8707709976289488486564) (lf 16040714439) (lf 132507057823949)) (node (node (lf 12013723795) (lf 12482723847) (lf 12013723795) (lf 12013723795)) (lf 3825541145) (lf 136903762026649) (lf 2039929)) (node (node (lf 10805813403) (lf 139648178307096) (lf 10805813403) (lf 10805813403)) (lf 5033730115) (lf 53332690051153) (lf 3178765)) (node (node (lf 1026915284114751620) (lf 125359358771296) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 114912455614661) (lf 1071983720075411622) (lf 3162439))) (node (node (node (lf 40134926082057) (lf 3506557) (lf 40134926082057) (lf 40134926082057)) (lf 12819226791) (lf 132506252353737) (lf 61030076833839)) (node (node (lf 954848893111279748) (lf 16107233392) (lf 954848893111279748) (lf 954848893111279748)) (lf 105015911276715) (lf 120960977551514) (lf 1040509)) (node (node (lf 6375858207) (lf 117660227125306) (lf 6375858207) (lf 6375858207)) (lf 55531042054213) (lf 9445746397716005191888) (lf 3227927)) (node (node (lf 8486285992611741450374) (lf 15436054630) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 8560262142083443769480) (lf 128108474212521) (lf 3391829))) (node (node (node (lf 1417373) (lf 11274616837) (lf 1417373) (lf 1417373)) (lf 1080961229026328720) (lf 120960776315028) (lf 140203773485231)) (node (node (lf 10330428896601853558792) (lf 14362001425) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 499741) (lf 121510733455517) (lf 140203773386943)) (node (node (lf 725166411895472272) (lf 128656283091016) (lf 725166411895472272) (lf 725166411895472272)) (lf 8412670172895966150788) (lf 1876069) (lf 3326247)) (node (lf 10994736881380318609451) (lf 6241787981) (lf 130307900137643) (lf 3408225)))) (node (node (node (node (lf 1335429) (lf 3309933) (lf 1335429) (lf 1335429)) (lf 7315234853) (lf 5302214727) (lf 68727060930637)) (node (node (lf 663569) (lf 16107217008) (lf 663569) (lf 663569)) (lf 104465954128038) (lf 136903762043093) (lf 141303419347177)) (node (node (lf 102815008776339) (lf 92369177608216) (lf 102815008776339) (lf 102815008776339)) (lf 140200551866527) (lf 140202833862863) (lf 3326211)) (node (node (lf 6778298403) (lf 131955757547606) (lf 6778298403) (lf 6778298403)) (lf 127008023109831) (lf 1612349146650951718) (lf 3375425))) (node (node (node (lf 1351813) (lf 3449251) (lf 1351813) (lf 1351813)) (lf 7449485359) (lf 53331750412361) (lf 1080994218401956012)) (node (node (lf 1677893651) (lf 14228185172) (lf 1677893651) (lf 1677893651)) (lf 12416524441) (lf 136903761928345) (lf 25233924152)) (node (node (lf 10805813397) (lf 117659019165736) (lf 10805813397) (lf 10805813397)) (lf 15235326147) (lf 1585320401457348688) (lf 3293453)) (node (node (lf 56628003282983) (lf 136354475212896) (lf 56628003282983) (lf 56628003282983)) (lf 114912455614601) (lf 128108608659625) (lf 3408201))) (node (node (node (lf 110512261243017) (lf 3441023) (lf 110512261243017) (lf 110512261243017)) (lf 1450033) (lf 8855446076609772716176) (lf 132507192090855)) (node (node (lf 47830836371475) (lf 1106044) (lf 47830836371475) (lf 47830836371475)) (lf 855787295844221098) (lf 68725987057749) (lf 1040443)) (node (node (lf 10671579287) (lf 126456320278586) (lf 10671579287) (lf 10671579287)) (lf 117111478853827) (lf 9445746397715736690848) (lf 3473689)) (node (node (lf 10920724719606218145800) (lf 15704490090) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 113813212455107) (lf 136904835670185) (lf 3539285))) (node (node (node (lf 647215) (lf 13422362629) (lf 647215) (lf 647215)) (lf 1466515) (lf 1761367) (lf 9372026984762366017710)) (node (node (lf 119307280507029) (lf 15033171985) (lf 119307280507029) (lf 119307280507029)) (lf 8389107757) (lf 1008927826794610844) (lf 1153061708313116862)) (node (node (lf 2617548835) (lf 139651399532616) (lf 2617548835) (lf 2617548835)) (lf 56629748359235) (lf 195719848296484) (lf 3506473)) (node (lf 102815948431523) (lf 7315628109) (lf 129207851638955) (lf 3514795)))) (node (node (node (node (lf 1597575) (lf 3342703) (lf 1597575) (lf 1597575)) (lf 12684992683) (lf 7449862223) (lf 110016382146554406048989228)) (node (node (lf 1712273) (lf 1089660) (lf 1712273) (lf 1712273)) (lf 104465551376534) (lf 123709622509721) (lf 9445818464107210014928)) (node (node (lf 837756402579759250) (lf 14630977560) (lf 837756402579759250) (lf 837756402579759250)) (lf 4228259873) (lf 122610245099679) (lf 3482023)) (node (node (lf 6778363941) (lf 15034171488) (lf 6778363941) (lf 6778363941)) (lf 8486466157489772093574) (lf 128108608643271) (lf 3506497))) (node (node (node (lf 188423) (lf 3162491) (lf 188423) (lf 188423)) (lf 7449600047) (lf 62128917192781) (lf 62129856929895)) (node (node (lf 5704458261) (lf 1785991) (lf 5704458261) (lf 5704458261)) (lf 136351858360472) (lf 9150593986187843141784) (lf 141303956054201)) (node (node (lf 14832607389) (lf 126455112319016) (lf 14832607389) (lf 14832607389)) (lf 1017924579749298371) (lf 1585320401323032608) (lf 3244303)) (node (node (lf 11342766243) (lf 128658162139236) (lf 11342766243) (lf 11342766243)) (lf 119311039013061) (lf 136904835915977) (lf 3539273))) (node (node (node (lf 630801) (lf 1105925) (lf 630801) (lf 630801)) (lf 7583703085) (lf 186923151433748) (lf 140203907735783)) (node (node (lf 14429659287) (lf 10201735192) (lf 14429659287) (lf 14429659287)) (lf 855786745484361882) (lf 68725718556749) (lf 8389500989)) (node (node (lf 14966579351) (lf 12483264570) (lf 14966579351) (lf 14966579351)) (lf 125908377182403) (lf 15369789635) (lf 3277089)) (node (node (lf 128105521160357) (lf 139654083887216) (lf 128105521160357) (lf 128105521160357)) (lf 120410416439491) (lf 9150634525732254580904) (lf 3473751))) (node (node (node (lf 1695889) (lf 14362001413) (lf 1695889) (lf 1695889)) (lf 4093943829) (lf 188022327394326) (lf 1974385)) (node (node (lf 119307280490633) (lf 15435874321) (lf 119307280490633) (lf 119307280490633)) (lf 12684984476) (lf 53332690001951) (lf 141304358904033)) (node (node (lf 11476967587) (lf 125358553464916) (lf 11476967587) (lf 11476967587)) (lf 47834057990211) (lf 130307497681093) (lf 3309867)) (node (lf 129204361715875) (lf 15906480331) (lf 1062978719843958954) (lf 3424613)))) (node (node (node (node (lf 873787397950718084) (lf 3457393) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906250925) (lf 13893198023) (lf 132507057873101)) (node (node (lf 10134659219) (lf 1105937) (lf 10134659219) (lf 10134659219)) (lf 991289) (lf 136904298930389) (lf 9445818464106941382832)) (node (node (lf 6241394717) (lf 128653061865496) (lf 6241394717) (lf 6241394717)) (lf 1441185969645944864) (lf 140202699579551) (lf 3178761)) (node (node (lf 125905692565667) (lf 16107913328) (lf 125905692565667) (lf 125905692565667)) (lf 1477224663142154308) (lf 1071984270166999238) (lf 3178821))) (node (node (node (lf 1237127) (lf 3391869) (lf 1237127) (lf 1237127)) (lf 16040468655) (lf 123709085573321) (lf 62129856897103)) (node (node (lf 117108525670547) (lf 15436144742) (lf 117108525670547) (lf 117108525670547)) (lf 105016045559963) (lf 122610245001371) (lf 140754200232120)) (node (node (lf 4228128799) (lf 11275305000) (lf 4228128799) (lf 4228128799)) (lf 46734412128323) (lf 141302345490593) (lf 3522835)) (node (node (lf 11745419427) (lf 139653278580836) (lf 11745419427) (lf 11745419427)) (lf 8560262142083443769540) (lf 132506789388489) (lf 3178833))) (node (node (node (lf 1417361) (lf 1187845) (lf 1417361) (lf 1417361)) (lf 132503030849709) (lf 121510599237781) (lf 140203773485287)) (node (node (lf 7895918115861830975622) (lf 13422362641) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4094124077) (lf 123709890978005) (lf 1720444884026638398)) (node (node (lf 6509830175) (lf 14631370824) (lf 6509830175) (lf 6509830175)) (lf 125908377247941) (lf 15504007331) (lf 3162407)) (node (lf 8560118005452542083208) (lf 981897982156300482) (lf 13355938164705535279146) (lf 3162463))) (node (node (node (lf 1433759) (lf 15033171973) (lf 1433759) (lf 1433759)) (lf 169328817504276) (lf 122609976533143) (lf 1657386792662171728)) (node (node (lf 7969822186296669536392) (lf 16107044881) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 8523341883) (lf 12913288357932668928030) (lf 141304291786976)) (node (node (lf 12013854883) (lf 136353669906516) (lf 12013854883) (lf 12013854883)) (lf 113812943986883) (lf 1062977070778040516) (lf 3391797)) (node (lf 1053937981860438178) (lf 14832738501) (lf 68727060930667) (lf 3359079))))) (node (node (node (node (node (lf 548899) (lf 3539303) (lf 548899) (lf 548899)) (lf 3288703013) (lf 5436465223) (lf 68727060930661)) (node (node (lf 139273) (lf 15704342533) (lf 139273) (lf 139273)) (lf 12819308695) (lf 122060220711062) (lf 141303419363561)) (node (node (lf 102814874558611) (lf 1187964) (lf 102814874558611) (lf 102814874558611)) (lf 12819325087) (lf 123710025162959) (lf 3219847)) (node (node (lf 1351717) (lf 125358687682646) (lf 1351717) (lf 1351717)) (lf 118211393151171) (lf 1892455) (lf 3277119))) (node (node (node (lf 565253) (lf 3375481) (lf 565253) (lf 565253)) (lf 1433647) (lf 16040845519) (lf 132507057823917)) (node (node (lf 12013756563) (lf 12483354682) (lf 12013756563) (lf 12013756563)) (lf 8120639529) (lf 136904298930377) (lf 3080313)) (node (node (lf 10537361557) (lf 102265856147496) (lf 10537361557) (lf 10537361557)) (lf 1450199766641705027) (lf 53332690051105) (lf 3195149)) (node (node (lf 1368103) (lf 126458870415456) (lf 1368103) (lf 1368103)) (lf 128106595147973) (lf 132506789404901) (lf 3211591))) (node (node (node (lf 79790579942186610048679940) (lf 3539325) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 16040452263) (lf 8265082710607389065360) (lf 69826438291535)) (node (node (lf 1237015) (lf 16643981319) (lf 1237015) (lf 1237015)) (lf 105015911276699) (lf 122060489179290) (lf 1024107)) (node (node (lf 10805829787) (lf 14631256122) (lf 10805829787) (lf 10805829787)) (lf 55531042086981) (lf 8302034753247350751392) (lf 3277079)) (node (node (lf 1384489) (lf 139653412798566) (lf 1384489) (lf 1384489)) (lf 8560262142083443753096) (lf 136905372803273) (lf 3424597))) (node (node (node (lf 1679517) (lf 11275378728) (lf 1679517) (lf 1679517)) (lf 1080961229026295952) (lf 118761551593620) (lf 140203773452495)) (node (node (lf 10330428900450345598984) (lf 14362484822) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1024061) (lf 123709890928845) (lf 140754603065566)) (node (node (lf 1008894837821505680) (lf 131954818023496) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 8412670172896167501956) (lf 59930162274341) (lf 3408169)) (node (lf 96218878664867) (lf 7315529805) (lf 131407411962059) (lf 3440993)))) (node (node (node (node (lf 1597573) (lf 3342701) (lf 1597573) (lf 1597573)) (lf 7315365933) (lf 6375989323) (lf 68727060930605)) (node (node (lf 1187977) (lf 16643981317) (lf 1187977) (lf 1187977)) (lf 104465954128022) (lf 119311441764505) (lf 141303419347121)) (node (node (lf 120407194820755) (lf 102264782405656) (lf 120407194820755) (lf 120407194820755)) (lf 17114325167) (lf 140202833862815) (lf 3350935)) (node (node (lf 3020234789) (lf 136353804124246) (lf 3020234789) (lf 3020234789)) (lf 7896134315035445444742) (lf 196819494158374) (lf 3408193))) (node (node (node (lf 1613957) (lf 3473785) (lf 1613957) (lf 1613957)) (lf 3154468903) (lf 62128917192783) (lf 1067481769849749676)) (node (node (lf 46731190509587) (lf 14362001415) (lf 46731190509587) (lf 46731190509587)) (lf 16711622825) (lf 9150593986187843240136) (lf 25233924152)) (node (node (lf 14832378013) (lf 14631108648) (lf 14832378013) (lf 14832378013)) (lf 13624729795) (lf 1585320401457348640) (lf 3326221)) (node (node (lf 56628003266595) (lf 15033401440) (lf 56628003266595) (lf 56628003266595)) (lf 128107668906183) (lf 136905372803303) (lf 3424585))) (node (node (node (lf 6198790635083801870468) (lf 3473791) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288719401) (lf 1744981) (lf 140203907735787)) (node (node (lf 10256524826167014998022) (lf 17046683655) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 855787295844221082) (lf 53332555767837) (lf 876603)) (node (node (lf 12819095707) (lf 128655343566906) (lf 12819095707) (lf 12819095707)) (lf 125907571876035) (lf 9445746396616225063072) (lf 3490073)) (node (node (lf 10920724719606218129416) (lf 139653681234026) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 120410416455883) (lf 9150666052579048063176) (lf 3359063))) (node (node (node (lf 9961593105864873607174) (lf 13422862408) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12550824099) (lf 188022797295686) (lf 8855513644349823500462)) (node (node (lf 101715631349911) (lf 15033573472) (lf 101715631349911) (lf 101715631349911)) (lf 8389107741) (lf 1826911) (lf 140203706269886)) (node (node (lf 2886000675) (lf 117661971955796) (lf 2886000675) (lf 2886000675)) (lf 47834058006599) (lf 1603340847750348836) (lf 3522857)) (node (lf 129204227498147) (lf 14027432139) (lf 1071986469458690250) (lf 3539297)))) (node (node (node (node (lf 1335443) (lf 3375473) (lf 1335443) (lf 1335443)) (lf 15906218155) (lf 14027448523) (lf 110016824881924623630434348)) (node (node (lf 1204243) (lf 17046683653) (lf 1204243) (lf 1204243)) (lf 1515577) (lf 136903762043081) (lf 9445818464107210014896)) (node (node (lf 981871590655615122) (lf 123155503644696) (lf 981871590655615122) (lf 981871590655615122)) (lf 4094042145) (lf 140202699612367) (lf 3514795)) (node (node (lf 88255274378863047984037892) (lf 15302606948) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8486466157489704943750) (lf 128108608643239) (lf 3522881))) (node (node (node (lf 319495) (lf 3187075) (lf 319495) (lf 319495)) (lf 11879702699) (lf 62128917192777) (lf 69826572574827)) (node (node (lf 5704491029) (lf 15033491552) (lf 5704491029) (lf 5704491029)) (lf 1531963) (lf 122610379350219) (lf 136904835801273)) (node (node (lf 8117414157133615939732) (lf 128654135607336) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1613893) (lf 141302345490653) (lf 3260687)) (node (node (lf 11745435815) (lf 131956697071716) (lf 11745435815) (lf 11745435815)) (lf 128107132035269) (lf 136904835915945) (lf 3162443))) (node (node (node (lf 368645) (lf 1089543) (lf 368645) (lf 368645)) (lf 7583703081) (lf 186922681532436) (lf 132507192058031)) (node (node (lf 10671546515) (lf 11275477032) (lf 10671546515) (lf 10671546515)) (lf 1548349) (lf 68725718556701) (lf 8389369917)) (node (node (lf 14966841503) (lf 139650460008506) (lf 14966841503) (lf 14966841503)) (lf 117111747322053) (lf 15369789603) (lf 3391779)) (node (node (lf 6789194545579406164104) (lf 16644014200) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 129206509461699) (lf 9150666052579047833768) (lf 3490135))) (node (node (node (lf 1302663) (lf 14362386518) (lf 1302663) (lf 1302663)) (lf 169328817668132) (lf 1540282755446259734) (lf 62129856946257)) (node (node (lf 119309428007061) (lf 15436226662) (lf 119309428007061) (lf 119309428007061)) (lf 1564735) (lf 69825498701903) (lf 141303956250849)) (node (node (lf 12013838499) (lf 126458065109076) (lf 12013838499) (lf 12013838499)) (lf 56630687883331) (lf 125909316706469) (lf 3178801)) (node (lf 129205167055019) (lf 14027432133) (lf 1071985919098699946) (lf 3457381)))) (node (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (lf 12684992677) (lf 14966972619) (lf 132507057873069)) (node (node (lf 10403094675) (lf 1187975) (lf 10403094675) (lf 10403094675)) (lf 3825541145) (lf 123709622493337) (lf 9445818463007429755056)) (node (node (lf 4093878293) (lf 131951596797976) (lf 4093878293) (lf 4093878293)) (lf 1441185969377509408) (lf 8265145767599913156766) (lf 3211529)) (node (node (lf 125905692598437) (lf 16644784248) (lf 125905692598437) (lf 125905692598437)) (lf 1477220814650114056) (lf 1071984270166999206) (lf 3195205))) (node (node (node (lf 1368199) (lf 3416479) (lf 1368199) (lf 1368199)) (lf 11745452199) (lf 132505178595529) (lf 62129856897071)) (node (node (lf 117108525703317) (lf 15704342535) (lf 117108525703317) (lf 117108525703317)) (lf 103916399648939) (lf 122060556427466) (lf 136904768684216)) (node (node (lf 6375612447) (lf 139649252048936) (lf 6375612447) (lf 6375612447)) (lf 55531042021443) (lf 141302345474265) (lf 3178773)) (node (node (lf 127005338427555) (lf 128658296356966) (lf 127005338427555) (lf 127005338427555)) (lf 7969930299079227113608) (lf 132506789388457) (lf 3211601))) (node (node (node (lf 1679505) (lf 1089553) (lf 1679505) (lf 1679505)) (lf 132503030849705) (lf 121510330671253) (lf 131407411994831)) (node (node (lf 1253401) (lf 13422960712) (lf 1253401) (lf 1253401)) (lf 4094124061) (lf 123709890977997) (lf 141304358887647)) (node (node (lf 6509830173) (lf 123158724870216) (lf 6509830173) (lf 6509830173)) (lf 7822338331541218279556) (lf 15772442819) (lf 3211559)) (node (lf 8560118009301034123400) (lf 1053955576194228418) (lf 131407546245347) (lf 3318163))) (node (node (node (lf 1695903) (lf 15033475168) (lf 1695903) (lf 1695903)) (lf 1387141674337337364) (lf 122060287959238) (lf 1657386792662171696)) (node (node (lf 7969822190145161576584) (lf 16107315312) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 8523341871) (lf 123710025195735) (lf 141303889133792)) (node (node (lf 15235080355) (lf 14228095060) (lf 15235080355) (lf 15235080355)) (lf 118210990497987) (lf 1062977070778040484) (lf 3424565)) (node (lf 1053944578930204834) (lf 15906480325) (lf 62129722712141) (lf 3408231))))))
set_option maxRecDepth 524288 in
private def p1846902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c96392805895f3064c5224aef89de2bba57bc0b508a92bd61a2856895e72b442b44af185461aaa577c4bf11d52bb605a8aeb94d215a2381c50311d51c06381870095d30dcc2374ae7906229ac22a4acb816a09e241ecacb10792b961a2856914ce114a571ca5d0ad51ede41b87b685e70cac1f8836485e30bcc03282f095c306ec0ef4adf87f60fdc2be46578cae06fc2cf4add87fa0d7a56dc3fd06c92b6632b869c95af0a7c02280e890db264c24689808efb21b43be4ad58b62167a569c29d0d552b4651486a6959f115c566c7c515971c44564c8290d4d2b1e4268ac595261a9a3d8c81f0f612b0e41786a68a7b14f407f4ac18d562a24553ca6110512a0e15886bc94e31c6c3e7846e9497126435f487d8c9e28e243ac7110efa2922436c83f0ecd219652e827e8fa720b43e947f790961f3a3eeca470fe10006000888f05520004538888e8ed71cdc40887868e770dcc2c447178aa61a8a38ac8370fb91c3e0138023150506ce037870f0e75000643a80cb053606cc0128023004209ec000877d0f061c4438b87490f9603a45448871093a058443e41b3804a008c010829b04f61df4388874901d205840d94317886e14ca127c7fd10961eaa000c001004a008c01086bd0d720abc432824f039e1d9c388877d04fe0b9c449424f804a008c18b825704fe222c3c085bb0e2a22043fb8ab08003008401180e90e9a1c543d8876b004e009435e8aa7055e21b44328a4b073e072c0e7824f06e6000252dc6a10be121d606388750536296a55dc3d914db044c2634a5b94da21f42498a5a94db009c011802114da123443884570f8a1c443a48ac094db29b4011802115762b060b080e895771d3438a8aba94db29b40d9c1b310f929b60128023004205845364abf8f8a20fc3f24abd8a560e8a55dc48306d2009c01087b1073e2a9c4364ab986520e4255bc2e706352ad608982d495671894035476f8e321dba3b4c82d0ed129b60748a6d0e912ac601380250ad92abe1ad857c955b18ec2c44aab8c76162a554c1bb0b3d28961348a24954f009c01280210d7a1ae415785c70b822194445888104ae073c2b68a970ecd2a9633386e69547091404147138e261f9a550c5af0d712a7e3c78a9d907e1df254dc4ff09012a663d68a97907e1fca3a7c7ed0e9d2a5628486ea95271c4c4154a91905620b43c84a8f8f221c4c41586a8951b181c2b54a8b84d20a3a544c0270046115a543c7150ed52a1628883d9098d2a0e2668458950319543744a7f905229f641f883c94f7123435e4a79891214242404a7794a209da53ac3db098d29ce26e84c08f0b1c643c24a71804a008c537c6ad105229b641f877d04f529ae38b87ca94d3115c533c7f7103e1f22532c7ed0f05298e3d68a61907e1f1252fc56d14bb28743c04a5b890213fc43c48499096212252cc58914af291c4134a5594521ab242dc82b105a206a429c513090d06ce37988970d8a224a000c85b0002214c03781b30e6a1d8641287608f671c5c3d94a5386f211bc20a858894a31ab4513ca270ef9292e01380211495293e2d78a4d8dee1ae2525c39f080e0e8a524c2e104ed291e42587fc948b0d142b64a43891a1202520c5810afe0ffc1af4a3b884a28ea51fc669084a020a51ec1f90bed28ee124808294731bc43734a378aba007251ac3090ddd28ce31a89a694630b0426047338e6628be4d486c7135d28b62ae86a29457155c3514a298fe6289e41f88289007207c40149e793ce0022512c309059d288e0c38582942f09a41674a0b861a14743774733935e1ccc50581f703f207c447788b710fe1b144d8899507b60f641e9801d010601ac50b811304e20c3409a82ce94430b3c0ab84c0942f1ccc50581f703f223bc45b887f0d8a26c44ca83db142e007450fc1130981287638a87f694330d142294a0d941a1f3a399ca111432282c0fb81f111de22dc43f89950222044c0858a170e66280c03584bf143710042f74a199432131c4ca4a19941607dc4ca88ef116e284450bc5190a2e020a50ac5e90dd1283e2ac86a2941b1c6c3e149fd801206544fe4a0b9422283c5058a0d0d420b5447788b7061a0c2c04189950a2e131a507ca0b141a1a8416a88ef116e283c4d8830d0616020c1ec8994941b22dc4778a0f1362285c39985f7141621fc50a899507b2020c1858a0d05a9285e50789b1141622dc43f830d05aa09bc138801d142a265428c84c6941b09bc138801c941723bc45b887f141a04a44ca81110226280c5058a138be217dc11183f500d52836506887f116e280c509826f003a265447788b702220f6c2fb8a0b935e1b145054a1390fe22dc50188ef059a053c50985f10bee0fd450a801d132a042c1ec806b010608841228184942b0f6c4ca4a13829e23bc45b82490106198c508c9b1141f1b144d74a0d82262652505c9b10e67199433180828e4f1ccc383c0590e0e1c9a504c6350b15281e38180b10e031c040044a058abe0f6c2fa4a038abe158400e4a01816e27fe00489fd80b21c0441b87248f7b1ef439849fb84d20b324fcc46f13ef1f3c4fac71b104e1a9a3dec8370f7927ce3fe858893e30c2416649ef87b227b628b84be93bf1a844ef49eb86fa27a61ea833493cf01bc38288390e652796399806e93c70cb419585ee93c3035424149df837616824eec02b013e049c08a807100d5) (ReplayFast.packedGroup 6 0x2f8631a873a8d830acc3604add84d62f8232bc55d0cad28fe0208a3e84b3022c12c41638112058a05cc0230171065e0128196819f00d406741b1806e06c21bdc03906f50d2e013834a8693009c1a44439811a10e2024c0210091011e01080468877023421d404b8042012a56dc21317ed0fee04a83fa9573010455c402f805e2b72226c02f15b50e5e0208396871f01041c7439380820e4a1cac04107290e46020839086c700bc1b140538076014a225c0950899111e04a84468893025422540c1812a1122015c02b0181030e01580c284c7024c13142678126099a0b2c09102c905a60488168809f00ec02740518076014251dc0411475037601e80dc86bf00bc1af40c580560312132c09304c9059e0488166838b00fc0e24365805e0d921b0c02f06c10d9e0178366834b00b40d241a3805a068a0d0c02d03412fe60158bf897830fc45e042f3805e0bca60bc5c30d7d30560b0829b0635304e09a84ed182301a417a4c0f87b212fa606c3d90be9302e1ec85ee98130f642ac865f0bdd301e1ec8428905b09dc3bfc82d0efd202641f8808980b05441674c038c3a187c03547318e6201ba600c0b305de09e2396c0590fbe1cb25ffcac510352ff653e87d08ed71dac03747058e0a002252dca5b05992fee02c83490e521e8641287a08f3f1efc41c879e8d83173425686c097f3027c09380c297ef05d40d24bf582fa05ec1664bf38d42154c2ab81fd05992fc625686be97df19743774bed96821a9a3dec7bd00dd2fae0fc82cc97d3144c3774be78b861aea40bc67d0ffb205c3fe4be58b9a1afa5a0cb41104d2ace53e881886b30d642be462b85aa0b340948a128c4f189c55946298c5201a431547a5906e1e925f1c1bb05192f860e0829497bf0dcc3538b4308ed2f76278853317b7101c2374bd98766120a5ebc4370c6a17f433e4bd58d52295c2c74a41948200bc2c043fb87f6111a54cca99073d2a8e01f8aa297a7196c5e8c30b0dd12f3e45a8082979b12342324bcb8ff61e1413c4bc9832629745a94bc79192020a5e2c153090d2f0e18886ea8e6320dc3984a5d94ba09da5e0c32b07bd2efe4cf84a112b92ef62c487dd0ad12eee37f86e69773063c1718276976f01bc067873710221d1a533c45314ce15b25dac30905292ece1a2839d14c6114a5d8c6f10d711a0e12b86828fe71fcc41f881916792df604a808f06d20dcc5be47f5905a0cdc3fa8568975f09a414a47c7905a1f1a5d6c2cb0d452eae5338568962b20b43fa4b13962a2c4a3a5c82d0e952ea62f684c6974f1bcc3f147af905a1eba5d2c9070bd317a45b14ba38aa615f25d0c01901462ca22f4c9070d9217a25cfc5ed05a52e762f682d4973718ec31b88f70ab223ea5ccc26d02292e5e32e86e6972b181c57a45e98bd2236a5c9caad11ed2e4621b81610a692e3e2378589171b200c3ea4b8b812a023c44f8075078a0f1c1a683968f2720743c94b8996861aba40fc1770b05207640f881c970f0dcc21b839c970b01cc03a85530aa219ba553c6a714cb2a9c22947cb8f96299413c47358e6a01ba5c1c37308e9296652c86a6970314d43f5c7ed0fd517a618485e896ff00640898b2896fb0efc46f4b7584d21a8a59fc3370ad117a65ba8a150bd22cfc5bdc64f0ddd2cfe4fd807300ba2cfc0fe4b7983021a8a501c5fb0ad517a65ba8a1500e601c402e805b0dde09a416682cf1406045c00b85e90d45280e0898a030d4529fe53f86d896ef0f6c50282cb098d2dd602e805b05e92dce3038568940701d4039889f10c228dc501866e8bd317a40fe4a158fc601c402f805d00b60bd45b988db144a09a418484b9022e13ac00b853700e6017435182cd142a07f25b9c6c9120d2dc630388f296df0b9c36c4b6d8d92236a5b5c6c711f52da618486e896cf172c46b484b91f6193c34d483b948e20ea40bc84b102d2d9633985ee96c71b1448547e38fc6242a5b0cb5311e52d7e37e86b896bb0ac407f4b5b8c6a16225acc2f70dd12ce61b48b3896ab02ac5aa4b578c661ba25aac33708cd2d4e0c9856a96a317e42b44713969a1c4c3534b4f816a09ea5a6c4370a5920064168800969702d457347e38d8a241a3e7c3730e3710dc23787cf0e361f8c29640f181ee03c40544b49802e00642b14a0d86e60d142378a0d08a52d1e04a808f00ea227c02f8861072e0d941e04a37913e21842ad8a36968b15443514ae795ce1aaa415c2a902c21aac29787138e2620aa3e2c1930ad91c4605a84550f8a1c443f281610a5d2d0e3fb882696831c6c3e78472967f06040c186a286670ccc1ee4b3d84ae19fa0bcc1790d452cee2668906967318cc2c44b13962623ea59bc4ef0c661b9a59ac2af05212cce5688a449663056c2994b2f95a215aa596c6af145215aa595c161062d2ca61ef84c68f2f005c00c85630d451c6638c8796964f0abc46b4b25886e19f2591c4370d052c861b9858e963f0d0c2b44b1d86760dac1cf4b1b899a23ba58cc603068e15a258bc5fb0ad11c1641c87048e4f1c9c0374b15812a024c02f805d0caa18bc34c420b8416081c19049f386e610dc33e8817109627ca587cb0f11f52c4e365890a962318cc2c64b0f8d8e241a586c601120d2c2e0598278961302d422b49f593ea1ff2583c1db160b18cc581c1a70b152c0614e82d904ed2bfe2fd8af495fb239c57dc51311d5)) (q (ReplayFast.packedGroup 6 0x346605584689a2f123c2324d15895a217a689c57f0b0617041af4d118b8e1afa687c29f159534361ad84669a17022c3404c2f811a30ba684c7f70f55341e2d486be99430a6c6504d0581ae0a3a5aec0d509322d72681c2b10d7d314e16c8c529a030a0c3514cff86d20cd267ec26b106933ee5fb84c499f3128465e4cf7979a336c2604ce199c212fa67ac61b0af933ce42a85f499e3133c05b845499df09b43514ced85fa33ae16c8c1499d309ac673c5610d4533961358a2a99c701141cf4ce182a2131266fc1c30b4933760de828c99b7049c04f802a99b331ec4f24b0b85462bc405a8829153a31a216fc2df1615335e309883e99ab02f409b4cd387de111a668c4cd12e10dbe216836f0741333e0a0813d01cd33360a284f113c9136626c870d0fb5294652882789997004c3c54cc98f021ec41ce4cc780262042633c4d118cd331604c8472998710b429940e5891a129448940018046008400080e499831a842cf4cbf86b6161265ec35b08c132ee0c489fe997332b415b88c0996f02c422a4cb5882611ba659c5590b4932c62798472995f15442a989a70c8626a2656c6cd13b532ae63d8af6957b1e0c3a78a6b0f021ec405a8045068a286455e8ad6995305ec0fd4ca7893231ba652c0b701621c9439487010e4206ac02481ca9947132419b8aa699430b6464c47cb8f96115264fc26b04da1fb2116c22d0466072219ec6ab1052298419e44598e6227943928c7b068e116219ec7310e6a27943928c7b067a1c240588ae6867b0cf42294c9d8b821ae264dc497078d326605a8c15153e09e264bc56103de17c264ac2d902ba0c6a649c4cf02be14ba648c2df191f02dc13c4c8d802a004401f4c8b8aa6188c2c14c89808a0e8a643c609086a19f2642c19314ed320e15889229903107c5e04c7f8c9a167263ec5a90b76269c31d89aa98f7133c265870698f30a8416e4c77886e317263ac61700b2203a639c48d0d712d5654b8a9d0ada2d5413d4c71891e31be06a848098db0da423f4c6b835a06ac4f34c6985b209e2633c4310a5931962c0857d0442068256fcadf088d318e12b831898c3035414742dd85ba063c13b4c5f84ae215a62ec2570d01316e4e4843712c93166538882698af10b43934c5586e62e3a629c25705320c62628c425071d313e2a885a90b3931361aa833498971a841474c4985421aa2623c4a515052f3e04680890a6523ae4758bce988b0d2c004c0090f45310e2568a8298830ac435d47458e8a1cd261fc26b038930f62658c3b868e114a437c2d910dd30e64d1899509e6260a61bc1eb0be530d628d851d002930ce60e8331090530c60fc862a985f10d42178726876b0ed41dc8698985b090c1238184985706fc2d24c2983f2300c2f84c27980617ba612c081083e308e2fb885903f5308636486c7129d307e211841f06693076020803d0905306e211839698331b1c4cd4adb95b6273c30089bc97ef054408a4adb8ad226f2519c6010ad122b645689c90c0226da453c00f0aa621ec45349dd886e01141d048d1884e19cc466c07d0a41232603d80770a412316343868d0bdd230636488bd8d8a255a45dc55f0d4522de0aa80dc916b156c2ce48b1946626a2029c08f00a522b62fe8607136922a608a84c4914f154c1aa83db08d217bc42c84c50c422772451c4670266118243dca1509c621ea450c0d9051d227e3648946913b0cac1a88888912b00f401f82929123019c08a488d808200fc2d248898bde216431848858be2220e2c1885582ea215243fc193149121ee25b84e510b201aa43bc3db07a612dc1b0846090e712842da86be90df0a64433c19304ed218e135826d0fad21861ed833490bf170435f48598bde085c2fb485782c20a9419048558426068241fc1910ad50076446801c907321dc42a483790e620fa41ac8951071209643f88369023224441a47ed913220923efc88910211f5e43787ec8f73218c3ef479b910a1f5a3ccc8830f711e2e433879a8ee721ac3cc477190f61e2a041c86101051d9643087728077217c3b84029805200ea018c8570061007e00f8764805b00b456d40538052014a027c029009d014601480508093021c0244047810e011a025c087009501260198048808f00cc023404b8066012a041c8590105005600a80828027004c04140118022020a00ec8c500392156458801c907f22b400e4839919a007241bc8b7003920d6464801c904b234400e4811918200723f6c8a900391f7e450801c8faf22f400e47b9917600723cdc8a300391e66453801c8f1722d400e4773913e00723b8c89d003901e603c801c80ef01dc00e40418082007201fc03f003900ee01d801c806300c400e476590aa007203dc07b003900f601e801c80b31e2c02c40098f1600223aec78b0ec91c8e3c5872280df1f7c037472b90221caa386c8110e191c2e408870a8e132094384475b904a1d6a3a2c8250e891d0641287408e432094390475990721ee23abc8390ee51b4641b86d08ea320dc3b8473d906e1d720b8c83f02e11cbe3cc872e81371e6404d47398f321d42193c7ed064d1cde3f687d68da320d436843278f360c9a0b8c75702e11cbe3ac817081371cf404d406f8e7201ba395c73700dd016639780588e531ca402c470d8e560162004c70d00111c2e38580088e131c240044a3d8ac228f23cbc0a70f2d) (ReplayFast.packedGroup 6 0x2c9e50a88ef0d722e9433a8907164e15445c285530b8215cc47b86e711f6237c23084ef17ae238c41084cd0fd62d32593c8f3120e1af414b8d9b164d38a619683609c4f2a5c3e84e25865a37d2128c50311d506a612881a90399388e04a809109de13cc2a388ee9c431fdc5744e1f897e23aa70ec4f310552df61e28d71078d188619b8b7c86a718841a985ef084a0cd2571c19315c621ba70dc5c91c330abc35d4d2993c634a230ac6c714fa29842668453196e02dc30a86d89b970a446e5828e9c2f07e42fa4e1583ee0b3412485f09c27145408784c09c2312342304e0f880204d40354445888a126c2a24e0d8372167a58fc611163d382e01380250add203e54e8a7d14c20a741738b6f196e1b1c53b8ddb1522185610683cb07d6016440786149c131aa45148b169b0336042604abf816e324c55f84549c0f2354009801500221ee2435c435099621aa702c6eb116e0a52701c3b9005d38062f184c511d537fe049808f03b61adc0eb4d5584aa1c9a006c1950019038e039807100ea23ac19b846108d2058435588310e9e02ac07180c908da1a9406f8523096a0e6441387f710522a74227889b10ba3554277882b07d237b41a4879d05da1c026f6c32308dd355626080df1a49002e0058d549aef002c6bb4c8d80163232614c00b185130c60058c3080f3002c03c48c980162322613c00b184d21ee005887a80ef002c03b403d801600f244ac00b112901ee005807a807f002c01f4c1d80163072020c00b00812236005888c9867002c61946278016189a315c00b0c55300e0058c0280d7002c0354a138016284a655c0b502c237b40748cab0e3e012a6fec8e70a2623aa6fdc13502560b426fcc9f517c137de098802a9beb0ffc1b04df395a22c5a6f8c3571b43118423484a300552be625180f894d3002c2468c1c93fb0aa46d04899842607ea27dc4fb06021b72435c4f30a590f2e1a3833f13f90c9e529837707960c9a0c5c771031608b4435483f88ea1044239418b8ad620fc0c5486b98d627940e482090e0d08b60d6822d0b151dc60c8818b831627fa13dc19304f50bb60c6827a810702d453440618ab219846d4400f8cba1ba2006c2ed14ed002e005800f001a018441a4063829a0372030c00f001a002c36387df00c6018417a886b001e003400586c50d9222643b88773061228944f88dd10222020a534c34514d22be26f7c4a70d7137b6171819504fd37ae28a8de98722121a6f3c2e714ed1dae3b5830299c70dcc1a28ce286db01141b64de581b60a52059c2ef016609fa6f1c33b0ad9378632d83050ddd377e0d381dc9bbb05840714ddb8da62a9a1b6c36d073d376624e86f30d79375e26684529ab316dc6ac4dd5897e374e21385ee9ba3198c28b86ee9b9f1bbc34386ea9b9b035424a8a9a9b9709140e24dc9848e07126e3c6af105e207459e4dc58d8e20d26e1c6c5106936fe1188dbe9b8305b413b4dbf84520c626dec2e304ee081c18c409b8162026a6ddc64f0dfd36e624784669a4307dc16a475b9a42011a0cbc75b032d36de0fb830b05a932ee1738318991f063c65d4a9185ca323a3edc6f50dcd1c363558a910635136e38687db09b536d62db86be944f0b9c5134db385ce02d426687ca998713c46614db18c0e1b6255ec0b5157936be228839c96871aac5a18474864b0c941e4408383ee020a64ac2fb192936b61518a2687cb0f8c1f284528247047c18d811d0236115208fc123023e11526d5c5030dd536a60fb85f09b4f0a846d2c1931659368e0ab815105a136860b0831b0f222a4c5784d9f8f661e5255ec193157a09ea6cec2b30d79366e3038d9985ce2f226cbc8191b2b29f45b74d9385ce219a6c8c373008a02d43c0877b0f061ec43fb8a6b0e9e0e84574845515ae10ac27784c902b2363e2a586b10a8d359e0c982571ace1e4418c4d8d868a362e0c98a668b331664149486b80160034007886a9b13196c6c3c30f0dd121ae43588349b0b181c00e486b84d21b244354d83867e27fa6c0c41f098935fe0a581669afb184c17486d89af712242324d79832a15aa6bbc6230c4201aa5c6c475171a163a6bac24f0741279e1bb837913cd35ce08584c49ae30ca41cb4d6f859e085416a4d6d8cfa216e42d86a8845f051c2a3416f845e05bc0f14d6b8326359a6a6cd4d0ad135a654b88189acf2c542b54d659a7e137466d84c110ee13126b1c5450a9e052c0b24d618d921ccc4a44d5f91de004c008882493fb06344fe4c7f8ab231fa6aec48d08fd356e2ad855d0fbd35660dd82af03b902b60568278905b0b9c14d882c9aaf01341e14c238d42308a6aac013002a00f26a9c2a119093546326859e9a9f120c2118ab89a9b0cdc2304d4b813a00aa6a4c0ab14a1289e05a8af1144e09e25c4cb8908e5351e39c87d898b331643544acb85362b2a6a2cbcd08ce139c6a1c3a71a830ca41b04d3f89ba1192501c1931405342e0468d0a942b34fc0488095142a153a69fc091012a153269ec039006a11d269dc7310e3a012269cc0590f8134de13d8a070e4934d616c8c629a67126c26e8cbc9a6316bc35f4cdd84d6337218fc2a502c20c7a697c60b0cfd34b60d5858a9a570cac694c3f106c1349e2608d2599b611a2691c0c708e5348639087289a1334241ce4d1f886a0fac33e4d1d8d9e273a1b5c36b08dd346e0af81210a5d))) (q (q (ReplayFast.packedGroup 6 0x2a345978a4511fe17e446f85cb07822ce434c41e591e6016c481855911ee1a9c4178803150e20a454e8a971066157c2b08765012e176c07186a100e601740d282ab0c0e184430988ff095e235c0e282a110fe064c2b6822d066e0bbc0f2833f11c611a404e829083cb21740428729113607940d5870885df0bbc53b41e59136021442e87290e4a1c243a881e50e5d12be47b87650126023c03a81e103ae172c0d388df0722163c1b988e708f3036424342ab80b6240c2ac88f70d4e20bc401882914fa2a5c2af85610eca025c071889b0126023c042807300e2217403a884b165e15a45a98195031a0cdc1f488d703ae069c2c783230e021c9426b88e304a323ac234809f0981038e0718b6282370254049805f1c5215cc2ba869881c7017402f80e304a223dc155811b11be11e431785610abe178c3b284af10762bec04a808f00e201d402f83970a3e0efc2628e23013e1192257c0e300be017412882ab11ee046c46f84790c5e016c48188f30bf213bc3538829104e2a5c53e87f70ad2212c57d890b11ce238c6f6849b11b623ba23cc095011e15542de857507820f1c23c8c1a8557017402f862d0aa618c2128c05d00be15642a8862e82370aac071807300e201d42578251023512be04a80930ae21a74319805b12061a9c41788030e762bf2155c6f51c5a046e02d88ef0732038c2fc805d00be23cc3178e29170a15842af88e30eca2bec2308469017612d2071c0e3023623dc2ac8b6a8237016c48184ef00e601c403a86a7104e1fdc5748dfc81c71f8c25788ff0bbe016c48188df0b7a172c47988d702362bec48588e711c61184251849b11aa23bc35382ab10522a5c0c980e30ad9046e02d89030fc612bc47f85df11be16c447b85cb11ae16f447984ef0e0623bc08d88e308c2128c41588d48237016c48184ef010a01cc038885d00ea1a9c414882f104e20c454b8a6110061fdc3f58cd70a5a14bc475851311ce11541f28a530236285669c843a907b1efc21d44af80b6240c257846111c620f4485c07300e201d4266890a895f01cc0388075142a2bec128805b11be2bbc40d88ef095e12d423480bb146e23dc5eb8b3b11f52bbe02d8ac5120520f641e86c711f6154c5b8884a942b285471688f2942b016c4818afb11ce13bc039807100ea181c3538829104e2a5c53e87f7161e15a46f6884b11b6242e12888ee91b70fa41cc805b1206021442e84cd09a6238c1a484a30f46235402c82a30019212e2af85610eca1a84039807100ea1b6436482d711d6236c0898b9f09891f8e196833700b6240c02f8e2d11e60d843f188ff0bbe172c46b87c58d4e20a454b87c490771bd450a47e380b6240c19b869f8c0e2bca2efc09501261a6436f869e80b7016c71588f280b7212c5d286a100be159402d88ff1626177c5778b0f0ac2157c3b2809d10761f8c35b85c91b9520ee03a807300e2177c02f8ba5109615945778b0f0ac2157c3b2809f1c011f8e04a80930fc61a622efcb1300b623fc2b2884b012a023c02f88e31c46177c46f84970b8e20ea2efcb0f00b623fc2ef85c911ae212c3588345162623dc04a8093168e1a6c2fc8569120e1fe45c287b311de124c25588e719c623522efcb1311ee016c47f809501262c344738b0f06e62c6c319864f0bbe2e3c485869f09e61bdc4774b1b812a024c34c869d0bf21bdc5728b1b120d2c3602d88ff10960254049849311de2c345a386990bf22d825a3c05b11fe1f8e32787e2961b212c24988ef11f62c345b04b1380b623fc2b285590b5e2c4a59dc5610abe1d9241dcb4706620f0202dc84b00b62c3c2ac883b092e123446f88e3172a241a41dc8e711ee016c2b2884b1136021402e885d0ac2157c0d28765012e2cec46f8373120e181c58f8b95151a15a45a988e3032a063419d88d7093a1c246ff88ef0e52069c26982ef0b1e20ec36c4b3b8aca212c2508b470b9a235c7198b5280b715944258ba500be1fe4535805b15de238c5d388df095a129c46a88ef16762bda5d3c05f174a212c2b2805b15de238c3fc8a6b068a2e9c46a84ab11de2cec2294ba780be2e94425856500b62bbc47183450ff229ac5844aef894238a4234405b8ff21ecc53587f1148e1594425805d00b62c3c2ac856111ee069457788df174e1234252849d11ce23544778373086e163c1d081a7008a37fc46b4ba780b62bbc46f80ab11c60d1422b4aef895a1284062484b974a2bbc4718461065a38ac479884b11fe11940558337161e15843b280bb11aa241c5cdc29b0c0e0b9c5e5856890972e6c4254aef90962bbc47f8b9b8de21f8a577ce2b11e6212c71a8aef11be2d845d388ee96c32e144834aef9c6a017c2278e2b1c46212c5d28095011e0f1c2e68aef12161bcc48388ef099a2d845c9ca1d10862dba5b0cb6111ad2bbe5778b931006213c5cd4e23865a0d925c9c095011e0f1c1df859506d22e4a5cdcb9b0d9623ec3668e3111b52bbe039807100ea017c2778e2311ce11fc2408aef066223ac1ef84c10ac2028c3b24e359c5623cc719c607120d38c62b0855f0eca1a84039807100ea1b7417b88eb02262e742624e2f82261312716c55316d538ae2a98b0e964f10dc1a2867d1ad215a2425c7e3142a23bc35c8ba500be2c9c47f85bb0b8e23cc46f8e2908c2238c483884b170b1334572484b812a024c2fc86011095) (ReplayFast.packedGroup 6 0x30c602d8c30984f016c613401380b6004a008c05b0021005602d80148c4f016c313462b80b618aa601c05b180528fe02d8a3e809f016c027405180b6014251dc05b147501ae02d806a9427016c509420f832a15ac107827694f3016c5328011002a004c02085a2825f016c27284e300d504a60978464822f09a453c85090912036406d86ef08fe10946548e5104860b5409481169cb70a6c0564cc780b600546634bc780b6145c28c8bc69cb31ba45b382948a9315242a683f9018128562968d1b1429332e02d801519952db602d82910b422db42cf4e57884239562638853097e394e0958cd89ca30c2c16682430ddd30160ab8c049c9f016c27384e900d5393627184c49c97268c724c6c51341391e4e986c513a939162fa85ef048607ea721c66306223902697c2551a5d390602d8013002200543b94e3d8bde38f42f94e3f80b6193c61385f30dd238f62b08e3b848207ea71cc05b06b632f42be858111461004110806a9c6f201439b84f315d10f7620e832f07b938d602d83d300d6138408284c09c67036414a4e318cd21bba66cc14d19b138b609681649c57055c1754e258b56167a710c38308fd0bae0a784c085d30ba412a8318823b20cc38c882914fa0bac08e86d8886710cc1a1839c9c3f19643734e1782a602a2700c4970e0537fe249847e9bfb070c2cf4de7812e1c026eec3db071d36ce1a28d8386e62ef26b3c3f307bd356e4a58193124d34e626384bf02560452684c06509d9338e4a88607129533660518114996b016c3758b6d0dcd32a602d8011001532964d3872f12353236668899498d707cc1664c4d882e131c25f812b07f213b220bc41707de112261fc2f3098e12fc09583fd09d930d60db828c985702d414d8ddc984b04c417a4bff855e0b540bd81c497f321bc54f8d34974f0c3c5d34bcb8a362ee633186e6974f19943744ba586e60d1421b8d0915d12e7e124866e972b016c0098015002220d25c5c3c3078a0fdc1b24b718d8e26d25b6c15314752dae4c3898d125a0b9c303829917912d9e1238a6496c7036c2404a6580b629925b0c05b0a3a30d40098011169700fc01e8294968f35ac49a461584ea185255ec29f15790d4e2af83528c0b18146bc48a184da2282336c05b024e01aa335c66b010219b230ac0230c291dc614c8d66804b00943b843cb804a0f2a4f3c03913cd0f3601b8c6a86a70f341a9462f865a18ba59dc29917712c6e2138c24962715746154b0f8ac2385a586c65d196527c613489f0960f15546264899847e32a2381c41d0e0515d62ba8e2482eb05d444c4afd8ab2356a57dc3c308320f1a577c05b0026004400a879a80c7028c0314ad580b6004400a801311192a8e02d8aa294cb004c64646af94ca1aba545c9db19622642538ca310e2d28de39c87cc94530ac468a4a2786b611a2485c26f0d45241e14e8de692072ffc33e48ff886e18d440b8be091f709a4184828c91ef388441348f3802e00aa477c63f19b123ae4208b6e91cf365441448e3894a237e15986be91b709c435148d784d21c5a46ac4a308c922765308452913706d4146485d855a078212cc31b064208ac12c477986360c84383822b0ef2096239ec79d0e7a06c2425c16d0ad520ee32a8ad48fd30114152816104ae10dc29987e70fd21da43d7881d039e32242b38b228fc72a7413f47e1868e2a9a3b2c3ed07ce14d2397c29b1b651c0e197839080b7241c02d8b6c823b047418d462f86aa2272310c6730be117a626a834108a5177e1298d54895f183c12a867e88130a3c61f8292872f0c2454543278afa160c0ea85d6863b16a435d42ed86e629c43d542ab83661f8427e42a9856a0a3a128c415196907961548a2683a7102420a867c82370f6c25f40e384ae0c8204ac0190055016e134805b0d45024e2fd8b2e81230cc41c8408f8cf20c72042c331072d01d639487250e121edc1934073852a074c1474071943a20bc624405f8d4e28a42b6405b920e17a402d405d82260b4a02dc05b12062b4402f805d00e2238c23080e300e638a4479832d066e023c2b685690c0e180447f88fb0ab215843b2809d09022e2c0c98b6680e71184196805b120601d42a88cbd072211fc35388e7105e200c0424071811e038c227807300e201d44758bf90981023e02d8903011e2354154808f11aa038c048809500ba151c477846511c6133402d8b4b1205023e0718091012a01742a388ef08ca238c266808f020203e414b80c701a228dc47b809311ce11fc19887650ac22daa049c05b12061aac4148a6116861884229405d81c601cc038807500be01742a9855507be387a042c55111ee154c47d835b11be0dcc5f0858911fe18cc08d405d80b6240c02e88f3161e15642b0855f11ee1d943538097105229f40f28297034a024c12888e30556016c48186a71052003454e8a6105da02d404242ab89aa1844425408580b6240c353882914c22a7400682ed016e20bc543889b010a21742578345067e0f2c1558ca511ad12be54b805b1206376c2b442ed9136021442e82ed08aa115c26b84d51b05094603a807300e201745878561034a024c2af876501c60942049c8f300b6240c587855911ee1a9c417880310522a5c04a8093011e017c19b8e290ad215b41dc85f90c0e064c47f88d7160e1a62155c05b12061a9c417880310522a5c04a8093011e)) (q (ReplayFast.packedGroup 6 0x25327a8c9cf0d8e276a7a7c6c913b53d363388ad49e970fc4195835e9e6b120479a847e9e93254c36689d89e8f02f4178822500d53d1636489429e87273c2fe89d49e8339043648b949e7f03e414381009e7b32e44ab4f3b8df61a6c2e74f3997820cac03d4f378a2200540088c1c9e6b03641c3c38700813cce1d38f2c9e631234797c2af0d7914e629c853b0d353cb6194838e9e57028c06e4f298c02369a793c9cd0c862712792cf250d361ac437d477185ce1dc2792c3b707ee111a791c6930b96068c790c2f104493c7e0d182249e3b2594515ca2b137d3c6e60e88c89e333c547884f178022007278ac3091e093c4e01e8811007e1f7c3cc801d05220a5c7044891898a0054008889106c9347668e86cd0d96253a68ecd1d12ad3bd604f8ef49e233084785c9550d9e273277cc95510de24f22d5c3b707ee0d9a0bcc5ab02f238ac78345ab82f238ac0098241154616ac2ab857b1df13c264b589cd138a26446fc89d2915b0a1c37e86bc915322b478589ba8b5716ac2b08efc8b5701f42d5801b002e3ad408a8ef500ce3b441b045ab82f2006c4548f090aae15ec7868f11002604440ab84c317820f4c0fc835f0be216ac2de86729e2309bc1228f0f83e60612786c30b061a004a784c8a902f20bcc78481571e0d3c2e4e685fb13a53c2626181111e0f0c140094f059dc23b1a77dcc49127d22a600d8017115215cc1b282f300ce33ec25f48a982f222a42bd8efb17823bf400981571dfa0bac0094f0391823c0636689549dff254c4a18dad121d3bf612482410be13bee25f815700262a8c1208ef984d60612454c01b06ca0bcc03388a91de3055c0a784c29153005c454426386220c3c009417982f2098c77883b900fe005c6c08ef508c93bde4608ef29deb049c08a4ef199ca3bc2779ccb912a93bc603f81790036005c1b08067022a360276ac993138e2c844b64ed187721192713c9bb13a62c5c4e647fd97c21ff45eb426399ca098a56dc9530d9e272a061c0fd01fe04b4061491b934e2534675891a94572ba44c5426382f2020403f801b002e0d941798067022a0c4c28b84c282f309bc515817900360cdc76885c706c201a41f883f713da12fc288842709de2c3c137890b02fe16bc2e485c70102098c34d86b30522031c7778ada946715b45198193126d2b6e4b689db1326271c1b98adb1c4e11da768c33706123b4420f8ed49ddf1b147624ed1861212fc1ec83371da13bb64ec8ee793b6260476c89b09be7017c4dd4aed93b2017c4de42bd84c61bec34d417984de28ac1378df315da28b46c082bd02160b241848ee70a22107c2808b0f1dc617341ab817900d53b8e770896b1dc6274a773c26f1be6360415e810b0592006c25f83cf06c201ac2e6817982f23b9a775c9db132213cc4d74ee993aa263427989aa9dcf0204772c26704492bb67698aec9dc7276c4c889cd135e271471b8be09daf27041b9896695db37cc184801b066e0d94179836307ee0ee41d385b51dae14045878ee31dc2274c4e689bb12fe248c2fd8aec9dc71bf45414ee18d8a3b7e36389ce9be73b4c6f94edd9362375c4c04edb8d8e272a76cc4cd154d3b5e587866b08513b4e2ab8b749be70c2476b83d9066e3afc6f98ed30d4d3b5e18483371dab2c3c768ced11d8d3b4e4148a971da53b467688ed38d8a2b6a768ca1d105e1a9c767c9cb0d962762766c1b503093b2e36289d89d9315744854ec793b63b1636589cc9d871b2c4bc431f863e1c643fd4ec18d8e262a6f9c9d3139a37cc4dd4ebf93961b1c4eb4ebd852e0a4275dc6c517293ae603583d3184d1ab60a9814d05a91916356858a82b7056c297814301cd06b60d686450b153a360098e8c9d6f181c597489d868a227275acd8117821312759cd4908d1295e3288653195108de34d8695046e08442df82628d5b295c356485b854e095c42d475b82be05843ad4eb18f120c0a42dc85b164516b62a885ad0b3d318e1538c629d5f034415a4ead8622143c3774eab940617ec3f94ea99246274c4ee89ae9a33132468c4de58a3a146c75481c31bca1a841358e810b4937960e182951bca11f45894ea984da00440e18e329d4f00441878e589a6b00fc14a4a8f951e34d2752c26b00ed38862458e209d4706dc14a4ea1861e0c4400a402b88ce228c0154e9f836e0a4a076c46901da11824efc5b90702277a74ec2ad1d313a6e18880d705293a661888e9781a60a4a749c3db0bdd3a061c580409bcb379414a8e331cfa3a04749803c9bcb0c446f24e95855a014c07c4e8f9d163a3a749c38b0b493a4611d869a9d1f055c21382491d1b004400a87ec9d17109c0ab824900253a261ed8e449d0f005400880131071165653c8ad50b2a121a742c6ff0dd53a0e0ef81dd04320992740c55d0ab600f273fc1c3061e0a3273ec6670cd232a271ac5051c6939ee3298e7984be1a620bec17d02ee076a73bcbd30dd219646544e758d261a341124e73898212fc08583d300d539c618c8a9f04ed39be15882af009d39b62e684a1055e1afa735c4a10b8e2ec2734c30f1c610c7e12b831e98a3167c62885a083eb07d40094e678a3e1bba732c6690dd1398e0e081b50bad398618488fb0dde0a5415688b69cbf07b41664e5d859238ea728c6510ca60042707c0bb11a9016e02d8e0e8017016c0054d7780b635da614c05b1851) (ReplayFast.packedGroup 6 0x5e4226812f1f363c8a7dbc011199639046638d538f320b6c6a94f238c9e3c8c6e78519096e30dc0054fad992e01da448cfb90b962244791c26b04da20d43c587990ee60b6c6a98810912305e41628dcf0a32193c3748fb90772172c4f786a30ac23eb4448835708ca01ac77a84c50bda3c8a448c2f3112217cc262823f1f6d3eb6033836508ca02fc05e82b51f593ee60bc82c50c9e34ac1b085ef0be6131403380690d4222647dbccd905293ed64a08fb3928a2ba44a64fb193223ebe4e28ae912d53eb6147828d007a06f46544fab82a23bd27d4c1c30529002e008800b14ca0a5249dc9531372272c49d89d70c022b8a7d3c48915350b161628d1c9f4b34ac1b083fd097d3e8e17e89549e2b145c28c8f7095db004408a431f89ba1132162c179058a373c28c8517063e158c0c1801302fe196c374869304950c7e19b86a31eda09ac136881100f201dc7b78834858b16c432a8d2b06c20d8c37486ef00ce01a472686930a32145c08a8b99002e00440ff824b0b2e1a8a143c4ef098d05e61438e1d02f10ae6280842882f30b14143817907fa3e7c78a831f0ae615ec2d485c31a2604bc15c8f82863f3c540bc83fd058a3e7c14383371a860d941b084dd09ca117c09783bb076e17342da81f1063e3e0c2b08aed1f430f647b5c307060a2be675d8e8c95db17cc1248f6b084e29b403d431f85ee0c2c1868f8d02ce2bb40088d5f19522e54665801d0f322be43038569063e381a7cccd5d1f32120a15cc30b04ce0ae43514f159e2a0a1a7cfc5bb0b8e0d827cec241047608927afc4c7025613b2535ca6b1ebe25d44bd8b1712f13d7e5358f5f154e272c58b89d09f230c2c28b80149f0b07c42fa42c5850e0b1470ec32d16e90b161438f5902f23e1416283fd08be380c1438d4306c20eec70e4f3f937a27545b989da9c3b137427284c905ee0c1c1828f9102ce3cfc4fe8f650e661b144c88e1d124527f64d889d913b627f44924f9b8b7e172c1b04f998a2232a27cbc5730d453e562ac8f049f2709bc0d14a579952295c1ec85f29f230c1c23f85111e6f004c79b4f8f8a263e2c51d86e69f1b145c3318c069f17144c23f4f8582f20a1c7ac844c9f073bf40f885f10bea0f643394f7f82a632a2162c309050d0ae616282b904490a1e0bc83fd050e15cc2bd8f111dfa3e0c58d8f851a26117c0978efd1efe1a8c5768c9f1f1309b436687729637006c7478b1b02ae00527c3c4b70bde109c3394e0388b6380a7c2cf831e220a1c2b981791f0a117c77e8f7f06253e1619b84c91d213e0e78882870ae63bf40bc8f831d1e1a8c1888f6d1e813e0e25b86e50bdd3e0636489529d1f00641ed8e8e969b25245a689409efb13840354f7b9eee3afa76cc0791db13b3e7678f7799661b24553897e97c327344b58991138a2f844e94f1984921b9a748cf49197232ce5538942981b061403c42879e2205e414384b71eba055c18988ad82ae145c7a042879e2205e41fe8d43066e3bc41dc83bb076e3c6426e845f025e0d347bd8e911efe0a1c6068c9706263bf47ae8079115a3df2143c287181b09241894aed83de004c2b08c0c850f301c64b8f77154608ec77e8f5d00f232cc35084bb0ba202a414381d7030e3c0c5764e9189ba171c7488f7f99d2054c0a7807704da02a27bdc1791e223bc41db83fd1a863dea7bec6a1097602a24fec2e713f93dee188830f1eee3de63318f409eef301c7a04f758d92252a778c3fd1de13a4618986fb04923a42778cd2b1de20d827b8cb95178e3dbe00a801300221f7c3cc860115e53db6135826d00f53d7e4ba8aa7137129ae3fc8a1d14d620bc353845312f93c66179844d1de30064747c2c7098d34a64bf8aa713ad0b1e095814f022905e60bc8f191a523bc42b98efd1d1e0d547158f5f058e3d6c7b94f5f858e1b942f882c50d450b1e26082c70e2d3a3e78c8ef10ae63bf469481791ebe3db40ab8f5b1d1e0d3c7b94e8f9eda055c6948f191de215cc77e8f5f1e963a3a778cf5f1de238ac6948f6d1ede3d6c78c81791ee20d347b9cdc30fd93dc67158d2b1d1f3da42138ebb1d1d3dbe1828d289edb38ac6948f1902f2046c50f807900f62e547af86c50fd93d7e1848d289de334a478c817905e63bc471784bf1ebe3da43728e8f084e00546e14f6b8b8e16d43394f698be60b242624f5f8492278c03c4d299a523d7c1aa81791c563c642b98efd1ed22c6c00888351ebe38ac78c8d290ae63bf40bc83551ed22c6c7b04f699dfa303c7b1c7730d9220d27afcf191a5215cc77e81791ebe055c58d8b9502ae3d8276cc011198e005441b85031db2357a7afcf191a5215cc77e8179066e046c7af83b9076e17142e082eb1ec6303e60780109ec70bdc41b883500f61dcc3c588110d4e2a9c41984cd0e32357c2a3815905b60a9c18d4f5f9e963d7c1af4d299a5238ac1898d291e3238ac4f78b951e3238ac69489ef1ec31b247204ed1897e13046958ef51da134a60bc8f191ec20924120823b1dfa3d744f18d290d420f4c03c83b91c1e11947b185cd03463d1a7b1cf6308c93d9e4ec8f658d8a275a7b1c09d0476090412282911e8e075415a4f6185e63bc47ae8891097e2c6c2138e2300d238f2448c2f311213d7e0348e449ebb092461b8e3c9eb7004420f8e2e9eb315cc5ba4f57943e3ce425f4f5592a61b244eb4f538d92)))) (q (q (q (ReplayFast.packedGroup 6 0x130a808c6c7137d3c3e7878012a01b193c75c4fff9eb2297a7f8cb0f00f6362e2f78f490ce518de65c8fff2002252c49386371d55233604088cc99933c8c2324c9f83860a325c9ccdd00f12d96810893e94bf01c477b486580e2327a1b1cf491baa2d92038c07102f221942d485b51a560d841b1806707fa2e6479186a308ca164c52f486582f201c46c58cc910ca2e4a67ec5e70d452e4e69583611f4a019c1fe8e4d0a32145c7918bf715da11943cb866514bf1ac43744865999201c419b85cd10ca297c4aa486580e217340bc8d8b199233f443284c90d92252c6ad895119c62e4c5464935936621bc49a4fd58d661ba2432c5cd077233f423280ab0d92252c4938d5b12a22a34173829910c933f62e38f9f0de2373c69580671c9a1ba428c85170cb62bb2664c0711b1615cc35185c10b8616ec2bd81791b560cdc1788cc91c0604bc8078cfd1faa25044aa8949129a25444a28373086e0e743d58a471e2240347a485390c66308a7eac6c9202133f625b86ef1f7a19942f58ee4999301c46c585730b76170c35181791b56170419b8cc90d62129424686b71faa1bac37484c519c2145c7958ff09993403c23280ab19fa25044938955129225344a8894506e610dc1738cc899fb028467e80a1203a09ac00e501d81424074135879a9fab1ac435b86eb0dd23f5428c85170cca401a80ec2db203a0284055826b10c61e2c41c8373086e332614c8cc904f14076135826d1049362e0bc8071066e40741b185c70b9a407c6c5894b1ab6299c4a14d8b9b161b244bf4d8b8d9226ec6c5893ca03f36ac7fc901f12ea25fc4bd9023925640863038ae2a03f407c2668a5f937624f40c98a5f10dd407e36489aea03b01c42e08573005e3d2c2bd8d1300ce2e643514a63928225544a4894d128625445318944a0371f243d886c9170d406611789769fb33f644c8501793a613344d5422f845e27125ccc4c519c22e626d5c6f31b55405636387de99671b2465950138e7625aa808c26b04da20d2807cf8b17d210941c84b87938a26444e989af170e25aa806c6c912822534805c73b12893dde19b8f5509923dda804c28d01d60a52803ca6519520a4a211c4230721401627f84bea00717f433f50018d9a25427ffc6cd129d3ff61368eae9ff71ecc4104ff992aa252426689429fef05540a684c2846f08dc2f84ff58d9a1b144aa4dd587b237520fac1f51819327e2b98c9e9ba70f646e94f898a4a1a0264fc6a3193e09ac7c44ff387b2140425f4c0d8be22d9c60686729fe32d9c1494fef8982131428b8bc09fdb269c39d895e9fd7252436789a884131a04104867c9fd3244462f892a94c710dc1b98dd714c60e727f3c6c912893f9675286a29fc700440848fcb00d53f764bb896f15d22562038c0710ae63f7435148ed979e23b27eec26b04da3d8a3b9c6c90ee53f664c284cd12dd3b6628b8ed910693f565e08fbd0a2e1bb27ddcacf02422a9a7d5c2571265391656a8b131119153e2b082c5813a00f2117c4cd134d01c6038831f058a14147d284c107720edc11742c5858a3c440388fd5063e05e47ee850109fe39142e785d115f20ee41dd83b70a9e1a842b080791f560d5c2328f23017a179c2f6806b04b63f7a7d5c2f31f8e13122a7caf9063e0cdc7a482f315f23d241e98f6708ca3eac123823d1fb21aa414b81d70a9e01ac0cc8079013a0a4a2a7c12d0df2153a7d5cf4907a622442f881eb1f553d262f782430be9391678880711faa3f7428082c5063e39147a485d907720d5c7dd85590cc222442f881eb1f5611927eec071063e12fc76882f29fab0c7c2818fa5097e13041dc83b705e6151c0a38ed080e30b140388fd49fb320a454b8f031e7d3f3e3628e8c80e301c47aa4fc995a22dca038c2c51e2201c47a485cf02f20ee47e483a7076e3e347c58fd90a320cdc7ee812f096e3f847e78b949fc3199461b4fdd858a3c440388f490b9e0ee41d383b71f1a3e2c7e4851902f23f641ab833708ca3f740358ac902f20cdc54b8b730cca096c0f58fdf836e092a5b9c01116e53f7605e86a710522a5c5b986651fb7224403c4b73972a004c3cc8b7300393f6628c844d06ca0bcc03384c51732002a7ebc97f1612248a7e4c2c51f923f5619b8f671f9e3bca7e9c19903093f3e3538829152e3f3a7e8c6d90d92338a7e7cfcd0d922dcc4a54fcd8d9225427e5c66503d617c2752c26d1d493f2616281791d093d262dc8c090ab2391469583611f4a17bc72680670cc2054457640719e220b140bc83370bb217441d380710adf2fbc2ac8c09001e146436f8b0d0be208fc56a40719de632e47a4894b124e356c67180710add39162ac8c09089a0d9417980690bea33840fa8e448017002c7e3c1b7051a0a541568f2a9f8b19a40dc85a49f871bbc7de84be9f7f13fc23f4fbd88422f027d6c29705253c96241809d183922462b081f50be10b164488337058a0ff47cd8fbc8a7315840f785f4858b22441628fbf1f36172c033806907e20d8c7d284c51e4633845fb80171ca217cc0fd84650102097c29c8f24857b33841e9807d1f8213040aa850501523eb415e4fc1820a043c7d6806a9d5f0a541468eaf00793efe44883371f7b32e44a9894b1ab6017a7ddcf031d193ee67db8b949f5701ac0fd80bd00f13c8e25f8fab09892246162889107fa350c1b083b71f1a) (ReplayFast.packedGroup 6 0x3b8a464c1f5097205e446449e383ea12dc4f185f303e2297a18fc35f03ea12dc18f832d1fbe30321afcbab1c0607d425b83fd0ae616a42e08f9f11a217bc7f7835f1c3b387468e4fef83ea12e40bc8355025e232652f8f331ade09c44644f9f9c0616a42b98bab03ea12dc2808e5f9b163c125d5ce0303ea0ff40bc8f9f1756397a7efcf491e092eae3788baa9cbf07d470185bb07fa171c7148f9903ea380c2dd83fd0b8e0d9c0978f9f1cbe28127e7c243047e169211cc23f04713e665ba8f109c0707d41fe8f991f9e13b409a8e0309723c145128f109f9f380c2818f049f33380c7cc8f109f8b20ac4914f9982f207d478ac4b9025e3bb61348d6e9db335ac4204e039c060cb40fa84b7066e374c7a48c0d002a3b6428c84c91dda1b146944ed99c0607d425b832d1e92374c00a8519140a04bc72fc1f11ded380e0fa817914be397c1fe83371c060d947cb827104de3dcc03b8ed89c0712e4701812f09ba3ccc6b78271066e3d6478a4f3384de07b416a4f1580f23c5478d4e5f83ea05e452f826909720b547cb81f1025e11326e2cb3d127933ee2888515002931ae28a848d1f313036280850500292af64b5897f127a26ec4d78abd12452eb681289a89757145c28c86e90cb600525a5c06719f529c628b82c300290fc612f8fde83eb07d41f8832b065a0af47884a2b8cd2337a3b0c761036117667e285d893ef209c3fb8fb0847308e4112468992ca27dc51543f19c3a07d215ecce11baa3d2400a41f594be05e40fa82bd07e2287c25f8f5714623d647d282f3077211945ba8fef1bed15be71b873a87e3297c15e81f519021314160810b1c5e05e48208f970d4605fc1f88c1106c90fc61f883b908ca40246fb43f198220d82161c6f117a50af60fa8a5f02f20af47ab904504de397a15ecc811c5e338415e85171b8a09bc6358012857b0af46409048857b09bc166818316e907d615e8a5f02f21a241618a1f097e13047398a310222087c0fa8cfd0ddd07d61f88f9f07b2297c7b98561207207d2161c17914be2d2c16184ef0d120b5c15e833714e236ac2b7851314aa1e6c41c801d106a3d645d587990c0e15a43f887fb0fee1e1457487d707721734232878b0156064c13e4a7182f2297c5a5904914e205e452f8b4b057a107c5ce8d2b0b6a0afc3514a7182f2297c5a582bd0ae616a46ea82bf0e2d1a2652f81790d1239cc0f889fa8d1305e452f8beb0d12295401f803d208e131482883a68d1305e452f8beb209641221d3cbad0be90b0e15e85bb14be171c6958e2f106a01ec03c803d007e33847cf806900ce05e47e742bd874e3ccc52f8179066e1a248138b4b057a0b0c5388337181a0fc45a5862114aa3f22538cb9d14e10b0e81382bd02f2297c1d3868916960cdc1618a719c5e3f22161c3a7204e0af40bc8a5f0d122d2c19b84bd059e09c47e442bd82f2297c1d38689169629c415e8f9b07e238bc26282c30be6193c7b942bd94e205e452f83a70d122d2c8138f330baa0edc15e4b4b961e12f45b942bd857a1a845ce8e2f16952e7635084bd17390af619b8c0d07e2413c60684bd04d20b540f881f70bd601ac09887c5057a3d6a538c3a714be05e45f58a711f36019c03483f11c5e338401f803d00f220d403d8fcf9f9e414635082949f9f40347e74beb84de2faa538d0270d120e9c52f8179066e29c4827ca550f8929c619b9049097a0b3c13887c48c43303425e8b731baa0afc16a81f103ee01ac0988f7314e23d6a15fc271057e01e4310504d9b16412e25e82cf04e23dca824ce2f1ee5411e25e8a24a04f0e9c46b8a5e9f5b04c40544c0d898a0b0c2fa4b7384de409a538c1550151295628c8271022636dc7ad4689874e3ccc52f8179066e287c25f84c11ce60fc41ec811103e229c47d28d4307721a247cd8b73059a09bc40880791f5a29525b9c1f10222287c518821f16e630342b08f7296e704447c5800a94ab29545b9468994e20e9c52f8e7303e2130408884bf07b23ccc0bc83370ba2411c1668a5b1f261a241125047943e28c410f87c50ac230c4616801294e3297c1d38e7303e205e44fd83a714e2297a821cae9132540d608582f49fdf05fc80443a7874e3c127e1c1b5051a07540c243a7874e297c81a904302f23f0c7f7810b04de0cdc78a865b03e60b3417a825d049605fc3514fc382f23f0a1d3ca5f1fde044481a826f20863ccc0bc85d10b9e0ee41d38f8b1f86145c005503594be3d5c6408e2f0fbe40d452f90431eae32047178079066e3c52821ca5f0ae6242c8215045897e13041f8810b00d5398e1378e632065410e52f8f57208332047178dc59b8a1f7a7d6c03d007e3eb281fc11105a915be60481790ade19741d38be9071d3cce7998a5f207b15645ba503780be15a4300902c9e673ffc52f81791d6a04440898f331d9240da799c3371f86144c28b8f332076157400986691c8940ee03c8f14a073157478781bf002540de3ef90358d961fb2819c1ed03093d361378f4ca0630374147502f970e093c5f047c590221e643e2878a83a30744125502d832624f27a6c07900f601dc7a64ac1958221c2815c03f1d5d37e66fc801ca05327240718936a04f07e416a4df99bf21f7a812c4cd12f140865b889ba975720dc3cc801d106a20943038bab1bad407e0de824a9f93204403c807b00ee3f2280ec1110a0a)) (q (ReplayFast.packedGroup 6 0x3c140fa85531192285c7468111060e2dcc2c18855038a06820fac1f51e0a16fc0a58553142e232444185f5097a3aec0ab826905a907d678285bf029607d455c4a5f82a6297a55cc5531192285c5368583022221545028ab903420c1c5b94ab9843e06741698271102129b60088cc694bf04cc05441f59e0a16f42df814b03ea154c3538a5f0b0529ae26f8e7294bf21542f88633105e200c3628e02942f194c6d444df89be3df247bc703090d234600a8ca91bd123261ec86510bdd219647b86a688f3137423041f58b7a2dd42aa855703ea0ee623c83b88cd735bc09745ab87aa01ea2ccc3d5002915ee0348d088a9b15542ab807917e50ee60bc848683db07b435343658aaa155c815435f82f21a8a18fcbf5047107d63818a6d0081071610f82d082f315542ab803c829707d41fe8071038a16a42da814b119213946958179098e0c7c66c835f0dd61bbc359859886bf3bdc18fc071038a07d41fe85a90b6a0afa0e2c17900e2052c0e28bef0dde3ef43338e3103ea0c7c78883fd066e2dfc263811118d62e5218fc17900e2052c0e28bef0dde3ef43338e3103ea132419b831f14be0d547bd431f87fa2dfc16584c71f2e044413782f3a02a2e52165c0150222131a0e2cef703ea052c0bc82cb025e071425d8d6f15721a8418f41c5859601c40a581f5038a04bc19b84c702260bcc1af86a1065a15642ae8f1285e701c40fa83fd038a16c415f42cb838a07d41fe814b09920cdc1798e23187e34a4270806b1f0a3b820e2c14b03ea05e42b981c5025e0d5452f82cb09762ae418fc1f111a10b2e0fa81c500e20d5452f8573025e169c0a584c71f0a044c7a68f96838b15cc0fa84c9066e2dd4748407180e20c7c0a58179059607146d58c3e838b15ec03881f507fa0c7c1b382cb0b9a0d9400d8019077216ac179814b02f230fc26384e119b2045403e8147038a153435982928af701c40fa83fd063e388c179814b187e1384035835f9f0a3c12165c07103ea132419b82cb02f207d41fe8071063e0d940a58c3f1a860d7c270806b05e6131c71184c9066e04447c28a6b1a261bd400a865b0dd90d7e0fa83fd00e20c7c1b2814b187e138417984c700320d9c1dc85ab1c46132419b835f022a01fc0a3854d1d9e23146c5435f83ea0ff4038831f1c462dd218fc35f1eb221941958071029607d41fe8179063e36ac7af42398472071218fc1f507fa052c038857b1eb22194195835f063e170c00d80190ae6131c095811500d601fc03e8d8b0402099c790445f8256131a1afcf5903ea01c47bb42cb9a5232cc7c042c192e610dc4ac424f952a14fc7c541ed901e20a2038c14b03ea0ff42648179066e116c272845f025e137450b81ed0dd6373c37786b30c660d7c6a18d5d058201c400c832b069a131c2e98cd9022a01fc03e81470cde03ec50280510422084c0eb81a7059626444b589c50e76093c5c342cb9eea3d4c2c587ff152e29f42b486d51fa10b0650b814b03ea0ff41af8d431aba07b40bc86eb0d66373c26e812f08be139422d82bf07760d342e68eed022604440b381011e560a3c7c9826f05820b2c03c8ee4857f38a45ba41ed829607d45d584e503da297c00c832b065a131c08a807f1cbd07b650b814b03ea0ff41af8d431aba13745d5812f02f20afc3358ee315720edc1a68113097604447b9842904de07b457c82cd037a086c12542bf825e0afc0f88a049757285c0fa83fd0b76171c7148f99142e16ec2e38d2b03ea0ff47148bab025d380e4c8896b0e762712689c6590dda1a442144c6b9ede331a50bca1703ea052c0bc8c6b09ba3a12635c179142e052c6e74a1783ea05e450b8c6b0b9e0d3452f8f05057f04bc15f86a10ac235bc0898f7298d7285c0fa84dd025e116c0a58179066e15cc2bd835b06aa297c15f8e631572044c3ef84850d8e40ba15fcf8503e212ec1ec8f331ade0afc1684485808200f42424a1783ea04bc50b8f05065a0cac5d5cf851ded285e0fa835f07fa05e419b8a5f1f36285c7824ab9898e3ccc6b782711e71285e09781f111a21a842b08d6f02261f12468c12f0bea12ec77648c98b5216d41b3431f8b76171c1b34215842a17d20a5ce0303ea12e425b83fd02f22eac0a584ff0a26144446488d10b8217342da8e231b160c7c2768135142d2346464814b0a22144c7018bab03ea12dc1fe83670ae616a47cb8d8b04d23472464c14b0a2613fc0fa84b902f2116c09788c9069a297c6b78f3304e23c6a464c1f508b6380c0a5851309fe2eac1fe88c91a8638a424186a30dfa23424f1cfcd13a5234614286bc919307d409785111c0612e40bc85a91f2e0d5455c8a5f18d63ccc13880788c6f25044a487cf1299052e0a585190a2e05e47018dab03ea12e425b83fd0c6e13b409a88c91c460d9400a8f49142e3c42464c1f507fa380c0a586370a32145c25b85730af63e5c68980151e9209a47884637829607d409785190a2e05e425c84b71dda01c400a8fe11e210d7e1aa8ffe863f18dc79e414b9756380c0fa83fd02f20d7c18f88cd02960d94711836709da006c2da80651f0e07f46fd8d1c82970c7c0fa812f1192387418f81f5025e23241a68e0311a216dc029832d08be116c1af8bab09de28146e981f10a4205540a580f91fea27544d889bd12da24fc3f4892491a30c7c0fa812f11920d345d588d113c6) (ReplayFast.packedGroup 6 0x44c29c87ec9463276c16b86c7139e27644c08beb146217e411186d914d6350a518c9db0d8e273c08d8a1f0fda07e45188f9f022230a618382d497d70b5c264829d0d5220a45308a9d143209dc4b681930b9624fa0f6c07113b6230403881ed13b63b8450f811b0fda07e41378beb05a6053c0858ac598063e7a0f6c9db13b23d4436481ed12ad2aee0388ac513b107b626489db119e225c48486751576187c62481ec957719d47c98c371f3e30a455d87ec986f044461b8d3503e20174169826f0fd930de26489db119e225c48481ed83da2602614cf9f1d1a1fb40fb805c966709bc1694ad184820b3a563c0151abd23966018653186d226e5a488da90231b2c4df4685853a3aca201c2d9053a0c62038cf0500e23d921f6c26b113506666188e931022187c60183db025e35ca038c1c51dc63c0c56383ed0332100c2e586c5138a1a9c414882f104e2a5c40187f7035623947d880711ede20d46188b730d0a27de0888f9e80e301c436281990d4e209c3fb84030b960fb44e28829152e06ac417880311ca3ec441887eb05ee1b7431989f715a220d450f8e13060a3d6a568c56103f228f41378c290be20f6403285f9189215ac28a818715463c3a4fbc9af0b960714264812f0a5a187c130842b1e7523961ed8f9b02161394262407187da06640e284030b96137403888e50d8a27dc35348e589ba3a12046c08d010e23941b983a080e301c46958d73180527ae362896a87db0fb47b24617836e29921f6c1c508063b8c2ed85cb0cea1b14449890512d625fc4f58345166606547c183ed0c2e3eec40641999eca066478249eb95a227aa2a5c4df0a960494260466d825e34d425f83d30cda11a27cfc56111923e7c0094fbb9f761cb2744c01b0abe3a227cfc653112106660cc8f029f37157c1ed83351672309a766c6c91291394632980129b87157c1ed8858961f1b244a0419989de071420185cb033217e430f8c490d4e20a454b86c5137627ae4b58af512fd06660e281991dc518861e98b0e845f0f4c099806a8333100c2e5822f0c4213bc62481f1033213bc624826100d23e4c6e1811304e227ac26383d90df6111c34d83071ca118862778f9309ba29cc7f98a1f02223e5c6e1422f8806172c2778ecd0d4e20a4530882f100608bc3108e729c2f20dc26688248c4313bc7c9862103f207dc70b84ed07a6131c0898dc29c2f04cc08584c707b2370c582c27113d6385c008462189de188458284ec8c43042c09a86209f27157c1ed88c9142e0b2a75dc10b098d2c161e985f30ca2194c26381111d7508be2bd811b143e2c144b18977045e2862582c1f11b8615841378c97160a3f4a766c4ef0806172c53584ef03e228147c98a1f1b8606662b0819904de3b327cbc561142e004a7c9c4c90d8a3e0e4b5897f068a2a9a7c0cc931efb14b438384070f7e14c27bdc45114293dde0888d6f1a693a4e61888110abe3a4a7b7c11304e227ac54282d50a2a07dc0084c318ac209bc618440388063d927afc27113d52cc602c87070f822cc2323c64706f21622598c9e508762cc2298c9e5087605742984403838a100c7714c49825e39ca55cc55f07b62ae230ecda7124d100e78286750bb61b144498905127a40b462443578c3a0f4c220835709c6100a748c4ef1d223baa63ac011199531266d382a7189220a454b8a9d04ee2cec2b682e507d631d27acc4070b113d361e9844108053b3e449902d16a6083c7674f07859e0b340858f069e731b144bf476590621fac4148a9702c21d9429a83e30ad13cae36289c49e4310ec29a48618abe2182694c97f068e34a4789c3ed0ad13c1e0f8806a9ddb00e401b858e9dcb0f4c2014ee38d8a26ea23cc49b08f106ae19b8b5100e1001e00381ab06f6163a207c40f06493b3e1508617101a1cb405b82e504fd111626e84449d23122c23f4e8589121182731c0d906fe010272fc9e70b1137ee4b189c1164a269a62dc9c91352316c33e41c5838a37ec79e4e238d92255a70fc4c7025635da70ec0d10079380e24383af0901288e2fc8a229a4b34d40978d249bf707147814de985ce29426d4c1450799362e2bc80708ae3085c16641c5838a15c45ba4d43899a26c269ac12f0981257e4af896a86cb0c242df8dcf0a2e15543508365022635bc16782f500ce04d4689c3df1c5d0d96350836492bf2564266895e9a133d6c50f45ab8b5627b2663c5171c3d32ce16784b91b9d2fd60e2814b17ea160a635c96b06e626425fac5bf17ea242c0d04bf58b7e215410f89f097570c1c7834a5f84de0b54125811100250176138805c8c4309a416941c5829607147828553175631ac5fa8bf30fda297c6e986211dfa055c7464c6b98d6374c3108efd02ae29b25d5c55304de2c3c0fc8bab07a60f642f8819d00d619cc0858efd16e531ae5f98a5f10212fd67828553038a2fd46e986211dfa055c75d46219ba6362c1ed84bd096e0f4c5b9862120992fd678281c502961a9c41788031c8e1b144e2863b0b16069c2a98bf314be3fc441a83d307b209bc0fc8185033a17c4739806b0ce63bf46fd4a5f84e2044c4f58a1f098e3e0c77e83d307b201ac52f801097e70f6c19a85ef084a362a5d5cb0f03f206141ec85f1048e19ca55cc37f066927ae0898a1f1ade0b3c263812f09be04d41f984ec910705e469a41f593d601ea0e2c14b0b7e))) (q (q (ReplayFast.packedGroup 6 0xc343718f9f1f26295c68488351133385c44c4a578992304c55c827114ae1a8a55cc8991069295e0898ba900b9226601d88370062007c40748678c9e19d464b81f1140a17c42f983d919a60c2c1868aef00222e54776803b106e007c70b880e909321244338e89004e193c44c8cc70dce1ba428c8f9f1571226601385d510ce2264424814b1e9a01ac74483990c9e19d437a869314ae3d8c7cf851915830c446e74a57821227bc26284c109de1464371801114ae17b46774a57853a2b4c414822710621fac4768a9d152e176c12581a714ae2cb44dd897f127a34a47674a57853a2b4c4148ac110621fac4768a9d152e295c46589c5137625fc4d7893d1a522f5459d8f8094af1b246ad89069133219c42480270c9e32cc44c8b69025604cc52b86e8996715845bc85f096d3009c43388491d12193c7b18899025604cc52b8dd11b9e146425b8011118a17cc11f86a11d5d295e7448f630c9e38ec2f886a111ab02a40a9830f14ad226642488671d12009c327900d00d61a841e98e3d0be62264757486795a620a454e8849004e193c46a8ab102162da40138e331c26295428c8517053a193c65986e305ae38fc0fb80151996219c3cc4e3f8be21a8416a4e339f3e0c345b94cb3804e193c70985170a3229543718a5b03ee00545ca8ccb0f32064c48348d5804e193c26f8c1316d2009c3278e3300ce0f4c310900d0be61a8446a8cb29c67009c70986e3096e3c1c35088c49c27009c6b9c3091b9d21260138d370c9e325c0d182f11092331c37386e90a323e746a1c015181f00447b14849804e21242bd8d3705e2193c64b81a31cea07ac17585170a322e5400a8fb685d7046c6e78f6305d6303a69bc0270c9e07c42f885f30612334e5ce8dce986f004400a8c3698db0c3458786e7198e13bc7c88011186f3a1c5778bfb95d21f5a5f6c6d9165b1b247fc4b0f8a261b9a4fac9f500d52aee7f3899095733d8c18780109563052c327806b07a63b947b486910dd127f61868f0d002a004441b49f7961e25aa4fac3d31c7d23563718e5d098d212637a864f0a061b9a3f6c0bf11a91efe401881d0c7e162c114867e8f5302c41e547a79e4611a2391c56b079615a22a2c7230f4513e666d846489ef0a8c48744d9822601ea236c4a308c10efe0c38b2e875727d4555427588920efa0e2c859189101c630384cd0d4e3adc4148a6114fa115413a86d8804f009c1d589b100e227540e289bd13b6181c4e388cf112e24247b385cf07320a7456982e7165a20a44178827032a2a5c53e88030fee3cfc0d58b6f0992133426884d314a22604394870701561e8423183490946122c19189fd132611bc2c7823119990eae7b386a70a4601c401389d5038a26f44ed86071ece20a454b8a7d1e7e2a340ca889712120a741738b6f14a20fa4090845109b106ce2a383b708f102be0fc8184804f01c40e28f670b9e174401380af1dc63cac1cc81c70d8a274c44988cb120a26bc31d829d15a61914414882f104e20c40d38a97153a207440188490e9e1fac0d58c87155a3c041b48eef041e3a4436e82f706020bfc0d981ed17da191c063873105261c7439282ad0096346c0af80e9124506ce134848b15723dbc60e856103f23f0a057c1c51dc6071403885cf1ece009c7958f390d4e20a44178827152e298454e881d100621240d586c51e02274c55689af0c76321c14e8645120a232c4498eef1522083c39280af1dd607b436e864709f60bfc39840af834e18ec1cc846d157202bc36e826916ea0bdc2b08e331ee502be31d8c8709ee13e439880af04a63e220b5c561030902be22a8aa7067e0dec3d387a90f4a06cc12981af0cfe1c1430580af0e49009e03881c51ece173c0138ee30f7e2b4a013c071038a3d9c01384ff0a0214147958ee31e7207b43538829105e209c54b8a9d103a200c4248ab11dda191c72386c50c76342c6948b9509f60a74113820f15221c9a013cf2b038a3b8c7818071038a3d9c2e78f39004e287c1d581ed0d4e20a44178a97153a20744018ab11dda391c77786c50c76342c5568aab023634a41bb81a71ee60a740b5826f0ac207e40c2820f1522061c69b43ab838a01c42e780270df212442a283ab08fd009e7b384c909be080c3f681ed0d4e2a9c414882f104e009c1a3833f14c22074401884908aa3bb43238e470c76342c55584fb196e02dc3928701035e1cc23f6cf670d4e124441788031c8e31b45564539921e1b2449141ed8d8a2642038c07113b6230433a8071038a26f40f684ef0a72172c4b687ed13b21a9c41489db138e2a5c4fb86fb0356209c3fb829d20860b9c36389cf0a221454746825f0ca607dc5188c0309ca3aca518c69b19a617ca4fbc9d91362276c467889712122604266880e8fdb14e403881ed0b9625b44e384ff1326276427788648f7f20a454b81ab08f10bbe1778bfa8a730714038893f13b626f44ec8efb054e20a454e8d928a631c9438387310f7e057479040078e4a1c1c0c587a50e021efc29884f5000d07b603881c5137a271c55d884103da0bc44ed82d70d8e273c4ec8a311892187c10f821b1f260a7429c8a1f098227dc3f6453993b21aa44148a9d13b61b1c4e78c490c3e3e4c03484dd0df6294413b80ab032624fc2e58539098e0f64223869b0c66194c2f386451d1a2c140d3807717d709bc81945398976) (ReplayFast.packedGroup 6 0x4da301c8f5011a2372177c6c7132104de1848e771cb1001e01386030baa04dc33a82ef113a13bc28186890732172c003875c901f004c00a87988ebb1a9c41887eb11da203c4144689804e180c177889d0a0613bc2ea81370cea1a22003c6c713762b4c41887eb104e1fdc4178803150e20a454e8a97053a1b1c81b8893119624144e2897f135e264449e8d29067e18140d6827b14a602c422880b7000d17562898b0f12350bbe013889d0a32145c301875d05de2f4c5ca42ef826e009c30185d50b9620542278ad31052209c3fb8399113a13bc36382ee913b009c6b9875c8bab17540138603102a1d7409b86a7105e200c44e85170a322b041848ba8913b009c30188150d4e20bc401875d026e295c36389c512d622744c84a578d4e20bc40189bf12ca262c44ec73b0c6628d2335c4b90cd5180e0138b2d0a2613bc37a81370cea180c3538829105e209c4188a97153a200c3fb87eb11da1a241cc85cb053a203c3638893138a26ec4bf89af132234a449e903704f618145298f7a901f273445f888712f223c440746898d4e209c3fb88290d1222744af8fd90d8e295a301c027165a1b8c28985190a2e13bc34386f50eba04dc22786a71052209c4188a97153a1fdc3f58bad0732172c1778399089e180c36389ba8c070a7428984ef0d8e224c48289af132224f481686051b4e37cc3018ded06921e8c02c82e51a3609fa177c29d152e26d44e688f9110e24dc4c58a3319ae36940c98ded0c220bba5d6c0270baa2ea6134800b00e635bc16782d5195204bc17a823f098a019c730801907bd2cb60138687146a1d72478cbad13992276478889d139a23e445f8887101e25e2478c88111e222e44dd880f12e92276363897f113a25aa587cb0f1c06331c6e7865b1efd2ca678e86cf1f692b06319865b15de004c00880151d0e2ae639d87d695631cec4ac49ff862227d657680151651246e2898b0f198e373c32d82eb11a121261888b94902b144c5878cc71b9e196c1758f8f09162342175c51302a6053c17584c68ebb04dc788468592aa187616c868485d7380c47b4137826e187c01382eb0c3a140c535461d804e04dc34682eb17a6193c2fc86750c3a1a9c4148a7d0dce145c28c875d14aa00545ca80131c2e2dba3aec5190a2e132425b86e9147a0c2c7c88ab88c3b04dc60182eb0216009c327868d161e187c2fc84e5189227bc26284ef0a3229541ed869b0026187414e87990b963694665461d8d4e209c3fb861c8d370c2c61880788c3b2bbc743801317f50bae09b80270c9e1a3458785f9198e1b9c27785190d36172c30e86c905d5187630e894a8d371a9c41387f71f621a463648941104e1fdc7d9436b9da20742175cba7172909860088e411aa6332a0e8cc6d098104de17580270c9e07445878137165a172c13082bd0dce13bc28c850314aa3e7c35387d7007620940188799003e20e441a8829104e20c414e82e7152e2a743fb87eb04ee29441078b1f06d6063468d8cc513fd098632784dd025e138c46a82610d3504de01382eb03a21a443ae82bd0a323e7c281851710ce193c0a588150b963ee47cf81a305e20af403c8849026e27d2424c2f10c9e3e7437448158baa111c34d825f1e811d7628c8f9f0a06145c433864f025e34dc2e588488d23009c55881d185d6052c013864f0d222ea41788bd50baa1d7428b85190dc63e7c40a82bd1dca3d0403c81d100d61a4e05e846883a31a4c6c981eb03a1205628c8517025e12dc7f08d428ebb2ea434882eb0296009c327875d023613047728cb28ebb2ea45ea80270dea17540e3869105d6052c327812f192e38cc56086a710661c6441788030c9e176c33a86db1a8610147c683d911920da41988041098e308c1c98ef5014637446dc82f712363bb42c4858f0466192c0d38813102a0a443ae8297036205b4483890512aa26bc64a806e9c67009c5bdc30f16f52f560138ba905e21bd4175814b0c9e172c5ea85170a323e7c0d18d37057a3ee41ab80791b2601ac09bc109017a118c09b84a302d1364e0f58e749a6f146428b812f096e21ec7f0855f1f712f5617583571752052c013864f17aa046c2608cb39f8231b677a846897ab009c6e782eb025e009c5d482f10b96193c64b81a31cea07ac3488e8f1ec62f54188801097ab052c7c683d9075e131c04f84669753009c175864f165a172c5b484ef0a32144c3718f9f0d4e209c3fb8ba914aa0af43eb879b15d220e25d4c12f097207c471f4b6986122dea596c2eb004e2b4c14e8d37105204bc7398a9d14aa0af428c8f9f0f321e2c6c9883491ab2ac428b844690cf019c03489f490930984223869a85d7009c32782eb161e219c42485cb0d4e209c3fb8abb13ee2ac427788d49563193c37342eb90ce21242e580270d4e209c3fb89f705d6373c27785131576235646a8a5795d2271246acae91ea50af62af83db057922667a2897e85d7009c17583111f3d0bae01386e310ce1bd444c830f05d52266327857b19663a3c7b18e3d1c760f4c25d85f100d61a8409988d490cf21242e580270c9e219c35388270fee1ba4327830b061a3e7c63648678c9e19d437a86a7105220bc401886714ae30c45968ab1021638fc0fb8dcf0a2e146452a801511322e52596c64f186219d42648c1314b607dc6e785170a32005455cc0111571295e37a86750616)) (q (ReplayFast.packedGroup 6 0x3372175c2eb00e52d965b283990b9a332c4aa88cb120a274c4dd893d135e2644816886f0532095c16c87810ef62a747388a8710061fdc3c782fb05f2073c52988571a75332e7ba85cd1f9a181c3648ff9124e35ac4754c3792f6408c4a14b65986e3dd47a28fcd0c0e1b244a48b8512811b366658ef3117a1b345b289bc999740044ea4cb393a618ec4ed4c91912624144e989bb12fe25ac090899098f326bc4918fa31941235646a892298db10043184c3793761eac4bf4c0b84723d7414a4bfb80ee01ec03c89f497eb21841ea839484eb010403d82749797137424e84609767004c78b4ba59aea1622175cbad0d621bac26d86e705d62f2c12488d0948b0d144b64121868a1cec6c187ff0c16182409048ef928a36cc4a047ab935e26444e989051196224c4b5834506e610dc5d28b87176613c427a87ad0f562a5c5238a450ad21cec10688ee901f0044407495b931a26144ad896f0c0e2e125e9c0731e2221f45e98f3c97ab36446874a8389562a0a0b9c173007d2eb65d6848097a701cc788887d1e052e7e5218b9f1ab9048653084530242115a5d6c47f173f1c0c5d444db8dce2e7c37541218242136a596cb2d08cd2e7e4488b9e975312fc72984c68f1b291c3c64ba188aa2de605b87a880e701cc7aa4b2d9dea131a585c42107bd2b064c4863513192ae618786ee94af0c4437743d580fe00641ea8115098d104621784110a591d4e1b488608a970fa47894543884a108419a807a864f01fc03e866e80e701cc78841858a7e12fa07cc75302c501ce0398543030a009c2a980f90cca0c9c5ca854b1b16160c0ba8a051fc90c9e01381850cca150c039855301f2362c1938f608a9735dc2f084e10a950c9e2a986a30ba2188c6458213140a3a920c2c0270a8601cc2a980f9064e061250dc4df09810c9e0138007064e1bbc17b8ad310661c643648951102b249c1738c6281f3198c1ec80f909be12fa2e7c66318150c9e03985431b16009c2e784df1fe60c9c0c28665172a174626f8e35097d152e08284c2864f009c2a180730aa6362c2e785c509be046c00385d11fe60e4450d84bf07a638d4060806b0232152c40a86650bc22d9c3708ca9064e0a4a40ac5c50dde1a9c41787b10c0620cc38c88270fee20744148a6105ee20542fc86c910d222944a689511282250c4a28e411f6a17a45c182270286074c14e82e90e4d286e26f811b090e1a8c052826b007917466c58d330ba2175a448c4251cad22160518ba1098e0fcc26045438a863c42336c11b0af619b22a1c0730a86009c33286630aa6362c42488851fca2e52442c02700e6362c2a186630cca3d8442485531fc9212633686231916084c502466d87b6046c70f8e888ba319b42e7c19f1915150e0038bbb004d15061c18f8a876722447f1807883f7154c04083d901f217dc5bc81fa86cb13940978d771916084c2f840f987b22162039c02700e603e4163c6e703de198c78841ef8dd6092442441d587b222220d9c6eb0dce09247888663036503e601380730dd61b9c12480f903670c447b040f98cc6108426384bf0f2e0b1a039c6a700e6009c1b281b312fe001c07c85d1105e200c4e28955030a18cc2c581a71e2219945ca8e9d1616248a0c2c6ef1d5a0c3c5ca40739ea63c44013836501f2001c2e883b30dc21a9c414882f152e200c7ba86650c66162c0d58589034e0da44308f611d4a0a340398e9b03aa00f42b081850bd607bc26f8ff68767009c1b280f9076505260a4815301fd0ece37786c91d5a0c3c72043af8022004c6c2879886fb0f4c50d41b3800e173c1b284dd14e6126c1be814703650df626e836a81f303e47884365800e1bfa08ecef508c503e601383d90cc6001c08e82b911121bbc1b285cf0dfe10f47c683af07660df407c84f79ea6271215cc401097d03e603f8f6d05ee0da437f83d90ac227bc2638041099213842a18cd91dea025c07c86a7105220bc53088030a72163c77688d5034e3af4442411d800e0d941ec80270cc6020403f85cf0bde17cc2b0855f03f61bbc4f784c700f6019417b84c90af6150466c8ef5012e0ae429f8543076603e43538829152e298429c88d50d92338c7ba88a511b213dc08e48d595ee25fa442c829152e1b246718f7511b204764a1811d0e450d96013866313de13745dd4007804e001c1b289d7110a2f1c52b8eda910b009c6b9836490cf163c402873715d10d960038f54846f0c445364007800e009c11b886709de145c28c85130d4e209c3fb888506ca04da442c5bd0c36295c7cb8c3686cb009c346836517e9219e70982368d0f0c347af80768b7f154c4644237804e2ae428180070b7a16fc78885530c9e186c43388d5046d16fe0038d8b0b7e1a343438f110aa6221255cc0271b9e009c0038ac10baa16f4353882f10060c441878ab8961f0fcc2634ab9998e1b9c743801115de004c00a863315710b861708e40867b193c30d881483130a9c5808c79192a32440c4833c95831a1c34680071b16205478848f5898211a40a78ef4902b154c77e85f102ea160a003c007004e205447a8bc71d7e295e52b868d17a5295e0fb865b0616285c66985f283332f1c32d830b0332295448dc2710cd523d60138d731029117e1ec889d08be27ba0e2c3d9038923767788ed0913b300c4644815800e3d523aec65b0dd11a2628c813784d2) (ReplayFast.packedGroup 6 0x1204731847e836717ec59341778d9e25e2090c3411c81038e0d9812100e6038c24986bf09020a1406c835e81c7129c0d981770eb6038c0fd86b51759038e071897e83f723040d980730d7212643ad86e703f6136a3adc75b0de23bda3adc07303661ae424c84850d8719b4460895518f225fa242c6e70dd6331c32d88f682ef129c0d9812100e6125c240847f07060dfc5d481770aa609f614286a282ef22145e083df02f209f2052c4810aa6186c351857f014a05dc242466d9302276c54389b0894f3c44090807303661afc2a9866d19de1a8c13588951eda01e447b427d87ea15f20d9c1b312fe255413e807305b21b0c3a2892315961e044018ef30de610cc35c84a717c11b0e13e812100e61bdc70d86b9094e1b0c78841b3836623023a2c4ab1a0506ce13e86f303651b0e2a9861b0afa15fc7a58cf288130acc36143418d9e1f7a13ec4091de610244aa82d912fe26444e289af120a232c449812100e61d6c4e980e30d7e1dec49184ad12d60dcc21b8f110aa60d04264811b1482061c13e879119de20d40b9826b03360a3449e82f718a509f63bf87af1b5e09f21a0c553086e1dec03987cf09e213d43a287e7103614d40af8941066e0d042be85f90cfa2c8c31f8d548e8b0dcc3e387d3100232dc23a873b019e18fc3a2477b85b2058405a829b19422b2c3e582fb05f21dec3c18a9d0fee1fac3c78bdd0642279412a8c7a9283406c229475b94721bc432c81ee88133d4c46080730242102445e8f450d9221a446c89491ff225144a0895106e610dc3638a63129e0cdc1a085530afa17e45b78841108621143d7881d0fd60e8459185350d061d6a45ecbb10de23104258475b84aa1d6a204c6c9128625240908a2908111d4e35181770afd05f61598d14824305f43a98121117a3bca090c75313223bcc3a989c5137625fc482889302fa148c03986f30dce18cc35c84a712d604844e98cc703dd22f624984811bfe1bcc65a47538ea605f42498b2c8ea73dd47a2875302fa01cc364894d19c622f44a286f30dce18cc6d98941094e2f4c45e4b2d8ea601cc5ea86f3165a1afa5e9c6f30d711d4e0be875317a61bdc03982af05621b244a58927121e020c6f7894097a72f4c4a14bd580e61ae25e9c2db12ea0a5c15786c512562f244c0860110fa25e23a9c17d00e61bdc35d458d900220b42c781871bbd05f65e98bd512fe05f4071c9d3135e255464182d9052e058405a8279153a0abc3c780e3127905f65ea89bb12fe3bdc5e980730d7e150c0be89228a87271424c84ad0f5505f64aa82d9138a274c4d7897f00e6328405a816105360bdc13c86ef0f021e0c54e863310061d3c3c78c2b01d20c840638043049a095c1478293127a1a840be826d034e06dc61f8543112a16343a9866e97ab2f4c5ea8d6117e20ac439786c9121d2fc64ba82af186d2f566b08bd300e61b244a1894b19c62e14397894117e2243a5e9cef710fa3c4247bc49711a2053c0a988f7098d2cb615786cc9617276c543c72f124923be7758711124523767758fb0902f1e5c21441fb8dd60c4412482f703f6198c75082631abe00447038ca1106d10a600c8b0b098d0dae06c8dca85d72b8c49440d392da363449f407389ee01cc1b58d8b01a62f2c5e985c11dee0bac2e1842912aa274c4b5893d132226bc21b837305b2095c3b884a508c2119c09780bb102e2f844e688010c6a206c34048179092322c0ce883488530dac6c58f11058f154c42486a304d609b43b940d397a601cc1b585c11dee0bac2e18d8b01a61bcc54182c71e221bcc3738dab062228ec124866310c23a1c13182e10022381c41b87d717aa1e2a069cf1117a601cc1b585c11dee0bac214896b0b8624f44c8837312aa0b643b880d308651dc64e98257135e248c75486e19b3e215a219c6e70cc607ba214cef706d61b244a189490d8e253c0fd80d308131cbc48741fb8dd61b9c5d38e4281a701cc35885c3056207ec33286e10cc61024069900683f701cc15885c30b82014c37781fb061e0c44654801101850ede7fd83a086d72f4c1b58ccb1ded0dae039877117a610a42e6836b1dee0edc4aa89bb127a40b44d789bb13a621bc14c8ae304ae0b647388781153a22a417b8a870f1e374437586ef0392215c3598665034e248c74c8b94876f3dd40398bd3085217347e686070d92249c14c8d9886d7137423c83b71b1e29cc0a3836a8853205c4b58bd313a601cc3b888ef135e10dc4c8895506e626ec48288930ba6071c16c84290e762e943ff880510022a5c54e87b30fd6206c0d58b87086619f410485670eb609f468c853488532f4c40b89d300e61dc464888ef0c6618d437789cd061e0c4446e8b9509c63a3c1ec844b072610a240bc8171ee92376715836a902f335c039877119223f9c30388ef0d9225044a4843711ba205c39d48dd8c6618d437386ef129e1ac418783111c8223741ec8b2c99af2f4c7e64c9180e61dc45e988c113a626ec4b589db13220dcc55687ff1c6e2a5c4d781ab179523be26e8bcb06d634ac67047719dee01cc5e98ccb16ca148c6d586f305ee1b9c47785cd0ee225544dd893d03de2b8c33188a88ee33dd47e686070d921dc449348ef8c6632444778f7499a700443cc48ef8c663d147e686070d9223ba665c07305d6380c24b80d901b611fc1c1837f196a32a424286b3061e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d8405b8a110dfa21f44c889c512fe224c4658905196626ec4e989db1dd6133c3d588cd0efe1f4c4008a8b1556031c0d3826918862afc1488923205a0a5c5a740b781a61a945b082b7031626444d789c512fe224c46589051376274c3d588c7139a22a413986351016206c643867f0cfa0954129842f016e13d42678b8f0e5a01641bb87750f760f242ee81e302de000c2c587dd0e4502de217863513ca30bc3ab8759016e133c6788aeb07c21f0c2ee8a4702de2822463c2c90d362e542a1c30d095909ce400877f0e961f1c58a8399137627144e989af120a224c4e68e2714062d6c19b893d164e0da42e689230a86355a0c5c0d30d4a2d840c58b71059209cc256880f0d371a6c13881131b6d12b60888b730d0d09ce1858f0d061a0054669418b81a6231c3528b610316269c80c89c105ce181c36c88410f8e375c652834512c612b415886bf0b9a2d1a0c5c18b0c0e09cc4208d61099a2dba343c07d0a32283434342738e66181c58a8b530e5e09cc4ad892d12260ebe25685cd11bd09ce26687d30f8e2c5422a8cf1196e34f4139418b931a26ac80b82e70316210436386d9139217e416488fd14320ebc33281f70d36044c71f4a1980fa14640888f5f16e60074506c3db059523f6185830d075d062e47e88c311162c543e387690fa620046eb872f187a33c465b833f068a247c4b382b1095a09a4184828f0d7e031c2e68473107e24e427a82990315231e3528b6112ea25ec17386c712f20b244fe8a0d108236c426488c70d3628c428c81110236286234dc66503ee1a6c2af8a6787b617da506c6c712f2181c58a87d3100235ac2b4892b066e2832164c5171ba20f6433189ed098e15ec63682c90be528364bb86a516c227f450686ef1ebe18cc332858914620da4088886114332dcc41b4a0d89de14645f88fdc8e7b162c39e8a0c93fb0c2c4fe4a0d8e7616246438377069123365c783790fce206c426886b05fe13ec3988d2f0e4921f63628a111302233c48489bd13aa133417386070db2210458a87c71e7e2e84546427385ce181c6d88a8d0e46211c139871901111e662bd8c6c82a3304c16740d382a2020403f87990d4a2d8406989db138a25fc4dd8eef07b2194451e887d09923424262807b02161f262af889c82a31e643528b610f921484466815102aa055c477c269051e2ffc14a47c98f321a945b080d313b627144bf89bb1dde09a443e88bb0992287c41a8bab18621f245b9487d9dd626bc4c888ef141a0ac443e896a81a71e6436280d28f93044472840d3938e26044c989b1137a13343978925056221f44b68373068a286453380d30f861f240c385c9148e1ec476a839f034e010c0ee487d895a34423ccc6a516c20b0c3788cc710fa13bc28c8a71172a00445778a3100263a1c3cc8e17141a2d943888c3690fb1bc416186eb061a21f45ca4c9987b23aec44e4c9180fa044426084c707e6304c2bd84ed05a604cc5828c8b07be006c0fe4c8b87b607e403b487d8de20b0c375887d1e1a0c3400880152029320e2a98cf498f3101c50a4bf18b9a2afc15786bf0dc6401c25681b705260a3413680dc96c318dc7aa469d855a3a7a204c5c9081118de5b086370a061a747fa895697ab173435c469d96c218dc2818cb880130d2c064800887f71a741fd869696cb2b1c703872f172918de31b84f696a30c3c3ae4a31802200545a8475d8de21d7231bcb610c6e25545b08637195a2d845188bd50c6e13bc28b851917e22d941588a29072a2e547d8830f0faa337478887b10aa62e1c677833710c23d8a61bc011002a004c3eb4b65856226ec5b285430d7d2fc65b0863714622f544d78893120a26444e988cb0ef6248a5f3c2b317cd2d460098836957f173470c4a3196c218dc4aa8cb916c22f5431b85170a321bc451885bb0d760ac455f4a3196c218dc37885190a2e2f542778bf10e2226445ca89bb12d6196c1a28ae90dd21f4411d82411e222a5c5a88a3097e31bc428c8517157d2d663788e1a957f26bc4918b9505b22afc32d8b5897ab18dc4bf47118b8e12b45d8463789de2f54364894512a2250c4a48ff9099e0b9c3888637121e28a446c88a519c6252c7e88841162a1f1c65b872297ab1b2446085170a321bc46c48e409403132426f8455196e080c5004bd38c1635e25b0c0e312a61b2407189d6942b008c50a4b31854e371a1b5c01706d5298e1878a62965b09b474d43dd8cba1bcc37385030ab2143437481571546169456a82410bee3bf41fa83dc964f0a6c6554b1b979e2cc250acbcf14292c160898b04957f0a6c64c4275805209d21b5c26d06d52a1e03e8fc694c719a46f245959952165252ac51b16c1133e2678abe875f00541d743658aa60d9222fc51708bd25062af8b1a81f73a5407d48f78a26395208bc309022d1fb627287ec91cb0194472469b8cca1a6a463ca55143d22162448fbe8f9f3a3c08d470d82ae3e42207c5511c490f861f0840e864b0f84192405b8446016a17dcd1f0695022e17d815d0e190226044808b06411ea605b84cf0f951d6e1f681b5061e3a0a324c4f502ba14ba2dfc63f1b7e162a26dc63d13c9083e4e88901118e26e42fd872280eb02c461e820f031a1ea403a42ff85fe192436e44a78c3616fa1afc72f05b236b44eb4341936625dc4d389c1137e06cc4b142858902380424341fb892e) (ReplayFast.packedGroup 6 0x210440d87e70d4a2d8400080df010e05f43e18a470fee03c469e817882fb1a945b080b704e600243f3881b108221340008087056603c427986dd05ee05f43ea88030b16069c134828c833728a44b5417d8d4a2d8404380f109e60bfc27d80df0aca34f40be88050f660734658846f06f20ddc39587350e8e1e8406780b1196e115c265834a82fb34f406f81c701e205e62798cb109f611bc5e782ff06f201bc395858b0ec61d1c0d88003019d03262ef8680810f170c0be896b12be2dbc36385f912ca154c34d85cf0afe30dc0cd86868003071c1808179016a0a6c0b080870f861f3452387f70e721e143ac8d3d000230ac07480c900961c74380858b02da2d3a043c17902c20a6c05a81c70aca021c3ea87d910061ce43ac82fa82f3249436588d71239021e3688a89038e159449180b50536058457b8b090992132c19b860302f220143a780e9010e012c2a2871f1bda31ec29282091dd105e613482af16ea162c0d3822d051a05e418283c88c070b04763430186021f0c52385268603170c29388050e9e1eac39784cd1bae2dbc36383370bf22e8c48e42fb95ee2c2407484cb0a8903c6514896c8013002402ac6a50e662d82004c80104e603c400480b706021cec2b2870f0c161f4c69e87c7151233c440087590f5e1da43f98055039a0a6412b8d2d09960bec0c78a0708ad063e38e87250092063c0e742fb90021dfc2b2875906961e8c59d8058839b28a4301405590021fcc696825705321f4c69e87c715121da42b28453196e1d6440582fb0e021c2c02a815d0e3a1d1c02480cf039a20fc1e6470f8fa634f43e38a8910021d2c05a829b02c22bdc6158b0901d2132c06487590e1e2ba456b84f3127d1c3e2a28d2d1889182e3e386d10fa634f4544892511a62434279860a8603200439d86a516c202dc13980090e1e20043e98a29060225b2387c1c710021d2c3e385650e1e02d414d816115ee2c2407484cb0eb21cec2a2c04b0a8a0d2a387c8010fa62494180c301196110d61b989dc85f71c043ce8c4505f610d45c0882080131a945b080b704e61c3c4d78565104624f400488011452404a004c8011a5a232c449874b0f8e248c46a8fd7016a058461584cb0eb22b5c004482390021d2c3d582b302fa1c444b547ab935e248c61580c704d20c24157828e8e1f03c43528b61016e09cc38787328e230dcc2c881a711f51c3e3e384cd196e1f4c69e8dd70e5e1c3c3528b611002159438887570eb21eac40583730b22069c15888fa901715946228d2d0fe728a449447ab90021d644868d2d0e7631123acc3770b111c463528b611002149e1578b0311f506b648f82c30de2331c3238e0681e31a945b0873304e603c405b81ad0a4e1f4c40545278f8e375c19b8ee11c8e0b062dd8c82835b09cc07880b70da21f1c4e98fd70b761d62078c6a516c202dc160880104e606b429380f1135616ec3788c408a4f274c388901281e320043e38dd7066e03c4514852681e316ec5d886f10e22331c35d87ab0d4215542ab873b0fae044c07847ab8b0215f463288550c4e3c34137810b05a906b63528b61016e0b043bf87c704e62a243d5874b035a274c49182c30de230ac66380c7172a0c243c9c11111dd06b640087c7099a1cbc6eb8cb7123e234c48683370b760b0c3788d2d1906331c48e8e07035a04e472f42c1858202dc40082730f261fcc5148fec8fe71f4c3f9880b945223723f9c5c30f8e375c19b8f051906391a3c9c273058202dc3bf87930f5726bc48b82e715951e4e36885c30f8e274c7eb8759866e320c78246d18e5e1b1449242c184e60b0405b46478a320c3437542c190020b040be8be70de2149e76b85888583149c1608b591355149e5ac89d285831cbc5ac891e84e702dc3528b6112ee191c13987911036210429386470eb224ac12b8681058228a44b9892b04ae1a0421a8b3d0aca24447f486d105c60b94173879313011d6679c89810eb225cc36889110cfa05f416046d182c20a6c455887112fe1d645b786c7095e2adc33f867d09a625e417b8253185e1a6c6e88139146109ce3528b61016e191c13986a516c225dc293c6350da109ce05b86a516c225dc139852713010c0606383008f272384438872d101a18642ed8ec28a4f09a438b8ec284e7191c4bf87590a4e09ca391c4d309a2177a293c97309ea13c417388010efe22ac47088710e4624443d5892b0532095c59e87931032149c6ca47ab82fa2ac2391c72305ce0a6c0b087931802177a3c9c67f0f260c82139c75912fe0b9c40089730e762564139892b167a208c38c8a291fd11d664bf85f90bfa25e42a9869b0b9e27f42568a3084e720043e9858b04e611ca3abc60d0e4710d42688d970cf9191e4bd897f0c8e1b144c046d191ae25e2323c2c30de2331c4fe8a310a321baa305c257099e1f1c3bf87d3100211bc696860b109e214440e87eb0cfe21ac59d872d101a1b2c30c460b86f213ec17f89e713ca32dc59d8c7a862b213440d87e7062a14ca304c15d0a650c5636e83150d010f86368872484e7031c13943c9860e3422191cc2b1a8e11ca180c58b04e7069c116c2691669062e31d816f0c16182412b8299162a1da4400856d045a2ab4323832306921e743d1873100b20c041728e7082df1fcc5a940d3969233ba01bc2530cfd00d601c8035006e2e3205bc0d30d4a)) (q (ReplayFast.packedGroup 6 0xe0c1bf8cb50de231340d48ca906162fa47af8b67039a09bc7698c3f092e06bc19688fb009e1acc64d4091800200bc28980910de2175424286b8835301fc505830d095a0c9a048c001005e144c071821f04d228d45ba81a90c6606b455e826501220b2445490210d8e0b8a048c51306121bac51a8b67012223ec35a8f8a84cb01fc64841ad800200bc28980e30352014451a863306123d7c375821f055e0a140d683ed0412036c65488a9068216ac79a857b0d6209940f08187204215ac3ee8526847b0c24375421f800200bc28980e31da6144c1848b751ebe0ee42aa8040839b010401e8486835f035415881af18c102de12f81b703bd00be05b802f1a3902de000802f01c602dc10f8ef3039a0d8c362866c839b00bc0008053039a1b0a10fc5150a221724157831f0d7d073624c8358818b2b44169402f800200bc24b80b70b8e1afc1b5826916ea39bc0e680c5047a226c1c1837f00822eac0c182cd04e6304c23e84bf187e0f7c1f78c9a818b09a424b85550aae307406281fa839b09a4000849705f622ec0fd8f1b018b031410f402f86d60004017898113620734585402f9e0a0dac05b8001005e0e1c3628abc870f00041b581cc85f709bc673428585f60abc134822d090e0a1414781b5098e0c1c5518113070d0bee157820905f6087a1becc2b12450bee157820905f50dae00081ad1e090b064bc86c712fd00be2a982c10c363d2c50b83a7098e131467d802e86270f141e183f7089102de05b80010dfa0c4c1b58497193a1b321b5c00106d6126405b86c286d70c4c02980b700020d6436143138dfa000405b80e30a2a14441578af91e0a06dc189847b0d790d8e24b80d50562292c5ec835981aa0ac4061c36b01850ce65328e82865b0abc5f2431f88f6185c189c29105261a84135826d062609041248a6700f10c560fe82d08603131c6b384c0816f02dc78242ff939a274c755893c85f7144428a847b14ca08b2171c9c902de24da139cc3302fe0a5211ec3c3065a2e2a10fc5110a2a3cda104c269060a30d2062c113039a036418280a9059e04c406240b7800202dc2af85611ee63dbc0898a851ed502de46b8001016e242c1044213847a077a104c8db1ee502de1ed80b70f32046c2628cfb021607dc2fb824913f6081611182f483db087c70a41cd84d2329c06a82b118c214445d58dca835b09a45ba82af117615840d688a1022603641838a85035f2a8c14841ad807a00fc14841a98932329c06a8b750a220244241419b87b213120c7c647011105f66e289d281e303c40b8c687011103c634d80131e1a12b2064c37d00d502de1ed836317e63d247c38c3e811f18941ac405780ce015a046c9d312d623fc4e6405780ca18b2011c583029615fa000c6a516c20004011899106123b0434d8dd1095a3a1a011c00103da264a000c0010d4a2d8405b8023138a0c24808869b1ba212b457740238d4a2d844e382690e2e2042000c0b70d4a2d8400086330046015c4d8808d13560b0c3788a39198e1464563408d8c6622c42a98269061233bc45d8c311049015e319863b18fa190c65789ab1352186c253857f142e17bc2f88ac7042604446458eb904e2324460281551f5901266638b9480471a945b080b7000218cc13980230092015c51a85170a320224161869b0d8e2722044ca65195209a45da403585ce18fc3c887e7108202245b786790cee183c30683190a5a1c1c01a8ccc80af1a945b084cd00ae1f1c3d7872f196e02340e688d2811b015c3e98d3d0c7a18fc319808d00aa11ca046c2e7176e057432481410fca1fbc53e8719011e2dba02bc6330fce21045b786770a5a01562778a34809318cc02489d305861bc451c8cc70a322e52024c6330c6a27342a98269061233bc45d8c311069008e3528b61016e008c36280f080471a945b080b70002276c46b8f268003000402a40099ade07f2000c0b700ae0004004884110361f9c139802306e601242668b6f0c9200d462a873b0e5e13c43ff880514c21ecc39b8a8919e217a46eb8cb708aa023423a80c90672033c30a87430e8e1c1c382872b040a06bc0b84049873224f463b818f13a5008e05b80570002002440d87e70f2209cc3528b6102fa1334324872f0092008c0d68a2912ce063e2dd88bc80471cbc26682e70eae12bc01140498fe62432011cd0b006a0a6412b87a90f961a041908023016214a461787070e4a2e3c2df871f06ee201c02487010ede06a20bec93d12d6066c2e08309124605f44e986f1198e1a24375417d861209a412b8b3d10ae17e416b8a2513e2044c0318855052a15fc18f854c80af02dc3528b6100ae15bc078c9db010f09a43638717139d015e1398001001202dc3528b61109a021c585805709e61b1436e8eef13a6248c17b85530c36129c50b8323172a031c3c9408781e21b140cd4057909a206c3f3879100ae021c4ed893f124a0b9c62f40879036342c42687e70f2213cc36284fb05fe21ac18a84cf112624f44658923085e177c61782e310ad015e07886c51a16159406f87f301e20a6459e825709e61b2c27d82ff10d61a04267842f006a01bc398880d0c32015c59d877d031d000605b80010732021c2588179855e305a043c6a516c20acc04383730e22201439b8475018e0e5a064c4370191021e3528b6104d21c5c782400184e602dc0e38009109a) (ReplayFast.packedGroup 6 0x249a19cc18f19d20abc0d186f10d6a0a5c132817105d63e9408d84c905ce3f44420877f04ee1b246ad42eb89f2063c0b882f10de2119c0158cdb19de131c2f385e30bda1bbc112830f04cd08e6017826519d2063c0b886f10de619e435f833909de145c37186df0e0a0e5411c8d2b08b618bc262877300c609b46e5423985e2068c430877304da372c14680c7013a11a4264812f13c608e42fc8b6f108221143f58b4d0fa61dfc49a8b6b08ee0dcc17589608673063c378802f02e2099433c86bf19d21bcc19c82131a4a01a4032844b17ea0e4c7c6877304da33bc6e58ba901ae179c55c8ca88427063c378817104ca19e435f821306733e9422d811a8427063c378817104ca19e4028875b0de63494034806508962fd41c98f8d0672084c7528d0500ed0ce6188830f067119e62e9870500e509960c781710de2129415886bf0ba601cc28b85190dc61b7c43b9007199206dc33c812e82e30c2434d82fb1ba205c2017c6dd005e3c4210ecd25033e078410e8584805f0c24134826502263d7c51285170cd600ba385c18f094a0ac435f8d8b08c2119c05d826500e6145c28c86e3096e0e548038b071725099618482648dbb063c37986f1115218a436e84a505621afc2e9814b08c2119c26480bb16de21044218801103a1c2c0398a3511f618cc0d3858b1bf51c2e28b85190dc612dc1ca900707da06dc03c828d0d420cd236ec18f0de21b7415787051e2228d4184826911360c9c81847058a2e14643719007036e0a4c146826d116d1b7617388a920421b1c48e893705362f22368c5170a320052343c69b05f61a1c3618b948d9b0ca47d246c38a2e198c1ec81c5098e157c26c412d80220054014412982ce04b4094468780fe1a1a29ac4370fca206466185330a6a2c8c27a87228d6f154c71c468989f201a419388171a723ef401544f99a6a04bc27c42138dde01cc1098dd10842131c3cb8d3884270ce45b382128cf307ac12d824a8cef02ec2334085894233e41ad8e3909c6021422483bc8ce3145c33b418f831e2e9c3388647061237440444671831e2e9c33886eb1ba219de28c8f408ce32e9c18888ad0dce01cc33186bb00220a0467e8d388cdb34ac2f98d2b0aea17da0c7c18f0a2e1bac1848f108cbf12946ce462581123d020c7c625031e3c42321c575029518966c38c470c4a3e6231bc35518ca1adc015462d9bee0b42312c07d04922d9c12186190dd6144c3508e048c330dfc788461789422f5230ac5171549182e314814a80bb16bc02e44ed8cc238320eac65f03a9125e1c7827287ab06ec1578b6d17c50c5633085f6850b131c25f812b07a900fe00084ed007e1464186811117de36ac0d9826f092e0b3a0d9c111061a146403e84c1092e15ec18a403f89da000401f85af0de20b0c663805d8caa29e201fc4ed00020a141348309036600fc00c811300ba0b3c28b80890d3615320d9c3090aba2b740e08e7d11f63f542cf403f89da0c241348001007e06cc28b80891cfe1acc732403f89da000401f8517011219a403c86038386156c2cf45e98036004c1c78669162517562fd8aff1ad21a0a1e4c55d04de004c786866907910f3e3348079070222d20d9c0010b6a16a4142805d09da173c0d9855b15fa01ec3638b9483670a1402e800109da173c1e78015158e2b54518880f186e0074319865d03661f7a1e7c00100f630fc1f7405d800213b42e780170226287c00884c707b20f3c02e45cf861638c2226c9731fd225ea1dcc93d0ee225aa01fc28509da00042e7855b0ab2154457e801d104a010401f8029106e01e403d880f0b4618cc0d987d7077211341e083f90891173e1fb838908ea38c400a43898cce0e242ce428589da36ac00085030de62a9414245ab80b61a622a6c1fd1826344a2a2c6fd0d75149e11f837e863f044c18f8e2e8a4b07f41ef44ff80fa01dc138800889f7195c009436787fa0d9a279c46f131912f625e83348013002416a44ed80023e545ba42ff85fe26ea265c111060112b644683db111111ee089847b143d0dd61ba8700892f304c26041fd80ce304202ec57b09da07f409a805c890b0f6432f8a3c88f72c3c5bf43b18762076a23ac273154628ec2cf4457818a2c1220bc2490ce10fde01f80410b410fbe1c489e8839b005400981cc810726044b6893f124a020c4de43c98b3e06fc0bd903f14f10ee650f84bf1eae01040148417078109ce2d08b670b39038e2cf84250b41000600082730a06038c1848daa850b0c341858088845b0a14654822c850b0abc104421b84de297c16682d5043640d2139cf0500020a1427f827301c50e9e3628922870f031402e826f00f105be4dd89d302de24f21c1c5550aae01e21bfc27115690dae14a806305a90d8e37b8a8286b3006c632432d8c36154c50b402f84d22dd41328555022600bc71742858d4a18dc00082850a020cb425c84df04d23dac6b743418aa607c46bb85f4865b0cb4782422d84d20abc1168aa3051d0cb61348001050a140445d8f6b16ea2e742b09048863f0c14062802f87be35bc01742e3843e15f41fa806a8593181c57242859e0a09ce13488bb05f63dcc0898f5f1f42131a132ced304d22dd42aa8882843f1604110857c835b06a40888f5f16e601da0d4c07d00fe2832048c2b3182d00be03382f480030004017851301c6024424b8f8b0902))) (q (q (ReplayFast.packedGroup 6 0x7a62fd890280870804021418f8a2e146456a4043808609d2094c55b07de0052021c1290086145c28c85e9031e04bc25b81e90506004417942838616246c03c41e98caa156c38686d1150207a412e868d0496052c2cd8334831f146428b85e90252010c2d985a70052063c1418bc70022203c63a8b951e521f7a141c07904e20c7a021c04304e9099e18586ff1cc9063e2ad8b74825304a41338d2b0506145c28c818f09f63cb432a827314f222d4714807902263932133c55106aa3b4c13386a28507173c7d28d2b05020b2a0c7c129066e00a428b851919020f2479682730ab615440c78e2f207504a609482748503156c1c442758b9e28d418482690cce3ddc044426784e20fda094c0290a2e146428180430caa04a453c86e3047211a423084b504d2070c8044265888e1a6211cc12f09c612e40f4825d088e16ac168421d8a32145c2a8821f0b0207ec13981a10da228fc080c1b90b59010e28185190a2e00a4044802f8dfe0402014c043005e16d443980290ab2197450782830b3d00a67888043094200bc2da86b90de639ac764821d047200a43338a34805311ec132834d00520104189426588c2138c13a844907020ef211cc21d005e3b2402184a10b6a1ae428b85190dc61b7c53c83cf04e2044c3358eb508c1010e01780430a26290c6ae838d071608e41328a0f05122fba132cba907be0c040338cd8847300bc2898d5d07160e342468ec9043a11ec60e421d805e0806507865d0ab20bec34d82710d8622343688a0c83f7145c28c8496831f138c7148629029609ca0c1c1b90b4505fe0af831a82532f4453c40d98ab60e3a042c15f185d017632a8a38808700bc0bf80430ab219745078cef16ea22341ed8c2310b22d44097862f0f4d010e017817f00860ac4157805d0aa216a4677863707ed0176021802f00ba34ac04280d90a2e1464796812900ce138c7268cc915da1ad4080412986c238a451586d081b334ac3668fa50ab60a1475086a30dd60a0c35985a0810b34ac017817f16ea156c7148fa509c6145c28c8e2f00c701e4044405d855e0ac4017817f1796018c04286b50c2a040406c84ef0a321b440088e07158e31d461b880f00ba04a206cc02f0202185469286eb00d201944ff4085805e05fc0d1846108ce00ac2718cdb04da027404285170a320044046c30f1f51021600c83010852020451c820104ce18a47a34063856200bc184826900c61ad430a864702020222031c461005619ac7af4043805e05fc021805100c615442d48cef07ee1aec1aa821d18c9018e01780431bb205fc0428d2b011a116c75a84bf19c227b403181831e5a1aec13986e318950236698860b0d7d02160178043010a01446ec817f011a036428b851903061aec37186df200e070c6608c9e8307146428b84ef0b6e16bc35881010da2381c5638c75186e203c00881298fd20072080c30f1cc90366017817f1cd2036435d86f10c52040413382f102523492021c02f094a341c021417f84d628b2094c2011e3d04060dd8e8281b300bc35886150dd61b9c7508263062207bc0088772811b00bc35f8467005609b4677809d0b2e0a42042c30916ea09a42ae828f1cfe018c0044043805e12946988db50d7e22a4314814b08c2010c6108182808700bc1848b7504d219ac2c986ee805f063c378802f0a26329c2468a4301b2036c0218e2103f639b41318ca919ca33a45f48243115218cc3448cf7005627c40b784c9066e0b5c81086d910822c545194043805e144c6ae848d173e0c245ba8331201d00be0c786f10de600bc2508e6d010a02340b88043052e0ac43598e6f020204a44f78dd109920bdc4f1817f035724f44dd8bf912a905fe1738fd1108e1c64364831b1292058448741299ae20c4a080c0431cde063c35982b10de61bc401780851cda023467481a3094200ac17583c30032306a021c18f0de61bc401780851cda0234674817109421afc02185170a321b8c36f8129200e04040bf834d029601e42fc8cef0bc6332426489e30306052c2fc82e716de21044238b150e3206ac4d28fab1232215c499417f88ce00ac136809d051d04060bf834d077601e405d810082ff118423384e310f602ec2af8274810b128442f85c106b639bc57d8084811b00bc11c82b1011a0d340bf8f10830724f44dd8ae312a905fe1848b7504d2158c0c1817f06d508e60c786f10c5200bc73684a10d7e052c23080430dc6084e78a8f10811b034c01784a10055010e0398a3516ea23ec0bf8dc8805f063c37886f3005e27144c8896b06e6010c3438ce912aa02342a9870b19de0b6441a83b906aa21241578704811b00bc0c780430d0e2554379899112d627141b986f104ca023415787050425023616c83b88087063c379802f135e1bc44e9896b086e27144c88373139a2f84046902f0c6a20044548337174a206c385804318ee24f42e182af043b1c1410e402f831e1bc4379802f02e233a411c85530e161a8c67782c7055e1acc140863718ca374403c8ea510c600743c587b9104a0cdc170843704ae1b8464442c7847200bc2a98cef19d2063c0b882c70dc61b7c4538894858f154c6778ce902e20b1c1aa8772847300bc674818f02e208e415786b503460bc419c85170a321b7c43b8cc9099204bc271887b0d42157c714877308ce004404e8c0b0bf21b245b7894b1db2) (ReplayFast.packedGroup 6 0xf6c30f8c97165a01da165c18f0016007432782c7829e1bba146c0290016063c02189c50d4e20c43f5882f100620a454e827512aa26bc003864f051a26ec2a9861b094e2b7c2bf85f1172a39ec42a428d92d60dcc46589050cea176c36d873b0b1e069c119828d172a10144f7864b0992204c324806e851b2c040c3902d04be076c0ec82ad00a109d6005801d16d108062a9821e8333198c1ec8a3d0d85063e0cc801d0016010c01486ff0402198c146818f0dd61f3c0a98dea831f06644fb8029008600740c781990dfe002c100866304ea18cc16386c90d4e20bc401900a858f007401486ff0866002a146c18f0332002c7bc820084eb2f0c5774201805200745dd41998016063c0cc866301e10666014801d0dfe0c24376418f8052007400580e18cca2eea00ec0290016080400e81991ea9029614c832080af1a6c044401d803a0cdc00585170a06010c289851909de015c0c780a5120a232c4d7896b13222e544aa837317be089c569829d05b22944417808b01321ec41ce839f085a03845db418f814a271200ec00b0a2e140c100864f008600a400382750a261464277801d031d09d6272812f09c612dc601844704e717cc1088698840300a4281800b04022f1c12dc6ff174d080601485030dfe010c28c851709de002c02b827304ea096c26482011d9a1c4c7e642758a26140c021800b00ae1a9c41787b109de0cdc3488b8684e72e9c61b425b8016010c289805709de063e35386910d0903ae30e8e4080af146428b851309de007634d818e8017015c021801d09ba12fc38188851e2200a402b801d09ba29cc25f811104d228d418484211f7a2d9c146800b052a0ad4075849f08c508e609781c5861207120a6c0290dfe08f200ecf11003a04bc0a6830900ae07161348a351ade196c32c819d822202220a6c0290dfe0c2402b86ea803b007478840638aae06742bf401d803a015c25f8063098204442cc8a1f146a1964076401d80c6010c02b84bf0e061304014801d090e05340e28ca8803b3c44021802900c6015c25f84c1143e04442cc801d002607162108bba80c7018c02b84bf01022f0403e8de103a1018e01486ff00ae12fc0408bc100fa074418586ea80af00a475f8057008600a4003850300c604bc10184c90a2613bc11c8227038a0b1c35342398a32145c09b41c58a06145c32d830b0471063e5778e8710ca30da031c0631e2104de368801101db004c17940a58d221a9a031c5190a2e03b46408eb51c5e02941aa8ed300c502960858057008600a400385130a06146428b830904d204dc00580890dbe0294223818f00d5029619b835103fa02943e2418f84ba0fec34c86e3040a15c2076c5030a2600a42348461096a03b407b8396814b09bc00981f31e1a0b3202bcf1100ae12e40978517014a3c3479940a58086144c28b8395014a015c25b8b070a06146400e82830021015e02185130a0602940e28029031e362c1aa8eb500ae146428b86ff04b5015e5fb801d00ae155c3a9425b814e028c753418f838a02942348f230a2e063c00d855707be1a8c1fa881e831f029423485130052140c23084b5017602fc07681c51e46010c08e801d031e155417185d7061e1a720e2c0a50a06146428b8513008607146c58c8106aa0d7475a8e2f021601ac00e826f033a004c0f98f0d0aae15fc10282cc803b1f7c00e882510721f5c3cd87fd106904764e589d113ae17f408e41c5814a11a428980290a06118425a80bb00863b4c0e2818f178d071676984690a2600a42818461096a02ec07a80bf01ee010c28b83950a320c2c03c8383066a0f4417186ff00d6175c374819f04b62d9c0eb418f8a32145c28986d115de063c74340a59e2200a402181c5014a18cc289850311520474353882f103a200c62d86c717c1071628c85170a261c341858f0d178e2bbc7438011031f37e461b40a5814a1ba208ec969131e272c4d689d111fe270a052c0290a061bfa021c0430a26063c5f781c50f9e047413a82730b4e0cf422d80a484eb010c0c7811d0ab2117c2898bef038a1f3c32e8fa504ea13946018efd06221652144c9af19d6255213ac8f517dd0476021818f038a144c08e827309ba07ea139cbef0ab227bc26088f5029e0b2c23a411d831e010c2898bef038a1f3c7d281fb09ba3e9c539848902a604720e2c65d0ab2144c2e781c51416165210ec10f0601063e78880430a2609d2021c289008613742818a7313de046c5f7814f071e2a8c5864043851219742ac818f043a010c272836503f62274796827280870a24021821d17de1f3c32e855913de23d41c782738596167210ec289141e19742ac80430a2e146443d821d114e0e3c72282cb014211a20c7c2890ab2010c0c78bef0f9e07ec22f838f161a0c4455141fb8cba0b820c7c2890cba156428b8519031e09cc18d860303f50c6e32e855906360f6c1c78b0d154608fc007868d0be10c6e2ac8315118a090400742738a2e14642f482890ab2197443d818f008600a4139838f00320f6c5a584ac84e71764139431392760a461488ac885d7156c2ae807685c300a45dd42cb8af2052a163c8310fd627dc61088ed1126232c4d789910a5e14b4324815f0862315a148ca9d18423be44dd40d98cd206e42cf80d90b45087628b85190bd2154410e835503f50a260218f108403274c4d7871312d5)) (q (ReplayFast.packedGroup 6 0x122c5b140ed9eaa1a9c414883101da2a743f585391842224c48288cb135e26ec4aa899110560a8c17c876509e20b7c29840f18146034c01482f7064a03b641987190a72308414440d3811a138c09784e50146005c014800b003a001c069862700c6087c0fd855517f5034e00584a3011a138c27280a3011e005c014801d000e31c406989f506221bbc37586550d160c7c18940d3887e0f1c0268312814f0b1c26340a3802e007411c808c811f007400b865b157102360a680178052002c00e8007011e145c28c8011002e023400e812f04ba002c1ad865b061e034c0e185a304960e9410b8698800f16c4003408d8a2e146404780110016005c75a80a3014e00a470780a0802f023c04685170a32004400c801701da0a0c78840ed803a002c2de865b0032005c0768469017a3c8c31383df0b0a01a42208e79034102de0e1883a811b007428b8519011e0044046812f04ba005c00c865b001600a40fd80d304da0c3c05085b11cfe070c05b82c5056a092c233802d0761028618780f2811b023c28b8519002211a404e80a1011a034a076c019022638bc138830b0a4a0b3a05bc6550b62168a047c5190a2e002c014808f066e0d6c7b8800b011e0d3400e865b00f202dc097825d03ce0c3c80f40b7811e002c1a680790a2602dc45b80e1861e06f41358294816f023c005834d00f232042518cc9003a196c28b830b03e606f410d408f8a32145c04786d101d9023e28b801d001602dc2de83831c721604047821f094604bc2348cdb1bee13141ef801b0342145c097846919b613141ef801b003a03840ff865b061e0fc2070ccdb144902de005801d01c212dc0788029000e144c097810f1eaa097432d8291061e02dc0db83f1116e00b40f38217024a076c03c86990d420eb419a40b7855a013405b40f1831e03c2087c13701c103ce09282a881e3074441d81bf00f1038600e8517001600a42308da1033a11a425180651bee049c26283df003628940ff8f550cb60c3c1f88290803b0384281800b14e6126c00e809f1a7d007600e80e10a0629cc0058d3309ba27bc08d80f1005203cc19b810f00ee33a400e410f80263f22079c2e301c103c603e8665022a01e42b0816481c303cc078801d005203840878bba81c300a407980e100390cbe3328ab8863f01345be40f18052002c078835b069a0cdc00e8ce91f91096e28c85170ac2004c332887a833333a403c40f18332007407980f104b6043e3318011021e131c2f38cee83f7128c33b40f1803a03cc07882f3005207ec12d8f41033218cc18f836910c233a403b431f863e0c963538f54863f20bc401858909ed066601480f3177503c600e80f304b6066407842f380fe0f6469c425b803a00a4070411580fa1a6c08a40f3805203cc00e825b0ce105960338065111218c41ed8fda824b0c3c75140f38a32145c02b801d8016007426e8503093629cc69984bf0c520bcc5e0814b00fe10f420e8547078a04940b280f31a7d0bce00e82e388f2002a170cea50529007600e8f10858f10741978300829b0534005428d864e0b1a109c06707a201dc08a414d88da349a0a3c30d022235ba00ec14d1e22007409bc3091e290076788801d00160d6c2348cbd0946336c262814700521bfc09b41478a32145c00586d1002206741ef413780160d6c185813704861ba209bc37f028d00760148ebf0a32145c09b801d0dca084c00e82430dca18641468337159222a454b856916e2389a146c28d1e210b362068324851b0074121800b0dca051e23084690946336c316401d8a32145c0a3801d0da200440098120850b0fa41f1852c84eb16e40dc83cf0aba167a132c6cf12a907461c08334803b00a4187801c833b019c6f841478a32145c0a38088831f156c2ae8078828f00a4060c30b003b1bfc374400b803a00a47aa801d001600a434d81990087150c536401d803a002c0c780430c9e1f6a021c0c1001600740c784dd023629cc021814700e606742e8810f0c46018c03b419d808600740a38073001603042a9818f09ba12fc4f78a731dea34fc24f819d0cca17845ca8e411c0e15fc57882a3030e21d4414419d831e007426e84bf028e29cc060800b13de0f4c08d819d1ec2154c1d98d770212339403c419d8aa62e541d98d770212339441a4147803a063c00584dd13de29cc34d819c818300740c7800b09ba27bc25f83d3018229cc0e881470a8e127c08d8fa51a4d074600e818f09ba09940e8800a84cb063c00584dd13de015a0c7c18f04ea010c01480070016193c00e828d050a2fa43e782cd072209940a98852859b193c4f783d909ca04bc47b8c03083209ca132c00b003a193c5f4804304ca2342142c00b031e193c00e82850ddd0b2e08d84bf09820f4c0828c031f810a16005818f0c9e010c014800704ea0a341888284851b154c30d84a715be15fc2f8869902ea097c42a4285851a002c00e818f04ea010c16586a7105220bc53e87b1059a27bc1ec828509920e4c7c6842b13ee3dd4364894506e6241c5b7856707390b360c78275008600a4003800b003a193c0e884e5025e300c64b8d430016193c00e82650ddd074608d8fa503a109963e7823b1f4a23d427284e318060992165c28d031e09d40218f52851b010c4e2896b13220dcc353882f10060a340c78043138a163c16581a70016007432784c71a6a) (ReplayFast.packedGroup 6 0x9c42a680c4802f144c00185190a2e17a400b8313061609a40e18b750ab63aba00bc5b301b1000e001802f001600fc00b8084805f002c00086690069005e0018017001600fc4a786c91399005e001800b0002144c28b8519007e015c33484ef002e16d402f8bf103860c3c2cf85a30d420da473f82950562031c031802f08e1018e3648990805f1f443ec8a970e7200bc364837c80bf16d433484ef128a252c2fd8bf11ab6249c2b5829904ae1fc43fd87f70ede07240d38062802f005c4fb88a900be01d457f86c9137501d654b88190d9228bc59182571279017e4a4894b124e10dc2ea40578016000c01f8898806b16a400ec5511bf9005e2db80d88007002c2898057003a272c4d68b6106160adc4e889c30c6a002c4be84ef0a26263c2678227171e005c00180350646248413480750d4603441c14035818e01d200bc7d10ffe02f2001c9d1137217ec4e186351202223c54b8809041e181458c800300b21cb43dd877503c6005a00ec51300ae00741cc800b09de017c01a898d13922b4c41387f70d9e11cc4a880c7061601d6134807480e331ec38383e50a5900d6289803500e202844c54071806a015c00580711fd613bc3538829104e20c453087f70fd62a242378d3d11da13bc3fb8473044e02344df894f053a0b641bc877b011629440588bb6811b1b1c785407182ee250a01ac00b09de144c35388310fd620bc40e882914c22a4c02b822700e225e44d4898b137e33c414e89a9117e221c47889cd0a5a192401a84af185d01d635183830a4e0a52038c51305de002c289805709de00741cc805f0d4e209c3fb84ef08e6031c14e82690d460e0c08980c501520b5c6a4405f844e017c04286a710621fac47688270fee20bc4018829153a298454b807112f2221c45f89a9131626d44df894f160233c414e82d900ea2942038c6a710621fac476882f100620744148a97011a01c4367894a80e31a9c417880310522a745308a97104e17ec0498b17140618147058071115e25145bc829d18d101c60c687f71a7a2e847f586cf18f625343af81b11411017e35388310fd623b441387f7105e200c4148a9d14c22a5c113830b00e225ec461888b135626344e489b7138213cc6788c3d08e6294c14e86051efa2c6c063805f123e1a7449c4071856e1a9c41887eb11da20a45308a970db6028c4bc8887135226d40388cf117a630f41f040a38d4e20c43f588ed104e1fdc4178803103a20a454b808d0146261c4d980bd88e6282406381a7175d028e35388310fd620bc4018829152e17ec58b86051632382c19f80a3131226145608b5b03d2324c21787250f4a0dea051c093031a1a9c4148a970bf6382c58c8605162e0adc41387f71012298469e846f08e62de43998cf107961c9406687510f6e11640f18639002d02364b9896f12ea25dc14e85fb16a6024c7048635031a1cf202bc26715b6099c334801d0016144c02b81c3081d015e02b808593921b3c4a8405789de1a9c41887eb11da19a402b808d0d4e20cc38c88270fee20a454e8a61044e021444388bf131626d44a78b0119e211bc14e82d9031a065461e87250e0e325452889e501620dd2042c6a7104e1fdc11380850b7206e42d1836908de02863678944810b20cc38c882f103a20a454e829d010a220445c894b1266133c64a82dd031230bc31c8c5c810b024c3678d5a80af1a9c419871910621fac4148a97044e21c4455897312f225d44a180570c0a0a7464a852f010a14b2047c5b90305017e0c9827b08a2017a046c8270fee20a454b8985005e16e40dc806388de0da42d140578d4e209c3fb8829152e19a41cc8871115625bc4bc8975053a3824501854b012606346f6892b069209d46f3879c805f26a44d28a0312610076005851309de00740178b610d4e209c3fb8b288053085c0ff401d8a32145c28984ef061603043348b67023a3c2414e8269052a3b0435580c71681005e2ee82cd0ad1002e005801d002e140c37a8444802f007400b864f00ae295c00b802900160074003805700c6023c046864f025e139460180a1192e350a050c43f07b209ca047c01713de018c02b801d0c9e0b2c5ca8f61002e015c046c01d038a3122031c057003a2dec00b4057802e007402b8063025e12dc472405780ae19c2031c017174e1464005801d002e018c1a680a302d2015c178808d0142023c0cc40a18052002c00e80170a32018c1a680a306ae193c601806b1f3e0ed47e5807908ca1a8404e80a08147383c3f68ac500f102361ab868f04ba3e7c03580790fda05a404740638a32145c014800b003a001c00b864f00ae018c272812f04b60d9425b8c031b8623942f98bc714ca2e5409681750422076c130406380ae00a428c8517011a018c5d3801680c7015c01485190a2e018c046c0eb178d018e371801d00ae0bc428c800b002e0d5c3278063011a300c0358f9f03d63f2c112855307e2068a047c10919a9023600b805708d23c8c05e83db0331018e347825d1f3e0af4035869300f1015e28c851700ae005e7888063002e00740468fbd047212fa046c0171469018e051808f002e00a4005801d000e0234272812f09c6034c3138063043e16142aa821917f603b432c843f0d3103b610e89f481a7034c046812f0406138c27284c90146023c00b801d0cea002c1cc802901e21bbc32c89f501da)))) (q (q (q (ReplayFast.packedGroup 6 0x296415581a706d211cc01680c705c1005e197802f128625544a2894d1c8200d47568633053a1a9c4178803103a20cc38c88270fee20a45308e410272236445288690246294c00b860d0daa007201ac6a7104e1fdc417880311b2229436d82f70dde18cc3328e410272294c2c582310ed500be5f7830f005d007e00185031536214c248853f02360e42009cebf0026308401a40118006140c37580071d42098c00840138026000c281823c802700d400f801300ba00e4364894e8073000c01c803a8093000c2818541175900e6281811100e200a2009cf11006a004c01c805d137e0a7400589791316000c37a89c90d4e209c3fb882f100620a454e88f9110e101428185230db6018c303860f0c1a376c54887290e4a1e8438a8a35009218cc3ac834a80c71a9c4178803103a01fc0018503061228d41348f5f0c66162c59e81a7126e23ec14a82ad01b9012657480491705017636380348093050c27e40398026199c00185031469004e00186f5003e140c01c866f0026022201cc01f0112000c281830d1ebe0bac5ba4035803e000c281803900922a54373803500520c244484049803e00e402e80070092018a02ec0030a0618540f786e68073007c00185030dea0174031803b051a2e5401c80718006140c1848a3508421094127900480c7273413289d3139a271431a800b0d4e20bc401858b034e20744148a61132225fc52c83771e12232c44989050006140c1848a3504d223ec7af866f064e0a5420d80dd055a12a4077893d02fa151c69685ff1401017602e8f1080bf000c28186ef05ee2554007893d054e2a3a02ec01f0006140c51a82690cce2e5408881471435007e0018503003e0c3c37540599e322a5202bc6690dcd007e00f8ebe8077000c28184c1014e14fc23f401f803e3c4201cc95505b200e200fc0030016007c2818ab9048627c416b80391b9a1b1c4bc81e5123900e60018dcd001625fc6d68922803f3c4400185031572091c1218633061e007c37a826913e223ec14a82d505ae0a5c0638103150e3afc00580391d82002c01d82270d562d0c414882f104e20cc53088030fee1c64544901108e6026c36388f9205224dc09f8d2d13cd00ee3638978807325fc4828991112627144e9893d0d5620bc413883314b2200c3fb871901360de41bb858b08e636a4631401f8006140c73440078a322f0a001c00b0006001c00f80010072197402b8c4f005e002c00083850075015e00f80030016000401c805d000e01062ac802f07b2302415c81d48077002c00085510b520a040718a4119de05ca01cc01f001600fc788401180220c0469c801104260f7a01ac153029e029c42940298022073200fc029003e000c01a86631ba21b9c37f83d90cc6002c17989ef098e15ec0848c031c7900d60018007003e00a401887cf04c60c4460740318dde36ec375402f97de19742ac831115a900b608d8ca310c100a600f800700060c246e881ad0111007e788800b000e000c51a83090dd61bfc32c80890366044400d8300803b177c18c40179a162a2433f867d07ca177a009c30d0ddd003e0dd85ac800f002c00780070001003e001830f0dd61bbc32d86fe800f39a4001c00b0a2e146400186d114ca00440098041000e000401f8b0d0241001e00185170a32001c5778bc700261b44008803b003e00c456385131d0e002c51884ef011239042678ad3053a0b644148827106220cc0458dad14c22a743fb87eb0e3209e4239846f01620de45db80cf05f21d0c6de8070800f000c36885190a2e00440098a6500822c343ef80890d9e3902001c003000e002c0008017001e1d742ac86650d36146428b85130386337c2cf85a90b6a1acc1c78cef1cfe0f6c6e181651e9231b45cc4017801600042ac86650a32145c2898245048211d458685f70b6a3772003c51300061a6c55d800b0a26001c001869b16c21a9c00584ef0a26089c001869b000e2d8401684f7003a209c4188833002e1fdc3f5871900720da41bc8473018e03844768029005e089c14e835f192a2eda017c69b1d9a26ba00ec6a712923fe441588d9114a20a44138831002e29843fb87eb06f211542398649003900b600580030d362262014c6a7104e1fdc04b8cc500f22b3c19b8860803b33145db40078a26000c33285190a2e156400380b703860c6c2cf40078006156400585130d3613bc37f800f048a3bf458685f906d2005c353898f12a6275c23782db17fa2fb2001c5170016000c32d800700021d7437885af048a08ec55085a307f60ea456c40079e223afc289800705de262a003cad3001613bc0018675058200741cc82271052209c4188a610fee1fac23784731a7a23b43998007099a375c296852f050a101c21d813b0f79001e0038003001613bc33a82c11052298454488270fee11bc69e88310fd623b43998473018e0da454b801d0732089c4e689c5099e0de401689bb0a2e00a4185826901c200bc14a8079047e0d3c25e82d4805b2c6430280590e0e1f044f2843b0c1100a60178382803b3afc00384ef0a262b4c41387f71e3a1b1c7d782ee800f000c32d80070b4e007200bc8270fee11bc55d40078006145c00b80070cae0f3c00c802f0052070c1878ffc8053195c32d825f0372023c01681db075a0c3c1f880290d3100b632d802d034a092c11086e30d2d00be00c800b0226) (ReplayFast.packedGroup 6 0x9b403b4097812e01da068c55313422dd444f40cf913e2682005c1091346042409f800b0c3617e40678a291342024c4ca8013125e257412b8b6f15662c8a067c13f0016186c08480130bf226845b782e71082211c3e38719089a2bdc48a400b9aee154c00586a3091a09ac13688a306aa29a2005c0cf01a204fc311855316ea1a8c674826d00ee0d5463286b10016198c2f08395160d002e00586e907ae3a82067cd770aa61a8c67488a304da033a068c5c101a104fe379808f827e2e9c188808e827f1bcc37586e90cca03aa031c063136104b66778ce900ed049e31d89af132215bc4b541098006017c77b40a9821201da02fc05f025a00fa02fc1271aee042c311805f09be14142808085098a0f6c07080b680bf000c0548ecb025a02a400185f905ce1b144d8806300bd04ee36286d900c61cca09bcb731d1628f2096cd770216188c09640a98c36049c6bb810b0c46154c4e989af13ae02a44bf812d825e13141ed80e10e2d02a6277810b025a09a409b8a8503360a744c884c902662e243578713018e0cdc4b580a903e904de0858269016e02146028307026a0b542f2809c825b2dcc0fc8e8b0bee107c5d541279aee042c0938b73014204d4261812b87b22eaa093cd77021629d407086230146049c03b805b0266115a093c0a307b2131c095811300d60d4c03b40e184de0382061c0d50562014c06140ff81aa00aa07ecd2b0c5e37d42f740bf851e03fc07e8149017e059a049c0931c8d01e6158849918de27841c6812702ae01e435081ae824f22840934079893227841c68c6f02ae06bc51d826b04da01e2093ce8108fa2b7206cc1210942014424685b701b1049625282b31b69036615781bb1ab22b8406c8219034904861578db4823b04540018f0482370c34042411598322682087c1ab13a504161d389248207198c332808481f70dcc43340f390de2a7c67640d7815201da01ec0d7007903c6001892e81df26f4001899681d7143407540ed884e007a075c50f0109038e1c380c503020386138807681bb026c7a840db855a3a5a06cc01b0aba3142069c49d1499021e2e4829b0cea037c0e3844f1212233c70d8e6d055e276c37b896d00a21afc4d8886d05ce058404389bd01b2271c1b980d30b1a1e443f38841182a0c8466186491afa08ac398877704b1036604d8ede810f276c364808712ad034e70d86f71362276c26984d109920584173844f0b920abc35f886d091a39b44b6829b0cea034c06c80db0f022a74401878f064209340ef8ae1034e3b5206dc187149209fc4ab80ab16ea15dc23440d9855e17246ac81e103ba09340d383210f22200476a40d382c20b9c1578909112e034c6ac81e103ba271c12681a706e60c843c6858e81a7058417381c7030e20b43c88c1505ee0fb40d282030ef1034625086b6819f0d5403b40cd81c616846288f2d06b103063288653010902f631e8f590cf902de1828d208163147404240a789ca0002051c11b143e01da050c1f9166501ee330808480f33a042d28aa302ae2f1203bc07700f601e4042409d820a131204dc1bb0b6615646a8409380062672047c0850a1a2ee2046c3110109022e4e38003133102262d78c7e810b189457c407180e21af203ac3731c6e2ab2038c6bf0b921bf2031c981099a276a02fca7f0d4d017602d81350abe0ff4195821500d5016647480031211015e03284ea8093265c4d086011335010e4b583451375010651b80e8807735bc61282ce807316244cc402b891a353c521401988ce00ac04e80191486108c241403590c22ce46e1402f8002268a016c5b70d7500a62ac85b707a9009e0aa801f8a3e000c290401d8006009a00bc6a713ad004e64689a080230abc6da8000801f00fc4d1400b800617dc0c08c231c76020403e8e66800f260452289bc8007001c00185030de6002c000861500ae00fc1ee8010800f004c003800f006a3d52007c007001e000c28180130dce1bac3328236801f001c001800f0016004c281802f003e2d82007c00700261a6c02140078026000c281800f1772004c00780170006140c5d380070dce193c01640178026003c0018503172e005c0018503152a01640148153029e007200bc1710072000c281800b0d92005a01cc0030a0610ca00eca9b10a6131c2488702801f004c00186f5003a00d44f18013003a00e43648013003a00d400185030dea00e400780730d4e20a44198a9d0e320a74009800b0006007401c80350a06374417b83d905ce09dc13c8ab718c60c6477f818701560564493824d055a07840ec804d0516061407d400f810200d400185030cc6374417b8041001e1a9c41987190d92205201cc003006a0f6437a80390076012429f900480770a7400580030dea00d42818dd10072271435388330e3220bc4018829153a2644039895512fe0bdc16c8acb04ee314c2018923030e24f412682ad03c2076402681a7164225aa01cc0350cc60204001850300be010201ac3d90cc6000c2818a3d14d6131c6e184d8803b000c37a801302e200744f1402d802a2eca00ec013003a007e0018503065e00bc00f80db005100760018503002605c400580170d92002c001850302e2005c197802f138a26445ca86a7105e209c41988030fee1c64005897f1196241400e82f904a6100a00ec0031d5a18cc18881390a06148c36d8a530b16)) (q (ReplayFast.packedGroup 6 0x164ea800700a6276c4ec86a7105229f403c8b6f066e1a9c419871910621fac3a788270fee20a454b896d13b626c44848897119e132403184cd09a6134414e82e7009e2f4c3948de90e421d043d080ab00960d242358005091602e44c98161182a2f741908ccf0bbd01e657989d880a7276c4ea8f4313b6181c4de85530d922dd44ab4007800e26f44ec89db13460a7417386c714ee273c0c385530212008a003c9d91362275435388270fee20bc3d8881d10522a7453e839913b615943038b2303061a7c19b800706760d0c75b82550c0e216c21b8909112e233c14e82e716de37a40c684c909a602ac392872908d61c0439080ad01322494023848f0742264c209847309ea177a027c6071b4d011609a8131013a0f6c06b40198176119a007ce4b007e3bda005c00f00160062007c019127e26f400781a10b8e059c027811d1e7a171c0b389db05ce128414c8193008a0cdc52e856c808b09a423383c719b610fc01d8041816e00be1838084803324fc4b68053124a011401789b1053e00644c080b502c2018c0204019823a06cc49f8053124a0a7c4b680451212225c46789bd0326276c00c87f90eda1e0c6f181cb01662d4c30886130e520b9c0568dc10e1100664b68019132624fc0178053124a26f4061808913b602fc14f804513621d3c3d9873707420e7c19b80790bf2025c2778c390a521b2407480e71a4a059405580c703e2050c5028ce902e9025e4b680191326022400c89931e7a11dc4d182fb16ea09a404a80c70abe11740ba4079934625b449f8053124a011400c8993005e26c44de87b3163a0dbc3f5874f0186022414f8909112e01e44e38b531e7a1fc404a8ce916ea291c264855f0b1e056c04b83cc81130da41b98089138d030e4ed80451362275421b86c91346059406187b3086a0e8c1d089c7066e0da42ac886102b1030e30381930ff215aa05fc93f137a014c492802f136225b400c8193053e01144c98909119e1b245aa87490ece1e3c3d681cf03960dbc11482e7019a3054065876a810706644604053801e0ac4029802f094a047479e8269117602fc17d8e1c80f315640d8401980a600bc00c84990106260403c80ff16ba31bc4518d7e8107006422780c280330064007c9db0d92003c0b24019927e25b44928045005e26c44848897119e123400c84831aba031c2778161054a03343a4874d0e962a743d887e70106276c0698c670a5e271c26484d31c222f3419b80ab06da0b9c13f8e5b191d034e2d78c7f0239020e4d8831713a9006649f896d124a011401789b106d2006419b80830056031c1cf87b50e7203360b082a501cd020e00c83290105006600c838b010704b408e4019891a0062017c1a312da24fc0d789d5005e1bdc04180cd15062492066c9d5027e271c4c9837301a616ec4de8193008a06ac54c856c810724fc0d789d5005e034c2dd89bd0326276c09f849d0dee068c35e82970106006419b856d0ff61e1443f8177057e0592041c1af06c62752017c1af13aa1bdc0418aa1005d020e01781a30956124c0d789d50dee16bc0418551063a340406641af823a06bc4de81b38aa606c65ba8ef6835f276c33a81a30c0e159408e896d1182392c01f84dd1fe62f2c02883371a56264c2b4901d0fe2021452381f70cda18cc330873b138d068e00581a30dee06820d5c9a3066e2f2a0d2ca130141068e0058def0b8e068649f829913aa26f46cd89da80170684005811c834304742ac89db16ea2302005c00b0aa61704557802e833b30b43394199807e392a0c1c9d5164a26c20c0cbbf165624520b3c2b102cd03c6078893e82b30384351414b891a2f340c08466821f15cc2334105893a052c35f409584d222ec04a40d59966271204acb7519d2028c08980b7098a36040428e2b1739024604880c50982131420f808481230444510407b96e630c4242811100f501960708b4480a3024424980d500a214dc27384e9148635746a58d4108cd01467088051065235ec048836100ce23cc162808f09262a6c7254051812235ec70880d50926023c6ff8483012a141c285806700ca04c404283611c52006c0d2805104fa1afa028c0ab00a21acc0878209036e075c0828165049a3d3c16c82fd053609e454f8318821f336c2e98cdf1f9e18cc330841705a2056417f40d581aa2214083c08f1c95025604a88f31e49035624986bd052e31cc04880d5055e060c2e98e2d071a0e2c2cd8549010a041c23e829505ee0c140b286c9021d03562498d448123024406a849303060524283822c81ab023c77b40918e8a024403c85d281231d14249809100a62a0c35980d50a7a12020cac63f09b5063e37486e7061603aa047c6f3011e04720c4c915016a25c20c2c5b71551046e32c811b0dd5060e2858b6283030ff4714417d8b1e08cc2c4417780ce110c1fe8d628297052c5e540b18a3602c20bac11301ad05ce28a8511010905c619b8c1e827f12745274121893a0482014c13f0051030e24c80c282d30abc0384167894a1afa0b2c95502b33bdc001889e829f152c3f0414d820e1a8a096c5590259052624a8c6e828f0e6c229404180821152061c0790185049e09389da821b043427f41178006045a0a1cb7701c102de13480b6827f277c083c26b027d01de0838076821b043403b40bb817601da089c11300ed027e04f8076827f) (ReplayFast.packedGroup 6 0xfc1588c47011e002c00c86fd01aa05bc2fc81048033020c134800b16ea059c252803f13b6171c32186cb139a22ec6748018811f00fc4ed80211fe9023601f89db010609a438b8ec4810700fc7794079824e274a03ac3091861015e2f9811307b2012605b8084807f000c005402d8542064c537402b831e392a005c9a1005a1e44005892f0056267406889970c0e392c047802d10361a0c4ca8257007e14ac36b80a4807f00ac4ce80d1132e181c475402d8056267406889970c0e002c6b5892e805704744d08e4b0de2193c37486c906120592010d03d0239002e010800b0026023c04189a0804300fc010891511c617244ce80d1132e04944cc82b30132002c26489a10c0e00ac4f98b251306206c3fa8e108057008448a88e30b92267406889971342181c00584d309a20acc04c8437024a26641d784a50992071c43c8633023a18fc31e802d0056260c1b9804909ea01cc044871d1646011c1db402b9c222f3401580fd0c5e153a024c43706e614cc17683a102ba011c3908078805b03444cb86070fce2c546a6402180922664016861712ba00fc00582af1c3629ec35e899d1306015c000802116ae27cc06889970c0e2682010c373086e03444cb80df0d4a0bdc0468309080a059414d8ceb0f221e5458a877f0f5e20043f58bd30a960b7c1d0817d030213d4010404981be034406c402d81be034401680d9133100b601f8049130603444cb802d133a015c00089a10c0e0abc04c86c913e6059431988fb06121bbc0d384ef01f5015e01f807500ad012601f8523001613242468e11179a268419b80ab009226743788168809303445cd8996807f041c4ca400b807e25c40058049132a12747974049807e25c4005861712ba036c2db899901a63cc44c185230092268206dc00b1c31034e70d800b805a268401f89710016266406981211329034e01f89710016266406d88450fd6049448a899d1722015a005c99d01a2265c303803f12e22dbc4208843108a29f458a8801103a1fac5e98569066e002c02bce6d12b9002e4ce80d1132e1b14000808f132a181c43c8bd7164a2e44005899b0c66245407289831c22034c02b8c6d07e617bc2b0855f00310266352895d177e2f92005c60701322c7c39d815d02be018400540d3891a384445184ea809303444cb8995133a01d400083730c0e1c6c59b89f2807f037448a80e90d8225744d080d1132e00fc24c840901cd00fe4d082e71c920004068899701ba245407486c112ba0d144c184530f861f1c3fb88411b622dbc364899d0092034c01f84ef015103a6074899d005b1bc401640e99342041c4ca80dd122a03444cb8607170a0ebc4ae40e78592267206ec9a1016a11543e3884101b61b145ac800081b703444cb899d0c0e2dba068c0d10239034e0b282c302361b9a066ce4b0612033a065c76100f101a607586ee80af01a402b408d861e0232033c5610be90026004806703520f6c2af8ce1025e07c47c282231b450026033801b022201f413483070011030e088807d1ade0b3c004804505e9019e08880671a6a03841838d6e80ff276432289c680cf019c070815702aa19ac05f8ce080cf038403f84cb02ae19ac67083df00ce044416a810d02f6044475a846108d205540ab88f301ee0a4a05fc111059e35bc1e98b73008a01aa01bc63f006d02ce0fc816a815b044c26240a993322ba44ae409d85ca05fa016ce490001002e005802d03290266016800b0a69025e016800b03150226005802d0bbd0096005802d0049021e005802d13c901e6005802d0e6901ce016800b0e6101c6005802d0e5501be005802d00dd018e016872880c300b43834059805a1c92029c0c1184d012e2e583bc8017012c00588ce80971b1446540418152035a01fc65d0ab20612019c4d518750086016802100661c9a016c9050d8a0162014ce1d01ad009e0c38eb68023157c1ed82bd1f0a137a000c11d1346000404a8f3c8017000c45940018006002c00885c901ba00040b38087124900460018011004709a477b40118006275400e89bd001600442db800113b6181c26e89b10b9a138c225811d19d204bc22789c712da132445d86a306c2008c233814b10da0e4c1b989f30e3618cc2778073180e07c4089822d0d5a035a011c00300160abc00885b70002137422e807080230474011800300160abc00e8001007e00442ac84ed037600a4016853f029a16841b3838b0252250406d84b08047000c00582af09ba151200ec00313b60074011800b02f204742a981090afa116c0294023800627644ed80230992010400286a9105229844608ee104d2154c19684a71d1a0c1c08881ad16e613bc25b8f1502e6009c4c089931dba2b9c62c833701560da419a80d6808301040018ef68083000c782826909c2137c1a081f109760f6402082d4803b000c4ed801d0b52169c00284df09c21b1c0258e23139e09a41a081f11812018425d8c290109013e08982d2803b000c00e800b0b860072011c0230097042408e40238006012c0278023033e04bc4ed8053053a2762029c003007e388a027c00300960a5c2a8829d13b2305c00084a505362492025c00b127e0a844ec40078b660072002c9d9000e25b40298005137a013c025835b1dcd012e4ed804b13b1013e4ed89d9066e012e353882914fa1b244ab829d05ce2dbc09d84c91d65))) (q (q (ReplayFast.packedGroup 6 0x267c4ca86ab10522a7413c80ab10661c6441387f714ee227c006820b132e058451389151a2e11a44c1835500ca02a201fc023132a00c426884d3099a004c26482e700f2002c4cf86ab10522a7413c80ab10661c6441387f714ee21e439f80590416058448a80b91a2e33144c140339c96015444f4031809e002c4cf80790d5620a453e8b6f0bf20134018895d104e1fdc725889f0d8a00cc01f8a34809f0b9c03c800b133e008c4ca8a770d5620a453e8b6f041a20cc38c88310fd620bc4018e4b18321b2436288790c66197432781031332267409c860d0b7e00e4208807300e201643c38303013900c6725889f0612002c4cf802300f21aac4148a7d16de17e40268e4b1832013c4c180b10061013e60c800b133e008c4ca80790d5620a453e8b6f07320b9c53b820d153a09e441887eb104e1fdc72580310dd213bc37f852d08de19d41f38c78809b392c60c889f010207dc1858a5b0be617c40fe8332807f161c1cc84ef016202a44c140338066268a01bc9f1146a07dc0584033804a2662015c561003605640674025812a13bc01f89830016267c03c86ab104e1fdc691800b133e26841738033128e0c241348079052a06ec4978b45190a265a011c00b133e013c14e86a91052008c2278075134205240468914804726847258c190056008c03c800b133e013c35588330e320ba44148a610246113c03a852310f21b244a38a35020604e4012808d00ae2ada011c02b009e268401b8023132d00de2b2800b133e013c4c1802b00a201e435588270fee013433a86f9134220bc401881d1052298403a85230d9200dc4a3806d04a608d41188681200619fc51a83e513361b4c32e86af13321d642c8814706961e7c21c404d82820514239403780d2268401580510cea002c37c86c90db6267c4c180790d561b4c026803680d32684005899f009e01e4355882914fa1abc19b86c71336154c5b78a23120d01464d08075113e08f4725402b80562672027c9a112e201e4005899f009e257435486c7133620bc4018033128e39244d18075022e28d44c186330cba1cec4cc404f812e00ac02781150016267c4cb8999133a01d44d080790c0e01a43628a1d103a200c3df89a3017a1b244a38a350c66040c59886450272212c065404f812e25c402780510c46088c10b89a113361b2c4d186c913e2251a028c05112e1013e028835b0936002c4cf804f125e0a9c04c809f0b061a842ab8555021e0b140478dca813f126c005899f030e343456989a1015620a417387e281330d6c1008114809f171402740979c9201d44d1809593421b244a38a350cba306203ac075005700ac4d0408f81760ad203ace49134603ac4ce8097012a023c04c853b0a6e2684364894704d2045403a80b703ee029431589970abe008c04f846512e102960fb85530c5502666c389a2812f14247254095812a0c14067409581d6392a047ce49134603ac3328114810f0924041c157084e0212011c023143a01a203cc00b053a267a037cacd08a901a60058ac3133d00ce36489a0805700ac44f402589aa0a7435786ab07d6239a011c00b133e181c4c186a7105229f4364894714c201a401988270fee20bc40e844f00460a9c03c8b3d15ce114c59786331c960cfc0128a3509de3312011c60705ce002c4cf86a7105229f422786d90ad60a74011406989ae047c6d8404d904e1fdc417881d04a2074c5ed8d6c808f09bc057403780de3ac2011c97109aa135c3698c191c961b244a380130056024c005899f0d5620bc40e8803153a020c0c4808f08a236b44978a970ad2265c01189990202033403440238016267c35588330e3220bc401881d12e2135c26a8cd110f200dc04a863d008e081c10580970045011e43c800b133e25c426a84d70d5620bc40e8803012a18f44cb88330e321ec40c3892f00c21c7c0438047012e093433d83a312ba1714026885c812f0c6409e8320812b12bc2c5806302da065a047c8790c6619743328663133202142c481390cfa19fc20380888057392c60c86f50c9e00aa046c00b133e25c405a8a6108aa0a8c54e80838dae09e203cc2a70d52095c419871919760a9c354882f103a01e43698b3c80f30a9c354825710661c6403c813d05ce0c8203cc23505ee0a9c03c806f0f121b24362830280f3004c20a863d0c82104c31c8999134631644cd8bef0a12260a02bc06101f1014624d8e4f1979013e0cf8cbe804300842f9403f94c602c200cc1b50165003e01f8019001d008e0278162803300fc4ed8023003204747fa8e4904d2025400488bb014e04bc0608ce9180607c402b402187b2021200cc019004224f200cc019011a0362010c03f13b6008c04689bb0032248c09f89af01e600844aa404f80e21d52011c08f007e392c01f89db004627ac028804f0dfa185a027c051135e00fc04680231376274c49e902d1de604741348009138a00fc00c8923089e02344dd89db11260bec04a8b75025e157c0f88113009e02dc16b808518be2a143c880971321014601f89db011a008c4f580d51cda0bfc01f84dd012a3bca011c08d1376271401f80d500320e640118a1100a22f2c6358337177a12746b288a880470e644e2808d007e148c03c848d0046174c5af4023891a05a200cc03f0046006447185c90cbe00fc37e801905660ebc4d08105179615d43514019811a) (ReplayFast.packedGroup 6 0x3bdc08880c10026003c089856101c2042c00480150bf2178425f8e8b084e01ec1df819c802b15843108dd500d602140f68c2c802700047b34011800204240018ef7000e04440608633001e044c070800d18da1b141108013004600640d381c101e20a9c03f400f8002000c77b80070222042c1ed800f0012005400989db003612fc3538829152e007c31980c1012600140088607002e15a404583370cc204a200fc55f1b86032200dc001000600540098ef7000e003c00483db0abe042c25c82bd1806001460681f7062a17dc4e386330d4e005e2fc83db0abe20bc014880300d616241ff8cfe802b000c77b8007001e00241ed855f0036044408586c5001a028c15e85f91806024c00b8829105e2a5c4018569066e0cd460f8369002a2ab40fb83151389005e0008016801326ec36280ee800f000c77b82690002007c0018009000e1b141ed84c514ea13bc2af8ef705aa0b3c6b781f700ba016c26f8173066a17bc002899306d218cc3268b8f138d007e0018009000e1b1400983db098a132453a855f1dee021c0ab85f710f607dc4c0801502e22a9a004c0031dee038400f8021059e0b4c05081f1012200ac01280088057055c0a984c7045e035a012c00100063bdc070802105a607c4050809109be1ccc09784c9059e038c3628013003a00144c089bd0cea1a9c553882910620d141a38a6114fa1fac22a8d7d0156035c0a98085080a0f641438a148043000c77b801f005a000c77b80e10042028c0cd80b7010a055c0aa80c28043000c01086c51dee007c01782d701c2009402d802b03e202ac2f980d707b21ab4024402f80060084362829d0025008600f80031dee038405b802d005e035c098803b040a0aec1838020805f000c77b801f005a02dc01e80850012066a016ca3d02562dca00fc0031dee038400f83d90bce17ac2f082d51dfa00ba015c00314a2004a00fc4c700063bdc070801f026e02b426f812f010e054200fcd6f0492020c263400787b6001c262400d80063bdc08584bb003e044c2af800c805320a44178a97100615a419b8034803f000425d80031dee044408589db13ae09bc0fc8561147a019c060840100b6274c0358f0704422fac0d38aa3090a0eac4e24009800e000c77b8009022612ec51e40098002000c77b800701c213244eb8009026a138409980c5014226bc0208085150a38747758fc48013000c77b800903f215840d240098002000c77b800701c213244eb801f07b2131c2778501135e20ac49180290176002200fc00300923bda003c0031dee157c1ed80070216003608880530002000c77b8007001e12e400683db0abe13244eb86a7105e200c00f84df09ba25fc5538337008600d40e889c4803f000400189d70d4e209c3fb89d3132226bc775871308de25ac1b48861069a30fa003c001001a26441ed855f00063bdc4eb8a7509de001c0ab8269059e017419a836913f1001e53a855f0036000c77b802b1b8621ec26f8007003d00ae07684df181a00440f8822304920b42006c0031dee003453a80b702e500361ed855f00063bdc0858111001e014c006400f8222042c1ed855f00be0d047a4806b06a60212006c00113a6000c1ed855f1dee276c4eb89bb0d4e20a44178a9710060034430833707fa15a403585f91f0900361b4838b155a2712003ca750abe000c00385011ba604243cc4009800225fc4eb80ab00dd001e0008e4b1dee276c777867513ae224c04084050ca2129c1ec80330336001c4dd84c71322132449e84ef0a0226bc3538829104e20c454b87f70fd611cc29680c700122274464887b023217e44bf8b2f15ea053c0c8800c801300044eb86a10abe035c055802c800f276c7778e4b1dee0024060800f010a0f6451e8037000e1404263400780023bdc72580090182003c04283d9147a00dc0cd80331322275c04d89c5094e26ec1348eeb00621a9c1b48c6b1052209c21f8a970fee301c23980c7000e232443d85f9167e00aa003c0011c963bdc13480070abe035c37d813318061a5201bc10b0f92044a019c173150a32642af8112806300044eb89911dd627e2004c0010136271413489d700fa0c1c0048111035a0b3c5b98d6f09de14140aa8173017e01144c88ce1180601ac1fe83f90056316423782970faa0a4c6258803034e2c442f7402b8002001c1b48c6b10c2012c1e080d701ea12ca007c1f7060a0fc2000c00b00060004362800e804b04d417a40238ac2011a009c00113b1002e00589a0801b018441e400b9c96009400680230062004c26482e700f2002c4cf89950d5620a454e8279015620c43f588270fee20bc401899914a600ac4c1840b082a14cc0b08d17122900ae4cc800d004600c400984c905ce01e4005899f0d5620a454e82790156209c3fb882f1006294c01c898306e225742458464801b00c43698023132a1344269800b133e01e4355882f103a392c60c8879001a18cc3278103133a04e4044867e801b3064015800b133e01e435588330e32209c3fb82e71c96227c019803f001a0c8455b82f7045601cc0a0847304d228d44c18a55006e013405b822305ea22ec03b400d90f2008c4ca803109a2134c019800d00c61d0401f84cd05ce01e4005899f0d5620a454e8279104e1fdc725889f02ba058403980b9044e33144c180b11469003601180310026132417380790016)) (q (ReplayFast.packedGroup 2 0x38408981f90ac200042fb812b0c5500060018ef7000e003c08981f9000212ec0088066800300040018ef7000e04440608093001a003c07081130d8a00540048005002615847f98085004e30b200ac1110216007400a400d800e000c77b800f02260384088810b001a005c00ac05f0029005e003800d0006) (ReplayFast.packedGroup 0 0x11d0016000c77b8007001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1846902 : (runProg 6 (evenMask 217) (s1846902,get4 s1846902 0) p1846902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h26 h32 h44 h45 h52 h58 h59 h61 h64 h90 h91 h105 h122 h123 h125 h126
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3787,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1056 u69 69),(R u70 Z1951 70),Z2758⟩,⟨⟨(R u71 Z313 71),Z3925,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u91 Z1349 91),(R (R Z2219 u105 105) u123 123),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z579,Z4009,Z579,Z579⟩,(R u32 Z1544 32),Z2410,Z3317⟩,⟨⟨(R u65 Z835 65),Z4122,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1775,(R Z2591 u122 122),Z3568⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3831,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1102 70),(R u71 Z2000 71),Z2785⟩,⟨⟨(R u65 Z402 65),Z3944,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u26 Z1390 26),Z2263,(R u121 Z2943 121)⟩,⟨⟨(R u6 Z651 6),Z4029,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R u32 Z1613 32) u64 64),Z2433,Z3353⟩,⟨⟨(R Z892 u90 90),(R (R Z4138 u45 45) u126 126),(R Z892 u90 90),(R Z892 u90 90)⟩,(R (R Z1824 u44 44) u52 52),(R Z2644 u123 123),Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3876,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1150 71),Z2049,Z2814⟩,⟨⟨(R Z468 u90 90),Z3970,(R Z468 u90 90),(R Z468 u90 90)⟩,Z1460,(R (R Z2325 u105 105) u125 125),(R Z3103 u123 123)⟩,⟨⟨(R u7 Z703 7),Z4078,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1704,Z2475,Z3415⟩,⟨⟨(R u91 Z939 91),Z4154,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1848,Z2687,Z3696⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3902,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1202,(R (R Z2164 u105 105) u122 122),Z2845⟩,⟨⟨Z529,Z3993,Z529,Z529⟩,(R u26 Z1488 26),Z2359,Z3246⟩,⟨⟨(R u32 Z758 32),Z4106,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1742,(R u121 Z2532 121),Z3501⟩,⟨Z1003,(R u6 Z1912 6),Z2729,Z3757⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3803,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1073 6),(R u7 Z1967 7),Z2765⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3930,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u91 Z1360 91),Z2250,Z2892⟩,⟨⟨Z613,Z4013,Z613,Z613⟩,(R u91 Z1573 91),Z2414,Z3321⟩,⟨⟨(R u26 Z847 26),Z4126,(R u26 Z847 26),(R u26 Z847 26)⟩,Z1784,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3611⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3859,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1116 7),Z2005,(R Z2800 u126 126)⟩,⟨⟨(R Z417 u105 105),Z3956,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u32 Z1394 32),Z2267,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z667 70),Z4036,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u65 Z1670 65),Z2444,Z3375⟩,⟨⟨Z899,Z4142,Z899,Z899⟩,Z1830,Z2675,Z3651⟩⟩,⟨⟨⟨Z163,Z3880,Z163,Z163⟩,(R u71 Z1156 71),Z2060,Z2824⟩,⟨⟨Z478,Z3974,Z478,Z478⟩,Z1468,Z2329,(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨(R u71 Z720 71),Z4082,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1715,Z2484,Z3433⟩,⟨⟨(R Z973 u52 52),Z4158,(R Z973 u52 52),(R Z973 u52 52)⟩,(R (R Z1874 u5 5) u45 45),Z2691,Z3712⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3911,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u121 (R u91 Z1255 91) 121),(R (R Z2168 u105 105) u122 122),Z2850⟩,⟨⟨(R Z553 u44 44),(R Z3997 u45 45),(R Z553 u44 44),(R Z553 u44 44)⟩,(R u32 Z1496 32),Z2368,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R Z790 u96 96),Z4110,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1746,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3510⟩,⟨Z1032,(R u6 Z1923 6),Z2739,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1086 70),(R u7 Z1976 7),Z2770⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3934,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R u91 Z1372 91) u123 123),Z2254,Z2902⟩,⟨⟨Z622,Z4021,Z622,Z622⟩,(R u91 Z1579 91),Z2419,Z3331⟩,⟨⟨Z858,(R Z4130 u126 126),Z858,Z858⟩,Z1795,(R (R Z2619 u52 52) u59 59),Z3616⟩⟩,⟨⟨⟨Z88,Z3863,Z88,Z88⟩,(R u7 Z1127 7),Z2022,(R Z2805 u126 126)⟩,⟨⟨(R u26 Z431 26),Z3960,(R u26 Z431 26),(R u26 Z431 26)⟩,(R u91 Z1411 91),Z2271,Z3095⟩,⟨⟨(R u70 Z676 70),Z4040,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u65 Z1682 65),(R Z2459 u64 64),Z3382⟩,⟨⟨(R Z919 u27 27),Z4146,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1834,Z2679,Z3656⟩⟩,⟨⟨⟨Z189,Z3885,Z189,Z189⟩,Z1170,Z2135,Z2835⟩,⟨⟨(R u91 Z503 91),Z3978,(R u91 Z503 91),(R u91 Z503 91)⟩,(R Z1478 u125 125),Z2343,(R u61 (R Z3129 u45 45) 61)⟩,⟨⟨(R u71 Z727 71),Z4086,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1724,(R u121 Z2516 121),Z3439⟩,⟨⟨Z981,Z4162,Z981,Z981⟩,Z1883,Z2695,Z3718⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3917,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u121 Z1261 121),(R (R Z2192 u41 41) u44 44),Z2856⟩,⟨⟨Z563,Z4001,Z563,Z563⟩,(R (R (R Z1529 u90 90) u96 96) u126 126),Z2387,Z3295⟩,⟨⟨(R (R Z814 u25 25) u49 49),(R Z4114 u45 45),(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1752,Z2568,Z3517⟩,⟨Z1039,(R u70 Z1938 70),(R Z2748 u125 125),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3827,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1095 70),(R u71 Z1991 71),Z2778⟩,⟨⟨(R u1 Z370 1),Z3938,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u32 (R u26 Z1386 26) 32),Z2259,Z2908⟩,⟨⟨Z633,Z4025,Z633,Z633⟩,(R (R u32 Z1609 32) u64 64),Z2424,Z3339⟩,⟨⟨Z872,(R Z4134 u45 45),Z872,Z872⟩,Z1799,Z2627,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3868,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1142 71),Z2033,Z2809⟩,⟨⟨Z443,Z3965,Z443,Z443⟩,Z1455,Z2306,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z686,Z4044,Z686,Z686⟩,Z1695,Z2466,Z3388⟩,⟨⟨Z931,Z4150,Z931,Z931⟩,Z1839,Z2683,Z3663⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3898,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1186,(R (R Z2143 u44 44) u58 58),Z2840⟩,⟨⟨(R u91 Z516 91),Z3987,(R u91 Z516 91),(R u91 Z516 91)⟩,(R u32 (R u26 Z1482 26) 32),(R Z2351 u45 45),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z739,Z4102,Z739,Z739⟩,Z1731,(R u121 Z2525 121),Z3486⟩,⟨⟨Z999,Z4166,Z999,Z999⟩,Z1892,Z2699,Z3724⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z3921 u45 45),(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R u26 (R Z1292 u25 25) 26) u58 58),Z2201,Z2863⟩,⟨⟨Z575,Z4005,Z575,Z575⟩,(R u32 Z1536 32),Z2392,(R (R Z3312 u96 96) u126 126)⟩,⟨⟨(R u65 Z828 65),Z4118,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1763,Z2579,Z3546⟩,⟨Z1048,(R u70 Z1946 70),Z2753,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3789,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1057,Z1952,Z2759⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3926,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u91 Z1350 91),(R (R Z2220 u105 105) u123 123),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z580,Z4010,Z580,Z580⟩,(R Z1560 u27 27),Z2411,Z3318⟩,⟨⟨(R u65 Z837 65),(R Z4123 u45 45),(R u65 Z837 65),(R u65 Z837 65)⟩,Z1777,(R Z2592 u122 122),Z3569⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3832,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1103 70),(R u71 Z2002 71),Z2786⟩,⟨⟨(R u65 Z405 65),Z3946,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u26 Z1391 26),Z2264,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u6 Z653 6),(R Z4030 u126 126),(R u6 Z653 6),(R u6 Z653 6)⟩,(R u1 Z1644 1),Z2435,Z3359⟩,⟨⟨(R Z895 u90 90),(R Z4139 u45 45),(R Z895 u90 90),(R Z895 u90 90)⟩,(R (R Z1825 u44 44) u52 52),(R Z2645 u123 123),Z3641⟩⟩,⟨⟨⟨Z141,Z3877,Z141,Z141⟩,(R u71 Z1152 71),Z2051,Z2817⟩,⟨⟨(R Z472 u90 90),Z3971,(R Z472 u90 90),(R Z472 u90 90)⟩,Z1462,(R Z2326 u125 125),(R Z3104 u122 122)⟩,⟨⟨(R u7 Z704 7),Z4079,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1705,Z2477,Z3424⟩,⟨⟨(R u91 Z942 91),Z4155,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1849,Z2688,Z3707⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3904,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1210 u96 96),(R Z2165 u105 105),Z2846⟩,⟨⟨(R Z550 u44 44),Z3994,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u32 (R u26 Z1492 26) 32),Z2360,Z3247⟩,⟨⟨Z761,Z4107,Z761,Z761⟩,Z1743,Z2537,Z3505⟩,⟨(R Z1025 u5 5),(R u6 Z1918 6),Z2732,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3805,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1074 6),(R u7 Z1968 7),Z2766⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3931,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u91 Z1365 91),Z2251,Z2893⟩,⟨⟨Z616,Z4014,Z616,Z616⟩,Z1575,Z2415,Z3323⟩,⟨⟨Z849,Z4127,Z849,Z849⟩,Z1786,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3613⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3860,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1118 7),Z2011,(R Z2801 u126 126)⟩,⟨⟨Z421,Z3957,Z421,Z421⟩,Z1395,Z2268,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z668 70),Z4037,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u65 Z1673 65),Z2450,Z3376⟩,⟨⟨Z902,Z4143,Z902,Z902⟩,Z1831,Z2676,Z3652⟩⟩,⟨⟨⟨Z164,Z3881,Z164,Z164⟩,Z1158,Z2061,Z2830⟩,⟨⟨Z481,(R Z3975 u126 126),Z481,Z481⟩,Z1471,Z2340,(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨(R u71 Z721 71),Z4083,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1716,Z2485,Z3434⟩,⟨⟨(R Z975 u52 52),Z4159,(R Z975 u52 52),(R Z975 u52 52)⟩,(R (R Z1876 u5 5) u45 45),Z2692,Z3713⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3912,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u121 (R u91 Z1257 91) 121),(R Z2169 u122 122),Z2853⟩,⟨⟨Z556,(R Z3998 u45 45),Z556,Z556⟩,(R u32 Z1497 32),(R Z2379 u126 126),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z792,(R Z4111 u126 126),Z792,Z792⟩,Z1748,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3512⟩,⟨Z1034,(R u6 Z1924 6),Z2742,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3824,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1089 70),(R u7 Z1977 7),Z2771⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3935 u126 126),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R u91 Z1373 91) u123 123),Z2255,Z2903⟩,⟨⟨Z625,Z4022,Z625,Z625⟩,(R Z1584 u96 96),Z2420,Z3333⟩,⟨⟨(R u26 Z860 26),Z4131,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1796,Z2621,Z3617⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3864,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1129 7),Z2023,Z2806⟩,⟨⟨(R u26 Z433 26),(R Z3961 u45 45),(R u26 Z433 26),(R u26 Z433 26)⟩,Z1421,Z2272,Z3096⟩,⟨⟨(R u70 Z677 70),Z4041,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u65 Z1685 65),(R (R Z2460 u44 44) u64 64),Z3384⟩,⟨⟨(R Z924 u27 27),Z4147,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1835,Z2680,Z3658⟩⟩,⟨⟨⟨Z190,Z3895,Z190,Z190⟩,(R u32 Z1172 32),(R (R (R Z2138 u41 41) u44 44) u58 58),Z2836⟩,⟨⟨(R u91 Z506 91),Z3979,(R u91 Z506 91),(R u91 Z506 91)⟩,(R Z1479 u125 125),Z2345,(R u61 Z3166 61)⟩,⟨⟨(R u71 Z729 71),Z4087,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1725,(R u121 Z2519 121),Z3470⟩,⟨⟨Z986,(R Z4163 u126 126),Z986,Z986⟩,Z1886,Z2696,Z3719⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3918,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u26 Z1283 26),(R (R (R Z2193 u41 41) u44 44) u59 59),Z2857⟩,⟨⟨Z564,Z4002,Z564,Z564⟩,(R (R (R Z1530 u90 90) u96 96) u126 126),Z2388,Z3296⟩,⟨⟨(R u65 Z821 65),Z4115,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1754,Z2570,Z3519⟩,⟨Z1041,(R u70 Z1940 70),(R Z2750 u125 125),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3828,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1097 70),(R u71 Z1994 71),Z2780⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3940,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R u32 (R u26 Z1387 26) 32),Z2260,Z2909⟩,⟨⟨(R u6 Z644 6),Z4026,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R u32 Z1610 32) u64 64),Z2425,Z3341⟩,⟨⟨Z875,(R Z4135 u45 45),Z875,Z875⟩,Z1800,Z2630,Z3629⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3873,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1144 71),Z2034,Z2811⟩,⟨⟨Z451,Z3966,Z451,Z451⟩,Z1456,Z2311,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u7 Z691 7),Z4045,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1696,Z2467,Z3390⟩,⟨⟨(R u91 Z933 91),(R Z4151 u126 126),(R u91 Z933 91),(R u91 Z933 91)⟩,Z1841,Z2684,Z3670⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3899,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1190,Z2154,Z2841⟩,⟨⟨(R u91 Z519 91),Z3988,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u32 Z1485 32),(R Z2353 u45 45),Z3211⟩,⟨⟨Z746,Z4103,Z746,Z746⟩,Z1733,(R u121 Z2528 121),Z3491⟩,⟨⟨Z1000,(R Z4167 u126 126),Z1000,Z1000⟩,Z1895,Z2700,Z3746⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z3922 u45 45),(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R u26 (R Z1293 u25 25) 26) u58 58),Z2203,Z2869⟩,⟨⟨Z576,Z4006,Z576,Z576⟩,(R u32 Z1537 32),Z2401,(R (R Z3313 u96 96) u126 126)⟩,⟨⟨(R u65 Z830 65),Z4119,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1768,Z2583,Z3563⟩,⟨(R Z1051 u69 69),(R u70 Z1947 70),Z2754,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3791,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1067 6),Z1958,Z2760⟩,⟨⟨Z315,Z3928,Z315,Z315⟩,(R u91 Z1351 91),(R Z2221 u123 123),Z2886⟩,⟨⟨Z610,(R Z4011 u126 126),Z610,Z610⟩,(R u91 Z1571 91),Z2412,Z3319⟩,⟨⟨Z840,Z4124,Z840,Z840⟩,Z1778,(R Z2593 u122 122),Z3570⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3854,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1105,(R u71 Z2003 71),Z2791⟩,⟨⟨(R u65 Z408 65),Z3951,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u32 Z1392 32),Z2265,Z3052⟩,⟨⟨(R u70 Z661 70),Z4031,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u1 Z1647 1),Z2437,Z3372⟩,⟨⟨(R Z896 u90 90),Z4140,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1826,(R Z2646 u123 123),Z3642⟩⟩,⟨⟨⟨Z161,Z3878,Z161,Z161⟩,(R u71 Z1153 71),Z2054,Z2819⟩,⟨⟨(R Z473 u90 90),Z3972,(R Z473 u90 90),(R Z473 u90 90)⟩,Z1465,(R (R Z2327 u105 105) u125 125),(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨(R u7 Z706 7),Z4080,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1707,Z2482,Z3425⟩,⟨⟨Z947,(R Z4156 u126 126),Z947,Z947⟩,Z1850,Z2689,Z3708⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3905,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1213 u96 96),(R (R Z2166 u105 105) u122 122),Z2847⟩,⟨⟨(R Z551 u44 44),Z3995,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u32 (R u26 Z1493 26) 32),Z2362,Z3257⟩,⟨⟨(R Z786 u96 96),Z4108,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1744,Z2541,Z3506⟩,⟨(R Z1028 u5 5),(R u6 Z1920 6),Z2736,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3816,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u6 Z1076 6),(R u7 Z1971 7),Z2767⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3932,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R u91 Z1370 91) u123 123),Z2252,Z2896⟩,⟨⟨Z618,Z4015,Z618,Z618⟩,Z1576,Z2416,Z3327⟩,⟨⟨(R u26 Z854 26),Z4128,(R u26 Z854 26),(R u26 Z854 26)⟩,Z1789,(R (R Z2617 u49 49) u52 52),Z3614⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3861,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1120 7),Z2016,(R Z2803 u126 126)⟩,⟨⟨(R u26 Z424 26),Z3958,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u91 Z1409 91),Z2269,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u70 Z670 70),Z4038,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u65 Z1676 65),(R (R Z2456 u44 44) u64 64),Z3378⟩,⟨⟨Z905,Z4144,Z905,Z905⟩,Z1832,Z2677,Z3653⟩⟩,⟨⟨⟨Z187,Z3883,Z187,Z187⟩,Z1163,Z2063,Z2833⟩,⟨⟨Z487,(R Z3976 u126 126),Z487,Z487⟩,(R Z1476 u125 125),Z2341,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨(R u71 Z723 71),Z4084,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1721,Z2486,Z3436⟩,⟨⟨(R Z976 u52 52),(R Z4160 u126 126),(R Z976 u52 52),(R Z976 u52 52)⟩,Z1879,Z2693,Z3715⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3915,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u121 (R u91 Z1258 91) 121),Z2170,Z2854⟩,⟨⟨Z557,Z3999,Z557,Z557⟩,(R u26 Z1499 26),(R Z2381 u126 126),(R Z3261 u125 125)⟩,⟨⟨(R u1 Z795 1),Z4112,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1749,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3514⟩,⟨Z1035,(R u6 Z1925 6),Z2745,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3825,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1091 70),(R u7 Z1978 7),Z2776⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3936 u126 126),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R u91 Z1374 91) u123 123),Z2256,Z2906⟩,⟨⟨(R Z627 u69 69),(R Z4023 u45 45),(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1595 32),Z2421,Z3335⟩,⟨⟨(R u26 Z863 26),(R Z4132 u45 45),(R u26 Z863 26),(R u26 Z863 26)⟩,Z1797,Z2623,Z3618⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3865,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1130 7),Z2025,Z2807⟩,⟨⟨(R u26 Z437 26),(R Z3962 u45 45),(R u26 Z437 26),(R u26 Z437 26)⟩,(R (R Z1427 u90 90) u96 96),Z2274,Z3097⟩,⟨⟨(R u70 Z679 70),Z4042,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1687 u105 105),(R (R Z2461 u44 44) u64 64),Z3385⟩,⟨⟨(R u91 Z926 91),Z4148,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1836,Z2681,Z3660⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3896,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u32 Z1178 32),(R (R (R Z2140 u41 41) u44 44) u58 58),Z2837⟩,⟨⟨(R u91 Z510 91),Z3980,(R u91 Z510 91),(R u91 Z510 91)⟩,(R Z1480 u125 125),Z2346,(R u61 Z3167 61)⟩,⟨⟨(R u71 Z730 71),(R Z4088 u126 126),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1727,(R u121 Z2522 121),Z3472⟩,⟨⟨Z992,Z4164,Z992,Z992⟩,Z1889,Z2697,Z3721⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3919,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u26 Z1286 26),(R (R (R Z2194 u41 41) u44 44) u59 59),Z2859⟩,⟨⟨Z568,Z4003,Z568,Z568⟩,(R (R (R Z1533 u90 90) u96 96) u126 126),Z2389,Z3298⟩,⟨⟨(R u65 Z824 65),Z4116,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1757,Z2573,Z3524⟩,⟨Z1043,(R u70 Z1941 70),(R Z2751 u125 125),Z3778⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3829,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1099 70),(R u71 Z1997 71),Z2782⟩,⟨⟨(R u65 Z396 65),Z3941,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u32 (R u26 Z1388 26) 32),Z2261,Z2910⟩,⟨⟨(R u6 Z648 6),Z4027,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R u32 Z1611 32) u64 64),Z2427,Z3351⟩,⟨⟨Z878,(R Z4136 u45 45),Z878,Z878⟩,(R (R Z1820 u44 44) u52 52),(R Z2641 u123 123),Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3874,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1146 71),Z2042,Z2812⟩,⟨⟨Z454,Z3968,Z454,Z454⟩,Z1457,Z2317,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u7 Z694 7),(R Z4046 u126 126),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1698,Z2471,Z3410⟩,⟨⟨(R u91 Z935 91),Z4152,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1846,Z2685,Z3689⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3900,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1193,Z2156,Z2843⟩,⟨⟨Z522,Z3991,Z522,Z522⟩,(R u26 Z1486 26),Z2356,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u32 Z749 32),(R Z4104 u45 45),(R u32 Z749 32),(R u32 Z749 32)⟩,Z1736,(R u121 Z2529 121),Z3498⟩,⟨Z1001,(R Z1900 u69 69),(R Z2723 u49 49),Z3750⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3923,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R u26 (R Z1294 u25 25) 26) u58 58),Z2214,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z577,Z4007,Z577,Z577⟩,(R u32 Z1538 32),(R Z2406 u45 45),(R (R Z3314 u96 96) u126 126)⟩,⟨⟨(R u65 Z832 65),Z4120,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1773,(R Z2588 u122 122),Z3564⟩,⟨(R Z1053 u69 69),(R u70 Z1949 70),Z2755,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3792,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1069 6),(R u7 Z1965 7),Z2764⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3929,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u91 Z1354 91),(R (R Z2222 u105 105) u123 123),Z2890⟩,⟨⟨Z612,(R Z4012 u126 126),Z612,Z612⟩,(R u91 Z1572 91),Z2413,Z3320⟩,⟨⟨Z845,Z4125,Z845,Z845⟩,Z1783,Z2594,Z3610⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3858,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1110,(R u71 Z2004 71),Z2792⟩,⟨⟨(R u65 Z411 65),Z3952,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u32 Z1393 32),Z2266,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z664 70),Z4034,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1661 u41 41) u49 49),Z2439,Z3373⟩,⟨⟨Z898,Z4141,Z898,Z898⟩,Z1828,Z2674,Z3644⟩⟩,⟨⟨⟨Z162,Z3879,Z162,Z162⟩,(R u71 Z1155 71),Z2059,Z2823⟩,⟨⟨Z474,Z3973,Z474,Z474⟩,Z1466,(R (R Z2328 u105 105) u125 125),(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨(R u71 Z714 71),(R Z4081 u45 45),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1710,Z2483,Z3427⟩,⟨⟨Z951,Z4157,Z951,Z951⟩,Z1851,Z2690,Z3710⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3906,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1214 u96 96),(R (R Z2167 u105 105) u122 122),Z2849⟩,⟨⟨(R Z552 u44 44),Z3996,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u32 (R u26 Z1494 26) 32),Z2366,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R Z789 u96 96),Z4109,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1745,Z2560,Z3509⟩,⟨Z1031,(R u6 Z1921 6),Z2738,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3817,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u6 Z1077 6),(R u7 Z1973 7),Z2768⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3933,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R u91 Z1371 91) u123 123),Z2253,Z2900⟩,⟨⟨Z619,Z4018,Z619,Z619⟩,(R u91 Z1578 91),Z2418,Z3328⟩,⟨⟨(R u26 Z856 26),Z4129,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1794,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3615⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3862,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1122 7),Z2019,(R Z2804 u126 126)⟩,⟨⟨Z428,Z3959,Z428,Z428⟩,(R u91 Z1410 91),Z2270,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u70 Z674 70),(R Z4039 u45 45),(R u70 Z674 70),(R u70 Z674 70)⟩,(R u65 Z1679 65),(R (R Z2458 u44 44) u64 64),Z3380⟩,⟨⟨Z911,(R Z4145 u126 126),Z911,Z911⟩,Z1833,Z2678,Z3654⟩⟩,⟨⟨⟨Z188,Z3884,Z188,Z188⟩,(R u32 Z1168 32),Z2117,Z2834⟩,⟨⟨(R Z495 u27 27),Z3977,(R Z495 u27 27),(R Z495 u27 27)⟩,(R Z1477 u125 125),Z2342,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨(R u71 Z726 71),Z4085,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1722,Z2487,Z3437⟩,⟨⟨(R Z977 u52 52),Z4161,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1880,Z2694,Z3716⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3916,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u121 Z1260 121),(R (R (R Z2191 u41 41) u44 44) u59 59),Z2855⟩,⟨⟨Z559,Z4000,Z559,Z559⟩,(R u26 Z1500 26),Z2382,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u1 Z804 1),Z4113,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1751,(R (R Z2567 u52 52) u58 58),Z3515⟩,⟨Z1037,(R u70 Z1935 70),(R Z2747 u125 125),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3826,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1093 70),(R u71 Z1988 71),Z2777⟩,⟨⟨Z368,Z3937,Z368,Z368⟩,Z1375,Z2257,Z2907⟩,⟨⟨(R Z628 u69 69),Z4024,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1601 32),Z2422,Z3337⟩,⟨⟨Z868,(R Z4133 u45 45),Z868,Z868⟩,Z1798,Z2624,Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3866,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1139 71),Z2028,Z2808⟩,⟨⟨(R u26 Z440 26),Z3964,(R u26 Z440 26),(R u26 Z440 26)⟩,Z1428,Z2304,Z3098⟩,⟨⟨Z682,Z4043,Z682,Z682⟩,Z1693,Z2464,Z3386⟩,⟨⟨(R u91 Z929 91),Z4149,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1837,Z2682,Z3661⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3897,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u32 Z1181 32),(R (R (R Z2141 u41 41) u44 44) u58 58),Z2839⟩,⟨⟨(R u91 Z512 91),Z3982,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1481,Z2348,(R u61 Z3168 61)⟩,⟨⟨(R u71 Z732 71),Z4089,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1730,(R u121 Z2523 121),Z3479⟩,⟨⟨Z998,(R Z4165 u126 126),Z998,Z998⟩,Z1890,Z2698,Z3722⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3920,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R u26 (R Z1291 u25 25) 26) u58 58),(R (R Z2195 u44 44) u59 59),Z2862⟩,⟨⟨Z569,Z4004,Z569,Z569⟩,Z1534,Z2390,Z3307⟩,⟨⟨(R u65 Z826 65),Z4117,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1760,Z2577,Z3545⟩,⟨Z1045,(R u70 Z1944 70),(R Z2752 u125 125),Z3780⟩⟩⟩,⟨⟨⟨⟨Z35,Z3830,Z35,Z35⟩,(R u70 Z1100 70),(R u71 Z1999 71),Z2783⟩,⟨⟨(R u65 Z399 65),Z3942,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u26 Z1389 26),Z2262,Z2911⟩,⟨⟨(R u6 Z650 6),Z4028,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R u32 Z1612 32) u64 64),Z2430,Z3352⟩,⟨⟨Z884,(R Z4137 u45 45),Z884,Z884⟩,(R (R Z1823 u44 44) u52 52),(R Z2642 u123 123),Z3633⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3875,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1148 71),Z2043,Z2813⟩,⟨⟨Z460,Z3969,Z460,Z460⟩,Z1459,(R (R Z2323 u105 105) u125 125),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u7 Z695 7),Z4047,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1701,Z2473,Z3412⟩,⟨⟨Z937,Z4153,Z937,Z937⟩,Z1847,Z2686,Z3690⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3901,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1196,Z2161,Z2844⟩,⟨⟨Z527,Z3992,Z527,Z527⟩,(R u26 Z1487 26),Z2357,Z3245⟩,⟨⟨(R u32 Z755 32),Z4105,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1741,(R u121 Z2531 121),Z3500⟩,⟨Z1002,(R Z1901 u69 69),Z2727,Z3756⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3924,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R u26 Z1295 26) u58 58),(R (R Z2217 u105 105) u123 123),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z578,Z4008,Z578,Z578⟩,(R u32 Z1543 32),Z2409,(R (R Z3316 u96 96) u126 126)⟩,⟨⟨(R u65 Z834 65),(R Z4121 u126 126),(R u65 Z834 65),(R u65 Z834 65)⟩,Z1774,(R Z2589 u122 122),Z3566⟩,⟨(R Z1055 u69 69),(R u70 Z1950 70),Z2756,Z3786⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1846902 ok1846902)
