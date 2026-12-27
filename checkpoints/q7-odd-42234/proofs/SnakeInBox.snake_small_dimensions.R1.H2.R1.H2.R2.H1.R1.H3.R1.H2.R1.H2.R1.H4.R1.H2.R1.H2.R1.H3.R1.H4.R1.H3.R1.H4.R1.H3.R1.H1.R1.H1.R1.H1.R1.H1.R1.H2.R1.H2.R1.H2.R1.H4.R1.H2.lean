import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s2465319 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 13423247432) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819243183) (lf 1108007568621101254) (lf 210015244501054)) (node (node (lf 1712273) (lf 139654889193596) (lf 1712273) (lf 1712273)) (lf 855787295844155546) (lf 1859683) (lf 3350935)) (node (lf 981886983818403986) (lf 125907840311491) (lf 130307900334251) (lf 3375485)) (node (lf 3154436131) (lf 630859) (lf 132507192090831) (lf 15301927012))) (node (node (node (lf 1122437) (lf 131953878499386) (lf 1122437) (lf 1122437)) (lf 132503030833321) (lf 977398781112287384) (lf 1148553160883421374)) (node (lf 99516339626131) (lf 1135011022429913260) (lf 1603336999258325028) (lf 3391829)) (node (lf 14966595743) (lf 5839069255) (lf 68726792478821) (lf 1089553)) (node (lf 1044931881915957384) (lf 6375989319) (lf 132507192107241) (lf 1474705))) (node (node (node (lf 6198790635083801870468) (lf 128657088397396) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 103915996995749) (lf 8389353501) (lf 3449251)) (node (lf 118207768879251) (lf 139650796044462) (lf 196819964149798) (lf 3391845)) (node (lf 2886000675) (lf 128106595147973) (lf 132507057873069) (lf 14630469637)) (node (lf 129205167022243) (lf 132505178579145) (lf 9445818463007429755056) (lf 2031633))) (node (node (node (lf 1695889) (lf 138553095848026) (lf 1695889) (lf 1695889)) (lf 32439015923739) (lf 69825364418591) (lf 3244303)) (node (lf 32437539397651) (lf 15235326147) (lf 1080992018976014504) (lf 3375473)) (node (lf 1315075282931302404) (lf 12175256455500821782594) (lf 9298240007368015970476) (lf 1245319)) (node (lf 15906218155) (lf 119311307415701) (lf 141303956185305) (lf 2031768)))) (node (node (node (node (lf 1204359) (lf 15302295652) (lf 1204359) (lf 1204359)) (lf 16040452267) (lf 1108007568553853078) (lf 141304358953199)) (node (lf 82814444134824463330082835) (lf 4094124061) (lf 876643) (lf 3195205)) (node (lf 10805813403) (lf 125908377215173) (lf 131407411765419) (lf 3473789)) (node (lf 92370185240710) (lf 14027432139) (lf 140203773485263) (lf 16107233392))) (node (node (node (lf 1105927) (lf 116561655005256) (lf 1105927) (lf 1105927)) (lf 1080961228892078224) (lf 6107521051) (lf 141304224751857)) (node (lf 117108525703317) (lf 1564735) (lf 130307497681093) (lf 3408215)) (node (lf 12819095703) (lf 118210990497987) (lf 68726792478765) (lf 1376261)) (node (lf 58827831894059) (lf 16040730831) (lf 141303419347177) (lf 13422960712))) (node (node (node (lf 1286289) (lf 139652204838996) (lf 1286289) (lf 1286289)) (lf 103366241173668) (lf 1024077) (lf 3383707)) (node (lf 963853893275631750) (lf 4228358193) (lf 136905372803301) (lf 3408231)) (node (lf 11208532131) (lf 128107668906181) (lf 139104127639757) (lf 15704563818)) (node (lf 1053944578930204834) (lf 1080978823225868432) (lf 203416228479026) (lf 17046683665))) (node (node (node (lf 1433759) (lf 16644866148) (lf 1433759) (lf 1433759)) (lf 11584834533905444192282) (lf 140202699612367) (lf 3522851)) (node (lf 10404368998033204142098) (lf 1017924579749298371) (lf 61030211084363) (lf 3482023)) (node (lf 99517413499043) (lf 129206375243971) (lf 7584211051) (lf 1474695)) (node (lf 12684992677) (lf 14295793812) (lf 136905708339416) (lf 12483625018)))) (node (node (node (node (lf 1597587) (lf 16912908412) (lf 1597587) (lf 1597587)) (lf 8781505959783715651750) (lf 136903762043081) (lf 140204310388959)) (node (lf 10403111059) (lf 103916399665325) (lf 15369789635) (lf 3408201)) (node (lf 12684894365) (lf 8412670170696942895236) (lf 1071986469458493610) (lf 3408255)) (node (lf 128104984289447) (lf 15906513101) (lf 1080995317913600174) (lf 16912539772))) (node (node (node (lf 581639) (lf 128656283091016) (lf 581639) (lf 581639)) (lf 417811) (lf 14899962010) (lf 141304157634800)) (node (lf 7822122132367603810436) (lf 8523341871) (lf 128108474179749) (lf 3391835)) (node (lf 1318945) (lf 963883583378350214) (lf 68727060930637) (lf 12482723845)) (node (lf 102816082665643) (lf 14966972615) (lf 141303419314385) (lf 14362484822))) (node (node (node (lf 1417349) (lf 131955757547606) (lf 1417349) (lf 1417349)) (lf 103366241058964) (lf 8523604059) (lf 3178765)) (node (lf 720660063086346376) (lf 1441185969645944864) (lf 136904835899561) (lf 3359083)) (node (lf 11476983971) (lf 7969930299079227113608) (lf 132507057823917) (lf 2031749)) (node (lf 7315234859) (lf 5704933395) (lf 16510632114) (lf 12483493946))) (node (node (node (lf 1187857) (lf 16644915306) (lf 1187857) (lf 1187857)) (lf 103916399648923) (lf 1144036915530088654) (lf 3309867)) (node (lf 120407060603027) (lf 55530505183301) (lf 13355938164705535475786) (lf 3424627)) (node (lf 125905692598437) (lf 129207314800843) (lf 7584210991) (lf 13422878792)) (node (lf 1433647) (lf 1540282755446358086) (lf 141304224653501) (lf 14631108698)))) (node (node (node (node (lf 73733) (lf 117660227125306) (lf 73733) (lf 73733)) (lf 11216124826914795126800) (lf 119311307448473) (lf 1153061708850118878)) (node (lf 1220629) (lf 139100906021021) (lf 1053967672365564066) (lf 3162443)) (node (lf 6375858207) (lf 43435608825923) (lf 62129722712165) (lf 3539327)) (node (lf 792726454291169416) (lf 5436465227) (lf 1657386792662171728) (lf 1245329))) (node (node (node (lf 1630343) (lf 139651399532616) (lf 1630343) (lf 1630343)) (lf 12148170899) (lf 745557) (lf 3219847)) (node (lf 1237015) (lf 69823216705567) (lf 1044961022799544484) (lf 3473761)) (node (lf 88521290481808) (lf 1477224663142154308) (lf 110016824881924623227781164) (lf 14227767301)) (node (lf 129205167038635) (lf 5436465225) (lf 9445818464107210014896) (lf 15302008932))) (node (node (node (lf 918828892453732484) (lf 125358956118106) (lf 918828892453732484) (lf 918828892453732484)) (lf 4228177943) (lf 8523604047) (lf 3293453)) (node (lf 972865490711134344) (lf 5033746499) (lf 132506789159081) (lf 3539307)) (node (lf 15235113123) (lf 8560262142083443753096) (lf 139104127590573) (lf 17046741118)) (node (lf 7315234853) (lf 6107586627) (lf 139654621749462) (lf 14630977626))) (node (node (node (lf 663569) (lf 138554572243056) (lf 663569) (lf 663569)) (lf 105015911211163) (lf 1144036915261587614) (lf 3359035)) (node (lf 120409073901723) (lf 112713432342723) (lf 131407546245347) (lf 3252619)) (node (lf 8412490009117514285188) (lf 1053962173398212802) (lf 69826438324271) (lf 14362402902)) (node (lf 4228243495) (lf 12617996332616565440534) (lf 16980476092) (lf 2031784))))) (node (node (node (node (node (lf 1204357) (lf 14228553812) (lf 1204357) (lf 1204357)) (lf 16040468655) (lf 999917878962077846) (lf 1720444884026638398)) (node (lf 1204243) (lf 846779546229620890) (lf 827491) (lf 3522881)) (node (lf 1286173) (lf 125908377182403) (lf 130307900137643) (lf 3391869)) (node (lf 319523) (lf 7315497035) (lf 132507192090799) (lf 15704342535))) (node (node (node (lf 1220741) (lf 16644522042) (lf 1220741) (lf 1220741)) (lf 797232803100295312) (lf 1117012018962432152) (lf 141304359002361)) (node (lf 117108525670547) (lf 1135011022429913244) (lf 13134568224772871192612) (lf 3473749)) (node (lf 10671579287) (lf 5839052867) (lf 59930565189709) (lf 1187973)) (node (lf 1044931881915941000) (lf 7449862223) (lf 141303419363565) (lf 12482723857))) (node (node (node (lf 7379382255801213173892) (lf 131955623329876) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 103915996995733) (lf 696397) (lf 3482023)) (node (lf 118208171548823) (lf 139650796044446) (lf 196819158614054) (lf 3424613)) (node (lf 3422904355) (lf 128107668906183) (lf 139104127639781) (lf 14630821978)) (node (lf 837765199746654370) (lf 941365585509941392) (lf 811091) (lf 2031761))) (node (node (node (lf 1302663) (lf 139652607492186) (lf 1302663) (lf 1302663)) (lf 11584834534455804051498) (lf 122610245099727) (lf 3522835)) (node (lf 50031738724379) (lf 13624729795) (lf 1117020815994978472) (lf 3408241)) (node (lf 95119098552483) (lf 12175328513094859710530) (lf 9298226494919463764140) (lf 1376263)) (node (lf 11879686309) (lf 14497259716) (lf 1153058410315186392) (lf 16912679036)))) (node (node (node (node (lf 1335431) (lf 15704948842) (lf 1335431) (lf 1335431)) (lf 12819226791) (lf 119311441764553) (lf 141304358953183)) (node (lf 10134659219) (lf 8389107771) (lf 811043) (lf 3227973)) (node (lf 10537361557) (lf 125908377247941) (lf 129207851638955) (lf 3539325)) (node (lf 95668787273862) (lf 13758980293) (lf 140203773485231) (lf 2031623))) (node (node (node (lf 73735) (lf 117661166649416) (lf 73735) (lf 73735)) (lf 1466419) (lf 12765570287405265141786) (lf 141304291885304)) (node (lf 117110136316053) (lf 516155) (lf 125909316706469) (lf 3424599)) (node (lf 14966579351) (lf 118211393167559) (lf 68727060930661) (lf 1376389)) (node (lf 58827831861283) (lf 13893198023) (lf 132507057856721) (lf 14227767313))) (node (node (node (lf 1417361) (lf 119861129461846) (lf 1417361) (lf 1417361)) (lf 103366241173652) (lf 1024029) (lf 3178761)) (node (lf 963857191877664902) (lf 4228259873) (lf 132506789388489) (lf 3424615)) (node (lf 11476967587) (lf 128106595131529) (lf 139104127639725) (lf 16107044869)) (node (lf 1417261) (lf 5839167571) (lf 2023651) (lf 17046839422))) (node (node (node (lf 1695903) (lf 138553766936676) (lf 1695903) (lf 1695903)) (lf 105016045559987) (lf 140202699612319) (lf 3178789)) (node (lf 102815008792731) (lf 1613893) (lf 61030211084331) (lf 3506545)) (node (lf 125905692565667) (lf 129207314784459) (lf 69826572574827) (lf 12482723847)) (node (lf 15906218149) (lf 1761367) (lf 140754200363224) (lf 13423149128)))) (node (node (node (node (lf 1597603) (lf 17047126142) (lf 1597603) (lf 1597603)) (lf 1450033) (lf 119311441666201) (lf 140204310388927)) (node (lf 12013723795) (lf 103916399665309) (lf 15369789603) (lf 3424585)) (node (lf 12684861589) (lf 8412670172895966150788) (lf 1062978719843958954) (lf 3441023)) (node (lf 128104447402121) (lf 15906480325) (lf 1144046262788145326) (lf 17046683655))) (node (node (node (lf 1122439) (lf 131954818023496) (lf 1122439) (lf 1122439)) (lf 3959840787) (lf 122060489179290) (lf 3162371)) (node (lf 7822230218758660702340) (lf 8523341855) (lf 130307497435301) (lf 3318163)) (node (lf 270367) (lf 963883583311200390) (lf 68726792429613) (lf 12483338298)) (node (lf 129204361732267) (lf 16040714439) (lf 141303419314353) (lf 14630469649))) (node (node (node (lf 1417373) (lf 16644751446) (lf 1417373) (lf 1417373)) (lf 319511) (lf 6376054863) (lf 3195149)) (node (lf 7969714099905612644488) (lf 1597507) (lf 128108474212521) (lf 3391851)) (node (lf 12013854883) (lf 8560226109437932765320) (lf 139104396091597) (lf 16912449541)) (node (lf 4094042157) (lf 6107619411) (lf 17114800375) (lf 13423018056))) (node (node (node (lf 139273) (lf 138554169589866) (lf 139273) (lf 139273)) (lf 103916399583387) (lf 1004422578034032798) (lf 3326251)) (node (lf 120409073885339) (lf 55531042054213) (lf 13355938164705535475754) (lf 3473779)) (node (lf 125906229469349) (lf 129207314768067) (lf 8523735147) (lf 14227767303)) (node (lf 3288719403) (lf 1540282755446358038) (lf 17181941996) (lf 15302197348)))) (node (node (node (node (lf 172037) (lf 119859250413626) (lf 172037) (lf 172037)) (lf 97318524526761) (lf 136903762026649) (lf 1153061708850118846)) (node (lf 46731190509587) (lf 139100905971885) (lf 1876069) (lf 3244363)) (node (lf 10805829787) (lf 47833655337027) (lf 68727060930667) (lf 1105925)) (node (lf 1044931881915957412) (lf 6376005711) (lf 1657386792662171696) (lf 1376273))) (node (node (node (lf 1122313) (lf 117661971955796) (lf 1122313) (lf 1122313)) (lf 12550824099) (lf 745549) (lf 3227907)) (node (lf 5838659603) (lf 140200551866543) (lf 1062975421309026468) (lf 3490145)) (node (lf 88521156264080) (lf 1477220814650114056) (lf 132507057873125) (lf 14228168788)) (node (lf 102816082649251) (lf 62127843418185) (lf 8892402629997261095088) (lf 15704662122))) (node (node (node (lf 9961593105864873607174) (lf 128657491050586) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1396149972701069334) (lf 8523603999) (lf 3326221)) (node (lf 972865490711117960) (lf 97322144410151951708749891) (lf 136904835670185) (lf 3309933)) (node (lf 8338730055520019054755) (lf 1663051) (lf 9298240007368016167116) (lf 1105937)) (node (lf 11879686315) (lf 6107586579) (lf 141303956300009) (lf 15302066276))) (node (node (node (lf 1187977) (lf 139654083887216) (lf 1187977) (lf 1187977)) (lf 102816351084699) (lf 778321) (lf 3391803)) (node (lf 120409073868947) (lf 117111478853827) (lf 131407546245323) (lf 3449251)) (node (lf 8412526037914533249156) (lf 1679437) (lf 8523735119) (lf 14630469639)) (node (lf 7449468967) (lf 122610110881991) (lf 2089087) (lf 16912810108))))) (node (node (node (node (node (lf 1335429) (lf 14362771542) (lf 1335429) (lf 1335429)) (lf 11745452199) (lf 1108007568621101206) (lf 1720444884026638398)) (node (lf 1812127763) (lf 855786745484361882) (lf 7181475939) (lf 3547567)) (node (lf 270365) (lf 117111747322053) (lf 131407411962059) (lf 3416479)) (node (lf 385063) (lf 630853) (lf 140203907735759) (lf 15704580202))) (node (node (node (lf 1351813) (lf 138550948364346) (lf 1351813) (lf 1351813)) (lf 1080961229026328720) (lf 1117012018828214424) (lf 141304359002353)) (node (lf 117110136283283) (lf 1135011022429847708) (lf 130307766132963) (lf 3490133)) (node (lf 12819095707) (lf 5839118407) (lf 59930565189677) (lf 1245189)) (node (lf 1400875) (lf 14027448523) (lf 141303419363561) (lf 12483436602))) (node (node (node (lf 7379454313395251101828) (lf 16644735060) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 99517816152213) (lf 1024085) (lf 3514795)) (node (lf 118208171532435) (lf 1144019321196232862) (lf 196819963920422) (lf 3457381)) (node (lf 6644129827) (lf 119311039013061) (lf 130307900350669) (lf 15301640197)) (node (lf 1053937981860438178) (lf 1080978823360118928) (lf 811059) (lf 16912449553))) (node (node (node (lf 1433735) (lf 128658162139236) (lf 1433735) (lf 1433735)) (lf 11584834534455804051482) (lf 140202699612375) (lf 3162395)) (node (lf 50031738740763) (lf 15235342531) (lf 1117024664621220008) (lf 3441009)) (node (lf 99517145063587) (lf 120410416455883) (lf 9298240007367613317292) (lf 1376391)) (node (lf 12685025453) (lf 14497259668) (lf 140754200477928) (lf 17046896766)))) (node (node (node (node (lf 1597575) (lf 16107602032) (lf 1597575) (lf 1597575)) (lf 16040452263) (lf 136903762043093) (lf 141304358887647)) (node (lf 10403094675) (lf 68723570860077) (lf 7181459523) (lf 3211591)) (node (lf 12684861595) (lf 7822338331541218279556) (lf 1071986469458690250) (lf 3359103)) (node (lf 95668720124038) (lf 15906480331) (lf 1144046262788374734) (lf 2031751))) (node (node (node (lf 188423) (lf 119860189937736) (lf 188423) (lf 188423)) (lf 483379) (lf 122610245001371) (lf 141304291885296)) (node (lf 117110136348821) (lf 8523341883) (lf 130307766132933) (lf 3473751)) (node (lf 14966841503) (lf 927851487757353094) (lf 62129722662989) (lf 1474565)) (node (lf 10994520702001000833058) (lf 14966972619) (lf 141303419347153) (lf 14228267092))) (node (node (node (lf 1679505) (lf 125358687682646) (lf 1679505) (lf 1679505)) (lf 99517749035156) (lf 1826911) (lf 3211529)) (node (lf 963857191810515078) (lf 499761) (lf 132506789388457) (lf 3457383)) (node (lf 12013838499) (lf 128107668971721) (lf 139104396091621) (lf 16107217008)) (node (lf 3288703019) (lf 6107603027) (lf 2023603) (lf 1376408))) (node (node (node (lf 1695919) (lf 139653278580836) (lf 1695919) (lf 1695919)) (lf 105016045559963) (lf 140202699579599) (lf 3309861)) (node (lf 120407194837147) (lf 55530236715075) (lf 59930565173291) (lf 3359091)) (node (lf 125906229436579) (lf 120410416439491) (lf 8523751535) (lf 12483354682)) (node (lf 15906349229) (lf 52232641470535) (lf 2072701) (lf 14228455508)))) (node (node (node (node (lf 873787397950718084) (lf 109963645616186) (lf 873787397950718084) (lf 873787397950718084)) (lf 7583703087) (lf 136903762043033) (lf 140204310257855)) (node (lf 12013756563) (lf 139100906021045) (lf 15772442819) (lf 3457353)) (node (lf 846764701413228692) (lf 8412670172896167501956) (lf 1071985919098699946) (lf 3473791)) (node (lf 128104447385737) (lf 1062963875027697860) (lf 1144045712696787118) (lf 17046757502))) (node (node (node (lf 1237127) (lf 16644636744) (lf 1237127) (lf 1237127)) (lf 12550840499) (lf 14698496154) (lf 3187075)) (node (lf 7822230220957683957892) (lf 8523341883) (lf 1062977070778040516) (lf 3375457)) (node (lf 270365) (lf 1646665) (lf 110016824881924623630434348) (lf 13422362629)) (node (lf 102815948431523) (lf 16040845519) (lf 141303419117745) (lf 14630920282))) (node (node (node (lf 1679517) (lf 138552827412566) (lf 1679517) (lf 1679517)) (lf 4228276263) (lf 8523604055) (lf 3244301)) (node (lf 972865490711134356) (lf 4765294659) (lf 136905372803273) (lf 3441003)) (node (lf 15235080355) (lf 8560262138234951729288) (lf 139104396091565) (lf 16912523388)) (node (lf 7315267629) (lf 5839151171) (lf 16712130775) (lf 14228324436))) (node (node (node (lf 270353) (lf 139653681234026) (lf 270353) (lf 270353)) (lf 105015911276715) (lf 1144036915530088606) (lf 3211569)) (node (lf 102815008776339) (lf 55531042086981) (lf 13355929156955920744490) (lf 3506547)) (node (lf 125906229502117) (lf 981897982156300482) (lf 7449960527) (lf 14228185172)) (node (lf 4228259887) (lf 1540278906820018198) (lf 140754468831420) (lf 15704850538)))) (node (node (node (node (lf 303109) (lf 125356808634426) (lf 303109) (lf 303109)) (lf 132503030849709) (lf 136903761928345) (lf 1153061708849987774)) (node (lf 99516071190675) (lf 139100905971869) (lf 1603340847750594628) (lf 3342667)) (node (lf 10805829783) (lf 4899528771) (lf 62129722712141) (lf 1089543)) (node (lf 8560081976655523119240) (lf 5302214727) (lf 1657386792661942320) (lf 1376401))) (node (node (node (lf 1188959098322862084) (lf 119860995244116) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 12550824083) (lf 1024091) (lf 3326211)) (node (lf 5838725143) (lf 140200551866527) (lf 1062977070777794724) (lf 3514795)) (node (lf 2617548835) (lf 1477224663142154248) (lf 139104396091627) (lf 14362001413)) (node (lf 129204361715875) (lf 7583965261) (lf 9445818464107209818288) (lf 16107044881))) (node (node (node (lf 1302673) (lf 131956025983066) (lf 1302673) (lf 1302673)) (lf 1531963) (lf 69825364451415) (lf 3162383)) (node (lf 1269787) (lf 13356277955) (lf 1117024664621449416) (lf 3342701)) (node (lf 1351717) (lf 58829979623499) (lf 9298240007368016167084) (lf 1187975)) (node (lf 11611234469) (lf 1744981) (lf 141303956299993) (lf 15704719466))) (node (node (node (lf 1319057) (lf 16913465468) (lf 1319057) (lf 1319057)) (lf 855787295844221098) (lf 778273) (lf 3440955)) (node (lf 837756402579759250) (lf 125907571876035) (lf 131407546245291) (lf 3187075)) (node (lf 8412526040113556504708) (lf 5436448843) (lf 8523735087) (lf 14630838362)) (node (lf 11879702699) (lf 135804653084887) (lf 210015244632158) (lf 17047027838))))) (node (node (node (node (node (lf 1597573) (lf 14631207002) (lf 1597573) (lf 1597573)) (lf 12819226795) (lf 1108004270018969750) (lf 1720444884026638398)) (node (lf 3422740499) (lf 1548349) (lf 6778806307) (lf 3424579)) (node (lf 499741) (lf 125907840344261) (lf 131407411962027) (lf 3441021)) (node (lf 96218610196643) (lf 893005) (lf 140203907735727) (lf 16107044871))) (node (node (node (lf 1613957) (lf 139650460008506) (lf 1613957) (lf 1613957)) (lf 1080961229026295952) (lf 1794139) (lf 141304358969585)) (node (lf 99516339658901) (lf 1135011022027194524) (lf 128108474425541) (lf 3359063)) (node (lf 14966579355) (lf 98530627489893313900199942) (lf 68726792478797) (lf 1245317)) (node (lf 58827831877675) (lf 14966989007) (lf 132507192074417) (lf 13422362641))) (node (node (node (lf 9887797121271134814212) (lf 138552693194836) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 103915996881045) (lf 696349) (lf 3547567)) (node (lf 711652314142883974) (lf 139650795946142) (lf 1612349146315407398) (lf 3359079)) (node (lf 87650737709102135901454371) (lf 128107132035269) (lf 130307900350637) (lf 15301910628)) (node (lf 1053944579064430763) (lf 1080978823360086160) (lf 679987) (lf 16912621692))) (node (node (node (lf 1695879) (lf 131956697071716) (lf 1695879) (lf 1695879)) (lf 11584834534455803985946) (lf 122610245099679) (lf 3277083)) (node (lf 50031738707987) (lf 15235375299) (lf 1925227) (lf 3457393)) (node (lf 125905424130211) (lf 120410282221763) (lf 1957999) (lf 1474567)) (node (lf 15906250925) (lf 118761551593620) (lf 140754200477912) (lf 1474728)))) (node (node (node (node (lf 1335443) (lf 2031796) (lf 1335443) (lf 1335443)) (lf 16040583343) (lf 119311441764505) (lf 141304358756543)) (node (lf 12013707411) (lf 8389107757) (lf 15772459235) (lf 3375433)) (node (lf 10805813397) (lf 8412634141899923931268) (lf 1071986469458690218) (lf 3383707)) (node (lf 128104447402149) (lf 14027432133) (lf 1144046262788374702) (lf 16912449543))) (node (node (node (lf 319495) (lf 125357748158536) (lf 319495) (lf 319495)) (lf 417827) (lf 14899962058) (lf 141304291852528)) (node (lf 6641530511650192507012) (lf 1040447) (lf 130307766132901) (lf 3490135)) (node (lf 8191210140627843104918) (lf 963880284776317062) (lf 62129722662957) (lf 1474693)) (node (lf 10994736874783114616866) (lf 16040714443) (lf 141303419347121) (lf 14362001425))) (node (node (node (lf 1286277) (lf 128657222615126) (lf 1286277) (lf 1286277)) (lf 846776247694688404) (lf 6376087639) (lf 3227913)) (node (lf 119307280507017) (lf 401441) (lf 136904835899593) (lf 3506535)) (node (lf 15235063971) (lf 8560262142083443769540) (lf 132507057823949) (lf 2031621)) (node (lf 4094009387) (lf 5704933443) (lf 1859763) (lf 1474712))) (node (node (node (lf 927837191354318982) (lf 131957099724906) (lf 927837191354318982) (lf 927837191354318982)) (lf 103916399648939) (lf 140202699579551) (lf 3162411)) (node (lf 102814874558611) (lf 55531042021443) (lf 59930564976683) (lf 3391859)) (node (lf 99517413531813) (lf 129206509461699) (lf 7584211023) (lf 13422362631)) (node (lf 8707709976289488486564) (lf 47834326425623) (lf 208915598770236) (lf 14362673238)))) (node (node (node (node (lf 1089541) (lf 116560715481146) (lf 1089541) (lf 1089541)) (lf 7583703085) (lf 136903762026697) (lf 140203773386943)) (node (lf 801725406134829203) (lf 139100906021037) (lf 15772442787) (lf 3490121)) (node (lf 2080595991) (lf 1630279) (lf 1941613) (lf 3506559)) (node (lf 128104984289417) (lf 1695823) (lf 1974385) (lf 1245201))) (node (node (node (lf 1368199) (lf 138551887888456) (lf 1368199) (lf 1368199)) (lf 12148170915) (lf 122060489179290) (lf 3195139)) (node (lf 7822230220957885309060) (lf 69823216705583) (lf 1062977070778040484) (lf 3440993)) (node (lf 88521290514576) (lf 44535120453701) (lf 110016824868412175078228012) (lf 13422862408)) (node (lf 129204227498147) (lf 8781650092566125297862) (lf 9445818464107210014928) (lf 15301640209))) (node (node (node (lf 1679533) (lf 139652339056726) (lf 1679533) (lf 1679533)) (lf 3422871575) (lf 6376054815) (lf 3260685)) (node (lf 972861642219094152) (lf 5033730115) (lf 136905372803241) (lf 3457387)) (node (lf 12013887651) (lf 8560262142083443769480) (lf 139104127590605) (lf 17046683653)) (node (lf 4094009381) (lf 5839151123) (lf 17114783959) (lf 14362542166))) (node (node (node (lf 401425) (lf 16644964464) (lf 401425) (lf 401425)) (lf 105015911276699) (lf 1144036915530023070) (lf 3424567)) (node (lf 120407194820755) (lf 97926090784102505085681668) (lf 13355938164155175485482) (lf 3539315)) (node (lf 6641602578041397330052) (lf 1053955576194228418) (lf 69826438324303) (lf 14362001415)) (node (lf 3154468903) (lf 1540282755446259734) (lf 17181941948) (lf 16107503728)))) (node (node (node (node (lf 565253) (lf 128655343566906) (lf 565253) (lf 565253)) (lf 132503030849705) (lf 1117012018962530504) (lf 1153061708313116862)) (node (lf 117108257235091) (lf 851282596235411612) (lf 1603340847750594596) (lf 3375445)) (node (lf 12819112095) (lf 5302198343) (lf 62129722712109) (lf 1187845)) (node (lf 1044928033423917192) (lf 7449731147) (lf 1657386792527724592) (lf 1474577))) (node (node (node (lf 110512261243017) (lf 125358553464916) (lf 110512261243017) (lf 110512261243017)) (lf 837768498751226002) (lf 745501) (lf 3416479)) (node (lf 87421443301523) (lf 105015844126878) (lf 196819964149830) (lf 3375461)) (node (lf 2885984291) (lf 1477224663142137864) (lf 132507057873101) (lf 14362386518)) (node (lf 129205167055019) (lf 7583965257) (lf 9445818464106941382832) (lf 16107315312))) (node (node (node (lf 1433745) (lf 16644784218) (lf 1433745) (lf 1433745)) (lf 33539064422427) (lf 69825364418639) (lf 3211535)) (node (lf 32437673631771) (lf 13624713411) (lf 1117024664621449384) (lf 3285391)) (node (lf 55528357404707) (lf 58829979607107) (lf 8855504637150434525356) (lf 1245191)) (node (lf 12684992683) (lf 1531270608053633044) (lf 136905775456473) (lf 16107372656))) (node (node (node (lf 1450129) (lf 17047683198) (lf 1450129) (lf 1450129)) (lf 855787295844221082) (lf 193520355377184) (lf 3522875)) (node (lf 981871590655615122) (lf 117111747289283) (lf 130307900334283) (lf 3219847)) (node (lf 1368103) (lf 5167996997) (lf 140203907735787) (lf 15301640199)) (node (lf 11879702695) (lf 122610110881943) (lf 210015244632126) (lf 12483723322))))))
set_option maxRecDepth 524288 in
private def p2465319 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2584242849b010201fc030805f08aa265c3df8931093e1afc324870d131e020403f804d009618a42fe85630ace16ea31fc9610f76121431f87cb08aa265c3df84d512be262c3d4463f8d4e1f1c31f87a90d83105c4bc463f8d4e17843dd848512c21f1c290849f0d7e192436386c10c7e1b8c4cd46a78bc225843dd84850d4e127c4b2c5170be51a9e35f8649134613543d486a7079625943d649a38bc2012c24d804d0abe17ca4b4c44512d126862b384be933b15ac2fe498b893e1afc32486c71315265e2428519132d257e3dd808100fe018402f8517126217844af46a78642189c2e987bb090a1a9c36383f1097e11342b386189263148449886290f8d23a64b087bb090a02643cc899d0f5a1f0c20a841d0f621ea41e582f311d1267e22a8994933b106c3e1499b8f76266c3df83bf0ad216624cdc04d0096126c2b187bb090a020403f85bd0ace250a4ccc6230bed265e2b589910bf926562b985fc91db0ab447645f58c4a17d2472c5d711c9264e31285f28d0712642e846478c8e1a0a4c8c70d0c921afc24f498f8b2a16fa4c6c31306660d4a4c5c321131315cc25f49878ad6260e22a85fc92c31eec242815d12c218fc36487c313061e724c2c88712e9260e03f807b0332068c0bf84d711361efa443c8870d8526061df85988b3f0efc2cf497f8642130a4bec573098125864b0879c92f70f543194979888a1eb24bbc4850a460bd424e4931810201fc28b8519126125d629085ee92e7174c2e849718c5217ca4b7c6230be525b624289638a32127231bc6ff0c6d227644e805a92c31eec24289630f7e14642b4896092d724e419c49618d82057424e87c305d625843d482f30f5a10343d8889786420efc2cc88970dc12586040807f00f6018402f875d0822136c0ce896106a5258e0ae896b12c50e0e27b84f307060d824b5c07f00f6068c2f087c292c71eec4b185170a4225a62f987c692c71b040ae87bb090a12744b187a905e61eb44b287c292cf0a542fb496588361e624b1c07f00f613640d14961831a004c199495f8b2a16f2328c651008d18d622684510c692576179849c8c6b10bc3da46338c6a18ca4a7c32107e124c62e087be8d331bf434c42a385be0e2c18942a18546014c150491787220e3c25a48eb806a00e420487788e7b215c20688488d43103c203469f85fa12e234ac6e90d29190e15785fe80371d3c350801b0e5a174c3ab85d50d3e1cf200dc72511d6179c00f80190836107420a87390e6a1cf4321801a91d71c942f285d50ba617ac4a7873c8d8b0c8422a86490d4e0fc2351c8e70e011a863a7872d0d4617542ed86a08d471cb43a786c50d461784129872909a2242c3a2873509060c84471894d09851b1639e874f0e5a1a8c2f080b90e52134448588ea8d471c942f484150d4324c439e46438d421a8c31f86430d221b1448b833e92b715fc460493388aa256248bc933122d2566157860092af115448d895591ba0fc24a9c6fb0d55254638786a6929f1d5c157894e92631c9434f87570c46174c3a985e9083624c234fc725055e253c4a5869e929f106c34fc73900361a7c48d494d91ae1afa499c4c91265252e05583e49293172c4a3c173099a12da49dc29d053624ea4a2c48912870c8425f4941891e174249fc0a501f6025a49ec173099a123c29d84b69277154c02c49398d8e1c3c34749378b9e143a49ac455120924ce47187449263111439c492f85ba0cb2496c0fb050924ae2a780589253239c35f49278af617f2474c8e911a9238e00f801d11c5249618484b49227154c48949238ada248624184be923f120c261491d890615b4260491b88aa1802352c61b0d4a187248cc20b00dd1a7e34f870c922f0efc3a549158e0a1b02489c55500b124462ea88ce921f13542f1490d860a0f8a332c6fd0cc9242e26d85e8921308d413f49078a56234a482c56d0bf9240e324870d0c01240614a827e91ff091c25d48fd8e1a1924370859a8037007c00d83cb07bd23ee23188f986e210da47bc55900b11c0e382870291eb10342f448f3881a179a478c4110bc523be31f86c891d71cd43a2848311d523b622886008d4b11bc2c3806e8c8b191435248eb803e007400c84a10d8218fc348833b062e101a474c3df0d8a1ba435148e78e1e1c32472c4650811238e24184a08cf3192433c48e18456172234bc6450d2d237e20b85e291bb1aac46dc6fb0e252366205840691af1c3c36348d585e61282469c483093d23461e685c8919f103420241f383e606b2466c4b9096e0e4c2a88058919712e425b83930619230e1d988c29193070428a48c7890a146427948c5890a148427846d18e1e1b42461c20f00dd23062e986270c3122fe1c68434917b0e342f948bb84e210c245cc2bd057601ba45bc4930ba122d62c286250c31223605e80bb111922ce37486cc9163175c15e846f0c4122be13f88ad825a10c2455c0fb086122a624e88a78c861b12452c27f0b9a186a34fc6490d3d228e25d84b509a205da44bc649112d228614c8894913f143c28a81ed071a016244ec65f0c73011c31c8652913715a426046338c66000244cc001008e18cc37e8650912f1b1c25f48958a96152402c489386e22246234842e911f0ad42ff488d83060614445c00100b618dc37f865e9113197c02d48878c821c1a442c2e105be1432441c0ab07cd) (q (ReplayFast.packedGroup 6 0x196c02346558caa011a31ec657008d000631e80008c7718ec000494d89062532446c02d111926be04a89ae94ab123c52a4a398ad22512480c2351201086603b821882c300740b0432780620c9a17bc01f05ed00f600c803c9337133c4cd492f83ba28e2352c07f14c90f2604086a4878f00e4497433381020f1a198c03906650cbe01c832e865b00e4198431180720cb2013c027062101160198044878b02041e443c381020f0a114c081078902be01180ae8167008c05940b1804602c205ac0230169088e03f8222844f01fc11341f380fe08a209cc07d027101060198040827701f409d40438066010a0e6c1cd03e5230e01c88c2818f00d406340cb806a032a064c0350191062e01b818a819b00d4066430d804e0c3205bc023016d089603f8224826f01f409b4189806e06220c6c03703190c4e0138312861f009c1874315804e0c520bec02502f905e6012817882f700940bd4177804a05da51dc023147527f61c589fc8547009c1514a6989a217a2533c16502de0712532c1db0449298e02b82a694c30dc421743a98b720ea42e04a5f866e1662374c371076d1b5e37486d694bb140c21a4a5b88ba20f2369c7050da529662e9861a94af0c1c25e4a558a8a14341c584b494a7049c13f4a518a7e150402c465d837209f202dc65d00b5293e2b6859c8d6707840e24659808e1acc32c4a4d88ba0f4c1f84a4b8a3617ba524c2eb0671291e01d8a458426068a49bc483107d18de31b80008dff24dc13e468b8df21a2a344c6ff0d11290e26d8a41883a17aa51fc4db0bc928f628c88409477023408580b49473052c0be4a37807e107406c4a358d4617ba245c18309161302478c5d509b623c2519c451132928c60e0827c945f08d413e499b8baa266a516c5d50bd128ae17e84b49453084c0bf81a0944f0ca42004a25893e166c260815d1441288e23286209443084c50fc17f033128762ea8a18943713442f2470f8b321b1e38786c69433136c4cd4a1789122102504c3d3107927d618384b493c30a1413e810d113d24ae02d865d0c9515762a8892a8ab7156c02b855c936b08b415a826492770154029855e921f17dc161c431085e07b408688bd00b10b061618069058123be4da888e9197015402b829e91730efc2b4851b0b3122d61268249022602c2454c28b103d1a9e465802709711a961c883c2848309042ea86270eca16ae26b85e48483175445a86a70c4e1a942ea88b50c4e243c35382410b0e080450484d70c4e1a9c48785d5116a22e41208587040228242d585bd11521ccc3ff891311d70a742fb48a98c4e1a9c48785d5116a23ac12085870402282447785ab0b7a08b445446ef8dde1722454c5170e5622a448989f50bed23be26485ab0b7a24ec2fb42418d4e175445a824100dd23460b384b6919f201c2fac4391005090631385d508de18642b38129119e1a9c45a88b911d6243c4f084050812105418b892f065a0b942e8822b140e17d41208a0d0bca135c3ed84830fe21fb425f88ef11a123ae2ea88b50d4e189c1f584650c3a1864475858700de28560928430942715342f94919806e2462508c5870576186a45ac46d1169283e011802707cd243e2ea8411121d283626484bc9417079414f4a098b7216fc2a983c29153120c3f587f111521fb2502c40d07c922a617988a911a116ae2d585f28d4f189c2ea80490096264c2fb8a051412186c14f86a70bed282631385d5140f16842f24a058c4e17dc14a87a094071e340374a018ba6175c42949e193c210224ffc10d0869197637e865c915322a437949fd85be0dda4fdc85f082e20b24a6c4bf129a12724fcc0230226244a4afc5c912be0fc249dc747127620224fbc023004e0fa24fac113053a0f94206880e93e7057446949ef8c4627ba4f8c5d30c4e178a470c08100f60c5c47049ef8ba61862361c6fb05d61b0c24e49ed8df61b0a366c6cd0e2927ae28584368d271bec34949e98a160a124f3c09501f927962b484be92bb120c295895c93c722cc35649e1865a004400982e513bf08fc2e849dd8e26256246dc5c90bfa236c37846cb8c021b2c38949db862e248a365c6fb0d96248a4ecc2351281275e38a859d0dcf1ba437349d58642274e1df833893a3175c20049cf847217424e6c4cb1249272e2a6808100fe18a426485c08cbf175c30c465380b6197c37f82170ca6011a4e4c3211241271e2b6832112aa17f2330c66100b51aae37d86ab129d271619089c387e21ab4366c6e90d9a12fa35dc6bd0d75270602e875d0156029406349bf85f613724dec6110a1926ee4a886b49373018402e847891e7175447949b7932e13124dac5990e1b1c34387c70f0dc126ce2b48489097d232624b88c893430c5c4d049b1814a093a4d7c98b0ba126b620a879893570abc30249a98a0e0a124d3c4150bcd190636586410e2617f24d2c5930a19268e28b849c933710442f448ef91de1bba33bc6fb0ced265e389898d8df61b2a324c6490e1a2562376c6490dda17224c5c00f002212624afc6a90e0a1bba498c08100f601843ae804d0e462632470c35106421ea2353c05f00ba0a5415f463f8f7612144b0863f1262127c35f86490dda1b1c35385d30936020403f807b009a1c8c31385bf0ace12fc18b83210f52105c1a987ad06260f2c17088e10ba124c628c89310f7d1a9e3e587bb0c7e) (ReplayFast.packedGroup 6 0x74e018856d090614ac2cc859b07760cdc24e86bf114e239c38485ff0bde07d408c810703a618e20fac56d0a5607e40fa891d0d8e166a5bbc123018d04661d0811911112dd6269803f06a9226e244889a96e7002c006803496e3101c1d883c696df0ecc1e34b6d93da234a385c67f0e152dae1e587ec96d30d0416e830e96cf26344a98b6292db25b4494899c96cb229c32b4b4d80f22d3247bc55711ed2d8e1908b61897e170c1f84b5f8a5e166a5aec2df16b70e2c1874b5988622cac1f44b57888a21225aac64f0ca92d3e1e5894e96970fc418dcb4b067106be18d8b4e828b05140d74749883a1d225a9c38b08692d4625b84bb099e0c32493c57b063e1b344934b4f87aa0fc25a6c0770b390fe64a983f8969725443474b49882a28b25a3c17f12392d1621c885c96871a341934b41877e167259fc32110a92cf620b8b0a96772cac2184b2d965a10ba59cc53b09692cde25d87438e86144a59ac08504c904161df810508fd2cce1dd851d0b312cc624b85d0965f15cc4394b2d824e10d2595c10b011a02ba594c10b07d12c9e2a185f8964b0b8c1d5831096470694287428d851a17bc0e8826296430e241e14b1f8f420024006800b0de92a7e54f870081d310f4222883c810b045c04280e8963b0c8419e4b1b80161bba58cc00b0df92c5e33d8264962b221c2f74b13891e12ea588c57310e12c3e1dc847e89db103420d87d6835f13b40d74b0d86d60f0a585c30907c52c2618183e2960f22cc32b49558bce133c210445f88be255449346ab8d561c4a119c2330c652c162b6880c96070c5c19c433b85e60cea580c45515e50f3e1e783d10c6d2bfe24784b695fb05440e14afb8796215a57cc48311a92bde5738888891b0f3c246865a95eb125c0db850e95e70f2c1f94af18796196a577c00d001200da4ffc48f0a8e12ea1dec52d077a1662161c5f7058617ca487c5f70be607b44fb890f13fe150c2ab8059021a044c21a83e915db0eb44fe4aeb95d209924ffc5f70be607b44fb890f13fe044c02c88bd086a023453a49ff83da27dc1f283e9082e0e4c187805905be27fa574c67f0e312b9e22384430c712b962b6888e95c70f3c1e8863295c315cc2ff4adf87b618ea56ec0470db92b6e20685d50bc52b6617583e295af15cc4474177897212d40f58176922f245c1e14ad587b60f64072888a95a721bc1df883095a31a643284acf908e10e44304ab5956a20ea566c3cb11b52b2e1e589c6959323742fe4ac790f2271c41b4ac58a8617ca561c4891389236e244857311b52b062b9884e957f0c0c1744abd8912219215cc57310c90ade15c82b711392aee3898ab9845a196a073c0e711312ade03c807508fd1ed63da800d0012002c35e4ab1956220fa55ac43910952ace2e9861c956310e442c4aaf8d0e1c42556c63b0d352aae403844f10092aa641e844f10752a9e2418686954b2124551c43910c52a861e983f2953f239c5364a9d953a114422a884a953b215c2278862953706cc2884a99887a217a54bc3a707620d5a54aca8505ca101a4f0c1c113c10d161a283490b752a4e09380fe9523157402c830b09752a3e0e08a510a1d2a36528850c951701b41d6851503c2070a544c3b1075a0ba2543c06300ce11ca542c039006a101a541c7df11721f4a540c12b019529fe1d3833294fb0ec4198497d891225f253dc43d10b529ce5398a7990ea14844364a778ad213c253ac12701f929ce43a8a6f10d923a647487b894e3120c290849c94df121424e47758eea21bc290886694db0ad43004a6b876a11dc532c0690b2524be1da85930f2b01a423c4791804a008c126478d892e11d611b85d088e311d403584708f13019c03184788f0b16942d4850c8f0312542e8477d825603323bcc2370ba2053c124404580f601123bac51b0a5621923b8c0fd08691db6009815706ea14523b0c2df05fe1d823aec00f04721d723b4c05501f91d96012802304a11d8628681e10ac91d0e0a587428ebb02943adc24d049607a40bc475586e60dac18783e28ea3123c181874d86e60ba23a4c4cf0bd1078628681e10a291d0e0ee81768e4710f440d40158e9a0052390c73f0eb51c6e39d871a8e0b1d5438246fd8ea21bf237dc7590df51be63a486f88def1cdc37b46f58e5e1bd2379c7270de51bc63a386f08ddf1cac37746df8e661b7a35ec7430d791ac639186b08d5f1c843574033804200ca014c71d00511a0600b86808d4b0094497406f83fa1a92022c02100890106010804080870084021403d80e600ac01e400d801a01ba005c00b00dd0026004806e802b1e2400a475b8ef2005238dc77500291c163c880148dfb1e3400a46fb8f2a005237cc78500291bde3b880148deb1da400a46f38ec20052378c78100291bbe3b280148dbf1db400a46bd8efa0052358c75d00291abe3ad801480cb019400a406380c6005201cc039002900de01b8014806700cc00a402980520052340c71b0029019e0338014806b00d400a40478d02011a000c681000119ce34086728c7b1b7c31e463b8df218ea327c6f90c9d19be37e866e8cb71bec32d42db8df60b6a343c7050ddd1a1638286b08cf71c1433d41478d0a051a044c685011119fe342867e8cd31af435745c98dee1722331c6f50b91196e37885c88caf1bcc2e442db8d0e0b6a0a3c669028d02263318088808f))) (q (q (ReplayFast.packedGroup 6 0x18d417287b506ee10c424b80910d6123865f487b907ba2f7c02f805d00c2013429585190f8e1eec3118497092a1f2c35883130ada238449188b30e2a223c3d285fd089a114445587b491c3172c18b88e10f62101c060879897df1efc5f6c62917c52fae07d843497d3172c2f484d10f392f9e1df82f30b322f96178849c97c711143e34be185c20c3a5efc5cb0bcd2f7617085ac97b70f4c5578b9897b3024c2e84bd780fa01ec02e8bd581b6036404580cc97a710e421787b497a30d5c3598358979f0a545174b5b910a2d6a5e6c1c10a252f16126824902262f125e5c23504922f26148829300b12f1e11b8493049a092425b84b902260e4c5e2c1ed00b12f0e0df827d041e143a5b0c8d712a22d825e0c0f302292efe210804106a52ef607b8430977710341f14adf87b22b7a5c2c23517092ee62fb85f305322332475c8eb11292ede1f484b3049d2ed609580c697631e44117863a975b029405680fe971b2e342184b7b8f32002c00680090de52de608980ae96e715a4405400380062de2577c00316f52a560018b7291ef000c47b45478006151a0fcc00303f10b0e00182c29523000c5774a8f80062a42546c003151d278600189e080cb000c032478980061e22543c0031519018e0018062806b000c01a40678006019a01bc003006d2a160018a848073000c01c4a5180062a522aec0030ab9244e0018a50916b000c45a48cd8006244a451c0031199228600188a280b3000c02c489f8006227a44ac0031129180e00188a082ef05dc37e841b0de516b61c9830e82ef000c0bb8603007200cc35883e307260c3c5438913112a2eb42fb85ad06ae2ebe37e84db0ddd2a1e1f280a90de516b6001860300ce16b411441778006180c033854d0a86155c00a86f906ee1bf45d58b3d0e421bdc0bb8a87085e1af41e9844f0ad22b0a0bbc0030dfa2cf437b8bab0e42180c2a186f90a9a005435888f70ab200dc0328033077e05dc1f482eb13cb1224190896b13c905de2e783e1015a044c2fb85e1044a06840bb4a878006019c30185430aae0ddc35888f70b9a2a141f2810b086a2a1a5d6c1ed0abe24ec18283e307d2106412180ae9757000c2e68bae8c07000c5d680150b9a00d401c85f30bf22eac35e86fd0c461bec5d8856d055e102422886030e421c4c1e98953176a253c37b4bb5882e0f9412186f4976707941124bab8006018c2fc8bab0be62eb45d886230df92ec600185cd00c6019c3178479175f10345424bad8be618a437e4bab886222ec5d4c10d01f92e9e0ee81c2974b0f3422888da88c30efc47742b388c20acc3024ba388ba24125d0c32107a6113c1f84b9f87a611741f94b9d931a24725cdc48309812e6622e8600972f189430e4b95885e2d561da850c961f16242348620941f18842d2861c8f2308c41e886868e5f120c24e40038e5e000c3c8477d8bae17423b2c71312651d6615d827c8e8f103c1f3473b96aa00f239bc20f058d1cce0df82bb05091cae2be8606823b0474066471d88a62c3a1cfc4d513ed07ee1cf805185ae0d82027c46b085d008e209840480430a2c2f7401783f6076444e4007837e143a002c12d024e0a02001c007000a000c37e872f046a1d9400b802100a2013c31482a48043005c2e68007000a000c2d586ee802f1cbc3b28235009e0144152877d0eb21ccc0038005000600540118a0f0e7608ac38e80170e56008426884db0e8e1cdc241856d17270bcc1df888f11de1c4c29789ed131a196c250848b004b2b8c3358160804301440108025033e068c0ff822492cb259424e4b9180da0afa5c5c52b002927de08c8014804727dc39d8003000a001c011873f888a1c12393c2f505de2262011cb8b0eb21cfc4fb873b08aa1c9c02780230042001c002800312b21c4c4a98af3017203445c784390d792e3e09b811b171210c25c6c3ad08692e2e003800500061df411a86f48efb17340278007000a000c3be86f2941f10345074b87862210223bec6230bce008c0108003170e10543be80d11713048409b4b8793de187410782bf0252047c06845478a8e151402c4b858156092a5c1c3f51703278c2614b7f92720cf25bec323064a222a5bdc29b053a01625bcc90f0bee17cc14b8299072601625b2c0f308692b664248a5f888a2202359c2dd066111ee18b832108f51a2615588268cdb173413f828503be0a9a23dc35510710fb613f81df050906b60fb814103590eee4848283040e1aca1bfc173096d0cde24082f795b21272178c9150dc50b261bf82f684ab2d9424e41f982e6151c2a28249049a044c02c41198a56120c2b681f90bfe046425f86c9131a1c0c37285ef0592166a08cc56d03f217fc2fe84830a5600c408c83a105e21b944f6898d11a61274471891d05aa0cdc346832707da095219bc385027a1a2431b82f707a2095612a865a85e315b40fc85fd0a5611ec2cc41f98ada120c29587130e221c544f6898d0e061b9c469849d11c624742f78b4d03ae04f41c2810703eb19643368160823315b4241852b023217f4389871513da1b9c52f849c82330c8418b856d089a04645a687af0dca27b44ae87ab0f82074e2ea840d080104662b6852b0232166c0e988e30d7e229c47387090bfe0b242f74119806215b4241852b0dca1b8c37089ed0e06239c469849d11c617bc2ff81d705e2041c0fa86390231) (ReplayFast.packedGroup 6 0x186c609c49713c7081c0e148eb809223ac2f9493591661c5449a437588aa271a070c9e307ed026e1d582e306e9022631c8637013603840444c11847a08ec37a4be982462fa2607c12d14293036079828298170cac2004c099812203255fc4d9157d302640481191021301e24484f0980b161430c4c0382fe2e6a600c3a516412ffe15a822d04b52ff60ed82228d47223c351802097f71a1c388860697f32fd44094bf78ae625325fac57310152a7e54f802097e70c84290894c97e30bcc5f7c32112992fb611687fe97d3024407e48c380921874461861893a70bcc4e94a958092002454a4b7396e620325f1c1bb04f92f762178bd7874a0e241144bd3854610ba583cb0713652f3609b8139021e00fc06b4bb182260a9a5d3c46d0b1218625a5c3cb06420bcc1df8b4a96fb083c2c84b778092002c00680090e092bf610081a0918704a44614abf807e0682548c20d00bf012402f4a518b9629422c7c049021601622c6c58d00da163a545c5c51761272e0188b7c8ca70b84329476d8b9e1db24e0c3b515152626244898885af125c5e642c985ae0b220a2c1d1028926e62488abe935b081457e44a989522f7248cc14b174d1f0e0488b768f3b027c04b40618092246202fc00b1521017612283e88093017c02e8061163e1f0c024879c859f0b3c23f498f88aa0c8419c8b610d1d25e611d85d091d318bc2f942b788960ada3e5c6230bc91ee61df85690e1e28e2040c45507ee237448d407f852a2c9a03ec57115ed01ee05c8b00809301243dc84d100fe01ec0b981a280931f0c02487cb00fa174c0404241883a138203ec8e9046e01f412282410f391e66453872e80fb1e643e188e9047201f403d805d01a2036c20a80cc848301fc03d805f048125a60a5817892c30a542fc4931925600f2474c05f00ba018458f4081810217423dfc41907c91eee28b89928f630a3c2f74487890e04f424f47ad85d612723d4c011015d1e864cb86048ddb0f2c37647658a4212144ba849f0e3f0a1c0ae8248809301243ce46c58bbe0f8a038c5d50ba101362288958809301243e1404b8a7a17ca024c0490f7e135c03f807b00be1e840d181a102ca0632024c2af00fe01ec024856d0f8617543d884550c0a1c4c4a9898d16c624743d4817f17e101263e185970bf6126c040807f00fa01ec02f804b00c201343d680710f32105406d80490bce242c31687a90b2615b42418be70a2e14643dd850f0bf2091c14a8afd03311b0610a8af680e301c43cc46b592a61d92038c49b009a1eb43d883cb08aa01c438f8bd7083a1ea41df82f30d8a1ad4370868f08fe0cfc360803d0a5e1f1e573864c809b1d84026879908362f5a026c07f00f6017c025804d17761034502830f00260b7420389c102fa09023b0c4171215194e1818760809301f403d804901b6036404580b487470854329439b87360e8c2cc47b586e610ba3d2c5930a1d1b3624484f28d830b3c2cf46b185ca0c4231ac2e5066116562b4851912990d4e07d8282810302043e143518a42127a120c18d03310206040807b00c20d4412087b9092216543d48b3d0822133c3d6833106a612a431a89b912de2f8a31ac2410f72123c2ca87a90922018459e87ad009a0ddc02f805d17a5165631a87cb0b2a1efc1df82410f72123c3dd856906a21ac43e386230be6145c2cc86c10dc91ac645c86e5131a28e435846358b2a1efc12087b9091e1eec2b4804d00c212441bb83510c6a17f438986c1931a28e44d687b08b2b09043dc89cb0f8e0d442ca86b18f6210344bc459584821ee424784c90f761204040807f064216542df86270f9615cc36689828b2b09043dc848f099216542d185cb0bc918fe05283e88b2b020403f805f00c216ec2e086270b2909061a8805f00ba0184026849b04821ed44748497092a1ac40528b1e84831b043df849b06a2020403d804d0f5a276c12087a90822135449842418d821efc1a884810f4a258431f88d50f621afc47386d1048225c45f142418f761b043df849b0902012c02685170ac609043e585730bfa13c41ad86348f4b1b043df87a506a21784040807f12d22fa42de49698d821efc3d283510bc216844b447a58d821efc1a884810f4a1ec431f83cb0642263c2b3857f138611543e5498f810201fc5f647a58d821efc040807f0f4a263c5f6c5bb17d314f45f1498f8d821efc040807f09f22fb42e047a58d821efc040807f00be018422287c70c5209044c746c189360d4402687a10f4a1f1c3608be117d21eb41f488e9014a125c24a86b097d31e945f1493192620b941a946c18d820d423d2c7a10b2e126c2e5805f00ba012c0268bef0be617dc2af84f9052a1e943e582bf0c351e963d08bef0bee0a543d28be90f6201fc03d856d111e1c4c4c68923123a0c840bf879d0f522fc626d81a097df2fa43d8849b06a2020403d804d0bc2188c3e5856d08aa24143898953131a248c5b183170f52105c4ed835297d326b41a84bdf8ada248c470c4550c811ed620b8be107d10d465f4804d06a21eb41f182e1061e172c485879c86a32f7c5f78be90f722f7c47083510f5212042228be70f8e15b431187ca86a301341ee8be913b61ee45ef83510f96188c5f143518f6a0d4445987151209276e170831286a3020403d89db06a11ed62e5805f00ba0184026844d08aa1ec4200840508a2)) (q (ReplayFast.packedGroup 6 0x4c67e8cd7092612c467f820b001603e4096843313fa0dac0e0830d0a1e132c2c9420b8476082c685c1bb02b533fe15d82bd0015335e67e819100260aa417582a3004e0b5c217812d00160aec66b84db09aa33fc684c44d1a0f2af43fe87f30c021c4c4f6849d0eea3416439851910f1335e096800b0576335c67fc5f904da10d266bc2d719ad33d655e87f3094233fc35f8cf510e533fe25086bf11ce0464570886e99fb33f467f84d3099e1fe2681c6010bfe15b465f4d01841e081c2874cff80260c4c15180550ee133f6009830d00aa0e2c3b8c77119f704b409284328ee3003c3b84cf9821603f267bc8051026203449a8cea99eb239c570497f90ae25fc41c4cf386920f924f2c3bf13c933c641a887119df214c676ca390d8f1b1c45c4ceb900a202c51c880083230644674c06d00d60afa673c0d701b2043c05a4ce590860f2c4284ce390320f2c40b4ce186920d042004cdf893a333e222883e994b11a4219419180da08ec0c88b8d04f2329424984b1099a32c2652c1910026329426a830f0716333a66ec7fd19ba2af44f6898d0942336266ec7130c01336e4f6898d19a23366432884d105e0c844c44cd194e2202a652cca5171a09b42fc82a905d6334466c83ad05ae335266ccca5171a09b4668842f06e20bac2fc8cd78552335643f8cd390e221a443e8ae1125229c2668cb8d01e601ac009846911220d941d5830f06920d2c4e88059026e0f945ea8b2b02d22f2a652ccd1194a329a668c2a3199f22446534ccd844618ac2de4ccb89a232c265cc837197221e2664cabd0eea2fdc66389050e2627b44c6849d10ca213451c882e998f20e443a8a7305e222e25fbc77510f621bc4338851196a2fda662c88108aa2152661c119198311544264cbf90f611544284cbd8e2626344be84c5106232ee190884e9973220442a8873126a28e265bc87b0c8221ba541ca830fb932d61908832996721e4440885510e621ac28c849d1252261a55ec483157932c60c5815a995f24145ab4cad888a21120c8c191194d32ae22a8852994f01b403582c6916f24a424e42278bb217420c8c23b08d2329c0c885d3116e11a465381910ba608ec0078b8d04f209b4079842f0ba20d941d7814f17c2186426d82269953111441d4ca7993e0d946274c9f886609b42fc41918476327c24984b1194e2e34184830b04f209b407984e502b601640c881ee994f327c652c4b1092611a411d806d194a134c0c5815b04f210c2652c013061a0e2c2174ca3902232862228802993f327c1368b8c993f11a431884df09ba2f4c234823b171a0c1413c80f3085e01641d781630c3207bc2e5819102b5327607981130505326e07985d50862119c64cc009163127de4fb86f0992f01641b58a86992b08d4287853f122630365e48c0c9927082c1634c91824602440664c8f880e10141d886b098ef002c63b4b0789122c1a646cb8d13fa10d2645c5f70be6150c47b810d022632265c6843513fa0fa2643c5bd0b6e07f40ed84cd0445321607c8430990701a403585909903173c1264c7f818a10223a3c40f12951cee09a873a8c9b193401e40e781561d1a071c0e301cd31f63128c569817030404b470b8e160992205c40b181531e61b9850c98eb31d463c4c7b840216f263cc12d076a083c63bc009001a1bea63ac3b5025a083c0054c73801a0024005872098e318c430e4c6f8342067c0f1822498db05d402484ba98d7054c0a6819c98d308e411b86fa98cf0f2c4af4c658a2214340ac81c2958715cc5614c63814e092a630c29512c2092c05388cc844f01b4035805901fe0dc462f82270ab607ba62fc5b30b5207ba62eca051776044c1c9805898b710c421780f306d60162120c5e50482179a32ec2970cb927c620b84d513e119062b9864112f931660b2824898af17dc2f98c558aa62bba0dec1bd00152db65b6871298a70a0c09280fe98a3311c42a4c4f8bf2313614c8c4b852e0162624c5f70be60a6447b4c47887a212a622c6251771040620c83e3060a0f942c78bc505f61bd4054810101fa29d4161806b00d210bc4fe8497112a06dc287880f0c52188c2c94c438e22310633d89b4987f06d413e4c3d8c36187410483b5001130ee2c08583001130e624a84970ddd30de2c08b1a978b027c3df404980922f125e5c04917952efe0248bbe977301245dc4bc780922f1a001c04900052bbe0248aee91ef012447b45478092151a0fcc04903f10b0e02482c2921f01244874a8f80922a3a546c0491519278602489e0950f0124543400b8092002a004c04900110036024800c8abb01242ae49138092244a4fcc04913f1233602488cc91470124451404180920102021c049008501660248058913f012444f489580922252301c0490c05037e32a80df0cc10d462428350986b07a40be4c338922124c37e4b198092003458c4a03809211a42358a02986301240b9837f09720e4c5e24c2f855e21ea5e4c049179130b602488950a1d30ae20084090826031a614c04900b2309e1b3842e963701240068b1a984b05cc1264c23875e10ba610c08b018d294e0968a5287730c7c1dc833c86370c6c1fa4c1f9516195260ec605132e2e6a3d0c56d0f42247260dc5130a1a08240e14b5f842e2d7a60cc0490016002400686de982714346098510982f172c309850c982b01242bf8a870a22) (ReplayFast.packedGroup 6 0x308446c8478858b10bc5ae819100e200a445587b5175d073e014807103220a8c67d8beb085e040c08b8617076a003401380670dfa13542c941178a2209e421a4103841e2214032402980e206441758769094e340464f8303181e0c240818a9b0ed2327c18181910612303c03884a71a020bac08189c100121c1401482c4820b002437e4029993e303c0388769094e34040c882eb06060c2408189c11832002437b80290d5e1a0422682a90c1e185c23286150a1e1c842e88d31034a070c190822b0396076c2de8015077e0ce4348868f0d2a19ec4a88b610d7209a41fb856f0ae2112408281171139040e68084311722037407e86df0206014c08689e30bf2143c38281cf058907de2648592839f159c5c886f7006a00e401486af0d020aa4472857f0c261c8400a85d1064208ac1df83390d221a3c349867b11ae2d84372826904ca131422984570b3207dc0e7805b0a62194264fc0710ed2129c6808191193e04b44e08cf316ee2a6e54d85f299e704b4004800d1a69327e0388769094e34040c887b516b6134c50a86ef172329840044b5b9ab22e441864a9b8c1e0b123b4cc0f0ed20afa4edc42f08622d746978cf28ed306440388769181e083c54d888516b60dac032834907ca34bc21889db0581304e434887f1a3a21f24edc0a50402081c30785f31aae05ec26d880e8ed30a8c67d8a9b0ed210bc4e083b513b6015c609476985461da421a4b9180ae306a54dc20f1536304a038c19100e212c466e8b911ad234ec2f985f9052e0a6402c838b193e183c1634d3b832201c45c88d3b0606323407d86fd1adb13443774d6b932e2b8269dc19100e212c45c88d691a7633741634d6980da081c10089fd17d610d4032826d01e60c046aa4d6780120eb45f54d3b99ba0aec6b284691a7535964558d27085d26c611c89b09ac72b6430087110e061fec22288411496210a6b0c409080210543e14d5f888a21f2561c3cb158535761288d2f0869356e06781989ab30e2c16f830c97232e441604d57814a028c1508d5583de01626a9c875107221ec42b8321079612242b489c29aa321fc438883510a62b841908d4f932e26226a6c065057d352e128823e9a3f11143ea4b919722185403884a719ba11a44fe81910ba210d404a8d2f14ea043411f84b104a133f669a870499bb01ac4fe8cfa994b111440b4b91886210bc0928b9113f91a0e2e88431085e02546934071994a33f40c88c8d01f6349c217844d04da17e413b80f304f2303c15482eb0d060b1c39b806d0402019417d82ff05c201640f7807119aa3374270816f1a3d33760ae84d719b935262b9860680e334c4038862b0b7a1372341c42f0576224430a800d0d05351e2068a849a4f27f416f806699fb32946078cfd191a17cc69783e506922d74693842e998f2204663887a9a8b27b44c6849d19b1350e5ae842e99fb33f41604d41814a019269fc3e51a5e323269ec34909b9343669885bd0bc218aa67ecca5032232340928d2f19fa11a430b860f08ca18546988d3d001a002468680fc9a7b049469782eb040216f469e801105f60b8407e810d09ba0f942e8841b047e1f8c12888a982ba34fc3ed8775157a127435f88a711ae1c2469180211152206451c88149a7f1dd4437882110ce221c1a84d3d935e0192698c347071e0f0a67ecca5191a0494697842f07160b7c67e4d0f8b6613640bd82a103dd329665282a31a1e327c2f9860f1a6233ec1634d0f9a620aa41758d3f1a1e34f45e94d118e0a27dc37d4d0f994a34c468782a319f6344426a84d7004e0c5400682e100ae10d421783b504ee345411185bc9a1f343c69fc2a319f622440068009004e2c6426d8b1a9a63329415181910552083c15d8201086a10bc07d826d04ee01942fc82e11a220bac6988d3d889a3492698c5bd19aa34562ed85d0994b0a8c67d81911a2a329416282a319f622443b48d31086532961518cfb058a0a8c4488769194a34ee0068d39801234de5bb8d35888a1c6a3b4c00d00121da41894d15854610bc68a8d31058134ce5d485f89a63183c2f94d2f811a33e268ac2a3086a10bc16080691a2a0d2430786150bce34a2696c49d04aa229c6718d2b8e120082694ccad10f9349e30782c09a4b2af456c86010e2627b44b1877519bd258e435887312c621e2691c7750bdd3486203847894e7220453c8a73110f221c0104d1d823221da539ca7311013456013831500221da2688c347071e0c5266bc05500ae0a923b8c34105ba009a0c8c191181e002c3b88d151a22335a68ac4930962082a66bc7710322335c607800b0576323413685f913fa10bc22680f304760804103820f05520bac68a8d1d1a3f2af468f84d71a4221ac440887310f2180428c88b69a431dd440986010e2627b424e88089a3f1fec40986010fe61c4c4f68cd09a3b004c68c8d1b18b21384182805902d207ba68dc4d50b7a0e3c1874d198bb61de268ac771191a09b42fc8191181e002c15d8d0f85520bac66a47718322335c607800b040e083c0308d0f092612c4184830b0a1e056c4fe8237191a10bc3b8810d0bf2345468bc4d10fcd345600582070926083c28782c10402083c3078465078616f4678c87d19e221da689c62d0bcd34163ba8d0510d5343e6878d11892e3402687c06919ae004c0078c8d01fa33e4686c05519fb33cc1874cd78322)))) (q (q (ReplayFast.packedGroup 6 0xd2c06985f9060a35e6577880e9aef022c01a40d386260a8c02a84351a1e2fa409b80d30fc135d607e81bd076a10ca6b9c83f193f327c4234d5798ee0dac61b850f036635e263bc50d0412144a61ec88f10390d1e08d8347182527de2b68a6d104124a60048b77001627dc63b46e986260a8c02a8057086a2cb45f48a75001e306c2e58407125e11e42d2c51100da070a1a3c11b125213741a485a506820d1c3748029187a11ac501858b186e0f9437e80a5101d34f62c58c3700c930f623583130546015402b843514ea33cc007858b183614442e58bd38c6230f22d2c11b1252169426e8bd3060a0d24532416382c6056a69dc0690b26184a532c42f06e20f944ed8a651ae934862c581b30a1d343607b80628b4b24a4218842f0b4a046c26e834917a60c1401483e513b635d42c7808d0ace1424282806302c631c42e6815b02fe208c434887d10ee2e6c29588b31a5531963108a9b085d24a608d8c64823b24a408e4c6598ca306264fc119108531966948d3d024d2ba66b88c9e95370ebc4fe45a58236137a093cc9f191a0f942358d2e8237049c08d89930b4a2a6c26c80550716350c21a8b2d0bf2113406e8a75050e30ec28881a510fe208c1568a6d15d2099a2d2c12709c60d041a4811b1326012c2fc85a518ca0c1466acaef0fcd319618982a300aa015c2178435165a14346328a750122172c0368d20999b101c0458a84986f125c0de850e97fb125c0db851282372ff4093811b1536136402a80570716009c6a184351a1e2cb453a800f187614440e183e500da087c686461381da03dc6b9805882372ff409384e306820d2c1a48c37199a2cb4151850507ca046c23386130fcd046e218810b011a2fa408d840301b2176429880ae999b30dc09384e3068e0d245fe8ccd060a35dc1f24ccd80d20c4c02b8ccc986f049c66a8583187630da66ac12709c62ff41a08349005234ec18283e51a1e0dc46bd84970a16335463d818900b208741084d3b90fa0c4c1518055085e10d4286844d01ba279c5f484810b96125c2038d5710fe2fb44ac87130e22196c69d8ce29aef35dc3f34d7b8a1e06f46bc81b318f535e602c81c3014601926bbc0ad014a016457a86ee9a1f10bc6b7843498f7002458d4bfd98f613641a38349024e15fc68785cb0a1a143c1b582a307ca35d430585bd03fa2ff26bac43113b6163c0468d7395ea018a687cc7b0692136401481270afe186c68785cf0f0a143c151815707ca023c3774d0f8052049c507846b0afe186c63d84d9069221f42e8849719aa35cc656830507ca01646978d0f0a1610d26b9cd571ad30f944a580a50de5355e18982a300ae335c21a817919d734bc1274cd580aa0c4c1f280a90f9931ee093857f16ba0c3c2868435009e173c6978cd70496203a5e2c855129e20da113c84f19aa246a093cd5719d635a41a48d710626015c151843500aa29d400781c9131602545e284d900520624113812708c633cc2f985a518f535c664683e51adf049c6974d6999d62f145ae830f004e10d402a8a75011a0f944d783fd0bb1355e5e28c1985d6306443f475d8c0217f42b98cd4823b0ad46ab40d781b61d7408e80d69aaf2074538881e9a7f06240e482109a7719ec14589b49a3b0ab440e4cfb855a209266ac2ad103d306641182b519a92f164c98bc506923062679c00901f93066675846b1a7e21f41758c1899d72f4c64fc42f13b601ac4fe4c9b8932056400581550b0e186c63dc5b30421306663a8c19199d31d622288409833148453888a71a56208a5e2cb5d061e138c02a838f086a2244027842f01fa00242c3821f0b7a182c4d74baf8ada15cc43748d983a6175446c840690cb2af4383870913da1b5c24e886514ee219a0bdc23502f52e4626484d5061d040e17082df0a2634044428279086e04b40814b538372144a54dc4cd09b20c3a4f1c455109d23662318a9482f708ec0bd46e988d21624374489d88ca27420e7c235039d1da668081b90a1e144c1b885928dbf04a454a46af8c5e17da340c9831031184e2ec85318ba21e3411c8062873f173411b823915090b164208ae1109109d6675880c83ef21cc41b8855147221e20c8c20f0c31045e0ad806482070ed40064071841e31ea014c19100e200a408184a70962340408b8303181e0c2c0fb82c51ace019c08284c90b26143c0dc827500b2250464d8478858b07dc68088ab18b610c403381b904da143c0f785a70b2507de0fb86170c2a143c13a85d083ef316c21881b904ee143c3098940822f01c408184a71a0200a40c882c5025a359c08b84cf05fa1bf208bc2c5025a00a40388103094e34041cf81911ab2045c1da800d03ee0412162c0710206129c68084b1005206443da88ab085e2854162439f8206129c0148071073e185c30a850f04ea25021cfc029057a01c408184a71a0212c40c887b5115610bc162c06706d62d4458c41cf9792093a081c029020617e414b829904da2d4c02c41038a62073c6078029058a040c6b3807103221a0417d86f10df61c141cf806716311a066078d67089a0aa45ae8117086a159c1da8c7504f2003428986f7020a12042e586070e2626344a18d4718e514c66078029058a040c6b380710322185c4428117175e2d72081c2c5039e303c0148071032201b410782bb1a02040c08b85cb16ba0d241a08bc507ca) (q (ReplayFast.packedGroup 6 0x2cb44978a7508f2003c2d289ae8387070c28847719a1e0f921a0c04f09b61f9c1a4831307ca0d045ad46e98ff61c4c4f687f514e21fca1a0c313060a013c1a483e5015a0164052834103be25bc53286e90baa1e3466646e98f1224bc57a431383be013c01384db0fce013c0ef802709b613541a4831300aa1dc4151896f137a172c21784350dd226bc53a49bd85d60a8c02b805519ae2b0c0ae81790296144c3fe89bd19e9047608e818a83bf013c26881df1a2e17e41858cd49a2f077c02784cf0962129c5a88d5900aa17cc3558d1499771c4c655c693131a32ec655898899e732d44284cab8fd60c843f74c3b9aa621220efc1df1a2e013a5adcd0f191a27f457dc06b1a5d0a962ea840d1a25077e57d804f0992129c4b781df0d0612c46468b2d1a1e0a946c182508d0731dc5ca89a483bf013c4b784a70962132457d830b09a2077c4fe806b075a1a0c152c4a7191a174469785df07c9077e1b88b5b0b9a177c2ea83e5049202b469d82a50862077c497850e96b7273c3c686ee95f7013c25884a716a2133c6ac84b100aa134466b87e715871aac687824e92df2b0c4b7804e958700a40278ac316b62bec2e98b5d061e350c02a843508d611a46878a7519e60f944d7858b0bc2186a57dc04f15862d6c26d87e718762d7457d830e994b053c3ad4c3b89b60d242e98ae907ca1e3405286ee96b7013c2e984a709a217443f389cf046e1bba561c04f1586009c26d8b1b8fda2c6622287fa95f7335c02a86ab1a1e092a561c04f099e174c2538d5909622d4402a86ab0ba1279e65488548f0b111443c46ab886a2cb44f344cb906a21fc42985a70d56246a0a9c85510f2275441b40d385161ffa027c04f0f0a034c0a985f30bf2132c561830b1af12b0e43f88711ab2046c411828710ee10d421780dd089a310c4ce4a8f87fa17423c2c0d3009e054c2f98785099a18ba3c2c5f30bf2132c25384e5151e1e12265c4cb0c5d054e069811b02a5089e11385730d0127de4388835108a2b0c42949ad98ea21ca0a9c153009e034c6be887f175e208c438883510fa21dc1df851b11dd1a0e2e682370d05062e536818b103d1bae5f484308d431a5c37545a7995621fa186cafb109106f64fb85fc8317267441041538316034c2538b95009e054c26689ac8317034c25381bd172a0c2c0278153096234c4266806903162cb4265862b131e159c2d38509061a10c422684670d410c3607b830d00c60a8411b815a935b34c44d6862b131d26b62c18c3b1635263e643850e8d4321fc340871312a6263441a8b6310a51a064478680837b034c0a984cb094e35645ad850d0a26160459681bc861b184c07685091aa9054e0278ca501a612c425382eb1b0e1394186830b172a263c1888d5b08f2355c2e68d7b02a6023c04980091b0a1a8409c4153847e2c640ab8153186e080c0f789ad00b236062078d7581520f926abc5d11b020ff400483e518ee028c6ab80590a12080c0f74d5b8622263c2188d2f07ca356c20787c3081217346c0800901e235d26c0c1171b01356e2ec85d11af6203a4c7cd5b131d2e561b88b949b0f35f40694117837a045a5aac37116a9263e41a887f10ee214c1df856d131d34ee69d8d2e9b0b31dc21681151aeb01640d9821b03dd0c366ac830d16b614342898c7700aa003c6ba806b0b25360e08689e69af7173411b82390a623602652c2a119ae013c06984b1094e35ec1868ca50b9a08dc11c853100ce3602652c2a119ae17442ec8d5b194a02941264ca597522e346524d8180ca2c626bdc0d3061234a26adc06b1a76119c2184d3d925e10ba652c117037a077c6bd41178a1e2a4408b8592937b0ab433ccca51049013e06984a7009e17cc2fc8679137a25ac08689e70ba2182c69e4cbb90622b4c65d833892d710c421a846913f919e6069804f0bf20a1c2f98993094e0bac6ad84650c1618342e8850d0a1e08ac1c581a515de25ac43b8823106a214c1df832105560ce433c82629ab7013c2fc8d3d885e2a3e1c58d78935b010c0cc496b89a61f9a33cc6790d1d07562ce81d50b31071e0768058809f071c23580d3135a26f403484b1094e0bac0278431071603dc30980630ace142454785cd0bae056c658817f09a625aa690c69513a925ae41a885310ee0efc190896b09892a3e0e3846b005226b463849bd88d601ac4fe842e935b11ac035804f08620e2c4fe857f0c250d1e00480f11a4201620e3c0d31a520c2425884a70052071c1a38a8f0b9a175c4de84e5112618c469e80090b1634846ab850f0c3e26b41f2806f085a108c6ad80969a7b34f458c4a8f868e071c01486310c3a186c2c58a02838f034c69483090052071c54785d719e12a3e632846519e1071e0698d29061213340228c8d1a5e0f9425884a70052071c2328469084634c46c0860b0c2232442de8d83151e08746794d83821203426c0c4cd008a34bc2e889e70212324406841c7861213340228c8d1a5e0f9425884a7085e31944fe85cd0bae01b4648818b0846071c09b80d09a6f002c69b4d7f9076253c4144d7d89a61fe26bdc065038526f64de842e838f27f4036805301e2071c0ad8d26868f034c08dc4cd0ff10406116868681a70d1c08d85f30c5e0d1c0698b2d05462d741a483e500d627f41b585f915de11ac218810116550d2e24b8d7681a70d1c08d84dd0692) (ReplayFast.packedGroup 6 0x2ebc2fe87150dce203445b859d0a320efc41749d790ea2b4c4378baf13ae17f22cac29700b2165401384db0ffa2ebc3f987ed0fde0f2c2fe871312a6263432d8af304ae2e6a2cac2eb060a165437f4963909a219c436893519b116564b1883910ae21b443d83210b29258e5d785fd0e2627b44c68cd9131229bc28c8cf28dff21d4418884f10de2ebc49a894282b7013c1a4811715da10d413880f3165a331c0e186ff02b6174c234800b12721e9455e8d05050e0bac4b184db0ff6348c38389ed093a1fca4b1ca63061d24e625385d08f4b174c3138a1082b7013c6638349022e2bb421a827103860a1c37f8273089a0bac3d2815b120b2af46698baf0bfa1c4c38889ed0e06348c4b1415b889a129c25884d1099e17440ad85d502fe32dc3fe8baf197a24123d2c117009e070c663834915da10d40798a6317211bfe5768beb0de90d2608b8cc7009e070c01485f90692359464d823b187d0d265768beb165a0d2423486f504762f8c005434995da10d40798b2d089a0bac1a486ff047609f40da81bb00b2002c23187a5137a2af41828cb3199e107c66886bf11ce32ba3d2c05905d61344267830b15b22ebc65d85fc8dff2bb45f58d1117d635b21a4caed165a0bac26484d509ae0d2411d827d0376002c23187fb1012204c400880b100a2fd45f9434989ae2fac3774117998e013c01486ff069222ac217843118b624e445d80f904e607a408b85d30c3a18842828d14822f0e2c5c883710f4a125c08b47a587162e441b880650b26143c2538d1086931bfc663804f0052349c1a48299052e17cc02c86230bb617841c58beb0cdb2a143c443498052013c6938d370dfe0a1c66382eb069233d400a87051ada1bc4241852b162a12721a4c029009e349c69d8d551a7600a40278d2703860eb421689e905462d741a483e50f4a044c33685d09a7700a40278d27198e070c25384cf172a345c6ac87a5085a25042ef866d02260f9237fccc7009e070c0148a311a7617e46a888ab0862316c01a806500c600cc03380390e0a03cc0dc827d0dfe173420485930c3a2e3c2f08bd5015e0f9469a4d518052013c51881c31aa233d437a4d5384f6144a6a8cd3b0052013c5188d511aa635565f58d109aa710b413f823d1a21354669d8029009e28c40e184a7172a1a0c216827f050208f40df8063163d34ee014804f146234de66384c9009e13545ae8beb0386019c0328b2d163d349e16b842d066d27a62e7842d13d128c611d8a309a17345c2168337172a1e9414281b9037e016408986fd1a16359a3d2c23d04de01943d24d1b92de10b4608827e9a2f10d41398512866f08ec19b4d0b8256025a67ac46b047a03ec3998d66830f061c1084cd58ae61fd2669c86d10ea26144404ccd975e17f2663c1c3101d330e438887d130a21a2432c8651a4527de226846313ee2b6264dc42f08620e2c079805883bf05fc14381de933b2ebc32141df90e221dc0ef887c9273013c62d88fd852e17e245bc99d0ad623f21bac83106ea21ba0fbc153127207da3cac18f0421107e3c28842866f070414241c38386013c11a802905d6258420f8795066e0d241f0840d0bc2177c5ae830f1a8609342e88beb00ae053c0bc86f70de21c14390878909ae296400a83210ace14ac4a6433783860f94052894b009e107c3ca89610052330c5ae8d43086a0cdc64d88b70f11326e2ea846306221f0c20348b7883e0bac02781c312c21e544a5802907ca330c6a1844d16ba0cdc16b88b709ae0c3c02b8b2d046a11e403683b51936056413e82870fe61f744c287fa9937135c11a8d150446346a45bcabd198e34145d785fd116e1f6a19bcb2d07ca02944a582350ba611a42e886f30ba6258411a82d702b2326c13e87e31a0a0a1c3ed8337114e1c246914cc3814a02b43ca8235060a330c5e480590ba609f42e881b503721262661c235060a13545e48059187e344220fc04f0386107c1a483e119862d745f5823509c609340b286fc998712c4547c30b039d107e0e183e5014a1bf402781c30052252c1f280ad014a1e54547838b085e0c1402184e3165a330c20f82d71122118c532887e951f08d45474cc3846a1e5426e8305151f1bf45e48c3f00b11e56258830b1795107e0b2800b030e087c0cc41c3809e08d401481c30f2a0d2401384a7116a107c2ef85d0916b2a3c2174795809e00a40e18beb12c20bac45a80270f2a135426d8cfd05ae330c1438cc9957a3414652849d114e1c2469187fa998708d413e814b049126164c28a70994b333c4354b51855e334a45ac04f0052070c5f58235094e12c43ca84d1099e2d4402280550ba210bc59685d517122f5445a4bf7846a25ca561cd0b001529961578d50949715fc64b496f8a1a31dc2c94795809e2584694431380c634da0efca4b0e0e263444d41c3846a0e2c1518bc9096209f448481cf01f6163c0dc81b51a4d013e02781df038617e418988cb061e0d0626d87e68627013c0e185f30bc217e4577838b0ee2070c0ef804f0bf20a74577838b0d5617cc01384db1a2a343c6528c808387013c18981df12de0d0426a8b9116ba015402b8771081a177c2178435165a29d423c800f135e01b42c081c28dd301b43ca45a58dd2089a1a0c04f0626077c4b7834116ba0c3c02a80570b4926f66638cb917ee330c66445a58ee210342ef842f086a))) (q (q (ReplayFast.packedGroup 6 0x316a4dec37305d214341d9896e841b08342c9437d90fe046c2138baf137a120458a844d199a1c4c3888715131a1b4c373874f0f1621dc43e887118660c54320851b010613c4279859907320df416c836102822ab24dec9bd005212ec0b987f894e70ca417449bd82361fe426989bd14e62c564558c32937b1fe4269811b175e29cc4de82a90bfe1c44369887710fa21c4244851b137e13c2539c44d199a1c54373883510ee27de43e88b910e126f63fc8029137a08ec11e84bb02e21bf44eec431085e03cc1b38058937b1fe44ee893902ce26f4455843101e601640e28c2700c927763fc802902e212ea4dfc35b085d26f6142827d054f03cc1534939805212ea482cc851931001e2c1800691b32c9420448bb801a2a545c348a986e21604286486587c60fa405584228ddb15f402d46ab86da019a324c36d0019138e4848283040e0712153c1e9054d100e248849300690c564c4887084e3003407c843683ef20e45a0887a8393175467041c3855a1a22070c3bf1051034601c80350805013e4a2832101c100a6027801105be0b84068811d005210ba0bdcd2f1752092a093c41b129504762fc85f3086a2cb468a8271175100a60e1804f05be0b8408b80d10026004401482eb02f604744b5846908d611946878a751752003402981c9024e0bec26d8179157a341465287e7049e08ac69687fa824f25ac53a805508ca11ac23485d305d60c54093841b0bc2010c30d8a91040613840fb88a903310726235896b00222ea416f85d3002612c449c8d5d047d04760bd81c3089a013c16f82e1022e034417581c909c6192426d8ad91a0e04743fd464985d62b642d2811d1a49169668285a510f1138e2688ad90ff61fa4156828b1ac50e9e55e8d4483930b7c18182fb03910d262318467001907261758d0f140a26f20bdc04f05be10d40798b2d03860b8408b80d100520bac5c481c90ba611a4232800d069205ec26d81f719420be611a85d082f70e9c68282eb09c20be402c8abd194a33240d8849d050e09f448a817b0dc607bc109841f0b3615a44d643a78ba60bac25882fd09a20c0449c804500b209c413d81f703de080c52c85e117aa347a1a4c5d305c20bac18182fb05fe34142e88059046a09c4270821b074e2af430685e708361f6c24e86bf11ae09d20e4c04f05be10d40798b2d03861134170811701a200a417584e300da072423c85d50c920d2426d8ad91a0a349461785a50cdb0464667464989a224e411a8ca10ff5138e16f8b2d089a0bac00684630c92138c33684db137919b622682df165a0034231864909c60d26175834889c71344271464985d60c0c17d89bc8b4b21cc41b88470cda21aa271cad905d6333438989ed0ff6138c6828abd19bd138e17582fd19550d263fe8d090fe61fec08c8c2e83930bac18182fb05fe0164270821b0b1a0e9c1438904838703444b8804f05be070c06884d509ae132400981c9062a015402b8cd70d5605e40efc2490fcd0726014804f05be034417081170386135c26482eb039210342f085df03be11a4235861b0b0e00320efc5a510c90726068804f05be0b8408b81c309922ba20e1c0d112e2034426b84c9089a013c17082df05d62cb408b84e3038607242ef85d1046a077c56c41c981a2132426a81c3062a015c02782df165a138c21a80f305c2045c26b844d00520bac56c81c90baa077c11a8d150bcd077e3f987fb19a2192435f41c989ae1324009847900da07141a481df046a34520e1c04f01a20b7c59684e3086a03cc170811709ae00a417582ff00b2072420681c28393013c16f843501e60bfc02c82e101a22cb4271811709ae132416e802905d607240e1c1c30ff9138e23487a50019129e4a588128393175446c85d1043a06c4138817b03dd070e2fd84d709aa13242268479039208d45e48d1504fa076c0e141df854e09f455e822b0ff61fcc66887ed0fde1bb435f41c98ff6336c4ee40d1809e0b7c068842e82b72ea467540d1809e0b7c008815b01a210d45968d32831f239c4a8875d1072215c186894e81a3013c06881df094d034645d8469009e0b7c596800d08ca004c170811702b6004421a8a7500a607240848ba91a1e00a408d80d105f634a2068c58709c6087c108818f0326094464880d10f9d22ee027815b05be0b8408b81df1831219653988268cdb12142b58be68b2b17e417f8c4a82b7056c272c961101d056e02781df02b6129e4df8d2882b7013c16f843501e6056c5968469001a34c40148d2903be161c17082fb05fe138c02c821b0b7a0e9c30582710ba1077e1818d2882b7056c609804f05be0b8408b815b0b1a10d40798b2d00520bf4181830109ca27dc02c800d04360e9c0d881df04210e9e0d8879503dd0d2600682230385056e02782df086a2cb4170811705d6056c5a8887e83870e9c1da85bc82b703cc25882fd06060c0402c89f7001a06c410e81ef1792203a08bcb2d172a31dc006404f998e013c175811706920a1c0ad842f0862359464d88bb06b60e2c4fe8273052e07a45c8806d0386350c68284db10ca1fea0e1c4a71995056e1a48117198e013c0e1802905d611345768beb086a2cb4079827104e6056c14b85f30c46176c2f086291a2a24e4240866d02aa16342ca84630016084410981f309b6275c58a883910da21ec1df85190ad22f942ce4b1593ae) (ReplayFast.packedGroup 6 0x2ea2625c1b906a527ce28c8ccd0c8222dc389817f042627b44f9819882a308140a8818c980703ec0334b9d83d207940cc4b2186d63132513c8950bf128965ce87128437152c037821b185a144c357c3af0b2505863f0808302c2137426f803f10ee15b42418a27164221c428c86af052a208c44787130e2a27b44c686e714492c8631788ea94bb03cc52e8c0c963b078462d42b781f608f415b4a2782c2020c6094111821e0444125439f8b9a289c1cf4ae58fa22b943ef4ad790a2046442a4ac38b7a2c842884a658832252a16bc53f05ad26860bc814f029631b24bec5f70b5217e245ac1b502d2317a0b0c16110fd19be103827e89cb00a41ca4233836209f20e5c5f7009617cc46689f9021a32220b0c0830ff213640e588b5157a20d4438857302c208cc22689950e2626344a1885308ce139433580291ae232342d483fd135e2ea42fb466b87c6103c3f044e5977216a401485f912c20f8c1f4829907fa103c0578315931608f42e842338396058445a88710ff213640418431085e0b0c06e8b5d0b5217e414382331046310c561423388620fa41f189611656103c5324161916a21c42b987f909b220d404188690f161d3c55e8427108a0bcc119844d132a190449387130e2227b44c686d312ee23545378315027a149418e84e502c2208a272c7c10e9e097422386510cde1a644d0423381061fe426c88b5106a21a442282f310e21e2c3a78abd09ca208c56187130e2227b44c688d514de0c544be813d0a4a0c740b0c161004a19ac119868695872b5c41144e5839610c407988cd09c914d60ec8534934306b41c148b58396203c29e802915a223ac2d889688ddb2fac38d4297852e06e45a985cf05051b6e22a882a8397020c21381cb0db621a4625887c80a31cd43d388310ae617f40288d4e8db71b6c41187f90396020c43484831a5229b438989ed131a23a440783e90c7e02b468789a106d601644898c030df91b6e3fc84d9010621a42418d290dda1c4c4f688e90db61e76432880e8db7020c43484830dda1c4c4c689ed11d222d436d8c2f0dfa2c7461f46db8db616042c18c99025a321236dc7f9010634a4376886909061c4c4c689ed11d222d456186fd17d60dac36d880e8ddb34a40e587f909b2020c2fe86010ace0aa461f80fb047a22ac61786e911221bb4095879d08460f8a61fc9e1187e1bf4489837316c932862e18c0b911a130a5a8ca6d0ffd2c7619b85a101f22a1a561c4970382232411d8a8d0a1e0dc4029851718b6234c233815d00c22b0a45ac37316ca2682039c07900e62c743d746ed80522d745b289128db707bc4df8c0d00b209e45f188b5005114d622185350db6111c32c41cb810621a40e588710ae621f4650871116a1072e0e5880e856f027c60541cb9a5211343fc84d90106072c2178d4306d630620e5c7f9089a1bb4411887d010621a40e584490896116c22c87c10f161d3c15b86510e26016c4c6857d195706145cd46ed98b607be2a081ee856f116422d844b056e194437685fe994311342b9831e98f3019c1bb4a87892e22a40058583186d268624a837305d226845434c03892e06dc11b8c0285af0dac16b4c6d981a0dac2894c0d846a303402c4c0395ea058c2b38c0283df0a4411081b902de07ba625c8710ae61f043a780510bfa265c18a4c3f93c21bf424a8c78985f03ec11e88ab11f60a14613c467037e00224f0c49704762782539c49506e629ca60ccbe300b130161e0830507292bde21887b50c7e0fa43098cf8937f2f2411a827f04fa03cc4df4ad195de17e23d8c5330f611d3624a874c894b116425249bf837201624d1c031005e130a4b4c36b072923a617589a300511d960ee8968894b116c57b40518bfa1c4436987030e2627b41a88a7112ea23141c281d7020e0e74568805088c324543818764863f1b4c4df88c48107020c43f4105820a2c9a041c4a50106150c08d88e8820b07a42a1848f02da2bbc1b58c1a81bf21bc56985988107046c5d78105094a2f0c43b88230ff221c411682b509a6122444788350e261c4438a898d0cf61b4c37383150982122c599831d063e061440780830a2e1182041c17310ee1f043c5874f084e12ec61980830c761a6c1b084f10a3e037c13282870d5d2fce070859897cb223c4104105894a041447b829902361aba4fbc6d70e29129643f811b10ee15b4252882310fa2f0c44787110e061fe4269880f02e627dc2478be5097527de41a88230ada223c38a86e713ed220e20c888283f305cc24781f909752f9628b8020874312bc2a2804887370e6c1d086e5131a26221a1c409068610125f1c0ad07d12f0e2568028894b04142528b918a8a151c40780f3116b08d45e48a5d0505158630085fd0ada30ba252c80f046a046c08284ad094a2e442b0838d1a520f8c2e888b50bb12e4611a8b8780ae31b25a8c5ff167f0abc43f4b1581e610c2589c837155b111441448919ace22aa355c6ab1121278e2348c0492072cfc41b4105823623a4082437d91ce240c57089e286a708f41a9410586fa123c08d8029020a08d425d817502da26f462d8b5512de0dac5e48bc314a6359c37e410586fa123c08d8aad16aa25bc1b98b131a0204b4005810496272d544b7837306d6342c68d4aad8052046c1be8b13091e22ac556816b18b52ab601489bd00ce01942c9850f0372)) (q (ReplayFast.packedGroup 6 0xbd65b5865711660bbe4a187ea811308b424183cb0cae172412a88b305ea0bbc25f84c109160c940c2888d011222221d7c5d70cbe137c30e42cd8aae17ca048c071059a0ebc43b887101221fe42698835095e264c6118b7d14ed137e6118b7c895f33bc43e4091875e21c41668bc300e221dc3fc84d3106a02446418795108a137461185911522080c25744dd877e15a424487c10f161d3c429894506420f2c4c689c30dca115c229859d03aa1b02048c071075e21dc16687f909a620d41df88710ad22f0c3e0878b0e9e0244429894506421b3c4c686970d761b9419e859d1666075439d82150e3a11fc22b888915ce203c4328844875f0b345e1848f075e150c25d8105101d0ebe1668bc319660ebc2c4858b19321ed4218842f01ee03b41b586fd00b205ac4ff43af90fa0b34247882319661ed44498431085e03741b5870b0a2e19f2166ccb300e2137c43b882310d221c428c82cd1906120c26e8431085e276c1ad83af108a263c36a8bbd045a236226fc8ff059a32cc2c585891932203c47586090f1a1ed453842cd80e2208c43b84df055621a443885190ad210c421780dd06b6263c36c86d30cfe1b8c2cd822d059a0992368c5d719d2288a27fc6d10dc1137e659842f06d623fc21888930f6a01c426f82c309fe19f444a85f101e21bf4407810b046e0594127467d8c260d1c64c44ff904632cc03888ff055608b406e8b1d108a21a424184dd0b9613fc3108a150bf20a1c63688d90cfa0992578c02115721c1a47fc86900e221dc43e852b104610c406e870b845a0a2c01082ab0e1523665788852895f134c659842f164a10c446c889d17d21094067810d033212bc2fc464991fe17e2201c0131a7e19221b6c8f70bf212ec0f4829e812332cc2eb8a2306da10c42178d2f11b22fa40488ce900aa043420183770bf2174400984af1a952ef62eb834317d2024402a8c2b06520dda5c5c93b0bf10db62eb8ccb144503f6035801106da03f421b4b27964e10c40f4810d00b129ce1b5842e818b0d0c53980c5152929ce539803506852c8e2418808963b10c44ed87b5085e03b41b588950c252c3666b837695ef0ca46154a779966175c6384a4b9166292a538cbbd00c5264e03889929497107c58989e7147226b2119c48f04650d1e61b834700c9283e0048d34932732cc318865e931f122453b48a98bae22a430e4985942a276a4bec325116b0c8c44648a9841e332c1a18c2315291bc6004800b17161bc2080cce50201102e2eb840a823733a43104071823601c2441c62503951b7e45580628c3f123c45445a9891e15fc29d8a4b161a263a2b1c54d13250d9621883e9024a34ba119c50f123212ea038ccb300e23114659807106ca280c2d482bb08ca21f44078235195a187c01483930ac62f2411945a98dbe16a448980f319911b7e0df85870576001c65e85108773280c2c382bb19ea30fa1b2ccb310fa21a41b28a0f0bae28041dc85a90052187c65641d7922a1c0c36981d68c3f203c43288830fc10d96659807105760af464c861f13c6173465982bb057a32644558431085e1aac079826d06ca0164407866b82d20922326c3711639187e659807105760af464c88ab086210bc35580f304da0d9402c88b5101d01c6659807112fa203a30ac6250585136629e89928773120c30f83b90afe136436445b3922622a226cc6df10e101c643e807119590ee630f8567128620d426c87f88543175c511407180e221f4434882305162614175866b0ff20bac26c879c80e321f441188690f821e2c3a78cb310e215fc15081fb10a616cc22680710c36172c155822d069a1a4435486c90ff2136441a8321129e06bc48f83f707ae060c44686370c9a0ee21a6c28b0e0619ec01082630a2e2c8a038ccb3089a07ec429886900e21aa436487f909b220d4190891f04a60fda038ccb31406081c10084690afe21f44348483122a1c0c47480210a2e01c41a68ac28b6715fc30f8619182e172c489850f0a1a34045258614854332cc15088708b6318fc03242a18b5200a42d8857f022e25a45388af708d6183c5018a870ff216c42d4802912d2136443282a10b652bde08b80290afe331a538c46515ee203a36fc31f0ace187a27ac323183d01ce03987a6870b111443543518016003437841fb88ca1b7c66841d794e225d42908351003e0e14143810703ae09f432881a50d3213cc0fd84f49817315441745758aea302a66dc01106ed1b7e2eb8c150686278c50785870dbd315641f8b4f109925f64c98c5512f9334e41d89c91051334623285d7182a278c50785871176332e2328129024a236421b4c758cf2333c010852118e923662eb834311b1332639985cd1421317e15d89e100c9305e21880ed13b7276c3ca434d869a0f8a3cacc17086116ce03285b300b2028c1f445b38b66317c0d9879498bf06cc62f4cc78862184c60bcd2f07d12c3658684690785292e02a805714952c362bf86190c3e172c60b88a9161918561b98614822f12541b9811693d703ec4f58352997b172c4f48a0e996f1734125419581b606541284c1588ca197a525ca4b182a016230ac615196e10c265dc2bd19fe0034004871a982b172c1b58c14996f184c13c82be9967020c43f4caf8bee17cc14a8aef07260e340b0cd0f07d1020e041886902c2203a644c6030bed31b621883430122) (ReplayFast.packedGroup 6 0x1c4433d871312a60ab436a86db883a1f5236ac9e7162635fc19085c7166a0fda350c44510920aac116893305162baa340c08d021602c2048ccc5178900ee048803b018a243c2f083e508620f8c0858029112a2d6a336c8090a32202a062c03b012203142edc6230585031601d8091018a133c1d785d50b42178416143af89a21f9c26784c909a22f0c16685db06361ff4088cbaf0222122412287130d010c6e2a183ae859b17dc1668aee818b024406286a10635031606280910636136c26b813d97da04f44218867090619b21fac56d0d8e20141fa88008d8f20ec49a8cd28cdb214465f8cb518cd0c6e3f380c58076024406284db0d8e09d6336813d80e620bc4368cc1107e2b2c4264073890601cc42b8839061a21241798321077e274c18d868f11ae094c4bf40738ada01cc40c8275102901ce2b68483111e1c4c4f6869312a6263403989a319a612fc26088e3027a1b6c415897d15e504f64f682f311aa12740ec813d045a009432d466d831220844338833090619b2363c0910d43136c26f466d8312210c08088510d5232fc5a744c3879623fa1fac45516950d0e4b48ad084eb24d44e440c5812200ec0c484e1018a1fdc13a85d506861044217840105c60eac1a0c37700aa1baa062c0910076062406287f704eb1fa40fdc7fd0fe623842b6888f09062aea0c4c62918ad03f6406880104ea1b1c40540a1960e21ca01dc0910076134405040518d420cf201dc09100a20d0404880fd0daa0144048834100a22044028880907ea024407e818903f6138402888050a5600ec40a83bf0cda159c261466d8ba62614310403b8a5600ec01044c38e1e272201dc70713da241c0ae87090dce2634349852b090620041df859f06420cf410984c30076287a1fac05103f620320c4c1fb031221e44358837110221541cfc32117bd062602881fb073e219c417886d109a062449a83f50b86250a1cfc80d0232204a0a9c0dd188103f602881fb012203f40a983410122174c1cf45a5923e205a07ec0910142136c07e441f95b2107c33685a481fb07ec04884df01f90fd61908c3d07ea1c4a07ec0fd0cfe2d5a177c8790ada22020c4c8670ada21b207ec86b00fa211a050c7e700a302440c48051178602842e980fc848b0bbc3f740a180a22f0c0c480910d8a07ec028818917862f8c04884cf0daa028426887f7117611d431f83e9085e1e541ad80630922174412284bb0ffa1a043fa85170e221b4c4c74475892611d2050cbc30a8e02841d74051831202443ad84db00a2174c6a180fd87c60d942f0861c80a302443ad84db031207ec07e86d5157a109c4b186ff197225345d7805111b22b5a4a6c87b1072215c45d88d881fb024426d8d430122136c36a81fb17c603f431f8d110d8a1e3207ec74d01fa0cb23adc189012207ec2708417129a1d6c4aec55b12af00a41f1475b8ba61e343ad8029060a0bec2b281ed03d626c4377494d83f61ff43f987fb02321fda45dcbaf0ad221d23adc41707c50626048818909a21d6c3fd450590821414414475b8312024426884450fd91416676883a87430384477423396fe12fa088c6ff109e170c1ba40a18122123c26884cf008a2f0c2e685df0f6a2e1c1d084bb02da306c1b8836b046601640348065022202840788bd50196025a262c56d0d450ebe24784bb137a05d40b68c1b06e208cc4e780648467164c11941f3931a254c41d845516c506260a98189108e0ebc04884db106e21ac24181fb10f207cc440856d0f1e1d4c412822d17250ebe3fd818982a607cc0c48cce83e702442ea81fb03e6136c1cfc5a10bc22acc1d7865f19962e9c10788ba83e702442ea81fb09c210441a189d1073e10bc1958329118617440f98497161a34620f9cd770eb507262b986a2831307ec20f811915b1031627080910baa1044200832906560e7c1a181c90f1a174421780c5031235dc282850b058208440f981e303ca093a1fac953131a0fd412984c4910f14ac08c8849110e20e20a9c1fb01222534435884700fa136c4ab407d90aa120c43c87c50f1e1d4c41b82f31696054c22984570d221a3c48a88d711aa12744e481d900f9255e3fd894d83f602444a684db0cf2255c667435180120d424abc4831952247c1e5841f0a562bc2443c88712b9247e4218829077e14ac19080210e0e1c244f68693131a1b9c483833d123e167c0ae803b1441253633c87f303f61fb43fb852b00421c1c3f7848307962ae233fcccf088a327a0fdc1fb0122256c26b87fd0122135c3fd809109aa19fc36a84d70992135402287e70f9a035e055841b01ad19fe04884d50cfe19e426b8aad129a2dac654494d855a32a447fc32112ad23865b587ee8cff024426a84df89be17546b0843083f7024426b87fb03f6024426b867f0ff923664a1831f0d911b5626f81d28cff024426b87f5084e024426a84c909ae19fc3f98abd0daa014429085730d462362028c6db00a1236640c86d991c2250a36ac1d3062e1fd42908573129a1b061758bba8cff024426b87fb012213240fd8445108e205c420883f10920bd429086a28cfb00440634609856a205a2d0c40109bf2c9421744af9582215a15cc2b910d90bd64208573109107ee04886270ba62acc30c85a100520d940fd42ef931a0bba0fdc0910c4e174c30c81fb09ae132426a856713ce2af417a822d0cf1))))) (q (q (q (ReplayFast.packedGroup 6 0xa2c33b8849055a1dcc39c86a1045a0514042826307ae05045ff45a5802e11342e985a5108e0624311884311d60b34420883f0d22179426d87ec8d2320ec41480e1064222ea2d2c01708d611a446c89650b4a20fc1a6c5d3137a162c247884310760aac3f689b1045a13440b9882901c20d3425c83210d2229224dec8430ba6061428245a58ba620ec3f685a513631f544bfc7ed12fb107448549658ba6189c2d587ec92c721b42a18874822304443894935874e1c4a494c3cb0cc61a1c3348711169e29b441c45bf8b862b1c44045b98a86162c680861a879316fc1e485b891b3002400688d8920f189c2c3861a8243107401f84db152e11e40958121146d1ede2b4897a80332d3c4a986b70d5a1a54373832116960efc3db84430be60cf423f85170032167a470c009001a002c37b475790ce20cc1798b4f0eae1aa246cc00b0e3522ee2b485190b322d8437048b58ad221023abc91512c91cee31485aa87ab0f54191895e8ccf199c0424145856a051230fc5fb1a0501d603a861e852f152c14b472b8b2e22ea00cc01912c51bc657483e288bf297402c4025864a117a00ec01d0049138e11a84e28d8f35c41f146a7801a24a230fc0190e75176e11a8c60877708d41dd447b801a1bc2229c58b18bd0fd611b8c58875707b462e43758b96323a186c4971519070e12e81c285fb08d460841818c72194444481810c650b8e2a18afe830315c40c084c085630ac439541f78a76187a088cbed0cb502862228810802f00ec46c801680e71f0c2184017920e028403985db002e044401d813d04ea203436383f5107e3304565882e827b123c2a184b5126a12da088c073120e028401d811104aa0b8c01d80a100e6044412a8017120e1f7c3e8801b8faa1f5c2b6888f0e2e1aec3898953079626342b6845516022adc1f8801b064a22d2088c0a100e6241c01d81110f9d005e2ed8073120e028401d885710921d5c3c987c910f604f412a886d090607dc41c844708860c845a582f313a6114c22b86910d1e245446b88d5093a25fc00b89c883ef00ec0508073027a095448382e303ed09562478543020a12da0fbc5db0fc904f62ed80a100e6241c01d87e70fca044409e848f0a8625f209ec5db120e00ec05080730fca04f4088c41d0bd2172c1718543096a12dc1838b2680e700ec1d58b4900e5042642b87930f9221d443d88390ad212241908a39077e30ec119898d08a6115c37281f7042a24c2039c907007602842ed83ab00e604245d7825505fa04443a485cb0b9a30c43f4888f0e221b4c186411185fa00ec05085db120e0eac039810906ea05cc0884375885e356425c84bd0b9e155c024430d8e92172c2e6842f18620d6c3fa898f0a2e27d4568422783e620a43f682270e910bf601d80a1120e176c1d5807304ea0b8e20e842f17ae0b8a12ac82110de2f94244810182021c42084c85710ea21ec2b4848902120bf437287fd02e6095441c8321077e07dc523823285fb263451c87fd1072095617e85cb0e910426413822d10ea1224186885710da1ff428c825504ea2c1c175841d007e11ea039c5db17da204c353880501420eac2ed89071026070c5f688e1100601cc1e58baf111e1c44369867b086210bc06e8c9106b6099414385f90a2e23dc4c781090fea28dc1ba48e199ca21bc65f88da875723843e887d70bb61f943ea83cb045a0eaa4c9c5f114ae2bba470c4310baa238426f46a79032338c35348b58fb622d45cd46c787ea2132039cbaf0fce2af45f6888f0e261c4432d8101132600fc03986c693272ebc4478abd0e2204044c983cb1009264e41d8841107e11544f94073879601cc42646c790920bd4363883e92f714645f3404b8c52012a4a4c62914250ea62e083a90785241e05086290585176e2ed80a08dff291416846eb86222392050c0a10dfe266c26f43d787ae25ea36ac16d178d07ce2b681f285fb05cc61884b905fa31a21d5c3ab0fb91a9e40f83ab88aa236a113c5cb044d028637f803b0756211c42a83cb0dd602844408cfb11fe20dc35387e30ff618b452146a78fc61fec0b98a43007e1d240d185af8b5e2522050c03b0dfe0eac37586d5120e21e441b88550642211c1e58825045a028435387fa920f174c48346a7891e1a9a483c7490fc51bae1d588108dab230431385870b0a2acc50a8b76844f1734618418f90762124414828b055a115411388ff031e1c442e387010cf6112c224828d0da90eae1d589070dd620646718827102a261615788fe92fb12d425b8d5902e2059c60d4963842e1cea4a6c65b128712243fa4907888a0eac37f88030076241c24787ed0d4f05cc3da86a6926b356448fcc771232144a483c5d30a0a210c31385e4875719e41d586eb888a1bac41d411b86ae0d6435983b302350eae37f85d3088a06121a7c5d1029a12da0c2c7490fa9051633b822d136a196c1318085028a06145ff42e385460d3c17183ab06611bfe48f886b108e1bfc48385d3007617a43f1807d882a107403e491f999e347c22286ff0ba600ec2f4841d082a241c41d85a50fd9241e37f86270ba600ec2f248c5907e231442048e188221f0c20246ff8dfe00ec46cc5d50bd21d6e20884de8dff1bfc412884710d6220442a8cc509060f2c387cabb14d91bfe33c89e70dd710c406e86a08dab1ce43d586510cca21244f3845514da) (q (ReplayFast.packedGroup 6 0x126c2b4856d0e56258c247837f86fe14342878d5903720704450437f8a86123c267837f09690d361f681c48143006408880a102be328a050c0a10e260d321bfc307189d0d364c18812859b220466289aa8567174c3d2862713c611141588b768143200c08882b30142204c2cb87e70796254c22a894f1002133c1f88317160202e43e7803f083a28dc5ba8357179a0c1c03582288143200c088801902be0282165c5d30fbe1e9431389e305622dea159c80305660442042c4c901090ace406894901410ac62358227857a18720a4c1490319057e3118c48828b174c3d2862713c6057c46c846b1565044608882270f3e1d9c396880510062024591880d10260f2c582845513860ac4223814485630c8c192872d0f3e254c4c68b01111a247213ac6e50b3a085425282718e261b9435b847f0c0a0b2c2ce42279012328c00c86230be6322428b85d30222201440187e716e62fc451f880083ff224c0c08b7703f70af40fc4181830208f407d873283f303e419b81f180d211ac36f837304e106062c581bf08a612541b9851482bf0aec65d414589060f2c4e183250dca1c4c22182b10566016c5af86508223006465181058c522ee206ac3710b021e044648066818b2b5c42640899ae62122041c4d106fd006600c88230112203c429887f0106169c42283cb055a132c5368711108a0f2c11687f90fc200fc05d8aa710d102ee0b986d50131022600c880f01121204241848910d221c46948543020a24e412a40898032203c42280d510fa31f40448877017600ec5e187f909a620d453f84dd10e2150c1a140bb84aa21c43fc87e102e61b5404c803f09ba20d204cc1a3033e07fc0c640898032203c42280d510fa31f4434887710a602ec22680c508ae11341e588230f161f043a7822d0556198c2e486570c8a191c36b87f90fc2022443881110132029c1ef889508fa0bcc2fc8835050e091c01f86fe8223044411c82370f6a1bf2044c5690a32231c0d380888177006440788451046035443e8c7d10d221dc3c587c10e9e02ec4294111849629cc57740bb879608b4331865707aa257c33488a711660c942218af3088e02f405d888d03022e6c297857111a6057c4e540d5803232b2042c48f1671006600c85c3002e11342418489010a20643ff881d103e03544108111104e271c40a84cf04aa19e2088c6790203188c47540858032122424185c50b86005c22681010222051404281f1075e095443a875d0e2616944a641f1909a219c4368d1d11fe20bc11387f2810b005c226808513ce120c1c2862d088a16fc0c7c4cf14821f8a0a2c017100602843f38b2310160ebc09e81210f9d0446080801708d211ac08881450c4623ac1668abc828b005c2358469089a279c0a2818f0ba612242e1844516ee21e443987e30e922f1441b832d0d5a0c841df869506720bac3fd81f90e9a08e40e1c23700c9063e46c834d108d05162418ca48223174c244848110062c8c4058b1f088a204431185b88203005c2268101022206240428483070a13242448481028a0dfc58c41458a2e14ec4398a9f10e9044640180a112922c8a080c6270ba616ac08086270ba613242f2410189061fca00cc0190ffe206440b87a30e62338c00b844d01aa208408088270ada0abc302871312a6263458083f1064a0c8c44684c08203035400b844d0fd2174c0808a1b0c4619e2080c5d31042206440b881d1696205451f8623088a209206ac1890cf1006e3898953160100660a281110032005c0c780d5100a215c42887ef0b4a006c090827481ab130c00b8145022200640f883cb031e070c2268101075e1ff42b088ff0e26254c3f58b0101721f3420e87490daa172c06a809d014e07ec3c440d5996e035414e8b8883f723dc51541018986005c0a28111003211340fd81008987005c0a28111003207c40c784c30b4b005c37483af02e61b540c6819b1766089412481e70b9e0dfa261c017028a044400c81f1031e11340808275044f048400d87e4820321ec080856083e30f2c226881317da2abc5a8418f8222006400b844d0c5a07cc1138121083a1ff42f584cf0cfe1fea00cc111002e11342e9818f0c460064402885111d60b34427884d0f6e20ac51f87ee803307c447582cd003209043e640198bca136c1e5875700321e9c39a8831045a2c1c34383d5064a0f5e35486c915e6223444d41f1901a1f9c3e78a43143620045a58808831f005c23584690ba60444226844510aa1f143c78b7710f20f2c0f887fb031e2f1441b86ad12a60c841df86950d6e270c19e847f0ade00f4099892a831f242c20e87e28223005c226818f07ae0624409880516a20f2c08843d7889a07cc11381210ff6070c1168ca90796196c389860116ad089e0e1822710aa22042618836844f32a4116892883e711143f1418f8ba6063c0c4873b0fcd063e31385d30b562c620a2c017089a200c2d2884914da1c4c04281891086063c41f83af0289063e4248843089a126c536871303e620a400d81210fd902164248017089a29b43898085108635cc0f98829099e051611387d4810b005c2138085107e13240a2848f0a760dfc3f641458992211c37487d50daa1fb40c6812102e6066c0c78a690b5e17aa042c8470516212400b844d107629b4388867b0e061c4c39c87ab084e1ec42f7844b070e196432886710cca) (ReplayFast.packedGroup 6 0x42400385d5128208f411d870506e6123c3418025086904261d780bf8a86313a050c301096901fe22a8ccc804b03cc2a340078032028400380250212279a012c007004a279a03ec173049100960038025109e122442b8019014208d40c4829502be21444268519055e0924570815d1321009600380a10032279c0c4807f004a051424a8102804b01fc0c4849708a5001e00387ed014202fc0c4801905660092003c007014202fc0c4807d157a006411a8121004a1ce43d5883f10920bd442088471306148438987110892112c4f6898d0e061b4c4e485ef0f622314143865504921a2c0ae82c9094504862e986270b55009605080bf031201f40038427157a048422283cb0ea62204662878f10e624cc597802511b61c4c38889530da6110c1f884f106460d84545869a82430e1422283cb0ea6220466287c50f1e21cc49988db0a4a148c389871112a60fc422384f4817f04843f681210032028405f81091631048609080a100fa006405f81090ba6063c36d890a82430064050807d000e02fc2e981091a0a0e143c289ad0ad22fc4589890b083a07ca084c295133102fe03e8007024202fc00c80a1052a0fd43fe8007017e028400c829507ea01f43f98abd046a258428b824902ba052c5e782a91322042205fc07d000e02fc090c089163202243168d05088a0dfc52187e2817f001c00c80a1046a0a5405f8178821311540e040bf80fa001c05f84990032028414a8abd046a0924125815d02de138c4b089dd0d02145c22686e90242299c0848bcf175e0aa4302837d0e261afc4a9849f181502fe00c80a1052a01f411a80bf01f60d4c27181dd049102fe00c80a1052a01f40038235017e05e6124817903d625820e0cbaf0c0902fe00c8295046a09240b7808509c625841c9838d01f210bc1dd878880fb0064050823500fa062406a80bf0ba60604313895b0f02278c2358d3881ab08d424b81c1052632542c0800b01f20a0c16b8bc8817f028403e8189003208d405f85cb01aa066c374807d0032028411a8189017e172c06a8891033604b44f48bea833703ec4f583df086d02fe0508007003202fc0ff819b179607be1b58bea817f0064050807d052608d40f781ff112202fc1248bcb0a7e0dac68b40bf81f608d405f8313048e294c62d431381f6025c54088aa817f027405f809683ff0064050807d052606240ff8cfc8527160c0df8c9483ff0dcc050807d00322cb400682c70b6601544df40d58f020354032831280fb0064050823500fa174c0c08781020207fc449829303e2283a149c181001633fc0fc407d800e006405082930b96125424b81030c5a022403e8b1883371d940bc81e906a501f60448a3f0bce01f42104103846a0a540818c4b0cba01940cd4293800e006405083910382117c00c823504920a44149889f125e316a03ec44500fa21aa22fc0190142001c1c88453038205740b281691342303428b838d1192159c497843301f21cdc51882870ff617bc383870113da239c4c188d310d9114e0e08235052a2f3c1fa828301e62254124876913410e4600c80a1046a0514229824917920a441b583911a2203ec1e0843716aa25ba229c019046a114c0bc876503d607a43b4827c88a7006411a816f0722344407d83c118b62d5423c896f14a60f7e1b58bc8878322fc2b2439186e60e442b283930f6a2cb41ddca8908f10e461b98682828b08d414a81450491066e03182c6828b08d40a2817903d61da432e414582de040e4b0854908bd001e00c80a102be001c2e98103028a1e9431389e305f2124424983070012066a183c46b0dbd066e24984910e7d040e00380190142057c08183bb060e066c26784d1031e0f54640809d03e50c1e050817307821fb20cdc0190142174c1ef819b092200646408bcb0bd2027421088ab060e29f425e8391177d066e07d85d3046a286c455846908d6183c004828503fa08140cd43df892612440198037033e0f521e0c3bb0926006405080070206057c0b983c107ab124c24886ee878305d42e98019046a03ec45584e3089a11ac12380970172032c579874914961ab21ddc01901422fdc003437f90f220dc3dc8872831f210c28288468207174c4ec409180a605d445140859792016407984e2800f063c0508007010a132400c815f0daa0dfc08185cb092217a42108091060e0f040b98bbf14fa22ac01c437f846a2f245e5824b02ea1a0427141038a9e040a0c7c0a1010a132400c818f0daa153c1bf83bb097a05cc3f643bb87160c04376437f803202840af8a5f010a0064050818f0a9e132436a815f0206172c3a483cb055e23fc5894103896a0e2c1808beb19f902465e5854f060e2832042c007003202840af82350c5a021404882cd0b9625542f240858c5a0dfc65c84450a0a210a003c019014208d424783bb0992021429d8007096e05b41ea89bf1792040c1638a530dbd0f56183836b06022fac38d86fb0dee0f2c4c243bb8142006411a848f059a057c048c0910fd90ebe247854506d61a0a166c4d11861063e11a8bc91796092c0ba80a700b102461e5862d088a0bbc166871312a6063c048437f899e29020afc15f00fe0a544b088f70aae15640798c0d12020eec0dd88ad058d044625d8029096d02864028803088a006408880a11022159c4a4815f075e21ec5d7848f0a860dfa1d7c15f0ace))) (q (q (ReplayFast.packedGroup 6 0x22400380b709c22d2205bc0250112005c22681bd0fd61c54373804514fe001c20a82c108ce175405b85e70c5a28b45e1847506361fdc2c68baf077e16642ce8517042617e4568829d05360e5409b840301b635dc06c40b78fce022600385d51432022205ac4db1691022601280070baa02d409880b7016a001c2ea8025002e113409080430262107c23184670d4e022431685610e2627b44c68b130fb61f3c3c685e70bca0fec24188d511d205743a68065047209241268cd7022601645ce8b470f0904c63168a1a824318b408440b7904e21ec440888710d902d60128017089a02dc0988143024202d2098c04309a204c40bc87e502be1f720bcc4d10175057e0c587150dce2ebc021880d10022d0451486408287009409880b7002e11343f287d50fbe15b43e88ae50ebe1f6c3e982ab02f104c6268813c816f009400b8a7f089a001c2ea84151692179c53480b7016a2ebc098883f1086210440b8519074104c65d78ccd0e2626342458abd134627b438881311042219c419886f045a0bcc46a868714de149400e4131975e3334389898d09162af44d187170d761c5437389ed0e22050c116813102be20bc1df82cf1681057e3698519118e234c0d3801d0d0d04c656982cf13ad02de2f680b70f1a057c424887b107221b424181310d6e27b434988e913a60c5c203874d01821bea098c3bf08fe04c40c788950be2029c0ca418f80520d0a0bcc2f3077e307447784830e26060c297870f13da0074250415f82be182441f884301c2205c2b688ef0a2e1b2c0148317080e1d34060871a82bf139c0af882110ce1ef43a5883314da120c179871313da235429a849c82bf139c2b6814314da0ab4389871513da1b9c0af84830d9605be18b8407018200d4474874c82bf2d343a2882f077e110c22388ef03aa2b7429b41438ada205440e82f3077e120c4d5827117ce1c5c349852d0a5e1aec0a1833e816f204c401880d0ada02dc53687130e2a1c5c34986e70d76200440482f3077e110c19f81d5028701d423f40b78ada1cc43b587a3102a2074241818e80bf017c637402785ce10d2012c007004a009c05b841508222b640a1815f089a158438a86e715061fea0afc4df000d050e0128027000e02dc208841f0c5a175450d40b7804e18b400380378baa179a013c025000e17540138abd062a00dc20a8411016a02dc3f687f30fba1fdc3db87ea816f001c2088415016e1134090cccd0e261c4438b89ed131a1aec5d78043157a1f6c25f89a309161f743ea8ab70f2225dc471844713e620cc17988d5063a12740ec8898816f1d6c00340b5816e212201bc025004e001c2ea803700e6113423380c7080e0c5c3f28ccd0e2626345d78abd097d01ce0398404810b35ac4c44037804e00940038037107e210c424884105ea14643f682af058a2d2438a84db0dce2fca01bc027000e00dc2ea87e7046a0a540bc82950ef100de0128027157a097400385d5084e2d2426d80b7175e02d411a82950ef2092c2e88249150a2944053815d02de0b4c05c8085185225841bd844d0a2e333401b87130e221c544f686770da61b9c06f84f3055e048446988668243166c2cc821707320d8434e8673035a07340a1825a816b00940138abd000e2d2426d80b7175e17542c680b502420b9c17082e50802113453f8ccd0e2a1b9c0af81878bf20e546264121816e2ebc2c6849902b21684226846308ce333400587150dce048455e8435147603cc09b80db032e061c13685f902bf145c06f880d10021edc4044121889a2af41ad8037023b19b440640b5975e001c5a484db0baa2af42e8823b150a16842268349199a1c4438a86d30dce047428b893b006e037c05a8b8f06b613cc06d8435034a065c0c98277042102de55e886d10f620e43db8874806f2ebc66687110e2a1b4c37384f101bd009e0138037092612442e7815f004a001c20a86f301f622ac5f5846307fe0ddc04b8055016d009e01b8007004e1f342ea849109262a14060899b06e9009e0138006806f00dc0af87e6823b04742fc80b386ce313201bc0070baa174411e815f09a2009c20a841101660bf426f8467027200dc47b8299178100de25a85f906023132013c5d514d1009600385d5004a08d43c689410ba21e040818d11185e03ec0cd88fb08ce002439b81bf06a62f24148836b07821442012c007004a00dc0448121004e1fb201bc445006d051610181a0821317544d34037800e05143fd81090b9e30e407d803711f60a0c61389ea821317542e88109047a08ec37741218baa105409085d10f02125c54280c101f600dc20288fb184e0d4a0a2c025000e0514013881083df136c2f14027804e070664485f2804f001c01285d50382173c24a8497004e104454280fb006e0d4c4f5827f037e119c163403783de3132013c007004a070424a8043004e125c24a85cf006e03ec47d833303fe0d4c4f5827f0d4a01bc2338c93033107fe62685f112d100de2ea8a85006e01942f08c6e838317542e8823b02421784208804301321a940be80530a962d4c10d8c2d06e208340d04145828a18b4435875311021f143c7887911e2120c1778837031f0bcc1df8be70a5e09d4349833f0f8e00f20a2c4150baa17a426d81210ba21e0424b8a85018203ec20388fb0621048611d823d150a04261b9811716ca2252012c803088a) (ReplayFast.packedGroup 6 0x11a42c4864c831b04dc08783e4824301ac0f8405d80be009c31385d300861f34090818101b2063402e87ce83ff060418386f5163e03ec0ff405d846a174463785e100ba0f8a090c7cf004e189c02f87df0fa608d431186271a0a04843dc87dc8243213c45c86e308c2213202fc5d3024200ec02f811b883617a202fc1210ba6017c206807280bf174c02f8761082e048401d80270c4e174c0208bdd0235017e0138627008604843e6821100be1f3a0a2c011002608fc3c0405f8ba6188401d805f00d2320c637878d0319017e310803b1846017c5488144842300ec50a806199d20afc0308afc8243009c31386230ba61194234846b0c1a04841088213824e2042108c1270836084448587e68423049c20d814f0422123c2e883e5013e02a411f8547186d084620d87550ee1053e09380fc8243009c31384650ba6188c234846b0242053c59e80430f9a05e43e741938f5a0f9a0a7c7e30326053c100c7610f99053e3e7878d065a1f445bd870b01ba08045ae84348243174c01386230c4e119409087cd0ec209b2090c121029e1d840cac04302f1053e59e814e824334143e687610fc61f4401087090dce2a0a013c1210ba6009c0c082b102f608a430c858916f504862e9817b0241064e3ed852b0fbd04863e78291121e064c09080270ba61e3451f85e5143600ec234846b065a084430d85670b162ddc004800d18e623841a8847b002a120c44b4193804e174c10982b103020a4c0ca80270426174c14d86190b12064a14dc469032506562e98027042606041588121046a2504120819505272c3c63d419583020ac40ca82290c3106562c48194845311a45bd42138fce0a4401385d3042608a2148c5d315b6119432f840d11521682114c61d0c362c3c235858b18f5084e01385d30f1a243c0908213082e178c01d846b0c2e0afc1f183e50ca63502109cce9004e174c3c6832d0426123c3a889cf0a623532109c0270422350c1b242118ba61e342358617057e081c100820996ba082428842018e9a16c2090c5d30b56174c013895b08d6278c09087a518f5048601389f10b52174c2bf861b13c604841038201158608241f1841b0f9908265ae84a90a29009e2e9802708d2308c30c40278ba6009c10485910c3211ac0bd8b7a8413174c0bd85970596009c5bd846b156633741b241218ba6230430d846b057d009e2e9802713e228442c3890704020f24264812108361bc2090c02713e2174c2c3890704020f2404ac4d70f9901762548028804f01a42e981210c32186c60a82bb00c2009c20d83e516b60f8a013c2010576174c01385d100ba105c2f3405d812a243c02e814f8412053a013c2bb0402025448785d3031e009c20b86f10bc5009e24080270421025648785d3012a12044c5820d1436084610882098fee080e2b487f48243174c0bd81208007000c1f1417b8836179a090c209041e159c2e98213048a048420b820d12ba178a090c12100d2159c1078a910406082410985d30ba2091430e84650fc6053c02e823501f9017612280430ba605ec2ad826d0bca0664014805c82f713440bc8c6b047d053e4a182108243159c1078209042609142e9861d08ca08a40f780690ace083c54882030412084c122818f0ab6174c30e84650b9e08a40218333004e09f4142842d024217942728bc88243080c107812116f200a41f440278086173c034826d0332053c032817b004d09b623280fd0fc508a631a804107aa156c114841712ae0222122ccaf0bee000c5bc83e88453120410842138ba6062c10980958ba2023c04a821a83df105c0f7421b92d60fa2109c5d31316286c2e9898b041a1204487861d08ca08463f187f70fea091437288b90fd5083626788de83ff11a447c41f985e216620f9c48512f5076645e8bea839b01a4031823d03630d3414241ad83721504287419d80aa298a0cdc4850ad6065e27889f70bfd065615e82bb18f5064e15e82bb163d00e601c87e2831f12442498064831708f44964189946a18020bec1eb02f90486034806d04122a44142827d054e067205dc8ab037606c44ee8064802f005c25a838d00b100e63ef81190fb5005e25c81eb0969001e00385d5004a119400b80bb08222274202831706560ca446186230c4e036c54a82bb03020a8445585670072057c06380b50fe6248436487fb063e26b206dc06b11620af40fc8c828177001c012846509bd012e6048812807300e401a8408804b00940258189163600940258189000e036c00b844d0baa135c2f4818b0822010c05d8ad912b20484388870318ea1f8a090c7d5008602ec4ac8b130e2627b43c6809902ba111457c886a8097001c06d801708c600942ea81210c52012c2fb85f311962334086843506ee004400982e713bd048609087e70317135c5a4404b809600920b7c377085d057e2498978828719bc14141058b8216dc101822281b7036c0128105163504c6290880a8243347c3f140db804a135c0038b490faa001c26b8b49020a07ca06cc23b166102de0be809881130d5c1aa838f0451009601280890f99009604487fd000e10540448025002e11342ea80b70fce17a43fb81bd0e221b4c389898d13da15b43f487ed055a1fcc49187a1090600c406c87f50a32231c4698487034e007438740d98f1a1fcc491848302dd02de05b80070baa1d2205bc0890ffa)) (q (ReplayFast.packedGroup 6 0x239406187e0804700ec0118255101d008e2eb83171932136443b8015108a21a424180fd0ace12fc367869713a620d401187e081fb326460782a081a3033c00c80e101fa00642eb806101c2326450a80d0819f005442280cf1abd03f661186d08047030c01140d181a20a8207bc5711955006600a88450032357a068cb970b21006600a8019019f01840708905101e1f843fc8235052a092c04e824902ca1aaa03ac2170a3e166a030c015000e005469480f710a603442c582a100c2123c2a18d0080c30184070861500ea00ec00a80cf085e2f5c15183590ff200fc3f040cf80c203dc090885280c3038407b8853140201d4068803b002a162c15087b500d201b42d08311084a239406780610ff1034603a80e10c2a21dc07b8853140201a4036812301fa00ec438806d106a0efc0a780d10dd5053e2b4806d092210bc1ad89fd096a145c0b7898e824721c443b8015108a01a40368869090a1edc41a80fd81fa0344202812188261f8207ec01115ed03de00a8d2907d6005400c807581c2203c11a829500e9038600a80071406005423280e103020062070c015000e119400a801901c200544228c451abd038600a800708ca005400c82bb108a203c23580e101ee182c6248d5e81ef08d42e880fd18650386226801508ca214c422887710e2122400c80e1122a21a428c8445093e21f40ae80f681fb03ec0c5890117a503de11a8295049103862b483cb0912270c19183250f821d3c1eb40bb81c2210a00ac01502d502ce0e38430804f023c0bb4015802a009c53287e080eb02ec3ac4071919617e200ac01500ea15fc0388121007602cc247853b03ee245c28784b70b7607f448c40b3802a01c403a857f029e048a03ac027024201c401d801500ea02cc3da842f08620dac07680f700b2151c07e86fc8167009c03a806b00e200540598d430f3901d600a8893002a048c0138c9900ea0cb43a88071024200ec00a80271932162c52a84310f2a056c40741238246048600a8027030204840fd8c9882b7123c1a38547096603c40e1815a830f205440e89c91031053e3da842f08620dac07689130c25048e0388d430f2904862c483711192053a059c7b508620c4409188e48123152c47e407580e200540c0803b0b1601a40138c150c621e546a1830b164e0b8a038c027002a01d42bf807114060ee4411888310fa1194235880f10ca0bac0598117150e1bf4048848f0b52182c4e7409196ba0c3c288838f012102ce28b853b1a561e64434409183fa16ea03ac02708ca11343a787c1106a214c43b8321077e017419c82eb0f390176190868f11ae25445b0894f035e0fdc2b78ca0802b01d400a85d7085e10c42d08b2500b901d6013807519e201c4059816b002a009c217843110ca04841c58b5d13fa2a6c03583a501220afc632416b804e203a059c02700ea33c40388015085e10c4079816b0f3901d600a802705861894218842f164a02cc41a887710e215a41df84890f821e2c42981bb064228e428f851d04661b3c4c686bb0dca2d0410a807508fe1c7422b89308123172c2e680911862016411180f10b7612cc0ad416b96ba359464d855d01fb124c0b584b68167175c2d0805d8812103c3e1401580ba0054441846b08d211940138071193221f4411828b030e03f46468303061603741e180b30a2e1c2a0c3c80f10ca0bac66140b38b0e16dc2dd860b043a0164078818f069e019202ec015110611ac2348465089a009c2138c99057602cc235802708d2326400a807108ca01740af80fd15da0c0c5f5806481fb0fa41f184230152027c2ae8c33096902ce43e887110d2036c407883510a60c8424487c10e9e08d443281d705d61aa43648bef035e15d41fb405d8c22182c2e685cb002a11a448b85b70a9e1574079821b08d203cc0898435028601741bb4015804e1194678801503e2009c23286c7084602cc175883510a621c44f28876816721941f48d0f0152027c1b688f70922124c2fc88cb18f10056232802719e207c453f8465004e322c307860b02be02cc1758aed06062fac37c80150e42279437b40b387d20f8c21180a9013e23dc059818701fa019421681b083ff26bc5d48b8b14e907c6013846510e221dc4348519037720d442988710f7221da0b7c4ff0b310486217806d00d227f43ca40fd847605da059c8f70bf202cc0c340db90e221a4290887c81a30d042174073831a2f5202fc6b301110176234846b0019009e01386270c46174c02f805d01a201cc232840d03a60c5c06d890b0ff5036e43c88730ad220dc1df89b3131a1b942cc8d0514d21fea039c0270c46017c02e80d10ba601cc3b087fa81a3174c0c080d90242053c5bb4073804e188c02e862710aa0dfc68281ff1021017602f80270c4e188c2e9805d08ca103448881d301b603f40f8807308160ca409382b7152a034415d81bb047609f40ce816e83e30174232840d0ba6168207ec5d3030203640a78a9480bb017459e85d300be01740af80fd128208d40f840fd804e189c02e81ff01f9080620d8a6883ff174c02f815f046a049c2e88043092205e418383d5019624fa02ec05d00be009c31386230ba607fc06c81f10ba60174093820083ff156c20b83e3005217a20a7c4690b120dc43268437092a300a02ec02700be174c02e81270c4e053c06c81f1824206040ff8b1f092a) (ReplayFast.packedGroup 6 0x2542ea82e3016e02fc2068941029a009c1f240bf891e150c25a82e3027a35640058742816f123c2a182e3096a0c0416f80be812b13445a487cf09a22d2412b8178809b10e440b404586422e044a74037816e013426b894909aa011401b8094816f02dc02684d70fd9025604a804c816f10e405b804d09ae1fc215fc82d079a20a206bc859079a20fa01bc03701ae0afa01bc41b0c5200da15fc04d09ae1f9a0e5c3d3100d02de31481cb000d0136314804d0bc90226156881a809b02244b886290bee27e462b8bb90a7a145c4a485d30baa07f405b81cb07ca105c1f4841b0fca0bac49a804c816f2fb455e85d303fa175400380fd0cb61c4c02687fc811325c431485f713f2315c5dc85550a7a25245f682bf0ba617540fe8abd016e001c07e865b0e260b040268088858325c429e862917720afc2e98c5717da25242aa85f713f202dc55e85d5000e03f433186690cb61c4c0fe8a9d009a2a8c6bf40b787ca105c1f4841b008616b400980b6812f025c03142bf8c52179215ec61b025a186215dc2330242161c46042b7825a186a026c5d30baa2a743038573009a216a159c2b51a910ac63fa85210fe50aa64028aab08aa053e00a88128037006c4c34019899e1d242e585cd0032053c14e8c62854f08dc11c80628033156400c42a38c462acc30d8c8305430ed4090429b8b96173416640bf891e02fc48f414f899e053a14bc4ab07d10a4e2f485e709aa18b20c0c5810b0608ca044c813011221243b0806f882e1734037890d15dd02261ee81808023107401f84db19ce28dc0088bcd00d60cc4044426d906620dc08c882e84af28740214205850609f409282c683bb162c07f40a38146018a0d0c7b51156018a033c4b7096a05d4185805880cb1f940c487e280c7018c0338065046503b6076843482bb00544254129973223745cf40ff88de11b411940b189a62492045c8b5108501f6674861b076a1872037c3e5015a01bc052803b0cd609b2037c059029617e201dc2fb07c5002e14a82350076002c052824a801701f405882a912ce040c01d86290c4603fc11a829500de1a0404581430252174400582c700d6294c63f840508221ac2094c5d50017002c55a41038076004400789670c46001c4558beb0c7e040c57640b1807608d414a8901011a092a01dc9670c52188c07f8235052a258428b803b00fa092412580b10d0224ec1418143121214041548007058e294c094815d0bba17420aec15d0342002c4258857109a2db4026400b953a2a943ed87d90fbe1e842418bdb0ada095c00541a18baa101203ec06f12c2150c14a823500fa00ec28b89670c52188c07f8681050624240d282a90ffa2ebc2ff87110da61b343fa406f852a08d4125403b92c20a540378557007501be0ee8961052601bc4b389610c5203842af814b87260f8a070c0e1112901be4b3862900de03fc11a82950bc2105c124803b0086052c3b28549038a08140d0429392ce25843118235052a2f3c1418125049600ec5d6838d072610bc5dd86e9058d0a463dc883884ab0f8c1f283930b1d07764b0829500ae00ea07fc2950bee08d414a824b014e2e14003809d04aa09240a581dd0c4603fc03481c5112a09b424a805900d618a41b489a481ff08d407f8143058e2422136c06700ca018c0044255846a0a546298bce847f28f441f423380123262019c543091e2cda006c1e70449002e5cf845d15910026006800b001200cc119823f16f6106c039423f8baa351a11dcb9f12a61c4c0264233801a002c0048233000e1af2119c00d0016002421c871a8453001c0b74223838e344a109c2130fc5052620d803f148601cc035806917a216d455f8149034508762e680ad176d086e3d980150f9108564e7847516122a120c7c40d0baa2eec1f281c3031e30842338400842315b436c84550b86271a0fbc855087a212c4ee88ab0e4103f60fb80fd107507f6157868883f729e444041f990b22184290885a83ef03f450441f180da088a0e3c4d70bd1063e0e183c700d630820c5c3ed176209fa038c0710baa23d2061c82112462072060c40d031e0f8a038c1c70316134426d81f10e8e188c20685d501822eec50282eb0152027c02c839305fe2a1403880c310f621b441c8875077e1cac28c81f90e5d01c606c8070818720345d7880104220efc37286e10d26239c666844d1606074a060c623081a17540fd840708020304061844d03ee07f45d78ccd0e2a1b9c400880d042304744c041fd90f621b40fe883883ef014c44a895700a622545498477075a0a5c0fb41fd877e21d439585190b321b944f686c114dd07ee02b8b69177507de0a28bfd150907c65dd84db031f063c0e141d793da1cba0e1c40d0baa070a0e3c40d0baa07bc0bd83e3031e070e5b88910831f10340c781bb80d604ac1e381d2831f30841f2418b89ae18a456d41818872001c431417785aa0c9a0b7c0e9159d05ae21c884682b704ac090414f80b223dc4fa41238b9e0ba2090c473002a11e207ec3cd0796212a062c0c510ad038605683e481a30c0c1f440cf824e1f92030c007154900ee11a824b179602b40f58058806b123c2a180350766164c5928c76806b123c592850c80472744203846d08de024c01a8a950b161db200cc175096d005600a8007002a21146af80e101a2298406880cf003201840708c990046)))) (q (q (ReplayFast.packedGroup 6 0x95c00184e100e2022c5a285690fb909b639580150ad229ea12bcbaf049e095c0d8887a84af093c5d7856910ea005453d424f90f215a4439421d8e5621ea074c00701d1050e10e8143086210d41d68232843b03e445740d181a209320fdca251745034606882a683f307e447b80ad053a0fa42598303048907e60fd81f90c9201b6249806c83f70fa40fcc30b15a107a611a896111ee155c056821d039e0a5c2e8419b800e233a0c3cc210cfa0c3c1f340c3933a030c388413782260a02098cabd057220bc098886c81872454360849c816b030c0cd80b5026e29940c3419b888a066a09bc5ed01b617b409b843d03f1024e31387a5012607a209bc007026e091c3ba80cd056104de2f6843d03f207ec389898d026e272412741fb8bda005449981fa84a303ec04b424f816a333c20d894b0185091e42785211099066e4208521107d061e4188521105d04c636c884c818704c440440b58fba14843ed40af8f1a018a03dc41b0f5101b6248806280bf26ec5d0404d8fd21f44057881b00da017c2e9862302f60132036c0af048d017e41380af103600dc05a871312a6017c04a88191742205459e801900f5017e41380af103600dc05a8713131a20842b6881d0186247418b817f00be01c4026405f830e00fc20e84db06aa017c0368c6e815f06f43ff4029883635d4001819b07c60f943b88895015e0a7c01481e505c6068c01f8b5c837b049c00340b588a206f203dc817083a242c05a85d31032004403d8826848f1c8c4124245854e093a11ec62314b1011624180448047005401142398bf6158211bc0370545089e00a8682839b12143db40a581ea0732031c0a500c503be077806281eb03d4031409f813e018a04ec09d00c503ee07d8062811f023c031408d811a018a108c70d130108362a18025017e05ba067c2fd128102fe06784d10a8614ec10682010836174c05f420d80421f3a0ffc1570fbd07a62e980ff044e00220c7c94f1059033e01087e681932f640644021804208dc11c80630a8e063c05680d08043123c4b98021046a25042a280210a862f240128547043a05ba010c18f0042150c29d80cf0a2e07f43168a1b041a049c0f4861f0fbe1c542b686e713021faa0f4c40d15b612b41f1418f8a8600940b74021804a151c2a1853b0a2e0a6c2ea81fd0ffa1fec54e85cd037a062438882870e06318c01087d0804b151c00a81e9031e08440128be3015a07fc25985cd0499084628b853b0a8e07a40c782110479090e07884308423005443b887f104615b444787150dce11144228be30612260441a41ff891e07fc4e78244831f14ec40685430a8e063c1218015015235d43df841b081e20d443f821110a5063e0c785430487001c694418f802a150c0f4851704862cf40c7801510262cf400a8247104e20541088818848f15b459e888f0e2a1b9c4c08800848b11d4031424390fa21fc262882281e303c403141ff86e60c0c0b041e99722001c0f4854701e607fa11ec54310f907fe21a8b8d06e6140c17e8285193a250409683e507fa04820f4cb150a8d055e0ab81271019079e1fc871283b32d7432985ad0a1906c600a843d10b9067e53280068337106c00183e50152289a0abc843000e2d120aac3e307ca3234182858e829f105c1494137800e04dc093814f0ae61f720a7c007024e00543f24137802a2fe2081c1270fb903362ea840d038d031e00380030ab6031c26d8029002a000c03f8bbb018901fe68280cd00fe09b4389898d020608444334103975e2722066c875052221ea063c003000e03342f5841b018d033600a80030c59031e00a8038817f18b42f5400f881a088a001c007006e00541ee8003001e0f8c1f4841b082e343c1ad80bf0bf2145c06388f7015a2d6422680cd10ea21ec148873c819b2ebc66687110da6301c3ee40c7806e003c1f184170836010c001890f0bc202fc2fc83e91a1e0e342af81eb03ce068c28b835b177600540fe87f30ffa1fdc0cd8156817f003c1f1841b082e010c00183e91a1e243c2ee85e1177600dc00a85f1015e12f405f863f15a2090c1b385d100c605540cf87fd0fe61fdc3f5839f0fdd02fe6878b2b026e232c5c68cda815f044c0f48247053d003e0018037002a2d6c1f28a05082e003c18580af15de33da057c01516b617e4259825119ed003e001890f16b60f942ee8417191a00dc5ae8b2d03fe10ba001c1031016000c08180371019000e0018103006e0054066840d0836177406383e916b22cac3748b8d08f2303c00780af16f204dc029828102be0712007c00f017d04de0578b791715031e06684170836053c1758c8d01e6031c5ae842f089a25b43ed40cd87ca040c1f18c8d1656005407d80f901e604dc01b87e700e2033467b414f8206053a0abc86f10ea213c4188ad3175e11545b38270819b033451b40c7861623dc62740bf802a03ec11e88ab171a1ba423c80b7981e06c2001c007000617dc20d8c4d03b2091201cc0390fc9024e23685850cbd00d6311816e806716242c58232804f02542ea8037091e150c0138093000e00d456286230bc202dc2a1848f164a00cc5b7850c816f1004203812b14d611dc1d6850c806b009c2ea803711d6188c2f080351282100420382391769024e2a185d5006e2b144a086231776123c18181c301262eac0ab80c70a26143c03486ae804f) (q (ReplayFast.packedGroup 6 0xac57140d380be2b9a000c02b000102ce0158636812300ac02f8ad480ff00ac31d4067805618ca02dc02b00be222202bc02b00be1982027c05f0056016a024c05f0c79011e02f8046805f017c32a402980be18e2012c05f0ca1005e00385d30b9a172c00b8b3d082e00944868029033e00bc024803907c60f9417d80ad00c6016448981b702d206cc65840498baa001c00b841709b600a42f585d3004a2434017862d00c217340cf8b3d0b960f8c1f282fb015a018c02c8913036e03541fa8af502c601340fe82870ace05fc116888f0e261c4433b898d0cf6096c13280dd086211343eb87db0906131c1f7870e805f03845684029800e005c20b890d004a1f9c024802f00521f3a024c5d50ba6001c00b8b3d0fce136c02581490f9d00be1218090804b005c0128007082e055402b83e307ca323417d8b5b011a2f240da8169005d00962ea8007002e009426a804902921f9a024c5d5000e005c59e8049016a2af420b85d300c2013c383870113da239c4ac844d19822cec0c9404f8b9a17bc14380d305320f92024c017000620440cf87e2804b174c0018007002e2cf402585d30006001c59e819f0071005e2e6804f004a005c024855103da07ac12485d30baa33da024c017009e172c1388110802f009402780070b96005c024811100fe3234185830300b203c40b387e68093013c0128017000e019c646804904a9019e0278025002e001c1f1804988361f3a00bc00700ce005c21a8c8d071a306200bc5d5000e172c12a85df0daa01245f183e9002e02341498a89085d01262e6830b09660122033c0070b9604440b6807f1786323418180f100cd01fe2e586c50969009602785d5000e17342e58025053e01fc08b8b9505260dac02c80b3015a05b410d80f102b610c2059c5d5000e013c01285cb172a0a4c1b58117053e05c43f3407f809e0094138829e809f175403f804f02621604059829282c3265c4e440b3809e04c45ae807f0b0202cc02b83c30a82001c1f185cd0bba177c2e0822103c607940ef40b380fe013c09881810ace175400385d300c21734596836b16ba1424105805901662f8c0548c9d089a0134536880510020a6c3894131809e01fc2ea80070b9604c40c48293085e14340b081e7138106262e5804f00fe06b464b80070ba60184098804d056a089c6008b5d04160f8c5f180a90bba177c5ac85b7089a145c3f1828b031106b62e685cb0a8207842878c0103b616f468a85ba8263001c2e685cb035a325c07984350286044c105404f809e089c2ea85d300c2213c4268855095e04c4226831f0e22190a098c5d5109a089c42a82470ba612bc4278abd00c217344ca871111ce1c0c369831f056225d436686e9050e034c0d28204809f089c2e980610baa11540988837165e21cc481804f0c820964042429b931a27243ed4131816a174c0308455157a175400385cd02622564389871111ce0e9c38182b105d617bc14383e907c6106c06982999656050a03fc2270ba61754062807f044e174c0038299083600e214cc2270baa001c2e985cb07c607645ae8d3c844f001c2e5803700060b042ee83e316ba089c21a854b04a9090e14c85cd05850246048805884170fa41f2841716b9079e00985ac82e31734121817102ce056c21680590146025a018c4c90aba019a017c5d30b9a172c102820b145d00b61168822805700ac24181e70efd00ae4d181e70efe1b3c34b802d0eee1e2c017802b00621d8c478876f11e60cec3b941e7805a1ddc3c585d5005e286c3b1402f8f161d9c017803103ce1e3c01b862300161e1c3c9876b0ada26dc44741e7888a1dcc093875e805b0a6c3bd802d087a1e3a016c78b05361dec1e9802f005a00c40f382c70f0612245c141e7806e1e1c14d877b07a60fac01680310c461e4c54e81e717450b1e14d877b07a600bc0168031158a1dfc2418b82853700543c986b5002a1e4c22a802d00620fda148c49309220a4210dc0f1012d07be2b9808505b2065a0bec85d006e217a03cc69d06c501de352817d0a1d017e3cb805f0f8a10f43e087b3037a1e7a02fc29b0f5e1f0402f8079043600dc3de8077156d017e164829b0f5e1f043cd82c70f92174c31181ef0f4e017c16542c78f8200dc16387bc85371f042ea879b059201c420687c50536088a164c2c90f8109161f4830b06062bbc12242cf89a605cc12485cf0d3e0a9a165c44f156d01e62278455043501de35c86e700ee01e452742c98f56001c21c87b2858f15b45a686e111ce11442fe42c5967a093a14dc5fb05350b0e079814285631afc380849f0e3e17ba030c0610562129c3f242c18382243a158c06108361f92151c37305f90a7e2478110853b1e2c3a7888a853710f410d42979aca2bb421a4243891e090c0884293965a048421740ed822603b41b980968523027c1f3427182e205d43f3424382ce05c4121805884db03ec21a8b21028506ce2c1850f0366325a12bca5b1075093e00387ed08721fc210ec2fd0ba1080e18180ce83a70f941f180a9112a16520c3c40d0baa074c203812b030d06c604f83e4811706c4045872b0ba6080c3e5824e840709b40d8c08b175e21ec10181b110f1080e2e987ca81172ebc10e85670ba6095c31182bd13de022c090823d19d2002c5b9408b8116025410181fe8117087412b86230212022c26d87cc8117) (ReplayFast.packedGroup 6 0x164502894104e6092c35281bf01ea08cc0a8850b00de058c1f283e9082e0e3c021832f076e11c452c8627044a047e0cc87e680df06fc0dc800518b608cc1d68b8d00de09ec3c0406b80ba2784008806b023e04863c0808d0509047e035805d0b9e08d417e851505be0f8c20d87a9165604da035c01107ca0fa420b820304110176008805d04ee09e4092878100d602344a0812107ca0fa420b820880d7004406c405d80220364008817d0f0209ac0b5805d023e01ac513411f823e063420d813880d701ac3e7417d82d6058c3e7405d80ba05c601a816d887a00f20b5c05d007a05a60058167887a00d2090c0330e6d017600880d9002a329c218843506e6058c00880d900ba001400a8121029e03020b1c41b0361057607e8d7e82b70f8c03d83e882b30134411415580c221fa033c35f06ba019a0a1c3e9048a0c2c2598ad0826714ec247850f139a14346008c86823701b42558a8e807700ec08d4131807635a208dc3e307ca0c140518058822f001408b82fd01f60a145c681bf046501760e0805d05fa09b205fc24507c201b425d405d80ba17c408b40a789ae046a028c41900a1015e3f880150ff9005e05380171145008e18583030612005400880bf091e174402b8022801b01dc286800d03450106612804080fb189c008807d056e0aea01ac213000e05ac01a4105881a08a2059c0b31685027e0828a05092a125c04f4105977607640828032822300540b740c589220b7c25a4089811200d42278c4701130aa406280890bda005431684d7000e046c098804d002211343b0804302f204443c687b50862350c6868794822300540308111016a0722098c01500c20abc008800702620444002844d0ae62b84388831f1982057c1548127046a0be4065849100da0942098c44d0261031606287ee81370054628408981360222098c0d90341022604480070022178c06284ec8223213c062c455089e018400a80348137026c088806108aa17b4062806108aa13443f741118136018422a84d70fdd026e00a8089887a00d202eca2701e62d94151814280af026c18883b30a19014618482911399013e42a80c5087a057201ec85f006b1fc40088035105a25f43ec403580a205f401e803510b2015c3118061073e212c5a487d8807b01440be803510b2120c027883d0e82136c41682f3077e111c22180570c4601842b68be70a5e04c401786930c9e00f419f405780a200d442c804f107a05f40e6885b11d6201a028c16f009f1f6408d84d710ba022401a8859009e01841cf8119109601c4430404f8fb2046c26b885d006a21642418089002205ec31188610a56013c44b898110961b943618bba809f1f6408d84d710ba00d442c801102f6188c430852b0896112404483bf12fa106c3a08567011615c42b7815500ba212c190805708ae013c088864b0b3e00f4028405d977628140e181d90ca60d2a02bc3bf064211fc02e833d026600f4327805682ab00d442c852b09061adc096c9ed05ed046e008811a8113004441689fb121500d64038035024e1f6201ac12d011200d403040898fe2055441e8089088a21820aac155002208040218179100d055600880890ec205ba044c12d100e002c04481551096246c389898d0fe213440b9815913260b3a0acc4d102e60b8c42d884b02fa28e44164155812a1fc2096c01114361fc208ac44d08662a72082c1bb038503b634c8024816f004411b8623006e02dc5be82bc81a3084451940b7802204841198191156502a62a98c04814b1134228842f10bd0276055817301a101ce08283a903e20f0a009c30b002501ae054811480d312242b6839b0bfa1c4c388898d0da612fc1ce898e802f1244249809c8027153c25e400580d203e400b801300e6001411a80b6800b01cc00b801301f2001414b83e2800b3214407841b165a01cc00b806b13fa0fa400280530f5101ce00b83731659005e07c8431002e0bf4096812b00e62cb200bc2fd01f232140968285014a056407680170ba103b617e8c85025a03e414280a502b2174400a84670bb101ce07c827f07da0dac19b80ed00b100160098069038a2cb41f4800506ce31345d8406f81f610d201fc8530b4e113c00a885e803310ac078843f005d004600b801102de004401f8019102100fe01f843d0032005c4034019824e006201fc011002e05ba00cc0110fc6005c21e87d880230044116804d0016005c40385f5002208b4026800b0ba6175400b8a9d100a171c0308037160a20342fe871312a6253c40087e709b6201c3e7803f083a2cf4039880900d207ec0bf8c6e802300dc2e985d5002e2a7403082390e2601bc07e865b00321f3c0308a9d04721c4c4a980fd156a0fcc05c80111afe10e40c740118022093a00cc5d5002e2ad400581550ba6018400b81fd0baa03f42e685cb09062ac4166801911fe1faa0aac5cd0b961f3424182cd0fb501be01b85d30baa005c54e8061047205543898953006e175409387df131a174c00b8a9d00c201bc2b687d316c61f5a0aac0370baa20142e985d5002e2a7403082390e26055432d89530ba6175400b8a9d16462cf44a7880082ab072c402406780ce009202fc05f053900ae015805f0e4d052602f81f480bb017c02e413180be00ac13a41118056017c1d1401d80560072071c02b00be038a078c02b15bd038601583ce81ab))) (q (q (ReplayFast.packedGroup 6 0xce0198077009500ce00a8c5100130014008800880470014008840d0066123c10680230efa0f9c25d814d042a0514047403380160044018c4e111e9002e002801112b6189c2bf807d0266186c20680ff040e08241f14009846e33a405b40058012001402c400980660016020803b001600dc01a8009000a126c05a848300620184157880506fa08d415840418012002c02080a700a60c840278061055e02143ee40538082002c05380110ec21f4a020c00b006e00d40048005093602d42418041009e018449987eb0e26105c096404f806e012e02a80348083002c01b803500aa0c840048061055e02143fa400b80760104025800b1009012e01d8041000a126c0274041800a126c0048041018e00f40b3800b000a002402081ff0096022c2418011112e014c4be880080a7002c3e7404b800a126c0048d0500160472020c7f7000a012c01a8119087a015a018c0370076026a002c00502aa005401e81670016188c6248808800b00c400280350016066a018c005006a002c00480370bf600ec67b8b3d10110016029871312a60014018805d0012010405a405d80a61c4c4a980050062002405a8b3d00a61c4c4a980050062002405a8127008605e43e64031801202d4222803b000e03f412b8d7f00220612002c2af00a61c443818713131a111401d8009000a00c4003883d0e72210441d8a170bde2f6c245819708820a3c1188066806300240298713131a00ec00880310fe61d8466c403180a6002400287150dce1c4c4c685ed0bf600ec0088041024e00c459e862d01be1f4c50d89450fdd010600887cf04021f9a018c03b001208d40938031008205e459e87ef0fa625140814005888a17ec01d800900222ebc17a82b917ea00c411a8127087a00f400285d102be032c248825080a700ec0448958806302b40368030807700ec02e87f300ba0024037809300c233540378037006a014c004803b016a024c030805d157a0abc3fa85ff032e1ca4389871107022eec4f687030da60bac2f787b109e6128c083813f029101be02e806f009600d203bc62311e501be02a8009007602d4029805d157a018406187f280a7014c02ec03b00ba01c40378009018e05c2037c0cd00b901ae038816680bb00cc02cc007007a05a4401403b812a00ea029c00702de012e00587e68077093c2068b090022057c206803b1aee0f9201dc40d0022244420383b116160c42019c007001b10e401e4009801a0024114400d8016066c004c00900220364029800d01ea00cc0c080cf02c600ec00580388077004406c800d02c6014c046821d07ca105c021803b001203d401983e905d6018402e82fd0a0e09f40c080cf0ace30d402581c10bc2190c04c8713101a1a4c3f789d50fd5003602980110f02125413d800d0a260b7c594805300221e0413d8495001a144c16f823502b500360088781046a014c00683e907c6042c03d400d85f6003444a801101b200ec0048171000a0a840d04055802a05b2006c00909f6145c029803b0ace2d9400680eb083600cc0c08061153a17f438a86e70fa626040ff40538022002402e80af0f0208d402984fd050207b4301805505fe0c0c2b285a3140d01561f483e3022601ea029c01100ba0024057878100aa01ac1f482ff00a60162035c01100ba002405780550f0208d43d4841b00d606e402c82ff07c501ae24a851305be0f8a02ac01100ba036402a8113022e17e40b840558022017400480af00aa0b7c1f440558022017400480af092a0364289806f007a1e0413785f902cd00ee004805d0022036401d805501de02ba02ac40d07c6015417d830305ba35d40c3403b8076004406c800900ba01ac02c8a0500ee028c057c2fd13520872051c06b00b20bfc5dd4077811a1e0424a83691aa501ae01d801101b2103402e81b907c6281409080538b9e0bf416f8b5280770044206800900ba13e427e83ab043a0a0400688951226103400883e305ba10040ee8d12801b014c12a400980d606e401d82fd00121034006814b00b20f8c17d830305ba36040c3400d910a0f8a004c06b007609ec13782fd046a173c008805d13c201bc0df81b9001a143444288a106d20dbc03b805900120f8c20b841b0192028c238812f021e0fa2051c043114a189c2f0822503461f9a006c03b05fa003416e80a307c6105c196400d80d6004402e89e100de05c401d82fd00d6140c4dc81b902460bfc02c82fb05d606fc05180090a2e09ec11a85cf002201744f0806f006e08f40e0811500c211c405780c9008604bc08783e50bc200343f9823903ae1c4a057c41b03a5028e0358503007609ec17e8235002201744f0806f007a028c01b823d0a9204542388061015e048c1db82fb078902be18b82390e26254c5268804814701ac008805d13c201bc0b8403b802201744f0806b03721e042e88941024a09fc0578d6907c600ec5f0819d002201744f085d10f02058c03581b9015e00ec060832f07ca35dc051894107c62f841c781250a1601bc0df823d08e204ec1db812f001102be02e89e100221e040b1812504fe01ac0a88941037e105c02180af006e002c5d986a5023d02be008805d13c21e04092812b015e025a095c40d002201744f0806b00de00f43c08163037202e4065812b0c42018411d81f6815f02bc0c54125802201744f085d10f02023403581b901de) (ReplayFast.packedGroup 6 0x17ec624803b099a011c030844d00ae265410f87110da601942fc803d189a0d6c062838909ee0bf42dd81a5041e0a12032c06d0bf212440508c4c80c31334023806f00da031402e4019801e000c0178001002a056415a85fb0082014c44787110cf617b428b8387088e17cc2fc803b050e165c13181d10031014e222803280a300e45d28014809f008c01f8acc808f124c4684035813a0042017c00f001a001c008809d0085009626680248007000c0034029888a0052012c173128e046c25e400588720052001c025002a003c00680390a2e00b41178231002202740558003006601dc294852700a200c40028155006a00bc0738028805f0c2c0e784b102ea01ca014c041004600fc499844b0e2600bc4a981af00fd009622280110066145c4b0802c8033011c36e8538801f145c24d804f0052003c01c807b0a4a148c012815508b2116c22880190072121402082ad00022b8438987110cb6123433d86d307a201840d481ab00a501861318383051203b202bc06500c208ca012c0390a32148c292807b001e00640aa84850082000415982b50e261c4438c8bfb131a19ec323807100ae038406a8675004a0a2409a808504c5015e0d5805680e3122c00e40578306051a00cc25d0059003e24d804f002a01ec0aa80790a2e003c2fc828700320564156807d07d20f94038805680fb020c03e83e30112103c003408982aa008c02d80310832001a041c05d1ade00f203ecaed13fa2bec037407195da0e2c5ae8a9b00de2b441a2810d1415015e01e805701ba310c300405b807200040b0899e805300640ac400f802a003c0ac849b009e145c00cc9610021003e03d815500fa01ec0aa82ad0936013c01c85170cf6003c27784290bf20a1c133400f80f605541568451008200e429185250112181438986d30d0a19ec24d804f00f2121428b84f7035206ac21f800f003217e401482d301ca098412f805b0022020c1cb8aef006201c405440898d0a19ec22885770af213ac274843f0052016c072842b0b8e09a2042c2d103520862041c5230a4a00bc014848504c6099427781a90356039407180f100b60bb418c82da80fb1c44476407b893601e43dd804e80f300e401b8519001901de01c851b006d01c62138378807b10d401e406f886200f2036c0fb007901ae079803c80cf03e401e406588ce00f2030c4630079017e1b9803c80570dac01e401f803e00aa02ec42f007901665d78037007200344ca89f7118d00060008b10807f000401f405780020292016c0010059014e000805e809f000406d404d80022cfa025c0011825010e00087f8808300043a7403b800218ba01cc00110e100de0008876806b00043154033800221f2018c0011069008e0008852802b000442240118002203a006c00110d1002e0008d288013000421e887c800f00043f040058002005454c887c80070a540f440018012000400280110f9e001c4be880909a208044018445006a04f4001800c800f00040058805000e203400480110f9e25f44008023073e0182011c001002a00f421c80231005002e000819b00620fac003800b001201c41524031800228743f340238002004400a803d087a00d4311817b0f9d008619083d312bd003e0718018800f00040038009014e1f3a004c0010fcd001e01b82288003000401b800f04510006004812700220024010897d0e9209040008abd000a0134003803d004611141e680350c460184228870e80470044004897f00430004045800902ae003c003803d087205bc4148841142e00845a481090c4601843f680d109a208fa010c82901fa20ec55489c4801f049c004c0010f9a0024011800f018e00f403587cd0046003c00080c70041008e00487cd002200dc08281c6801f1f34007819480131f340078001006200d401b8009004500c63e6800f008605e40008005009a111404480b5006220ec0058a9f00c100c6002804d00021f34007804302f202d43e98089157a0c842f6822d05560a2c4af806507a6009e00a803c801f009c00784cf00221d8451f82cf02e6001c4c9816e804f0b14007c001004e00f40078445006a00dc04583cd157a00140268011045a196c38987cd147e188c4478060804f00040088015000e000c0a7400f80221f343b087d48003003c003803d0872003c00087d4804300f421c87d4801f003c20b80110f1a04c2007c0010022003c01b802100e2009c0184021801e0084000803711d6188c011c00500c2010c0bc81fd0fa6187c38987df0ada0a6c3eb400f8096003c00080110042286c2d58038801f012c3168033001e008a019c0010fae00140268035009601840448001008600840bc80330e2219ec3818713055a1f4c116844908960a34392802912a60c8414d83f70af615f405e805a80670014536804c80431f34000c1270002040408840018002123c010808300650006002804d00c2139c0088033037a25f401e845112b21c4c388871512a6263434286e7007600dc0ab812700821c3c1ec83db079a0afc06b8739017615b407b848b124e07541de8091000201e400c4041887224da01dc061037a00f4228801112fa00d41118445082a106c0ae4033824e093a00cc43b0031003e0088071001d008e01b803501d2030409387e6801700cc005801500221f5c0bd862318a1002e0058023018201c40088201013d)) (q (ReplayFast.packedGroup 5 0xe002800b02aa000c0098023000e00340108019007a00c4007805a8027001c00a801d0051000e009800a800300540aa800300021a8a009c007002a01040ac8155087a0ab4145800d003200c4224801d004600fc48d832111fe2a7c22587110102171c299801b162d004600f84cd0022004c2ae8027005500460128010805b24f4008402b839e0042013c0ad002100860558010803f05cc008401d8e8e004200dc0490ccd006653280108013009c002c0050011002e002800a802f00140254015800a00ca007c06b1226011a002c00f000a009a007c00f000b0114002400f802201340aa801b001e14f400a8159002e00ac2fc82870032180401087108033113400c40178a7a2b4200ac53d12c1003e00880150036003c2a6804302e6251c2e78007002e093200ac045002a10e40aa8001001a00e4022802f003e011400a81550036014c389871113da1b4c36680070022176c0ac81a703560074469401f802201140aa802f00722af4000815500a61c4c388865b0da608ac01686cd052a0694141806b00a1006e00d803b11d6004200dc003006e05545d7803b0072006c02787150dce1c44389898d008a005400f83eb0912010402687910912260403489b303de122c059404f911e31240ac401f8072013c624802c803700e40aa8baf0006011400a8037008200340f9806900360fac00f87130e2a27b44c686e714de26cc03a817701a61a3200fc05702a9006e00680390912000c01b8023007e267c3208059116e25b43888141042e005401183cb0036111c3438087003d014614a805080af2ebc029c04d0bfd01160228010808f011c0338180807b0fa45ae803c80a325842fb88cd0075011600381f901561d1c532805107d22d740118159008a0aac02b815500a604a4648803c80af0114003874714ca00c401180ab07d20bac01f802718fa2a8401b8d210d59011605c81f9000e1d1c532803f00a6055400680230062009c12983d30089014e2fd800700a2010c3a38a65015607e4006803f004600c44ac87110cf6056402985f70bf200ec29e805a80a70a1c57789b501ba0fa417f82a7049a059404b4051852a2e12023c06b008e0c34036404780be1254286402182a600f200cc02b00b9003e26680428007145c007800d005e000c01883090032001c20c8290803302c40214003808e145c007800d000600640aa8077006600bc01c8489004e010c0108051002205cc05f83e280a3175c1818011028611d40314021866a00fc01880210045011e00c8155004e003c0068563001100be00c8155000a009a00cc02f002a000c007800d0072145c000804300a2006402780530912) (ReplayFast.packedGroup 1 0x2a00a40218001006a001a000c0010012005a000c01500aa0054014800300020044021400182b20004001802d0085))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2465319 : (runProg 6 (evenMask 217) (s2465319,get4 s2465319 0) p2465319).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h27 h28 h32 h44 h46 h48 h51 h52 h58 h59 h61 h64 h91 h105 h115 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u26 := (R u32 (R u28 (R u27 Z1376 27) 28) 32)
  have u20 := (R u32 (R u28 (R u27 Z1380 27) 28) 32)
  have u12 := (R u32 (R u28 (R u27 Z1381 27) 28) 32)
  have u60 := (R u32 (R u28 (R u27 Z1382 27) 28) 32)
  have u96 := (R u32 Z1587 32)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2465319 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4051 u26 26),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1144 71),(R Z2217 u105 105),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4167,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1478 u125 125),Z2488,Z3613⟩,⟨(R Z631 u69 69),Z1725,Z2733,Z3873⟩,⟨(R u51 Z911 51),(R u46 (R u6 Z1914 6) 46),Z2835,Z3966⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4086,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1202,(R Z2271 u112 112),(R Z3263 u125 125)⟩,⟨Z453,(R Z1529 u96 96),(R (R Z2565 u52 52) u58 58),Z3708⟩,⟨(R u71 Z721 71),(R u51 Z1754 51),Z2758,Z3901⟩,⟨(R Z1002 u92 92),(R u7 Z1976 7),Z2886,(R Z3984 u26 26)⟩⟩,⟨⟨⟨Z188,Z4118,Z188,Z188⟩,Z1300,(R u46 Z2339 46),Z3333⟩,⟨Z504,(R (R Z1582 u91 91) u96 96),(R (R (R u51 Z2616 51) u52 52) u59 59),Z3776⟩,⟨(R u1 Z804 1),Z1828,Z2783,Z3921⟩,⟨Z1048,Z2049,Z2911,(R Z4009 u60 60)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4138,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1445,Z2401,Z3385⟩,⟨Z586,(R u65 Z1676 65),(R Z2696 u115 115),Z3826⟩,⟨(R (R Z866 u20 20) u26 26),(R Z1874 u5 5),Z2803,(R Z3944 u12 12)⟩,⟨(R u70 Z1093 70),Z2158,Z3095,(R (R Z4029 u12 12) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4056 u26 26),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1152 71),(R Z2222 u105 105),Z3242⟩,⟨Z391,(R u32 Z1484 32),(R u57 (R u51 Z2499 51) 57),Z3633⟩,⟨(R u70 Z661 70),Z1733,Z2742,Z3877⟩,⟨(R (R Z948 u91 91) u115 115),(R u70 Z1935 70),Z2846,Z3972⟩⟩,⟨⟨⟨Z88,Z4102,Z88,Z88⟩,(R Z1215 u96 96),(R u46 Z2285 46),Z3301⟩,⟨Z460,Z1534,Z2573,Z3718⟩,⟨(R u71 Z729 71),Z1774,Z2762,(R Z3905 u20 20)⟩,⟨Z1019,(R u71 Z1994 71),Z2896,Z3992⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4122,(R u70 Z271 70),(R u70 Z271 70)⟩,(R (R Z1317 u92 92) u122 122),(R u48 (R u46 Z2343 46) 48),Z3341⟩,⟨(R Z524 u91 91),(R u32 Z1589 32),Z2684,Z3786⟩,⟨(R u65 Z821 65),Z1839,Z2787,Z3930⟩,⟨(R Z1055 u69 69),(R Z2063 u112 112),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4013⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4150 u60 60),(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1454 u61 61),Z2422,Z3486⟩,⟨(R Z602 u5 5),(R Z1687 u105 105),Z2703,Z3830⟩,⟨Z876,Z1884,(R u51 Z2807 51),(R Z3948 u26 26)⟩,⟨(R u70 Z1100 70),(R (R (R Z2168 u105 105) u110 110) u122 122),(R (R Z3102 u92 92) u122 122),(R Z4034 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4061 u26 26),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1158,Z2257,Z3254⟩,⟨(R u65 Z405 65),Z1512,(R u121 Z2522 121),Z3653⟩,⟨(R u70 Z673 70),Z1743,(R Z2750 u125 125),Z3882⟩,⟨Z984,(R u70 Z1947 70),(R Z2855 u115 115),Z3976⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4108,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u57 (R u27 Z1232 27) 57),(R (R (R Z2325 u105 105) u110 110) u125 125),(R (R Z3316 u96 96) u112 112)⟩,⟨Z469,(R u32 Z1543 32),Z2583,Z3735⟩,⟨Z739,(R Z1797 u115 115),Z2767,Z3911⟩,⟨Z1032,(R u71 Z2002 71),Z2902,Z3996⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4128,(R u70 Z275 70),(R u70 Z275 70)⟩,(R (R Z1321 u92 92) u122 122),(R u48 Z2385 48),Z3372⟩,⟨(R Z574 u92 92),(R (R u32 Z1611 32) u64 64),Z2688,Z3801⟩,⟨(R u65 Z830 65),Z1847,Z2792,(R Z3934 u60 60)⟩,⟨(R u6 Z1067 6),(R u57 Z2074 57),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),(R Z4018 u12 12)⟩⟩,⟨⟨⟨Z315,(R Z4159 u60 60),Z315,Z315⟩,Z1460,(R Z2429 u112 112),Z3524⟩,⟨Z613,Z1705,(R Z2721 u61 61),Z3837⟩,⟨Z884,Z1892,(R u51 Z2813 51),Z3956⟩,⟨Z1110,(R (R Z2191 u44 44) u59 59),Z3199,(R Z4039 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4080,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1186 u20 20),Z2264,(R Z3258 u125 125)⟩,⟨Z421,Z1517,(R Z2537 u115 115),Z3661⟩,⟨(R u7 Z706 7),Z1747,Z2754,Z3886⟩,⟨(R Z998 u92 92),(R u7 Z1962 7),(R (R Z2880 u52 52) u64 64),(R Z3980 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4112,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u121 Z1252 121),(R u48 (R u46 Z2330 46) 48),Z3320⟩,⟨Z474,Z1550,(R Z2591 u122 122),Z3761⟩,⟨(R (R Z790 u96 96) u112 112),(R (R Z1820 u44 44) u52 52),Z2779,Z3917⟩,⟨Z1039,(R u48 Z2016 48),Z2907,Z4002⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4133,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u27 Z1339 27),(R u48 Z2390 48),Z3378⟩,⟨(R Z578 u92 92),(R u1 Z1653 1),Z2692,Z3809⟩,⟨(R u65 Z837 65),Z1851,Z2797,Z3938⟩,⟨(R u6 Z1076 6),(R u57 Z2081 57),(R (R Z3050 u91 91) u115 115),(R Z4023 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4163,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1468,(R Z2433 u112 112),Z3589⟩,⟨Z622,Z1720,Z2727,Z3854⟩,⟨Z894,(R Z1904 u69 69),Z2821,Z3960⟩,⟨(R u7 Z1127 7),(R Z2196 u59 59),(R (R (R Z3209 u110 110) u122 122) u125 125),(R (R Z4045 u20 20) u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4052 u26 26),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1146 71),(R Z2218 u105 105),(R (R Z3235 u61 61) u64 64)⟩,⟨Z368,(R Z1479 u125 125),(R u57 (R u51 Z2490 51) 57),Z3619⟩,⟨Z633,Z1727,Z2736,Z3874⟩,⟨(R u51 (R u27 Z913 27) 51),(R u6 Z1915 6),Z2836,Z3969⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4087 u60 60),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1210 u96 96),(R Z2274 u112 112),Z3291⟩,⟨Z454,(R Z1530 u96 96),(R Z2566 u58 58),Z3712⟩,⟨(R u71 Z723 71),(R u51 Z1760 51),Z2759,Z3902⟩,⟨(R Z1003 u92 92),(R u7 Z1978 7),Z2887,Z3987⟩⟩,⟨⟨⟨Z189,Z4119,Z189,Z189⟩,Z1301,(R u48 (R u46 Z2340 46) 48),Z3335⟩,⟨Z507,(R (R Z1583 u91 91) u96 96),(R (R (R u51 Z2618 51) u52 52) u59 59),Z3778⟩,⟨(R u1 Z809 1),Z1833,Z2784,Z3922⟩,⟨(R Z1051 u69 69),(R Z2059 u112 112),(R u57 Z2926 57),(R Z4010 u60 60)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4139,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1450 u61 61),Z2419,Z3410⟩,⟨Z590,(R u65 Z1679 65),(R Z2697 u115 115),Z3827⟩,⟨Z872,(R Z1875 u5 5),Z2804,(R Z3945 u20 20)⟩,⟨(R u70 Z1095 70),(R (R (R Z2164 u105 105) u110 110) u122 122),(R Z3099 u122 122),(R Z4030 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4058 u26 26),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1153 71),Z2251,Z3243⟩,⟨(R u65 Z396 65),(R u32 Z1485 32),(R u57 (R u51 Z2503 51) 57),Z3635⟩,⟨(R u70 Z664 70),Z1736,Z2745,Z3879⟩,⟨(R (R Z949 u91 91) u115 115),(R u70 Z1938 70),Z2847,(R Z3973 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4103,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1216,(R Z2302 u61 61),(R (R Z3313 u96 96) u112 112)⟩,⟨Z463,(R u32 (R u27 Z1535 27) 32),Z2577,Z3719⟩,⟨(R u71 Z730 71),Z1777,Z2764,(R Z3906 u20 20)⟩,⟨Z1022,(R u71 Z1997 71),Z2897,Z3993⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4123,(R u70 Z272 70),(R u70 Z272 70)⟩,(R (R Z1318 u92 92) u122 122),(R u48 (R u46 Z2345 46) 48),Z3351⟩,⟨(R Z525 u91 91),(R u32 Z1595 32),Z2685,Z3787⟩,⟨(R u65 Z824 65),Z1841,Z2788,Z3931⟩,⟨Z1057,(R u57 Z2067 57),(R u121 Z2936 121),Z4014⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4151,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1455,Z2424,Z3488⟩,⟨Z609,Z1693,Z2704,Z3831⟩,⟨Z878,Z1886,Z2808,Z3951⟩,⟨(R u70 Z1102 70),Z2170,(R (R Z3104 u92 92) u122 122),(R Z4036 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4062 u26 26),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1163,Z2258,Z3255⟩,⟨(R u65 Z408 65),Z1513,(R u121 Z2523 121),Z3654⟩,⟨(R u70 Z676 70),Z1744,(R Z2751 u125 125),Z3883⟩,⟨Z987,(R u70 Z1950 70),(R Z2857 u115 115),Z3977⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4109,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u57 Z1235 57),(R (R Z2326 u110 110) u125 125),Z3317⟩,⟨Z471,(R u32 Z1544 32),Z2586,Z3756⟩,⟨(R u48 (R u32 Z749 32) 48),(R Z1798 u115 115),Z2771,Z3912⟩,⟨Z1034,(R u71 Z2003 71),Z2903,Z3997⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4129 u60 60),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u28 (R u27 Z1330 27) 28),(R u48 Z2387 48),Z3373⟩,⟨Z575,Z1640,Z2689,Z3803⟩,⟨(R u65 Z832 65),Z1848,Z2793,Z3935⟩,⟨(R u6 Z1071 6),(R u57 Z2076 57),(R u121 Z3026 121),(R Z4020 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4160,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1462,(R Z2430 u112 112),Z3525⟩,⟨Z616,Z1707,(R Z2722 u61 61),Z3839⟩,⟨Z886,Z1895,(R u51 Z2817 51),Z3957⟩,⟨(R u7 Z1113 7),(R (R Z2193 u44 44) u59 59),(R (R (R Z3205 u110 110) u122 122) u125 125),(R Z4041 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4081,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1190,Z2265,(R Z3259 u125 125)⟩,⟨Z428,Z1525,Z2541,Z3665⟩,⟨(R u71 Z714 71),Z1748,Z2755,Z3896⟩,⟨(R Z999 u92 92),(R u7 Z1967 7),(R (R Z2881 u52 52) u64 64),(R Z3981 u20 20)⟩⟩,⟨⟨⟨Z141,Z4113,Z141,Z141⟩,(R u121 Z1260 121),(R u48 (R u46 Z2331 46) 48),Z3321⟩,⟨(R u27 Z490 27),Z1575,(R Z2592 u122 122),Z3762⟩,⟨(R (R Z791 u96 96) u112 112),(R (R Z1823 u44 44) u52 52),Z2780,Z3918⟩,⟨Z1041,Z2023,Z2908,Z4006⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4135,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R (R u27 Z1348 27) u59 59),(R u48 Z2392 48),Z3380⟩,⟨(R Z579 u92 92),Z1661,Z2693,Z3816⟩,⟨Z840,Z1852,Z2800,Z3941⟩,⟨(R u70 Z1086 70),(R u57 Z2083 57),Z3083,(R Z4025 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4164,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1471,(R u48 (R u46 Z2437 46) 48),Z3591⟩,⟨Z625,Z1721,Z2729,Z3861⟩,⟨Z895,Z1905,(R u51 Z2823 51),Z3961⟩,⟨(R u7 Z1129 7),Z2201,Z3211,(R Z4046 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4053 u26 26),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1148 71),(R Z2219 u105 105),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u1 Z379 1),(R Z1480 u125 125),(R u57 Z2493 57),Z3620⟩,⟨(R u46 (R u6 Z648 6) 46),Z1730,Z2738,Z3875⟩,⟨(R u51 (R u27 Z916 27) 51),(R u46 (R u6 Z1923 6) 46),Z2840,Z3970⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4088,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1213 u96 96),(R Z2275 u112 112),Z3292⟩,⟨Z457,(R Z1531 u96 96),Z2568,Z3713⟩,⟨(R u71 Z726 71),(R u51 Z1763 51),Z2760,(R Z3903 u12 12)⟩,⟨Z1004,(R u71 Z1988 71),Z2890,Z3988⟩⟩,⟨⟨⟨Z190,(R Z4120 u60 60),Z190,Z190⟩,Z1303,(R u48 (R u46 Z2341 46) 48),Z3337⟩,⟨Z513,(R Z1584 u96 96),(R (R (R u51 Z2619 51) u52 52) u59 59),Z3780⟩,⟨(R u1 Z811 1),Z1836,Z2785,Z3925⟩,⟨(R Z1053 u69 69),(R Z2061 u112 112),(R u57 Z2927 57),Z4011⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4148,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1451 u61 61),Z2420,Z3441⟩,⟨Z596,(R u65 Z1682 65),(R Z2698 u115 115),Z3828⟩,⟨Z873,Z1880,Z2805,(R Z3946 u20 20)⟩,⟨(R u70 Z1097 70),(R (R (R Z2166 u105 105) u110 110) u122 122),(R (R Z3100 u92 92) u122 122),(R Z4031 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4059 u26 26),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1155 71),Z2252,Z3245⟩,⟨(R u65 Z399 65),Z1490,(R u57 Z2505 57),Z3644⟩,⟨(R u70 Z667 70),Z1741,(R Z2747 u125 125),Z3880⟩,⟨(R (R Z950 u91 91) u115 115),(R u70 Z1941 70),(R Z2853 u115 115),(R Z3974 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4104,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u57 (R u27 Z1229 27) 57),Z2317,(R (R Z3314 u96 96) u112 112)⟩,⟨Z466,(R u32 Z1538 32),Z2579,Z3721⟩,⟨(R u71 Z732 71),(R Z1795 u115 115),Z2765,(R Z3907 u26 26)⟩,⟨(R Z1025 u5 5),(R u71 Z1999 71),Z2899,Z3994⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4125,(R u70 Z273 70),(R u70 Z273 70)⟩,(R (R Z1319 u92 92) u122 122),Z2382,Z3352⟩,⟨(R Z526 u91 91),(R u32 (R u28 Z1598 28) 32),Z2686,Z3789⟩,⟨(R u65 Z826 65),Z1842,Z2790,Z3932⟩,⟨(R u6 Z1060 6),(R u57 Z2070 57),(R u121 Z2938 121),(R (R Z4015 u12 12) u20 20)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4152,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1457,Z2425,Z3495⟩,⟨Z610,Z1696,Z2707,Z3833⟩,⟨Z880,Z1889,(R u51 Z2811 51),Z3952⟩,⟨(R u70 Z1103 70),Z2181,Z3158,(R Z4037 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4078,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u32 Z1172 32),Z2259,Z3256⟩,⟨(R u65 Z411 65),Z1514,(R u121 Z2531 121),Z3656⟩,⟨(R Z682 u110 110),Z1745,(R Z2752 u125 125),Z3884⟩,⟨Z993,(R Z1952 u110 110),(R Z2858 u115 115),Z3978⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4110 u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u121 Z1249 121),(R (R (R Z2327 u105 105) u110 110) u125 125),Z3318⟩,⟨Z472,(R u27 Z1547 27),(R Z2588 u122 122),Z3758⟩,⟨(R u48 (R u32 Z755 32) 48),Z1799,Z2777,Z3915⟩,⟨Z1035,(R u71 Z2004 71),Z2905,Z3998⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4130,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u27 Z1333 27),(R u48 Z2388 48),Z3375⟩,⟨(R Z576 u92 92),(R u1 Z1644 1),Z2690,Z3805⟩,⟨(R u65 Z834 65),Z1849,Z2794,Z3936⟩,⟨(R u6 Z1073 6),(R u57 Z2078 57),(R u121 Z3028 121),(R Z4021 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4161,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1465,(R Z2431 u112 112),Z3546⟩,⟨Z618,Z1710,(R Z2725 u61 61),Z3840⟩,⟨Z889,(R Z1900 u69 69),(R u51 Z2818 51),Z3958⟩,⟨(R u7 Z1118 7),(R (R Z2194 u44 44) u59 59),(R (R Z3206 u122 122) u125 125),(R Z4043 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4083,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1193,Z2269,(R Z3260 u125 125)⟩,⟨Z450,Z1526,(R (R Z2562 u52 52) u58 58),Z3670⟩,⟨(R u71 Z717 71),(R u51 Z1749 51),Z2756,Z3897⟩,⟨Z1000,(R u7 Z1971 7),(R (R Z2884 u52 52) u64 64),(R Z3982 u20 20)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4114,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R u121 Z1261 121),(R u48 (R u46 Z2332 46) 48),Z3327⟩,⟨(R u27 Z493 27),Z1576,(R Z2593 u122 122),Z3763⟩,⟨(R u1 Z795 1),(R (R Z1824 u44 44) u52 52),Z2781,Z3919⟩,⟨Z1043,(R u48 Z2025 48),Z2909,Z4007⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4136,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1428,Z2394,Z3382⟩,⟨Z580,(R u65 Z1670 65),(R Z2694 u115 115),Z3817⟩,⟨Z845,Z1860,Z2801,Z3942⟩,⟨(R u70 Z1089 70),Z2117,Z3084,(R Z4027 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4165 u60 60),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1476 u125 125),(R u48 (R u46 Z2439 46) 48),Z3593⟩,⟨(R Z627 u69 69),Z1722,Z2730,Z3866⟩,⟨Z896,(R u6 Z1909 6),(R u51 Z2824 51),Z3962⟩,⟨(R u71 Z1139 71),Z2202,(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z4047 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z4054 u26 26),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1150 71),(R Z2220 u105 105),(R (R Z3237 u59 59) u61 61)⟩,⟨(R u1 Z382 1),Z1481,(R u57 Z2497 57),Z3625⟩,⟨(R u46 (R u6 Z653 6) 46),Z1731,Z2739,Z3876⟩,⟨Z925,(R u46 (R u6 Z1925 6) 46),Z2841,Z3971⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4089,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1214 u96 96),Z2276,Z3295⟩,⟨Z459,(R Z1533 u96 96),Z2570,Z3716⟩,⟨(R u71 Z727 71),Z1768,Z2761,(R Z3904 u12 12)⟩,⟨Z1013,(R u71 Z1993 71),Z2892,Z3991⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4121,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1312,(R u48 (R u46 Z2342 46) 48),Z3339⟩,⟨(R Z521 u91 91),(R (R Z1585 u91 91) u96 96),(R (R u51 Z2620 51) u59 59),Z3784⟩,⟨Z814,Z1837,Z2786,Z3926⟩,⟨(R Z1054 u69 69),(R Z2062 u112 112),(R u57 Z2928 57),Z4012⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4149,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1452 u61 61),Z2421,Z3446⟩,⟨Z599,(R u65 Z1685 65),Z2700,Z3829⟩,⟨Z875,Z1883,Z2806,(R Z3947 u26 26)⟩,⟨(R u70 Z1099 70),(R (R Z2167 u105 105) u122 122),(R (R Z3101 u92 92) u122 122),(R (R Z4032 u20 20) u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4060 u26 26) u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1156 71),Z2253,Z3247⟩,⟨(R u65 Z402 65),(R u32 Z1496 32),(R u121 Z2519 121),Z3652⟩,⟨(R u70 Z670 70),Z1742,(R Z2748 u125 125),Z3881⟩,⟨Z981,(R u70 Z1944 70),(R Z2854 u115 115),Z3975⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4106,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u57 (R u27 Z1231 27) 57),(R (R (R Z2323 u105 105) u110 110) u125 125),(R (R Z3315 u96 96) u112 112)⟩,⟨Z468,(R u32 (R u27 Z1541 27) 32),Z2580,Z3722⟩,⟨Z735,(R Z1796 u115 115),Z2766,(R Z3908 u26 26)⟩,⟨(R Z1027 u5 5),(R u71 Z2000 71),Z2900,Z3995⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4127,(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z1320 u122 122),(R u48 Z2383 48),Z3353⟩,⟨Z562,(R u32 (R u28 Z1604 28) 32),Z2687,Z3791⟩,⟨(R u65 Z828 65),Z1846,Z2791,(R Z3933 u60 60)⟩,⟨(R u6 Z1065 6),(R u57 Z2072 57),(R u121 Z2943 121),(R (R Z4016 u12 12) u26 26)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4158,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1459,Z2427,Z3517⟩,⟨Z612,Z1701,Z2710,Z3835⟩,⟨Z882,Z1890,(R u51 Z2812 51),Z3955⟩,⟨Z1105,Z2185,(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z4038 u20 20)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4079,Z35,Z35⟩,(R u32 Z1178 32),Z2263,Z3257⟩,⟨(R Z417 u105 105),Z1516,(R u121 Z2532 121),Z3658⟩,⟨(R u7 Z697 7),Z1746,Z2753,Z3885⟩,⟨Z996,Z1958,Z2859,(R Z3979 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4111,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u121 Z1251 121),(R (R Z2328 u105 105) u125 125),Z3319⟩,⟨Z473,Z1549,(R Z2589 u122 122),Z3760⟩,⟨(R (R Z789 u96 96) u112 112),Z1800,Z2778,Z3916⟩,⟨Z1037,Z2005,Z2906,Z4001⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4131,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u27 Z1336 27),(R u48 Z2389 48),Z3376⟩,⟨(R Z577 u92 92),(R u1 Z1647 1),Z2691,Z3806⟩,⟨(R u65 Z835 65),Z1850,Z2796,Z3937⟩,⟨(R u6 Z1074 6),(R u57 Z2080 57),(R u121 Z3037 121),(R Z4022 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4162 u60 60),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1466,(R Z2432 u112 112),Z3575⟩,⟨Z619,Z1715,(R Z2726 u61 61),Z3841⟩,⟨Z892,(R Z1901 u69 69),Z2820,Z3959⟩,⟨(R u7 Z1122 7),(R (R Z2195 u44 44) u59 59),(R (R (R Z3207 u110 110) u122 122) u125 125),(R Z4044 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4085,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1196,(R Z2270 u112 112),(R Z3261 u125 125)⟩,⟨Z451,(R Z1528 u96 96),(R (R Z2563 u52 52) u58 58),Z3707⟩,⟨(R u71 Z720 71),(R u51 Z1752 51),Z2757,Z3900⟩,⟨(R Z1001 u92 92),(R u7 Z1974 7),(R (R Z2885 u52 52) u64 64),(R Z3983 u26 26)⟩⟩,⟨⟨⟨Z187,Z4116,Z187,Z187⟩,(R Z1263 u91 91),(R u48 (R u46 Z2333 46) 48),Z3331⟩,⟨Z501,(R (R Z1581 u91 91) u96 96),(R (R (R u51 Z2615 51) u52 52) u59 59),Z3775⟩,⟨(R u1 Z798 1),(R (R Z1825 u44 44) u52 52),Z2782,Z3920⟩,⟨Z1045,(R u48 Z2028 48),Z2910,Z4008⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z4137 u60 60),(R u71 Z302 71),(R u71 Z302 71)⟩,Z1436,Z2399,Z3384⟩,⟨Z583,(R u65 Z1673 65),(R Z2695 u115 115),Z3823⟩,⟨Z852,Z1869,Z2802,(R Z3943 u12 12)⟩,⟨(R u70 Z1091 70),(R (R Z2141 u44 44) u58 58),Z3086,(R Z4028 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4166 u60 60),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1477 u125 125),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3596⟩,⟨(R Z628 u69 69),Z1724,Z2732,Z3868⟩,⟨Z898,(R u6 Z1912 6),Z2834,Z3965⟩,⟨(R u71 Z1142 71),Z2203,(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z4049 u26 26)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2465319 ok2465319)
