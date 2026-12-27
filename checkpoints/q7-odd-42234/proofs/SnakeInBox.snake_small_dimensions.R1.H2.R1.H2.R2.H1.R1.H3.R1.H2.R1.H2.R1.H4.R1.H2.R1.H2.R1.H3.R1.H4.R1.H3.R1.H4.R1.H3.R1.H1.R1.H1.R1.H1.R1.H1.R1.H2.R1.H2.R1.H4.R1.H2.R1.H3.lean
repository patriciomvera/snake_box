import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s2463688 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 139104060407996) (lf 548869) (lf 548869)) (node (lf 95119098552483) (lf 12482723845) (lf 95119098552483) (lf 95119098552483)) (lf 14161633475) (lf 6376087583)) (node (node (lf 1433735) (lf 3277077) (lf 1433735) (lf 1433735)) (node (lf 102816082649251) (lf 16107044881) (lf 102816082649251) (lf 102816082649251)) (lf 981897982156300482) (lf 125909316706469)) (node (node (lf 7895918115861830975622) (lf 3350935) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030849705) (lf 131957099724906) (lf 132503030849705) (lf 132503030849705)) (lf 5839151171) (lf 68726792478765)) (node (node (lf 14832345243) (lf 3424615) (lf 14832345243) (lf 14832345243)) (lf 104466155389082) (lf 136903762043033) (lf 1974385))) (node (node (node (lf 73733) (lf 140754602934462) (lf 73733) (lf 73733)) (node (lf 96218610196643) (lf 16912449541) (lf 96218610196643) (lf 96218610196643)) (lf 15369674949) (lf 122610245099679)) (node (node (lf 1543675923) (lf 3440925) (lf 1543675923) (lf 1543675923)) (node (lf 4094009381) (lf 136349643374616) (lf 4094009381) (lf 4094009381)) (lf 13758980293) (lf 196819963920422)) (node (node (lf 119307280507029) (lf 3211591) (lf 119307280507029) (lf 119307280507029)) (lf 12819308711) (lf 46734814781461) (lf 139104127639781)) (node (node (lf 4228112407) (lf 3342703) (lf 4228112407) (lf 4228112407)) (lf 16980091037) (lf 12765570287405265141786) (lf 141303419363537))) (node (node (node (lf 1630343) (lf 3227907) (lf 1630343) (lf 1630343)) (node (lf 10920724719606218145800) (lf 14362001415) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 13356277897) (lf 1585318752055590944)) (node (node (lf 46730922074131) (lf 3227943) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288719403) (lf 125356808634426) (lf 3288719403) (lf 3288719403)) (lf 6375989323) (lf 59930565173323)) (node (node (lf 50031738707987) (lf 3490133) (lf 50031738707987) (lf 50031738707987)) (lf 1515673) (lf 990910679573217476) (lf 9298226494919463764140)) (node (node (lf 2214846493) (lf 3424633) (lf 2214846493) (lf 2214846493)) (lf 17114325167) (lf 1810525) (lf 203416228479026))) (node (node (node (lf 1286277) (lf 3326217) (lf 1286277) (lf 1286277)) (node (lf 8560118009301034107016) (lf 10200743953) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 58829979623499) (lf 15772442787)) (node (node (lf 1237015) (lf 3211569) (lf 1237015) (lf 1237015)) (node (lf 12819226795) (lf 128657222615126) (lf 12819226795) (lf 12819226795)) (lf 1712209) (lf 131407411765419)) (node (node (lf 981886983818403986) (lf 3342687) (lf 981886983818403986) (lf 981886983818403986)) (lf 34638576115739) (lf 122610110881991) (lf 69826438324271)) (node (node (lf 3422871587) (lf 3408255) (lf 3422871587) (lf 3422871587)) (lf 1441184869865881632) (lf 68725718556701) (lf 136904768684216)))) (node (node (node (node (lf 9518817198302440767492) (lf 210015244632158) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905692565667) (lf 14362001413) (lf 125905692565667) (lf 125905692565667)) (lf 46734412128323) (lf 8523604047)) (node (node (lf 1695919) (lf 3227927) (lf 1695919) (lf 1695919)) (node (lf 837765199746654370) (lf 16912449553) (lf 837765199746654370) (lf 837765199746654370)) (lf 1679437) (lf 130307497435301)) (node (node (lf 18143619768329) (lf 3473729) (lf 18143619768329) (lf 18143619768329)) (node (lf 1080961229026295952) (lf 136355548954736) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 14430150867) (lf 68727060930637)) (node (node (lf 12684861589) (lf 3359083) (lf 12684861589) (lf 12684861589)) (lf 8389107771) (lf 16711884953) (lf 62129722499121))) (node (node (node (lf 1122437) (lf 141304359002353) (lf 1122437) (lf 1122437)) (node (lf 783718705347707014) (lf 139271) (lf 783718705347707014) (lf 783718705347707014)) (lf 5302181955) (lf 140202699579551)) (node (node (lf 3422740499) (lf 3440927) (lf 3422740499) (lf 3422740499)) (node (lf 11879686315) (lf 116559507521576) (lf 11879686315) (lf 11879686315)) (lf 14832771277) (lf 132506789388457)) (node (node (lf 7969714099905612644488) (lf 3195211) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12752191654) (lf 1531270608053633044) (lf 139104127639725)) (node (node (lf 10805829787) (lf 3457393) (lf 10805829787) (lf 10805829787)) (lf 4228341791) (lf 121510733439179) (lf 141303419347121))) (node (node (node (lf 6198790635083801870468) (lf 3293443) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447402149) (lf 15301640199) (lf 128104447402149) (lf 128104447402149)) (lf 14564335813) (lf 827491)) (node (node (lf 10182981046450943836164) (lf 3424553) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3154468903) (lf 138550948364346) (lf 3154468903) (lf 3154468903)) (lf 7449862223) (lf 13355938164705535475754)) (node (node (lf 102815008792731) (lf 3424599) (lf 102815008792731) (lf 102815008792731)) (lf 16711622809) (lf 990910679573102740) (lf 69826572574827)) (node (node (lf 2214830105) (lf 3539321) (lf 2214830105) (lf 2214830105)) (lf 4228358193) (lf 6241869853) (lf 3080313))) (node (node (node (lf 1679533) (lf 3260685) (lf 1679533) (lf 1679533)) (node (lf 58827831877675) (lf 12482723857) (lf 58827831877675) (lf 58827831877675)) (lf 12175328513094859710530) (lf 55531981545509)) (node (node (lf 10256524826167014998022) (lf 3227955) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16040583343) (lf 139652339056726) (lf 16040583343) (lf 16040583343)) (lf 14027448525) (lf 1071986469458493610)) (node (node (lf 1946378261) (lf 3473761) (lf 1946378261) (lf 1946378261)) (lf 11584834534455804051482) (lf 118211661586583) (lf 140203907735787)) (node (node (lf 11476967587) (lf 3539327) (lf 11476967587) (lf 11476967587)) (lf 5570601027) (lf 121510733455517) (lf 208915598770236)))) (node (node (node (node (lf 1204359) (lf 1720444884026638398) (lf 1204359) (lf 1204359)) (node (lf 15369314469) (lf 15301640197) (lf 15369314469) (lf 15369314469)) (lf 11953940561512599404548) (lf 52232909938719)) (node (node (lf 270353) (lf 3424537) (lf 270353) (lf 270353)) (node (lf 1417261) (lf 92369177608216) (lf 1417261) (lf 1417261)) (lf 7315497035) (lf 1062975421309026468)) (node (node (lf 84626873552489231146975240) (lf 3391811) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12685090981) (lf 139654620758136) (lf 12685090981) (lf 12685090981)) (lf 14698602707) (lf 110016382146554406048989228)) (node (node (lf 1302559) (lf 3506539) (lf 1302559) (lf 1302559)) (lf 8389107741) (lf 51133398278219) (lf 13577312605488510795824))) (node (node (node (lf 1105927) (lf 141304291885304) (lf 1105927) (lf 1105927)) (node (lf 22542605918217) (lf 10200743943) (lf 22542605918217) (lf 22542605918217)) (lf 13893165251) (lf 1144036915530023070)) (node (node (lf 10403094675) (lf 3522851) (lf 10403094675) (lf 10403094675)) (node (lf 11879686309) (lf 128654135607336) (lf 11879686309) (lf 11879686309)) (lf 15906611405) (lf 16712081641)) (node (node (lf 7969822190145161560200) (lf 3178833) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12752044182) (lf 119311307530389) (lf 139104396091597)) (node (node (lf 10671579287) (lf 3359091) (lf 10671579287) (lf 10671579287)) (lf 69823216705583) (lf 122610245066907) (lf 9445818464107210014896))) (node (node (node (lf 368645) (lf 3449251) (lf 368645) (lf 368645)) (node (lf 97318121808009) (lf 16107044871) (lf 97318121808009) (lf 97318121808009)) (lf 15637979273) (lf 876643)) (node (node (lf 10537312403) (lf 3244331) (lf 10537312403) (lf 10537312403)) (node (lf 7449468967) (lf 125358553464916) (lf 7449468967) (lf 7449468967)) (lf 16040730831) (lf 131407546245347)) (node (node (lf 120409073885339) (lf 3359067) (lf 120409073885339) (lf 120409073885339)) (lf 136901614182553) (lf 52232641372183) (lf 7584211023)) (node (node (lf 88521290514576) (lf 3391869) (lf 88521290514576) (lf 88521290514576)) (lf 4228259873) (lf 68725718605901) (lf 25233924152))) (node (node (node (lf 647185) (lf 3211535) (lf 647185) (lf 647185)) (node (lf 10994520702001000833058) (lf 14362001425) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 129206509478091) (lf 1603336999258325028)) (node (node (lf 118207768879251) (lf 3326265) (lf 118207768879251) (lf 118207768879251)) (node (lf 3288719401) (lf 136354072559706) (lf 3288719401) (lf 3288719401)) (lf 1080978823360118928) (lf 62129722712165)) (node (node (lf 4093911069) (lf 3375461) (lf 4093911069) (lf 4093911069)) (lf 105016045559979) (lf 972895731106496662) (lf 140203907735727)) (node (node (lf 15235113123) (lf 1106053) (lf 15235113123) (lf 15235113123)) (lf 97322144410151951708749891) (lf 139103053717661) (lf 1711436585126035516)))) (node (node (node (node (lf 1597587) (lf 141304358756543) (lf 1597587) (lf 1597587)) (node (lf 2751782947) (lf 16107044869) (lf 2751782947) (lf 2751782947)) (lf 125907840311491) (lf 69825364418591)) (node (node (lf 1319057) (lf 3162395) (lf 1319057) (lf 1319057)) (node (lf 7315234859) (lf 119856968712216) (lf 7315234859) (lf 7315234859)) (lf 6241755205) (lf 196819964149830)) (node (node (lf 10330428900450345598984) (lf 3227973) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12617973908) (lf 14698569875) (lf 132507057873125)) (node (node (lf 6375612447) (lf 3342701) (lf 6375612447) (lf 6375612447)) (lf 16980091067) (lf 12765570287955625001034) (lf 141303419363565))) (node (node (node (lf 581639) (lf 3162371) (lf 581639) (lf 581639)) (node (lf 26940786647049) (lf 12482723847) (lf 26940786647049) (lf 26940786647049)) (lf 963883583311200390) (lf 6376005665)) (node (node (lf 14161240211) (lf 3309861) (lf 14161240211) (lf 14161240211)) (node (lf 15906218149) (lf 139649252048936) (lf 15906218149) (lf 15906218149)) (lf 5436465223) (lf 1117024664621449384)) (node (node (lf 50031738724379) (lf 3375445) (lf 50031738724379) (lf 50031738724379)) (lf 8120639513) (lf 121510599237829) (lf 9298240007368016167116)) (node (node (lf 14966579351) (lf 3506547) (lf 14966579351) (lf 14966579351)) (lf 12819325087) (lf 999920078253867162) (lf 9445818463007429755056))) (node (node (node (lf 9887797121271134814212) (lf 3383707) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034123428) (lf 16912449543) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1044953874094915720) (lf 15772459235)) (node (node (lf 117108525703317) (lf 3457325) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702695) (lf 138552693194836) (lf 11879702695) (lf 11879702695)) (lf 14966972615) (lf 130307900334251)) (node (node (lf 120409073868947) (lf 3277149) (lf 120409073868947) (lf 120409073868947)) (lf 34638710399003) (lf 1540282755446259734) (lf 8523735147)) (node (node (lf 2617548835) (lf 3506557) (lf 2617548835) (lf 2617548835)) (lf 1441185969646010416) (lf 6241820701) (lf 136904835801273))) (node (node (node (lf 1302673) (lf 3326223) (lf 1302673) (lf 1302673)) (node (lf 129204361732267) (lf 15301640209) (lf 129204361732267) (lf 129204361732267)) (lf 120410416439491) (lf 128108474425541)) (node (node (lf 10671546515) (lf 3277117) (lf 10671546515) (lf 10671546515)) (node (lf 7583703085) (lf 131956697071716) (lf 7583703085) (lf 7583703085)) (lf 5704933443) (lf 68726792478821)) (node (node (lf 6241624093) (lf 3506533) (lf 6241624093) (lf 6241624093)) (lf 104466222637226) (lf 136903762043093) (lf 1144046262788374702)) (node (node (lf 55528357404707) (lf 10200743941) (lf 55528357404707) (lf 55528357404707)) (lf 15235326147) (lf 1826911) (lf 139104127525053))))) (node (node (node (node (node (lf 286739) (lf 1153060608667254972) (lf 286739) (lf 286739)) (node (lf 11342749859) (lf 12483338298) (lf 11342749859) (lf 11342749859)) (lf 15235375299) (lf 6376054863)) (node (node (lf 1695879) (lf 3326229) (lf 1695879) (lf 1695879)) (node (lf 129204361715875) (lf 16107315312) (lf 129204361715875) (lf 129204361715875)) (lf 1053955576194228418) (lf 130307766132933)) (node (node (lf 1253401) (lf 3375425) (lf 1253401) (lf 1253401)) (node (lf 132503030833321) (lf 136355146301546) (lf 132503030833321) (lf 132503030833321)) (lf 5839151123) (lf 68727060930661)) (node (node (lf 10805813397) (lf 3457383) (lf 10805813397) (lf 10805813397)) (lf 1548349) (lf 16711885013) (lf 62129856946257))) (node (node (node (lf 172037) (lf 1153061708313116862) (lf 172037) (lf 172037)) (node (lf 11342766243) (lf 16912523388) (lf 11342766243) (lf 11342766243)) (lf 125908377247941) (lf 140202699612367)) (node (node (lf 1812111379) (lf 3490077) (lf 1812111379) (lf 1812111379)) (node (lf 7315234853) (lf 138548666662936) (lf 7315234853) (lf 7315234853)) (lf 14832738507) (lf 1612349146315407398)) (node (node (lf 101715094446217) (lf 3227975) (lf 101715094446217) (lf 101715094446217)) (lf 12819308695) (lf 51132995510293) (lf 130307900350669)) (node (node (lf 6375596055) (lf 3375473) (lf 6375596055) (lf 6375596055)) (lf 1135011022429847708) (lf 122610379350227) (lf 141303419347177))) (node (node (node (lf 9739988966106397196292) (lf 3252619) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10920724719606218129416) (lf 14362402902) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 14564335815) (lf 193520355377184)) (node (node (lf 46731190509587) (lf 3309863) (lf 46731190509587) (lf 46731190509587)) (node (lf 3288719399) (lf 128655343566906) (lf 3288719399) (lf 3288719399)) (lf 7449731147) (lf 59930564976683)) (node (node (lf 10404224882845128286226) (lf 3539285) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 2039993) (lf 990910679573217428) (lf 9298240007367613317292)) (node (node (lf 2214846489) (lf 3449251) (lf 2214846489) (lf 2214846489)) (lf 17114325151) (lf 6241869909) (lf 1859795))) (node (node (node (lf 1417349) (lf 3178765) (lf 1417349) (lf 1417349)) (node (lf 1400875) (lf 10201735192) (lf 1400875) (lf 1400875)) (lf 58829979639883) (lf 1053967672365564066)) (node (node (lf 47830433718291) (lf 3309873) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040452267) (lf 131955757547606) (lf 16040452267) (lf 16040452267)) (lf 7583965263) (lf 129207851638955)) (node (node (lf 981886983952621714) (lf 3375457) (lf 981886983952621714) (lf 981886983952621714)) (lf 34638576050203) (lf 122610110881943) (lf 8523735119)) (node (node (lf 3422904355) (lf 3441023) (lf 3422904355) (lf 3422904355)) (lf 1597507) (lf 105181121517887267174711324) (lf 2072701)))) (node (node (node (node (lf 1204357) (lf 210015244632126) (lf 1204357) (lf 1204357)) (node (lf 15369281699) (lf 14362386518) (lf 15369281699) (lf 15369281699)) (lf 55531042021443) (lf 8523603999)) (node (node (lf 927837191354318982) (lf 3277079) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053937981860438178) (lf 16912621692) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5436448843) (lf 1062977070778040516)) (node (node (lf 31338296188951) (lf 3506497) (lf 31338296188951) (lf 31338296188951)) (node (lf 3959840803) (lf 138554572243056) (lf 3959840803) (lf 3959840803)) (lf 14698586323) (lf 68727060930605)) (node (node (lf 14832345237) (lf 3391851) (lf 14832345237) (lf 14832345237)) (lf 68723570860077) (lf 1117012018962530456) (lf 1657386792662171728))) (node (node (node (lf 1220741) (lf 141304358969585) (lf 1220741) (lf 1220741)) (node (lf 1384489) (lf 1187847) (lf 1384489) (lf 1384489)) (lf 5839052867) (lf 1144036915530088654)) (node (node (lf 5570224147) (lf 3490079) (lf 5570224147) (lf 5570224147)) (node (lf 11611234469) (lf 117659019165736) (lf 11611234469) (lf 11611234469)) (lf 15906513101) (lf 16712016101)) (node (node (lf 7969822190145161576596) (lf 3244363) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12752191638) (lf 12544200348022960848916) (lf 139104396091621)) (node (node (lf 10805829783) (lf 3482023) (lf 10805829783) (lf 10805829783)) (lf 8523341883) (lf 121510733439131) (lf 141303419314385))) (node (node (node (lf 237585) (lf 3326211) (lf 237585) (lf 237585)) (node (lf 101716705222823) (lf 15301927012) (lf 101716705222823) (lf 101716705222823)) (lf 15638077637) (lf 7181475939)) (node (node (lf 86321931657363) (lf 3457321) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243499) (lf 139650460008506) (lf 4228243499) (lf 4228243499)) (lf 14027448523) (lf 13355938164705535279146)) (node (node (lf 120407194837147) (lf 3473751) (lf 120407194837147) (lf 120407194837147)) (lf 12416524441) (lf 1761367) (lf 62129856929871)) (node (node (lf 2214830105) (lf 3187075) (lf 2214830105) (lf 2214830105)) (lf 4228358177) (lf 51133398294605) (lf 25233924152))) (node (node (node (lf 918828892453732484) (lf 3293453) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 32438747488291) (lf 12483436602) (lf 32438747488291) (lf 32438747488291)) (lf 12175328519692063703115) (lf 59930162274341)) (node (node (lf 10256777031044682629126) (lf 3277107) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8781505959783715651750) (lf 125358956118106) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 132505178595533) (lf 1062978719843958954)) (node (node (lf 4093878299) (lf 3490145) (lf 4093878299) (lf 4093878299)) (lf 11584834534455803985946) (lf 122609976533143) (lf 132507192090831)) (node (node (lf 15235063971) (lf 57349) (lf 15235063971) (lf 15235063971)) (lf 6644342851) (lf 139103053766861) (lf 208915598639164)))) (node (node (node (node (lf 1335431) (lf 1720444884026638398) (lf 1335431) (lf 1335431)) (node (lf 15369347237) (lf 15301910628) (lf 15369347237) (lf 15369347237)) (lf 14295802051) (lf 69825364451407)) (node (node (lf 401425) (lf 3473689) (lf 401425) (lf 401425)) (node (lf 3288703019) (lf 102264782405656) (lf 3288703019) (lf 3288703019)) (lf 5436448837) (lf 1062977070777794724)) (node (node (lf 10330320810210796666888) (lf 3490115) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12685090965) (lf 139654889193596) (lf 12685090965) (lf 12685090965)) (lf 14430134467) (lf 110016824881924623630434348)) (node (node (lf 2214846491) (lf 3178861) (lf 2214846491) (lf 2214846491)) (lf 11658900734477227884572) (lf 51133398212635) (lf 1657386792661942320))) (node (node (node (lf 73735) (lf 141304291885296) (lf 73735) (lf 73735)) (node (lf 31339370061863) (lf 10201653272) (lf 31339370061863) (lf 31339370061863)) (lf 14430036163) (lf 1144036915261587614)) (node (node (lf 14161191059) (lf 3178789) (lf 14161191059) (lf 14161191059)) (node (lf 12685025453) (lf 131952670539816) (lf 12685025453) (lf 12685025453)) (lf 8707854109071898132676) (lf 136905372803241)) (node (node (lf 1269787) (lf 3211601) (lf 1269787) (lf 1269787)) (lf 1515577) (lf 121510330785989) (lf 139104396091565)) (node (node (lf 12819095707) (lf 3391859) (lf 12819095707) (lf 12819095707)) (lf 69823216705567) (lf 122610245001371) (lf 8892402629997261095088))) (node (node (node (lf 368669) (lf 3482023) (lf 368669) (lf 368669)) (node (lf 101716705222793) (lf 16107233392) (lf 101716705222793) (lf 101716705222793)) (lf 1044953874766020804) (lf 811075)) (node (node (lf 117108525670547) (lf 3309867) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449600047) (lf 128657088397396) (lf 7449600047) (lf 7449600047)) (lf 13893198023) (lf 131407546245323)) (node (node (lf 102815008776339) (lf 3391835) (lf 102815008776339) (lf 102815008776339)) (lf 1531963) (lf 1540282755446358086) (lf 7584210991)) (node (node (lf 88521290481808) (lf 3416479) (lf 88521290481808) (lf 88521290481808)) (lf 4094107681) (lf 68725718605853) (lf 141303956185305))) (node (node (node (lf 647199) (lf 3244303) (lf 647199) (lf 647199)) (node (lf 10994736874783114616866) (lf 14362484822) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 120410282221763) (lf 13134568224772871192612)) (node (node (lf 10671562903) (lf 3359035) (lf 10671562903) (lf 10671562903)) (node (lf 7583703087) (lf 138553095848026) (lf 7583703087) (lf 7583703087)) (lf 1728595) (lf 68727060930667)) (node (node (lf 6241394717) (lf 3391845) (lf 6241394717) (lf 6241394717)) (lf 105016045559963) (lf 999917878962077846) (lf 140203773485263)) (node (node (lf 1017906985415508131) (lf 1187845) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 13356277955) (lf 995415378645057692) (lf 141304224653533)))) (node (node (node (node (lf 1597603) (lf 140203773386943) (lf 1597603) (lf 1597603)) (node (lf 3154452519) (lf 16107217008) (lf 3154452519) (lf 3154452519)) (lf 125908377182403) (lf 105785658223678075989245982)) (node (node (lf 1450129) (lf 3195163) (lf 1450129) (lf 1450129)) (node (lf 3288703013) (lf 125354526933016) (lf 3288703013) (lf 3288703013)) (lf 7315497029) (lf 196819964149798)) (node (node (lf 10330428900450345582600) (lf 3293509) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12349374612) (lf 8043744303020015894674) (lf 139104396091627)) (node (node (lf 2080595991) (lf 3211631) (lf 2080595991) (lf 2080595991)) (lf 139100906021037) (lf 12765570287955625000986) (lf 141303419363561))) (node (node (node (lf 1122439) (lf 3187075) (lf 1122439) (lf 1122439)) (node (lf 10920724719606218145828) (lf 12483354682) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 14027382981) (lf 6241787937)) (node (node (lf 945840594210685075) (lf 3326245) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 15906349229) (lf 116560715481146) (lf 15906349229) (lf 15906349229)) (lf 6376005711) (lf 1925227)) (node (node (lf 32437673615379) (lf 3391829) (lf 32437673615379) (lf 32437673615379)) (lf 66524279021593) (lf 121510599237781) (lf 9298240007368016167084)) (node (node (lf 14966841503) (lf 3252619) (lf 14966841503) (lf 14966841503)) (lf 17114325179) (lf 999920078253801626) (lf 811091))) (node (node (node (lf 1286289) (lf 3178761) (lf 1286289) (lf 1286289)) (node (lf 8560081976655523119240) (lf 16912539772) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1044953874766020744) (lf 15369789635)) (node (node (lf 14295441557) (lf 3440943) (lf 14295441557) (lf 14295441557)) (node (lf 12819243183) (lf 139652204838996) (lf 12819243183) (lf 12819243183)) (lf 16040714439) (lf 130307900137643)) (node (node (lf 837756402579759250) (lf 3211615) (lf 837756402579759250) (lf 837756402579759250)) (lf 33539064487979) (lf 12617996332616565440534) (lf 7449960527)) (node (node (lf 2885984291) (lf 3539325) (lf 2885984291) (lf 2885984291)) (lf 1441185969646010400) (lf 8389369933) (lf 140754200363224))) (node (node (node (lf 1433745) (lf 3178773) (lf 1433745) (lf 1433745)) (node (lf 102815948431523) (lf 15302008932) (lf 102815948431523) (lf 102815948431523)) (lf 129206509461699) (lf 128108474425509)) (node (node (lf 118208171532435) (lf 3309885) (lf 118208171532435) (lf 118208171532435)) (node (lf 7583703081) (lf 136354743648356) (lf 7583703081) (lf 7583703081)) (lf 5704933395) (lf 59930565189709)) (node (node (lf 85837127663781805736280084) (lf 3539301) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 104466222637210) (lf 119311441764505) (lf 1080995317913600174)) (node (node (lf 55528357437477) (lf 10201636888) (lf 55528357437477) (lf 55528357437477)) (lf 13624729795) (lf 6376087639) (lf 140754468831452))))) (node (node (node (node (node (lf 548883) (lf 2089087) (lf 548883) (lf 548883)) (node (lf 125905424130211) (lf 14227767301) (lf 125905424130211) (lf 125905424130211)) (lf 8338874188302428700867) (lf 8523604055)) (node (node (lf 1433759) (lf 3162391) (lf 1433759) (lf 1433759)) (node (lf 129205167055019) (lf 16643981329) (lf 129205167055019) (lf 129205167055019)) (lf 1053962173263995074) (lf 130307766132901)) (node (node (lf 18143619768341) (lf 3408193) (lf 18143619768341) (lf 18143619768341)) (node (lf 797232803100295312) (lf 138554169589866) (lf 797232803100295312) (lf 797232803100295312)) (lf 6107586627) (lf 62129722662989)) (node (node (lf 12684894365) (lf 3506535) (lf 12684894365) (lf 12684894365)) (lf 4094124077) (lf 14564368537) (lf 62129856946225))) (node (node (node (lf 303109) (lf 140203706269886) (lf 303109) (lf 303109)) (node (lf 11745435815) (lf 17046683653) (lf 11745435815) (lf 11745435815)) (lf 8412670172895966150788) (lf 140202699612319)) (node (node (lf 3422724115) (lf 3522845) (lf 3422724115) (lf 3422724115)) (node (lf 7315365933) (lf 139648178307096) (lf 7315365933) (lf 7315365933)) (lf 15906480331) (lf 136905372803301)) (node (node (lf 119309428007061) (lf 3342663) (lf 119309428007061) (lf 119309428007061)) (lf 12416508055) (lf 1531274456545771588) (lf 130307900350637)) (node (node (lf 6375858207) (lf 3408241) (lf 6375858207) (lf 6375858207)) (lf 1564735) (lf 122610379350219) (lf 132507057856721))) (node (node (node (lf 9740061023700435124228) (lf 3260675) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 97318121824421) (lf 14630469639) (lf 97318121824421) (lf 97318121824421)) (lf 15638143175) (lf 193520221159456)) (node (node (lf 46731190542357) (lf 3326247) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228259887) (lf 131953878499386) (lf 4228259887) (lf 4228259887)) (lf 6375989319) (lf 61030076801099)) (node (node (lf 10404368998033204142098) (lf 3359063) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12416524441) (lf 972894631594852500) (lf 1957999)) (node (node (lf 2214846489) (lf 3473785) (lf 2214846489) (lf 2214846489)) (lf 1144019321196232862) (lf 6241869901) (lf 1851602))) (node (node (node (lf 1417373) (lf 3195149) (lf 1417373) (lf 1417373)) (node (lf 32438747504683) (lf 11274616849) (lf 32438747504683) (lf 32438747504683)) (lf 58829979607107) (lf 1876069)) (node (node (lf 47830836387863) (lf 3162419) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819226791) (lf 136353804124246) (lf 12819226791) (lf 12819226791)) (lf 7583965261) (lf 1071986469458690250)) (node (node (lf 1286173) (lf 3408225) (lf 1286173) (lf 1286173)) (lf 32439015923739) (lf 119311441649815) (lf 8523735087)) (node (node (lf 87650737709102135901454371) (lf 3473791) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4765294659) (lf 121510733455565) (lf 68726792364093)))) (node (node (node (node (lf 1335429) (lf 210015244501054) (lf 1335429) (lf 1335429)) (node (lf 11611218085) (lf 14630469637) (lf 11611218085) (lf 11611218085)) (lf 55531042086981) (lf 52232909938767)) (node (node (lf 1187857) (lf 3375385) (lf 1187857) (lf 1187857)) (node (lf 1053944579064430763) (lf 17046683665) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5167996997) (lf 1062977070778040484)) (node (node (lf 18143619751945) (lf 3522881) (lf 18143619751945) (lf 18143619751945)) (node (lf 3959840787) (lf 139654083887216) (lf 3959840787) (lf 3959840787)) (lf 14295916739) (lf 68726792429645)) (node (node (lf 14832607389) (lf 3441003) (lf 14832607389) (lf 14832607389)) (lf 68723570860061) (lf 1794139) (lf 1657386792662171696))) (node (node (node (lf 1351813) (lf 141304224751857) (lf 1351813) (lf 1351813)) (node (lf 26940786663461) (lf 1105937) (lf 26940786663461) (lf 26940786663461)) (lf 5839118407) (lf 1004422578034032798)) (node (node (lf 3422773267) (lf 3522847) (lf 3422773267) (lf 3422773267)) (node (lf 12684992683) (lf 119858042454056) (lf 12684992683) (lf 12684992683)) (lf 14832738501) (lf 136904835899561)) (node (node (lf 7969822186296669536392) (lf 3260747) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12349390998) (lf 1531274456545656852) (lf 132507057823949)) (node (node (lf 12819112095) (lf 3506545) (lf 12819112095) (lf 12819112095)) (lf 8523341871) (lf 121510733373595) (lf 141303419314353))) (node (node (node (lf 368657) (lf 3350935) (lf 368657) (lf 368657)) (node (lf 101716168335497) (lf 15704342535) (lf 101716168335497) (lf 101716168335497)) (lf 15638143173) (lf 6778806339)) (node (node (lf 10268876947) (lf 3162411) (lf 10268876947) (lf 10268876947)) (node (lf 7449468971) (lf 117661971955796) (lf 7449468971) (lf 7449468971)) (lf 14027448519) (lf 13355929156955920744490)) (node (node (lf 102814874558611) (lf 3490135) (lf 102814874558611) (lf 102814874558611)) (lf 16711622825) (lf 52232641470535) (lf 62129856929839)) (node (node (lf 270365) (lf 3219847) (lf 270365) (lf 270365)) (lf 4228325425) (lf 68725718605909) (lf 25233924152))) (node (node (node (lf 253969) (lf 3326221) (lf 253969) (lf 253969)) (node (lf 58827831894059) (lf 14227767313) (lf 58827831894059) (lf 58827831894059)) (lf 113813212455107) (lf 1603340847750594628)) (node (node (lf 87421443301523) (lf 3309875) (lf 87421443301523) (lf 87421443301523)) (node (lf 1450033) (lf 128657491050586) (lf 1450033) (lf 1450033)) (lf 16174948559) (lf 1071985919098699946)) (node (node (lf 6241361947) (lf 3514795) (lf 6241361947) (lf 6241361947)) (lf 11584825526706189451290) (lf 999917878962176198) (lf 132507192090799)) (node (node (lf 11476983971) (lf 1105925) (lf 11476983971) (lf 11476983971)) (lf 5033746499) (lf 139103053766813) (lf 1711436585126035516)))) (node (node (node (node (lf 1597575) (lf 141304358887647) (lf 1597575) (lf 1597575)) (node (lf 8412490009117514285188) (lf 15704342533) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 15369543875) (lf 69825364451359)) (node (node (lf 663569) (lf 3490073) (lf 663569) (lf 663569)) (node (lf 3020251173) (lf 116558433779736) (lf 3020251173) (lf 3020251173)) (lf 6241787981) (lf 7449894983)) (node (node (lf 10330428900450345598996) (lf 3178821) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12684927125) (lf 14430134419) (lf 110016824868412175078228012)) (node (node (lf 2214846487) (lf 3195245) (lf 2214846487) (lf 2214846487)) (lf 12685107373) (lf 52232909905995) (lf 1657386792527724592))) (node (node (node (lf 188423) (lf 141304291852528) (lf 188423) (lf 188423)) (node (lf 26940786663433) (lf 11274616839) (lf 26940786663433) (lf 26940786663433)) (lf 14430101703) (lf 6376104017)) (node (node (lf 10403111059) (lf 3195173) (lf 10403111059) (lf 10403111059)) (node (lf 15906250925) (lf 136350717116456) (lf 15906250925) (lf 15906250925)) (lf 1695823) (lf 16175145129)) (node (node (lf 32437673631771) (lf 3260753) (lf 32437673631771) (lf 32437673631771)) (lf 3825541145) (lf 121510330785941) (lf 139104127590605)) (node (node (lf 14966579355) (lf 3424627) (lf 14966579355) (lf 14966579355)) (lf 11732696719070832476190) (lf 120410684874907) (lf 9445818464107209818288))) (node (node (node (lf 630813) (lf 3514795) (lf 630813) (lf 630813)) (node (lf 128105521225897) (lf 16643981319) (lf 128105521225897) (lf 128105521225897)) (lf 972891882010476680) (lf 811043)) (node (node (lf 14295408787) (lf 3326251) (lf 14295408787) (lf 14295408787)) (node (lf 91277957943850287122169894) (lf 131955623329876) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 14966972619) (lf 131407546245291)) (node (node (lf 120407194820755) (lf 3440987) (lf 120407194820755) (lf 120407194820755)) (lf 34638710399027) (lf 1540282755446358038) (lf 69826572574799)) (node (node (lf 88521156264080) (lf 3441021) (lf 88521156264080) (lf 88521156264080)) (lf 4094042145) (lf 6241820749) (lf 141303956185273))) (node (node (node (lf 647215) (lf 3260687) (lf 647215) (lf 647215)) (node (lf 96218878664867) (lf 14630469649) (lf 96218878664867) (lf 96218878664867)) (lf 129206375243971) (lf 1603340847750348836)) (node (node (lf 118208171548823) (lf 3391803) (lf 118208171548823) (lf 118208171548823)) (node (lf 3288703017) (lf 139652607492186) (lf 3288703017) (lf 3288703017)) (lf 5839167571) (lf 62129722712141)) (node (node (lf 4093878293) (lf 3424613) (lf 4093878293) (lf 4093878293)) (lf 103916399583387) (lf 999917328870719638) (lf 140203773485231)) (node (node (lf 1351717) (lf 1089553) (lf 1351717) (lf 1351717)) (lf 13624713411) (lf 1135028616763637916) (lf 141304224653501)))) (node (node (node (node (lf 873787397950718084) (lf 140754603065566) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3154436131) (lf 16643981317) (lf 3154436131) (lf 3154436131)) (lf 14295867589) (lf 122610245099727)) (node (node (lf 1712273) (lf 3244315) (lf 1712273) (lf 1712273)) (node (lf 4094042157) (lf 128653061865496) (lf 4094042157) (lf 4094042157)) (lf 7315628109) (lf 1612349146315407398)) (node (node (lf 84122774184073) (lf 3342661) (lf 84122774184073) (lf 84122774184073)) (lf 12617810068) (lf 1744981) (lf 132507057873101)) (node (node (lf 4228112411) (lf 3285391) (lf 4228112411) (lf 4228112411)) (lf 139100906021021) (lf 12765570287955624935450) (lf 132507192074449))) (node (node (node (lf 1237127) (lf 3195139) (lf 1237127) (lf 1237127)) (node (lf 10920688686960707141640) (lf 14227767303) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 14564253893) (lf 193520355475536)) (node (node (lf 1220629) (lf 3162407) (lf 1220629) (lf 1220629)) (node (lf 8707709976289488486564) (lf 117660227125306) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7449747535) (lf 61030211084363)) (node (node (lf 50029859659795) (lf 3424597) (lf 50029859659795) (lf 50029859659795)) (lf 1405189058262794264) (lf 119311307415701) (lf 8855504637150434525356)) (node (node (lf 8191210140627843104918) (lf 3375481) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 140200551866543) (lf 990912328639266970) (lf 811059))) (node (node (node (lf 1417361) (lf 3211529) (lf 1417361) (lf 1417361)) (node (lf 8560118005452542083208) (lf 17046683655) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1044953874766004360) (lf 15369789603)) (node (node (lf 14295474325) (lf 3457327) (lf 14295474325) (lf 14295474325)) (node (lf 16040468655) (lf 119861129461846) (lf 16040468655) (lf 16040468655)) (lf 16040845519) (lf 131407411962059)) (node (node (lf 981871590655615122) (lf 3277151) (lf 981871590655615122) (lf 981871590655615122)) (lf 33539064487963) (lf 119311441748167) (lf 7449960495)) (node (node (lf 3422855203) (lf 3359103) (lf 3422855203) (lf 3422855203)) (lf 1441185969645944864) (lf 8389369885) (lf 140754200363192))) (node (node (node (lf 1695889) (lf 3195157) (lf 1695889) (lf 1695889)) (node (lf 129204227498147) (lf 15704342545) (lf 129204227498147) (lf 129204227498147)) (lf 129207314800843) (lf 130307497681093)) (node (node (lf 14429642899) (lf 3277119) (lf 14429642899) (lf 14429642899)) (node (lf 91882494582086001678942224) (lf 138553766936676) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 50033618214979) (lf 59930565189677)) (node (node (lf 10537361557) (lf 3359079) (lf 10537361557) (lf 10537361557)) (lf 855787295844155546) (lf 16711885015) (lf 1144046262788145326)) (node (node (lf 10773096719422698307588) (lf 11274616837) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 14161600707) (lf 6376087631) (lf 140754468831420))))) (node (node (node (node (node (lf 548899) (lf 69826438225983) (lf 548899) (lf 548899)) (node (lf 11611185315) (lf 14228168788) (lf 11611185315) (lf 11611185315)) (lf 1613893) (lf 6376054815)) (node (node (lf 1695903) (lf 3211543) (lf 1695903) (lf 1695903)) (node (lf 129205167022243) (lf 16644186232) (lf 129205167022243) (lf 129205167022243)) (lf 1053962173398212802) (lf 128108474179749)) (node (node (lf 31337759301653) (lf 3440961) (lf 31337759301653) (lf 31337759301653)) (node (lf 1080961229026328720) (lf 139653681234026) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 6107586579) (lf 62129722662957)) (node (node (lf 14832378013) (lf 3539303) (lf 14832378013) (lf 14832378013)) (lf 4094124061) (lf 136903762026649) (lf 62129856716849))) (node (node (node (lf 565253) (lf 141304359002361) (lf 565253) (lf 565253)) (node (lf 11745419427) (lf 17046741118) (lf 11745419427) (lf 11745419427)) (lf 1630279) (lf 140202699579599)) (node (node (lf 1812127763) (lf 3359007) (lf 1812127763) (lf 1812127763)) (node (lf 90673421238059478307651620) (lf 102265856147496) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14027432133) (lf 16175145189)) (node (node (lf 6789122479188201341064) (lf 3162443) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12819161239) (lf 1531274456545771540) (lf 139104127639757)) (node (node (lf 86441664369572614550798358) (lf 3441009) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4228341807) (lf 122610379350171) (lf 141303419347153))) (node (node (node (lf 11342651529) (lf 3285391) (lf 11342651529) (lf 11342651529)) (node (lf 92919941079177) (lf 14630838362) (lf 92919941079177) (lf 92919941079177)) (lf 15637995657) (lf 1859683)) (node (node (lf 10182728842672787832836) (lf 3408169) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7449485359) (lf 136351925076026) (lf 7449485359) (lf 7449485359)) (lf 7449731143) (lf 13355938164705535475786)) (node (node (lf 87421711769747) (lf 3408215) (lf 87421711769747) (lf 87421711769747)) (lf 16711622825) (lf 990909030104334484) (lf 7584211051)) (node (node (lf 270367) (lf 3506553) (lf 270367) (lf 270367)) (lf 4228358201) (lf 8389369947) (lf 2039929))) (node (node (node (lf 1679517) (lf 3244301) (lf 1679517) (lf 1679517)) (node (lf 58827026571307) (lf 11275477032) (lf 58827026571307) (lf 58827026571307)) (lf 12175256455500821782594) (lf 59930162520133)) (node (node (lf 47830836371475) (lf 3195187) (lf 47830836371475) (lf 47830836371475)) (node (lf 16040452263) (lf 138552827412566) (lf 16040452263) (lf 16040452263)) (lf 12396716465226540220432) (lf 1071986469458690218)) (node (node (lf 2214830107) (lf 3440993) (lf 2214830107) (lf 2214830107)) (lf 11584834534455804051498) (lf 122609976631447) (lf 110621361578709332567638062)) (node (node (lf 11208532131) (lf 3506559) (lf 11208532131) (lf 11208532131)) (lf 5033730115) (lf 139103053766869) (lf 208915598770268)))) (node (node (node (node (lf 1597573) (lf 1720444884026638398) (lf 1597573) (lf 1597573)) (node (lf 125905692598437) (lf 14630821978) (lf 125905692598437) (lf 125905692598437)) (lf 11953868503918561476612) (lf 69825364451415)) (node (node (lf 139273) (lf 3408153) (lf 139273) (lf 139273)) (node (lf 1053944579064422562) (lf 17046839422) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 6241755211) (lf 1044961022799544484)) (node (node (lf 31338296188949) (lf 3547567) (lf 31338296188949) (lf 31338296188949)) (node (lf 1378133375235407890) (lf 138555109113976) (lf 1378133375235407890) (lf 1378133375235407890)) (lf 14295916691) (lf 68726792429613)) (node (node (lf 8117414157133615939732) (lf 3457387) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8389107757) (lf 52233044189259) (lf 13577312605488510795824))) (node (node (node (lf 1613957) (lf 1157564759124410608) (lf 1613957) (lf 1613957)) (node (lf 31338833174565) (lf 1187975) (lf 31338833174565) (lf 31338833174565)) (lf 12027664488512300269574) (lf 1144036915530088606)) (node (node (lf 10134659219) (lf 3359011) (lf 10134659219) (lf 10134659219)) (node (lf 15906218155) (lf 125355600674856) (lf 15906218155) (lf 15906218155)) (lf 15906480325) (lf 15638241449)) (node (node (lf 7969822190145161576584) (lf 3342667) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 104465954029718) (lf 121510599237843) (lf 132507057823917)) (node (node (lf 14966595743) (lf 3539313) (lf 14966595743) (lf 14966595743)) (lf 8523341855) (lf 122610245066955) (lf 9445818464107210014928))) (node (node (node (lf 630801) (lf 3416479) (lf 630801) (lf 630801)) (node (lf 128105521160359) (lf 15704580202) (lf 128105521160359) (lf 128105521160359)) (lf 14564237449) (lf 6778806307)) (node (node (lf 117108257235091) (lf 3195179) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243495) (lf 119860995244116) (lf 4228243495) (lf 4228243495)) (lf 14966989007) (lf 13355938164155175485482)) (node (node (lf 120407060603027) (lf 3539287) (lf 120407060603027) (lf 120407060603027)) (lf 16711622809) (lf 47834326425623) (lf 8523751535)) (node (node (lf 270361) (lf 3375485) (lf 270361) (lf 270361)) (lf 4228325409) (lf 51133398294557) (lf 25233924152))) (node (node (node (lf 385041) (lf 3162383) (lf 385041) (lf 385041)) (node (lf 58827831861283) (lf 14228267092) (lf 58827831861283) (lf 58827831861283)) (lf 120410416455883) (lf 1603340847750594596)) (node (node (lf 10268893331) (lf 3211577) (lf 10268893331) (lf 10268893331)) (node (lf 3288719405) (lf 131956025983066) (lf 3288719405) (lf 3288719405)) (lf 16174948557) (lf 1941613)) (node (node (lf 2214830101) (lf 3539297) (lf 2214830101) (lf 2214830101)) (lf 11584834533905444192282) (lf 999917878962176150) (lf 140203907735759)) (node (node (lf 15235080355) (lf 1089543) (lf 15235080355) (lf 15235080355)) (lf 5570617411) (lf 139103053717709) (lf 1711436585126035516)))) (node (node (node (node (lf 1335443) (lf 141304358887615) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 15704563818) (lf 1368103) (lf 1368103)) (lf 117111747289283) (lf 69825364418639)) (node (node (lf 1187977) (lf 3522841) (lf 1187977) (lf 1187977)) (node (lf 4094009387) (lf 117657945423896) (lf 4094009387) (lf 4094009387)) (lf 7315529805) (lf 7449665575)) (node (node (lf 10330428896601853558792) (lf 3195205) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12617973924) (lf 14698569923) (lf 110016824881924623227781164)) (node (node (lf 4228128799) (lf 3309933) (lf 4228128799) (lf 4228128799)) (lf 12685107357) (lf 50033349713947) (lf 132507192107241))) (node (node (node (lf 319495) (lf 141304157634800) (lf 319495) (lf 319495)) (node (lf 31339370061861) (lf 11275395112) (lf 31339370061861) (lf 31339370061861)) (lf 118211393151171) (lf 6376103969)) (node (node (lf 14161207443) (lf 3227941) (lf 14161207443) (lf 14161207443)) (node (lf 12684992677) (lf 138549740404776) (lf 12684992677) (lf 12684992677)) (lf 5436465227) (lf 16712016041)) (node (node (lf 50029859676187) (lf 3342673) (lf 50029859676187) (lf 50029859676187)) (lf 8120639529) (lf 117112149942421) (lf 139104127590573)) (node (node (lf 12819095703) (lf 3473779) (lf 12819095703) (lf 12819095703)) (lf 12819325103) (lf 999920078253867210) (lf 9445818464106941382832))) (node (node (node (lf 630829) (lf 3547567) (lf 630829) (lf 630829)) (node (lf 6789194545579406164104) (lf 16644104312) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1044949476048404616) (lf 7181459523)) (node (node (lf 10537345173) (lf 3391789) (lf 10537345173) (lf 10537345173)) (node (lf 11879702699) (lf 136353669906516) (lf 11879702699) (lf 11879702699)) (lf 16040714443) (lf 130307900334283)) (node (node (lf 120409073901723) (lf 3490139) (lf 120409073901723) (lf 120409073901723)) (lf 34638710399019) (lf 1540278906820018198) (lf 69826572574767)) (node (node (lf 1335331) (lf 3473789) (lf 1335331) (lf 1335331)) (lf 11806195463340117327904) (lf 8389369941) (lf 141303956054201))) (node (node (node (lf 9961593105864873607174) (lf 3293455) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102816082665643) (lf 14630920282) (lf 102816082665643) (lf 102816082665643)) (lf 129207314784459) (lf 130307766132963)) (node (node (lf 14429659287) (lf 3178813) (lf 14429659287) (lf 14429659287)) (node (lf 62125695672361) (lf 128658162139236) (lf 62125695672361) (lf 62125695672361)) (lf 6107603027) (lf 62129722712109)) (node (node (lf 6241361941) (lf 3457381) (lf 6241361941) (lf 6241361941)) (lf 105015911211163) (lf 14564384981) (lf 1144046262788374734)) (node (node (lf 55528088969251) (lf 1187973) (lf 55528088969251) (lf 55528088969251)) (lf 14161584323) (lf 1135028616360984732) (lf 141304224522429)))) (node (node (node (node (lf 1089541) (lf 140754603065534) (lf 1089541) (lf 1089541)) (node (lf 10846892702916925472774) (lf 16644087928) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 15369609413) (lf 140202699612375)) (node (node (lf 1204243) (lf 3277083) (lf 1204243) (lf 1204243)) (node (lf 7315267629) (lf 131951596797976) (lf 7315267629) (lf 7315267629)) (lf 14027432139) (lf 196819158614054)) (node (node (lf 101715094462613) (lf 3162439) (lf 101715094462613) (lf 101715094462613)) (lf 103366442385556) (lf 51132995625029) (lf 132507057873069)) (node (node (lf 6375596059) (lf 3309935) (lf 6375596059) (lf 6375596059)) (lf 16980091053) (lf 12765561280206010400794) (lf 132507192074417))) (node (node (node (lf 1368199) (lf 3219847) (lf 1368199) (lf 1368199)) (node (lf 10920724715757726105608) (lf 14228185172) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 15637995717) (lf 193520355475488)) (node (node (lf 15944596496403) (lf 3211559) (lf 15944596496403) (lf 15944596496403)) (node (lf 1433647) (lf 119859250413626) (lf 1433647) (lf 1433647)) (lf 5302214727) (lf 61030211084331)) (node (node (lf 50031738740763) (lf 3473749) (lf 50031738740763) (lf 50031738740763)) (lf 1515689) (lf 121510330671253) (lf 9298240007368015970476)) (node (node (lf 1318945) (lf 3408249) (lf 1318945) (lf 1318945)) (lf 140200551866527) (lf 999919527894007962) (lf 679987))) (node (node (node (lf 1679505) (lf 3227913) (lf 1679505) (lf 1679505)) (node (lf 8560118009301034123400) (lf 17046757502) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1663051) (lf 15772442819)) (node (node (lf 7822122132367603810436) (lf 3178801) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11745452199) (lf 125358687682646) (lf 11745452199) (lf 11745452199)) (lf 8781650092566125297862) (lf 131407411962027)) (node (node (lf 981886983952629915) (lf 3318163) (lf 981886983952629915) (lf 981886983952629915)) (lf 34638576115755) (lf 119311441748119) (lf 69826438324303)) (node (node (lf 2886000675) (lf 3383707) (lf 2886000675) (lf 2886000675)) (lf 1441185969377509408) (lf 68725718556749) (lf 140754200232120))) (node (node (node (lf 1302663) (lf 3227925) (lf 1302663) (lf 1302663)) (node (lf 129205167038635) (lf 15704662122) (lf 129205167038635) (lf 129205167038635)) (lf 129207314768067) (lf 130307497681061)) (node (node (lf 14429708439) (lf 3309887) (lf 14429708439) (lf 14429708439)) (node (lf 132503030849709) (lf 139653278580836) (lf 132503030849709) (lf 132503030849709)) (lf 6107619411) (lf 68726792478797)) (node (node (lf 12684861595) (lf 3408231) (lf 12684861595) (lf 12684861595)) (lf 103366643761306) (lf 14564384921) (lf 1144045712696787118)) (node (node (lf 10773348923200854310916) (lf 11275378728) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 15235342531) (lf 8523604059) (lf 140754468700348))))))
set_option maxRecDepth 524288 in
private def p2463688 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x30aa11ec2fb047a231c4278973194f1aac62d4bcf87062f3a652c3490b121f7a651c76916ed32863778790982b305450e4c9f9752154a64ec9c312912d4e5a985529937277c4a24c1581c230546334c6d88a21522633c85313f2317e1a785890fc130565cd82171829313e5cb8970982b1aac60a8c5f142123f643a899d11f9312610b86a098530844354868c97fb19643e24b1d84221aa432c87190d19214e4298a1d0672008c0108c4f1909250625d8c489197009c0118bfc90f301dc4268878911b0f7c3c3864290a7038458e8853111a31b2449c3a518c522364468c09074a232c51088271125232e4658a0107122502465c3a50776224e5128c6313ba216449c8c0b18512236615833513f9214e0708b1d111a073c01180210236224c42988cb18cd326627f85fb0b3522360e780210046046c4488851120e223442c89dd18120e941ed8c63144a209c1dd8a210712280264bc605184532560ac85be98b731e45084b1d9412038458e8c5a990f0ccc3ef4b1d8afa2c72630c93b13a6259258ec9f313da007c19a89fd18122e6c1128223163a15c42b784d90376022a62dca0901c2321c6308c5b0af23252630cc8718c132565028027004600840e7811b111e224442788511276241c29683db0b82175c1c187ff1441324e1d2832a990f321c648c3a5191f03846044c87941215f46434c8b884e15d2643c0230042321c512882b1432073c08d889110a2241c1ef82fb185627f2643ca0901c2321c6458a04991b0d0c3f04c8b804e008c01081cf023622344478859109e277449d852d0b862834288856f191317e44064c87941203840118021171a17e440689dd10b22234642c1cf0235317e62f8c78990705641c04c818e5a01aa464c9c3119131fe5e4897098fb1d8c4044c7b83760b941e24c79804e00945dc4c7788421a2a621c7311885250661485d71282302a63acb25127931ce3a78c718c921a62637c6490d3d31b6199833513fa31ae35b87dc98d319243a7869a98cf2e6c1a18217182a1f72632c3bb06f5318e302880c98c3009c01280210fbe1f6c1a386b10d5627f450c8a1105f61924121867118bf31144634c5d90162cde59b89dc98b70e946044c599792258a62bc2e5011531562be8c5098a721444b3494192821fac42a89d896a32d444ee4c5186861f7a627c895189b21544e387cc989718243218c49897a202260ac02500421adc60a4c4797be2022622c9d312e5310e399806a9883271c61fc96d112930f65d3880a98771ac43ed4c3988421a3a61bc7590d4530d642889c09133272c44c4c3387060f6a618c9c11386241a617c74f101530b6483885113821f2a615c6b717a5226e4e6889a9853160c5024c278e062e4a612c85913ba308e3a7880898431f345e5880c983f154c2638808983b216460dc9dd101930661cc837a982f0c543484c15847e27f2609c9dd10b2268c3c64c0b804e008c6054c118f9a1944607c9c516c21a6a606c42300d5302e27a852898130d0c1954c0787121faa602c8531195300e30e847d0b7d300620b854097ff1cdc0354bfd8bae14b25fdc85913ba20225fcc7cf0fd62fde4df8bf593a627425f9c5c7109e27443f54bf18af21f825cfc02700462e7a5f7c5090ae12fb62be87da97d717fc4064be98bf215ba5f3cbb1047d2f9623f85be97c724ec4278be1937e1f325efcbcb0f992f7619f832c97b721544a04bd98a522f5e4bb89ab127d2f564e9893a97a70d343f04bd18ec6202a5e7c72b0ff92f363a787d110162f2e4de8bc993be27725e0c64917812f1e3e88bc58d322f0e5cb89bc9783009c012867116c61f3a5dfc9c11386269a5dec61f0ae92eee2e387ea977319243384bb793762302479c85911e52ed642c8bb3937a1f3a5d8c8cb10a627143e74baf8e421ff25d6c5830fb52eae216855309921a625d4c949174f270c4f14ba59376248a5d1c6510f81183627f860d085a154a5d0c4270d312e7e27b8528973b14242bb857097370d0c1964b99885a19443ad8698972f277c4be4b95895a01aa5c9c6490cdd2e460c685f5094612c43754b8f81aa150a5b7c4a316dd2e3628485790add2e2e160827097130f9c246846708222e1e49389cb12292e16347868d095e1cbc0354b7989b62de25c1c2870dd92e0632586f10d912dfe0fa831c96fb192c37c86c696f7273c4c4c9df13112de6174808a96ef20ac40e4b758c961b3a5b9c4a5055e01aa5b6c65b16d92dc6140838096df12943fd4b6d8cba00725b5c27706f92da632e87c496cf1dbc5b2c82910392d8e4b989d3137d2d864d5898296bf02f42934b5d877e18a44124b5b82b216e25acc42709bd2d5e429897696ab15542938b53928a2d4642c8938969f146428b801c969b17ac0354b4b873a2cc25a4c6e70dda0aec252806a968f21c441fc059107e21925a2c7470d352d0e41c80089683197c23f86ea967f197c330801c967b002402c88391396218a599cb3310dd2cee413881e9673251459bc859166b26f43e44b33939624c2598c7290e4e01aa597c47d0c4616da596c43108f21012595c00900ee20f44e68870965321c403b4b278fce2c9642889d496471f043e589b113be26f2590c3f907ea1b9258fc4270d3d2c76289851500392c6e07b85709633143428780db003a080c18d4b1781b6151258ac02b016205f40ad807900d5) (ReplayFast.packedGroup 6 0x21644be864b1a762a2c1cc8a6b039e0f6c1f083a507560bec1168a8f150620a440f883b8e8a1a6a27ecd4b09fa20e61a08a6289fb07d418e8d39150e352c19987cf138e215444a80bd190a23045338d4b1a7a29fc69c8a871a820ccc3e789c710aa225405e8d5d01c60354298853b138221444b3890703ee07ec4e889b312e6254c3258665145627cc0468239021235141ef88e509fa2a2c6af87c110c6178e2808b4289fb0e9428e8a7f145627cc04687e31ac218fc3218179092a016443188691076211c41c88f912b200241c985e309fa0d6423285a09ac3017c02e85f90c0a2a3c410880110521cf2472c3a514fe28ac4f9808d00fa01e402f805b06aa29ac18788e511d620ec423886311ee211400483e30906357c1c9817906f618fc0ae85f90b6d357e32586f9072219b43f3849900b135761998d5b839e04526a5c1f5062e07d44608a671a82356c5318d391a962a1a6adc0db063535362818d4c9a8334e469e88c114ce07dc0fd89b312e624ec53f8a6f1a8e29bc27a854b03ea162c6a085271ab302f46a9c3410635350632584f5145627cc04685d70bb22a2c02c8863107620e41a08d41062e102c1cc800914d6353618687c09a7b29cc6a6834113a229fc6a98a6f1a7a2a2c6abc6f91a93175c3f34d3d92e6230453381fb03ee34e45398d4d1aa629bc5318a87127629fc03e805f00b627dc6a480bd0626037c00c809f016602c42418d47145627cc0468d07138221444b38d3d0816002441c883b10c601642ec81cb0a4e13dc53b88d50b7d34f6325866d1a7a355637785c11001352653f89731a722a1c4608a6703ea07ec5398d4d1aa629bc6a38a63066628ac4f9808d1a0e27044e3885110aa241c44a831d070635241cc80c1018a29ac0e7805907b60f8443183a9047220ec08c888501d5354e2bb8a729aa3101c2a34d4f8dde20026a6cd4d0afe298a6a6c8c114ce34e454381f5062e352e69f8d49870635126a3c64b0df610343364d458676073c3e889c1138e214442a8907112a0f846a1c239023534f6325866d0a5a149437d8d449a73230453381f703f625cc49d81f514fe192c69c8d3d1a8629cc2c0857914c629bc33686ef0df21bec3788a8b150634c42e0852d0a4a351627c8d349a8735045378a7f0c9619b437786f90de22a2c5418d310a760c6a6a0c4f50a5234fe05e831a9a7b29fc32587d70fb219b4679c09d01361bbc3788cf29a771be43f44d399182299c0fb81fb127607d451589f3011a016c4fb857d14e6160c2c48a6f14c6103420584f51a6a149c2ec805910c620ec41c8009013e037c69bc343063534d651589f3011a03040628b3c9a67120c20187c49a6320b43fd4d2f87060c5a696c8270ff534ae3fd8a8a9a53192c693c6f10cd934961d28330907b273441e4d23839e0f82690c1cd168f2d1c03b48d58bf218fa426c8d508ce21344974d1d85420a6c1f048c194fe192c4608a830e8e347268fc5e70c5934760fa809b012e345c54387c9137a21644be869b042e346e19f82569a2f026c04b86b71a2923060fa8d16908701dc43988431182087a68cc6cf0d9212442334d17867e026c04b86b504c134561a382609a271d14688c2170d35343e0fa8d0d8dde2e4a685c77f0f69342643180589a0f0ccc3e74cf98bf217fc67c4d0584b6299a681c3831a0333943f54cff97ee1f32593cb27138133f63e48a8699f7332c3364cf98b6e29da5eccbd90cd933de2038456968720ec5a14cf58df21f9a678ccf1138d33ce3dc8a8299e32f6c2934cef99ce2a1a676c66d19d72c9c4ba4ce98de6339e3f38ce5998a2742671cbd70a49300e2888c0299af1f142008cd70b521fea670c26904de166c2cc8139028211942308b3c901f0eac40749279396249a66fc3f509421092192c1e7064a0c6a66ec50b0b71336e3ff87fd0be2310a66cc4ab094e1a2a66bcb6f09013356256842499a7017402f809d0e821ee2668cae90af22b6a667c5110b7e16dc2ba80b50bda056a221c56f088615d25a6c5ed169933363e1854497df15ec5f74ccb96c61f2265dcccb14092c66427844192ca18fa11ec23d08822c6465d4cc184460cb258cc23d163228146608a091997331c6054cc190a627e42bf8cc0999314a4663c93b198b213c661c9bf0f913306220833310a627e407089f3008e04bc0968183019a33042b981af03a1330607089ed003e10cc00e822317b92c66220823d163232ea65fcc350f912c6642989f90b0a1104199885313f203844f989ed003e036c58c812b0a8a150c0c384ad00d6083418d4cbd938a1f2265dc33713f932e6377868a996717ec31f4441888208f442989f919661f344df884f1276302c2c28a04996f285437c8a109967214c4fc857f141130ce5ea89be888332cc11e885313f2038419583a5088228243e689bf1382213c428893b120e302c50280db02560c640df8c3288830384196832b05ca08f42208a0517c627cc4f68027004614a45cf84f3141a15c42b7862109b2022a65ac2b700d5110642989f901c2036c284812d0a8a11042b84cb390a60d044fc4c87869e1f7a60ac34f0fb908f650e8c15047a321a658cbd50a59321e42989f90b12321a657c217065932b642c8cab928a154a654c7e718cf2f244e748c78b021f8211eca1d18ce038401280211736085c3588a19118e08f44fe48c78fa6)) (q (ReplayFast.packedGroup 6 0x202422f86470d8a1d143728a7e9bcf1d3c5414de5817a14aa6f1ca631bc303dc0974dbf80b627dc07b80fd01bd36f602f805b0bed21566de8dbf0bf2170442a4ddf90b226c43e04dd9802e00643314b19928e274c4d948558f8a37645438a6f14e613d403e8a2f10aa196c21c8b189bbb03bc05d4b19813a025c2c486ab14c6115c0e784070a4a2c6449d485594de29cc2c48ddd14c61f6435b86b1039e299c541833505f618fc4b2896b109e215449d890b1b2a0f846dac3831b69377604e80971ace376e1ff83f908ad359e04e809700fa28bc02f89f71acd37665378a730f8e162c3e484f50132025c4de89bf10b2213c4a2893b0aaa365407080bd1baf0d040934dcb8132025c1998339025e298a6dfca6f14e6372c5438dbf0bf2170404c80971baa298c0978129066602f46db4dd58672374e0e787cd0c7e314e62989c09ba30e0c3f54b5396a636526e7c2fb0481373621384549b9701f403c805f00b618cc2fb8dc9904e31426e3c93b109e37164b28dc1839e18fa6dfca6f0bf217046df80e114e613d42aa894510b224e429284071b5a00646e04dc386761f3a6e0c09d012e01f4517843908a936b604c809700f228bc6d681009b7f038453980bd16ab13d45aa4dbd80be016c2d185f29b77326c4de4db98f9e2a1a6dbcbe31b2936d605e83189b6701e402d80b902b936c603c8a2f016e04026d7c555189b31344a64dad868204c26d5c099012e363e0948323026135a604e809b0ed21c6c3da4cf394fe192c27e8d8f19e619bc4b8885912fa35a4332809d0136025c02f89f710561edc3a28699084e160c22b842507ee369e1fc87c499e71bc46798a829b230bec3c64d69951e29fc6c784fd0c96199404e809b00fa01ec3028d6b150633cc337897110b227746b4809d0136017c02e882d10121d043a287b29b1f13f453f8d8f151e18146b58da69b1f13f453f864b1b1e2a2c37c8d909b53175c2924da78d622a0a6c7c6b11b1d368e27a85249b1f1f4c02e866500be1cf43fd8da31b1d36962fd863c9b471f643e98d0b0cca01f403d805f00ba016c4fb851d0be61adc3bd881d0636168c10a8da183d61f126cfc7450d3136763a488089b27109c22b4d6b8c961bc46b54d31868e0cb2679c6f919e620b45454d0b9a16298c2c48d0b14c634c45438a7f09fa342c5318d9f017a364c5458a6f0c961f244de89bf10b2213c4ee893b12e6365433785c11b39367e05e8d931516192c2c3857b0a762a1c53987c9137a26fc42c884f13ba25cc3378d9d8dde1bc45418d73151e366e3028d869b330e0c4004d938c961be46c98a6f0b0e35845434d938bae1f9c4ea8851127a3654698c57f14e5342e27e8d0b1a62360c6c98a869b2f0d343ee4d9589ea149a6c9ca7f0c9613f45458d918cde25d442889d50fce175c6c7c58314dd36360e286429b0729fc6b7c64b1ac3332c3374d319a1634c408184fd14fe192c3328d831ade35845434d8b8fa22d8c3374d8589ea2c8a6b7c05b13ee209c6b787fe9b0736146988d830ffe017c02d8d8c9b07040c6988d8500fa01e402f805b13ee1ffc29d80df003202cc05884830b7e18cc6c1857d150d35ae3a48d6b101136165478d310cca29fc02f805d00b6361453b85ff1b161cf44008d8d8a7617ca6c5c82d150e0ce43e68d89937a21644ee8d878eb220226c2ca7f151e34c4081866500fa01ec02f805d00b627dc6c18a87105a2a0c39e87491002073c2e0853b01be005c00c80b301620a2c241837f0b7e29ac2fc863f18b2203a6c1cccb1a16360627e8a7f1aff192c3374d0b9a62040c53f807d00be016c4fb86ef0df21bc45458a831a1620b45438339039e1f344e0885112ce20042e0853b0be618fc06f858b0a2217e400c80b11afb120c2df4d7b87562faa685cd310dde29fc37c8a8b0de22a0c6b8809d013601f403d8d0a9ae320a43fe4d31820602f453f864b013a026c02d89f7070634c45438d710dde1be43788a8b15060e645358d5d137a26fc4e08859109e21444be893b120e35e454788291ae61ed42e0853b0e8a29bc06f8527016602bc34c84f509ee109c5398bbd14ed35e619c8d77875635d60e783da9ae720a43fd4d719a622a1c27e8a7f0c9635863378973109e26fc6aec3390f9d34c6081805b13ee34c4539857901be005c00c80b30cca35b2698c3830206199453f805b13ee35746b086ef0de22a0c6988d6f8a76037c00b8019016635b633187c49acb27a4486c3db10af215c4864d618706357408184fd14fe192c6b28d611ad7277442c89710cdd35a63bf87b69acb35943ec807b145e016c4fb85830d6e037c00b80af04520cb26b3c4250872115a6b2c3130fb9358e3ac86989ac320b44138a83151e357e3a489589abb13f453f864b15161be469d8d4b93aa350642889750cdd34e654789598c0a20223f7c4f50bae1fbc29344fd94fe13f4427888f120a25fc44a8a871a7225623f7cc750fdd256632581f512b235046a2c58914c535065338d41017a07d419a8d5b01c20c5c1c1832b074a073c19a811b04720f5a6a0c1f5063534e644a8343150d33164728d3a964b08b43c649598136025c12b8261042e1acc5a28a8291cb2c944ba48c186860c5a44accc509f9218e3ac869a908f17042a344fd94fe27444608a671a722a1c6a584fd0682298c1c183330f9e27044288907137a) (ReplayFast.packedGroup 6 0x29dc02d805f0be616147398583150d39e62a9894b1cef26ac4c186989ceb1cac6b84e7394c617042bb8e5314e539c60e786449cdf27044e189671cdb17ec6e04e6b9b061f4272fce5f1386259c2ff8dc09cd318fc6318e67879e1f42732c5c11ba9398e62c863e9cc31d647034e5f93821f2272ec6451cb725b44b54dab8b8214d42848dab14e6298c729c5fb1ba91e5e1dd87969c7f1bcc3f34dad99d229fa688c01902b235f25b6cb6d14f5215636f87c48f2f1e5c297805f00b6215441485f50bee142c6888d1f8ed22092688c37900f6017414581f10f89341e5bd86c890ab1e5c297807b00f2017402d882506f20dec42a815d1b66005c72e87c490ab16ac0ac88550f892fde5fb87f090b31c0c336485580fa01ec51789f7167e1dea427c5c117f11e5e02d805f0fee17dc2fa850b15160e0c29785c1104a1f143a28797150e1fac4e789d110b2213c4be89bf1a0e191c68883288f2f01f403d8a2f13ee20ac604877b0dbe2cfc05a83808a5f170403c8a2f0bf221543cb8e3f1b5a2a1c1a18e290a5e20646048e5b0202259406a884f06322744729452f9b5a2a1c1a18e3f10aa347c3cb807d00f601e402e805b18a214ec297862d06320c6c2d383a30f8a0eec40f81eb0702397636f828a9c53026404b8e289cb7026404b863f039e298c714c583069e38a272cc1f50cdd395e3f3870314f5395627987c49ca70e0c68f8a8b1ca317043f5485190a204a2724c0e10aa936b672489d1109e26fc3cb88550bf217046ea87cd14c616146d64dcb80be016c2fa4dad8672372c53180ef01b636b2724cd1f151639245418e3f10aa170403e805f180e29ac3f387eb0dde1c0c379838314f629fc32c8e4f1ca21b94240850d0f89394640d87c51b660dea727c50b0f8939262fc8d1f1c7e39244158a870b823754531885506822a2c6ea8a630f9226fc42789d101b6374418c4e499a3e38fc42a85c11c922a1c3588bac9c932a2c04e809b1ca21da453f8e491c9e1ee2728c09d01361ed4727c7c90dde2c9a724c7c9137e213c4e88e490fcd39364be8859139e1f9a725ca7f0ed21ed2724c6f90d4e29ea723c7690ca229fa722c6ef1c59390e42789d10fcd3906353864914f5347e3cb885500fa01e468f4e3f8f2e38f603e80790c6538ee3e58703164d38e61c18bf89c6f2e5c4e74e3593ba38ce4ef89a29c53036c09847979c522a1c3cb87c89c63319c3f54e158fce37ee63388088f2f37ec54187971c2a2a2c7148a8f0bf2170404e809b137a26fc42c884f13ba274440487e70e8a1bbc717c8310f6938b659387ca9bf71e5c7148dfa9c571d3c7034e298f2e385442a8e278af238961a18e238fc21f7c35888329c4318fc3f58e1f97ea259270ec099012e03dc70dc349025d385642a807d00f2179c3184e1192e62e4a3cbc05b00be187c2fa88550bf217047088a870f2e384c42a8577013a026404b812f026215ac428c53f08a91e5e42a85c10bf21e5c02d805f0c3e17d47088a870aee142404e8097066621443e589bd10b225f470a8e1b08aa108435c4e1b9506109c35c8bfd1c3329fc70bc7470ca21a6270ac3451c2521463cb8a830b82215402d805f0c3e17d47088a870bf2027404b857708ba116c2038421084e29ec3e58649137a26fc4e08859109e21444be897312ce1a6433687830c79384e6ea8a62970719845c14e118af23722707ce0f07bd367e2138d9e9c1b0e94706878c9c1f0e94706c745103d378e06a831c9b07026404b83330672298c07b857b025d1e5e02d805f0c3e17d442a85f90b82027404d88291ad21e5c3dc87b50e8a360a5f7c0f717dd360e53f8e0d0a123754531857b1baa298c32887c9137a21644be8699084e2c6a61dc0db14c51e5e02d805f0c3e17d44148d690dde1cac53d8c3b150e360c2fc85c10132025c3cb8dd51bc537d61e5863e9b0713f46c147978666016c02f861f0bea1cac53d8c3b150e20a46b48a7f0c96215404e80970f2e38143a287cb137a21644be8df49c13109c22d479786662a1c37785090f2e1f2c40f89bd137e270442c884f10a225f44b989070cde0e9419983230ae2109c34f86b514ce08b41ef83411ad7073c5314c3b80b6017c30f85f5105221542bc8c3a983737643e2485580be016c42a8c1b0c3e17ca60dcdbd10aa17e402f805b151e17cc28885a50b4e35ac5418e031836026c04e871b0f6a1d147048e0f10b2277440883a5075629ac3e286df0701383e4de87c91c1b1ac45434e0b8b02321a60dce090e3601ec02e87f70f3620b437486e5150e07c43e48289137a0dec42c83a51835382638d809d013638143a287b9105a2a1c703cb371011380e53f8a8f1c06361a702c09d01361edc3f987b29c07277442c89bd0f922a1c4168bed8d622fb2700c77f0f6535ae42a805f00b617cc2888d6b1bf72a1c3e489bd10b227746fd4dff86f629aa6fec745101137ee54785f9184535ae54785f9013a025c02f89f70afa1d3c6b58a7f17fa29ec3248df7084a115421386991bf3260442889e3101137de32f87c49ad71d3c328880913ba278c42c8851134626046fb86ab0d6e1a6c53d8a670de22c946b54df7813a025c6facba108b537ce377866c98a7314c3e44df18afa1f826f7c34f1b82298a6f6c69b1bd7278c6f4c9c3130133c638d877e936333c43e746c592a226c44ee85990f82))) (q (q (ReplayFast.packedGroup 6 0x1f9c63a85249c0b270c49e4e0397ae19b26dfc5650d8a027404b85e714de1f6c27a8827105a2a3c54187490c0a20244f189c3129238242a94d33938625d25a7cb4f0f8921ce4fb8a2f01fa2cfa2b2ca730aca2a1c2be8565150e3144539852f0d8a14442b780fd10e615b43e285e71b7e1fdc6998d7986460c6269ec9c3112134ce03c805b13ee28bc03e805f1a7a34cc1bc815a9ad739dc4f24d339a661f12439ca730aca2a1c297805b00be17dc2bc8b8d01fa21cc54786c514e614442978565150e15b403c805b13ee28bc03e805f18a21e5c3e2815b1a672cfc1ff8d7c90e72014713456594e621cc2b2805b00be360c2fb45659a6615943e388309a7b01ec02e89f7145e35aa42ac6470f8915966998a8f1516159454186c50a22027404d807b00fa17043e689bf1382274c4e189d113c61f9c3f586ef07061ed43bf874510160e946038a6b10aa0de267bc1710c7d21ce3628a730a2214bc43985750ade15fc2b28a83084e1b142888a631aba11144e28e0513561f143a289831247191c34c48738d8a179c5398d330aca2a0c28889f7145e03f46df80f714c621cc21389230fee39ba491ca8f1d760ce43e689c51356260c34c86491af229ea439ca7301fa33dc36285e714de159454185c1124621ca67bc6c51a662a3c28889f7145e1d6475f4923813a025c3dd8e4119ee30ca439c6c514e614446998a8f0f9227044e189e3138a26ac4c189bf13a625cc297856d0aca2a0c515808d00f601f434c869b1c8e380c3bf860b0c12381440586a7059e29ec03b8d3d10e619c44dd83e5124610ba723c6c50a2203f44fb8a2f1d7134ce2b28a830d8a1444297807900fa017c75088291ad2208440e87451c8e1f244e289ab13061a6421383bb1a66333a750ca8b0d8a159454185110a5e01f402f85c10f9226fc4e289d3135627444c18ec30e8a391c3b48a7f0d32109c3f385750df229ec7628ea11d8f196c3e24ea193ee28bc7504ec5803202d46be4ec38a5e2a2c3e489bf13a627442e0881d1d57301c75546e38dc60e026b5c1f1167e0a2a2b2c5c10a5e1b142888d6b0f9226fc4e98973138a26ac4c189c11386241c4b385650f892db628887c48acb27dc51785650aea03f459f889516d9159632384270aca1a7c34c82170afe0cb41988a6306660e940e786451d831e1c1ef4ebf9d7229fa755c79714d53a5e3238eaa9ce70e944054d6b8a5e1b1428887c9138a26ac4c1856d1ad615ba737c7c5063a0ffc0f5801c9ad7144421389f7145e03f43e28647167e1a64428c74714fd1b1602d805f0be639cc53b809d0132025c2e08d6b150e1b1453984ff0bf61f2473789bd14c6277c4a285530aaa109c07088508d8b14bc7398e9714f635ac54386c5150614242b684270ade360c4fb8a2f0c921f2c4e289ab13061a643a38a7f01fa3ae659f87c49d3f2d844a54dab813a025c517807d08b611742098438976b2ed44be46c58d8a36aa6e5cbcb10111b166b58a871b9639cc53b852f0b821fdc3f98829151e17fc74f86c514e53a7e74f8d83184136ae6b58a871b9629dc2978dab1d722a3c40e87451ad62a1c74b8a7b0c9239cc53b852f013a026404b85c10f9227144d589830d32109c7448a731cde298c22a853f02613ae62ff8ebb1c0d36ae6b58a871b9629dc04e809b066636ac54785ff0f9627044e189e31d7220226d5c3331ad62a1c7398a770a5e170441083231b561f2c2b7834114e639bc5314d6b9ce635ac6284ebd9d322422678c09d013601ec03e8e0519e21ee275dc09d01363ae63a287b50e363ade3ac8a7e9d6b19243a78ba78f8220245d389b49d5b0ccc1ed83d9039e0bec531835114cd37fe53386b708b535ae6e58e9714f639cc53b852f0fee209c4168a8f150617fc6b58a730a123a7c2b684271d5935ae75a8dcb14ee209c54785ff105a2a0c3fb8e730b8213fc75b89e313c227744e189d313be25244a989030b3604cc6ff8e9d013a026404b845508b614fc35b8a6705f60f7c3ea81311ad53ade53b85ff18453ad66e58a77104e2a3c2ff882d15063a5c7398eb50666027404c809708aa116c29f86b70262299c19a8a629d6b29ec213874f1bf231ca756c80d1d5a278a759ce2914c53ac62138c729d5f1c0c6734ead938626046394eab8e9e1a62754ccff180d3a9e1d283289d4b1aac74a4ea38cf61f126ffc3a5075637fa362c7c90c1e13fc4df89c1137a274c4e189df12a6278c3624e979d2e2a1c7398a770a5e027404b805b13ee28bc02f85f308423a5422a86af084e299c19b8ea314e613fc2fd8c4d0aa53a8e2108509086615bc2a280af1d432da400e4e9f874a01e402d83ab14d60dec0ae8db3016a15ba362c6c50b36203409983a506c237fa74ec4270aa53a5e3558e969d370bec3c94e99935626a274bce7300b6017c2f98e958842027404b845c9d270ccc0988a629d0f01ec03e8e8698671f2461985249d2314243e24e8f8d4e31da746c72b013a026c41686a50f713a2e2ff8e069d1314242b64e878cb21dea6bcc3390e561ff41c187cf1382270c1cc89071af229aa742c3ab10153a0e03b8871139a0be443280589d031bc46bf4e7f802e006c28d4cd78a5e207403d805d00fa02f41a1831906361f743fc820b0d4a19ec66b82890dd61dea44aca7f0de222546bf4e7d90e601da5e2cbc50f9139ee17d8a669ce7) (ReplayFast.packedGroup 6 0x3c02781c61f10493c06176821704ad3bfe2138efa9dfb310408c4efb89c2115277cc6ad0fb93bde1c187e89c671c0c774497d9c6625f277ac6b71be13bce35b87e09de311ec2024eef8ca22b4a776c4ff159d3bae270845a9dd31e343f48ee797ea2692772c41f0d1532061c0837902fe2d2239dc72f19011ce639c80690e753b8e05c8c1a923f272c48f4ee18cde19d4326840e9dbf38dc34d4edd80ce019439e4edb8a16179c3ff8cdd1db316dc15d817f16de01aa6b5c7c91b76156267bc9d512ce177467b87ea987b1ef46b5880a930330f44c04ed785f60eac1ec4ed585c60a2a769c5f10bde01aa768c5c31cbd3b3e30186430972154a766c34901ee3b3c09784471d9a1f7a767c18303a206b41954ecd8ae60cac196881918f53b2e0dd83c49d931f2c5e1869e9d5b0c6c18b818901bd3a961c48ac29cef26cc3e04e47840a1a32720c82b17d9315e01f8c569c231dc41de881e9b2f1acc6cb4dc98ee235361e0881e9a2f00ac017854499e31a943494cd78776207a627ca5701152d3e0db8574967f18a41e18820963316e42dd8401090521be4e5886e93830fd424149838b062bc24bbc699189e19b24b9c02b0312310a4a2c7c11632154a49dc02b005e151a448c837103921962b286c50bce29bc27a854b0f2e2a1c53d852f145602342e086491122162c08188650f9226fc4e289bd13a626ac4ef893b13062514293869917561a7c2ab855305a20284303896b80ee03a443a899d111521c64e98e1090cb1e5c5438b390aca10ac21684270d8a179c3cb854b0b8214bc54388910b1629ec3248a6f09ea28ac04e809b012e02344f987c9186626fc4e289c1080e10344e989ab1386115c4b9893b1366260c483852712d62a3c43288291ad21ad427e8a670cde0cdc37787b51ae21d141c1869b0436086441083a507760f6c5358d4d038e2caa432c5c10aca1e5c36285e70a9629bc27a852f150e22442c5842714f630cc2068097013a101c22b87c9137e274c49d852712d62a3c4e289ab130625cc216864915061ae444a89770aaa181c43288710d3527761c1831890e3085c05e809b0132025c4fb8a2f0696049c12b80ef04062cfc5a74865817a1f244e089c312ce241c4e289ab135226fc4e98973145602344f987450ea601dc43889cd10ca277432287830f0e2e4c0fa8cd700b205d41f083330635335e15083dd19570e9441249dd811a27cc31c81cd00b21c1c17c879492ef02f404c809701c20d14093496b817a2a1c3e489c11386259c21681030132025c30285550c7a18fc07080a1039a049c4b58975868a1ae24b5c08d13e61e042738933139a21f406349498a4a2f5c338489194f629bc4488a8f0c9213d42a5809d012e01e402d8a2f00fa1f2461989c5137a101c4d589df1d42260c4a284550d3e155c21c821701c2006428b83fb0b7e056c49ec3bb0661224627a86050f9230cc4de840713be3a84655479799e22a0c49e8a7b0c9222442b286c50f2e179c53784f500f627dc03e805f0b823724547877d0c0a1d3c73c89491d4236742128a7f16421fcc628493d912215942a5809d012e28bc03e8e4091231e5c4ee88270d8a14bc41083a519e22a0c72385c10aca179c5378e77112225fc4be898113a6277c4e189731346240c66b896a912333c454186c50f2e2774413852f10420e9472385c10aca179c5378e77112224ec49e893f13a6270c4d58905134a335c4bb896b94f619242c48a631d4a0e0c3fe86ef0cde1e340fa82fb1a2e299a448ccf115061b143cb89dd104e14bc41083a51c8e17042b285e714de39dc75689c312ea22442c48a63039e18fc4b5896d12163a941c187fd0dde1c841a1831714f63b0e0fa8b929d5b209c27a809d012e241c66b8a7b0c921a642928527084e101c2c4845714c61f646da8ea499af241c41387210ffa0e0c75686ab0fb9224636287970aca17042f38a6f09ea149420386c50f2e14bc2b285e714de33c454189dd104e391c2c48a63039e22444ba809d012e335c213842b0aa2115c35586b714f6299c324840d066a356c34d8119043208c469a8eb98e0e19ba66bc52f0d8a33c45418797104e391c41085650bce29bc27a85c10d3219242938a7b0776335a752c1cf1d5a0f6c3ee83351bdf1adc53349dd8aca1e5c36285e714de2a3c678860515061d3c2e08809129313d404c809713c627744e189df127a25244b185270aaa18fc6f780bd020a03840938a629cef2a0c27a807b00fa29fc3bd87471b7a2a3c302880913c627744e189df127a25244b185550c7e16245318dbf820a36526dec827103933c63cb85651d1a20b453d8cf11ad233cc6de4cf18f2e20b43588cf09b7b29fc3cb86b11b7d1e5e6de85830f2d1f6e41587da8f2f1e5c54185651b7a152c737c6b11b55393667a8a7e8f2f1b146de850b151614bc4fb8a2f1cde39343a287470e9e391c53f8a8f0f2e209453583a507123ae44ea89d11386274c4ba8981120a3ab47528a7b0c921f1473b8b3f0a8a02bc1968ea1042e1a7a75fc2fb0f293ae6545852f1c9a391c3a78a8f0f2e29ac2e08c069c9b17045458dbd1cde389c53d86490e063934750840719d9393654587030c92170472686989d43027404b8dcc9cef101c2108a7b10b3192442c4e6f8b0636f2723c7450e9e20745474e418d56117422d84150871389e2c18ea49c13)) (q (ReplayFast.packedGroup 6 0x3ef65e48f8c9f733ee47ddc5ff0c0a2b727dccae90bf62bd27dbc2790dd13ed62e38af09f67189c31480149f63133c26c845a9f5f0e241ec4fad850e32027d5c4e509c62d1a7d4c449089a1eca7d3c1b502b93e962e38af49f471cec0358fa188461a427cfc2e305ce07ca7cec2871eaa1b9a7cdcf550dc93e6604484d50dda270c1444f9789b213542024f95808200f42b84f93953e3afc5484f9189b210e2431c65110c53e3e2e38aec9f1b0eac4064f839f063e2e58386f915fd3e265838b0d1f0f1d1c3634f85836a056a7c1cb071efa2bfa7c0cd0b14f53dfe32486f90cd93df6325866c9497292c58086f915f13dee26e86311ef302143be4f7789ba1df47bac0850c6539de016802b063518be33087c48c5718bc043862a94bf020c03f863294b71e6c3d186e494af14346fb4a5383720402527c7c503d60c5a525c6f30e062bda523c50b0a86150406e89c102b616f2521ca3f0bea150251fc5450316150251dc50f0f8928de03e80790c5927c629785e513e128ce07e832a945f0aa43734a2d81b604aa511c5c7126927b600b89ec941f019c0ad49ff8dca270c3a149f78dca270c3a184af096215224f8c5a50bd2270c03549ed81aa277e18d8319056e08524e9c47f080927362c189cb8d561f824e1c6e5055e1bb24ddc1cf066a0f824dcc1fb172526de32089a90f29007650d801c936b282c4da49ab940e26aa4ceca231339265650f899492db289c4b6495f942e257a4abc9fb12ad254e509895292a327fc4a8494d9406253249aca0f1269022e4fb808a925b27dc496492993ea24a201dc029007500c64f780309203007c480404980520122021c08f008501160478044808700cc021404580660112045c9f10115005600a808a8027004c04540118022022a00eca53003926d6521801c935728fc00e499d94b600724caca57003925b652f801c92bf293c00e4957946600724a9ca4b0039254651b801c929b28ec00e4935948e0072496ca2f003924a6516801c8103020400e407f80fe0072020c041003900fe01f801c807700ec00e403180620072480c9ed0039020e041801c807b00f400e405992020162004c901001123c648088f09177240445d48c592022312430c90110c1220e480888280ef257c03b484992be2122434c99d10d1212e4ce884a908b26744224913933a24d2488c99d125922b64dd88ac908326ec42048b7937622da444c9bb111121fe4dd887e90bf26ec42f48af939a22ba487c9cd132923d64e68928919f273446748b5939a22d243ec9cd10f923364e588cc917b272c45e48859396221246cc9c311b123b64e98e7687e3274c1f848a793a6229a475c9d312a523a64e988f4914b277c45248a193be2282473c9df12a1079648781e4834f243c0d3417b921e05ea44bc90f112d22c64b688b0914725b4451487592da21d246ec96d12ad236e4b6894c85ab26ac16a42a793560a9a3e0c9b90f8123664da87c091af26dc3e043f192220fc2458c91307e10c3e475830e915f239c18748ad91d20c3a455c8ed061d0b5646e82d49153236c16a42a791b20a9a453c8d7054d079645881e4914b22bc0f241a7915a069a451c8ab034d228645381a690ef22a40d3417b914a05ea43ac8a302f521b6450817a80ef21dc03b486990ea01da02cc86d00b1219e4338058909721a402c400990960022424c8490011211642280089083210400449778c9225da762c5191d89344628c8d109d9319247644f5b8cb23d6a737c5831cdd334e04d8cd2986f194461b4f1986a23c6217ec09305f9032601180c883ff00940ff41fd804a07f2075c03501d503a601a80e8843f00dc10f442f807210ba208c02708212e260138b88881f009c20740438042010a273c09509cd01160108044818f008c0634f738d5637c270ec5811c3935a64148d6899ab00bc66a4439808210e2278c09d09e1037e01580de860b026c182430981360c220e9c09903a5012601d804883ab02640ea4b8b85262e2a5bcc04116f1040601e8100860f026c18341d181320742114c03f045110960178424842b00b410a49c18942270266fc02f19bd3dc6101820d05153dbe23e85b69edb11f43754f6b874a31725d1ce35101526ce4e989b317453da623e86e49ecf1ec426887b89ecb11f426f498f9356263a4e8c9d10f993d8e02381309ec31b6c2de4f5f8c1e2b3a4c5c9d313153d7620f86929eb71c8c37284a10d1527464e889be9eb306d41bd4f5789fe2b327aac71d0e3e01aa7a9cb310ff93d4613f837890df21bc03b4f4f8e9e1e4a7a6c2af05153d2e27086429e9306fc3224f478c162032435c05912be21aa7a2c60f1e8713fc2a94f418f7619b279fc6ef0d213cf637987e89e77171c5674f3985da09824d4c9a9135625a279bcd9d1e6b319c71f4f338bb61f9a798c74f15a93cbe3248ad091fb23f403b483d907a002248dc95f12353cb62e085b69dd73bac3214f2b8b8e38fa48cc9bb12313ca614283789e4f0e0c1bc4f259266245e4e689169e471bc45694f21808e049a77bc7031ded3c7e0f683789e3b196432e828b06f13c6e60989589e33011c2c4812e9e2f171c3f349d193a627443f44f1585560de2789c74510493c463028e069e1f0b7c1c04f0d8bfe361a785c4e716672ccc03b4f09850e0de2783c4150d153c163798ad29e0319bc3c6869b03ea) (q (ReplayFast.packedGroup 6 0x1fa410b849902f20a848c287c9150a462e1a18328a30b00e48c251898e9e2c9440484c50072202c4be81a50c921c0c881878b10f224948c4866d16ae275c31a87e6a31313141f28605085d2c963a786490e06278c4f089e51a6637a45fa8e99172619b463c8c69164a1f9c3f491030542076424c8179230f21ac45c81fca30b20fc8c1497d8e9e1c0c16782c518d225f43c65183898a46060d28b28981b150c2a2818d18192d163288b44a2ff107488b517d8026005401e517b8c2631f28bcc02b005e15228bbc61718f945d62038540a2e7184c404517189ee26cc5f0516f89ee166a8afd15f13ad45b60708daf89ea36ba8b5cd33172545a64e788e70b3132b63e584f51959459e5ed87c0a2cb34a463f8d9ca2c7101c05e8528a2c32d5c46b515f9d321e2a881c095220545763ab880a97ff1cd45ff515b8cb21c84016802f0d21456601c80350aad455e3a4880aa2ab13dc4d9515380b224da8a8c4991679453e2e58524a29b1f2c4de914b979240d28a4c6990f76154a8a3c335218d451611783d8846f0f6c11b83dca27f44fc8a08d092287176c38487e6a28317741c687eaa27f0e2c38587e89b7f32747028dbf209d2c966348703164a2e4a89ec9e313ce44ee7028c9d1cb636547f4904ea273387c3f351378b82366289ac3352267073c1ef513183be1a7a897c7070f1944b632a82190d3544ae3e68c25984a26f2894c5ff204d33362c186ab08423334347512790be219a892c3a707522caa891c8571375448631e81990c89447e272849b0f15447627b8524a23707340bb863ea233108488bc5090aee150288ac57b0a85444e28585e70a85444628585e72125443e2c489caa21b12842de510b8d561a32884c6b10fc1441e284850b1f714416280855285ef0bdc385878ca207024c3c95101993a156a87fc0951f5543f6386870f107d43ee1a488c6a1f3038482750f789ea154a70dc0f70b02386a87ac6e521e71fcc2db50f191ce258a877c647174143b626684f0a1d73e142de50e997722bf2873c5832125436e86d85b6a1cb1c6434550e38a321f1286fc5c921bd4386581864b15f5353e1c18d4ea1bf04e42cd50dd8eb22c1286dc1b50b79436632184950c7d435e1138328a1ab23a448250d3a03e29c2868d01f1531433e327864d093a2cf2866c7211001432e3908690a1931f344e28b610d41431e1d590c281a7034c0c750c586ce0dac1868144a17335ec85c89e0a1870e246ba50c18bae301a85fc1fb0e1e2e4a85ec5d71d5142ee4df90b997ea301a7decfbd139d3cee2eb8f3aa16f14242a250b5830e04c2514c469125e01645148008a167122c31e50b18336029c0a250af8b824252856c4210a8942ae0d28603165142a60098950a14f004c4ca50a589ce190a851c7cd14a942864ec8e5b0c7d02ae2ac8553015603a284fc0a10a06155284ec7591605426e011802110a6045a84cc1df06d9425e2108692a12b10842a3509388421502848c503014e1552847c1970c7d307e30b8c1ea11b131c2a94c9f8c2e327c63e50598c124162840c86f21022ca2845c40d168d4226062811aa10f1ffc3fe8737169942164378b29206e41e44d88525081a102c68480c31079420e0fd886f165240dc84190791361420e06280c121033424204883ca0ff23d4594507d8c9e193441e507b8c0a413a83cc4f909f620f283bc6590d1941d64378b291cfa21046849037081141ce0f68288a0e314442c0901c97d303845f4506f89ea2ba2836cb37101941ae23e86eca0d3023c0498242a0cf04cc2dc5065858e0b4411d43eb87d623b2831c86f1652342481b840d0a59102627c84090a49418635387b0a0bf144482ec0f720b715fc2b75059928218f270eca631c3a29ca82bc64b15c141562be845ca0a713e432b88d8a0a3198413e86e6a09f13d42aa504d838e0f6a80cc5d92031412e27a88d8a0930054008803ea08f1b2424886cea08b19643928690a0871c14272878aa083192c37d86c89db31ffc3fd8ed90b7140fe26a89c09db7179c3ff87fb0576142c49d8edb207a06240358b6f0b7a02c47c2503d8a16179c2c18542a0771d8440550398926191281bc5d90baa20fa81ac74f1d0940ce7028524a06312dc234502f89f213ec5a1502d8afa1f7a815c759101540a62838840a04f0eac19b8c20a04b1c4c02c8998a0471ac458650218e8e364280fc5090af6407607b856ea037086c10c8b2aa033073431f5017838a40564378914a0270bec1ec501181ee0caa807c2fb137540365b089e51d09402e4938d08995b32b44de50099cb618f2803c4f5174d40160c685f2a0072ea440450018b86149a7ffc85713d13ff63558bac9ff721fc44e4ba78ca21d645d34ff98eb23a2a7fbc4210d213fd63ac8ae09fe72cdc7c64ff191da330a7f7c65115ed3fb63ac8af69fd70ecc1d88b469fd3041431f42a783f60e1417a8269054d3f9e2c38c869fcb03841954fe382822cf27f0c83d110e03a27efc87f10cd3f7604a80910c853f6e56f85fb15d529de53b80150022004c49a4fd98822002448e4fd7922a22140744fd58c92377a7e9c8e7131233843644fc39f86050a153c6fd054d3f4637e89b89f9f17547e6c40d0a493f2e420892a9f8b1f247e289be9f9317ec55e4fc7959e17ec5664fc58c9223b27e1c89b16513f0627f85549f7f18fc62585d5168d) (ReplayFast.packedGroup 6 0x184017802b005a4a9a93eca031276284c3248e77001e00340058343254a265418587c9137e23b427b927ca54b280c49d8a130c9239dc935806300c200bc015800f001a002c0168343068226544ab87c9137a272442b92a513564a9e2848547063a17041d187f71baa073c6bb85f907b64a9c51352a39276284c3248e77001e00340058343132a1f244df8c45172626e433681f724aa4aa49518a26a55324ec509800f001a002c73b8343132a1f244e48857137a0d044ab864924d600bc015802d13a2267418e92a5135614242a385c10fee37540e785f907b64a9e1d28820a54b24ec50989f513de007c27b840d0816377c186884110ce173c09c81c9018a05ea951c00f001a002c73b83432252265294ec00b001e003449a8951253a0e941dd9291144e12d473b893b142627d44f7800f001a007c0058343249626544ce87c9137e26f45fa8bc9101a202c30a8765165221bc950870f0e1a34241c885d30fd54a8649d8a130f9226fc5fa8c450c9249ac4fa801f13a226e433687e70722126441f529d80160184936815d25394a7e27b9000a53b002c007800d1cee0d0c9258995133a1f244df8bf5253a0dea787cf0f04514a761c18a230fd549b6006808501fe49b294dc61510194a6607f8330a4fb49f44d5529785ce207a91bc22905ce48da94ac8470fd54a2e27f928aa527138422b529187720edc045528f876e2092657c0e1195d4a363e689bd17922562945c60f0aa94a261148328a50f0cac19686b7143d4a166f48c689927038464952838c921a6a940c3af168d49fe307880ca4fb14242bb8d16a4f720a4410527989fe49de2fd8554a4eb175c6d152738b6e49be26e86e4a4c71dcc3118824a3d7065c0cc880ca2b720943cd8820943f0b94114493b9276287c69bc02b005a34da7d5c3d90fd2285e5fa89049277003c006800b24c62544935802f005600b449d801d05f61f2c4e289c91d322d8442b915b0dde1a443238659142e1d1c37b87930d36086c8dd8fab07c1456e007800d0016498c4a8926b0f96271474c89bf17ea24ec00e82fb24aa1e343a3895f22b647aa49dc00f001a002c935802f005600b449d86910dde1cac4ce87cb137e2fd48dd87e89277196450b87c30c8e003c006800b24c649ac4fa89ef005e00ac00f802d0fa226fc4e289bd13922fd45b08bc910ae0c6c18e83410706255c49d8a270eb2202c4048d631d0a0ebc1d684c5129a21bc925899d13a21fac38086ff0b8234242a385e1140d24ee1c187c324d649cc49d926ea4e70e0c938c3a51ae949be006881f104247843b881b924db08a4198493b801e00340058829133a24ec3f5526b866639da934c78d24cf32fc4d352658e8e1e32931c02b005a498619f831aa4bf22fc10f525d8d5e1a4a92dc2cf05860f6292cc33f0651432e32c90caa4af19243365255805600b48dd5253839e3754928c6450976139a927c78907c149361c18d74a49700ac016924987320c72923c5cd0fd53f7e7ef80c6a48b13dc2e68526a4870ef41bc524185360f6291fc38306f548f63b48836a16f15ec85b523b850a0e0291cc4c50d3148de16f86e6a46b0a141de8380a4671d94409523185160dfa917c7cd18620f6a867c9f513de007c6d18675219e19c2916c2e3070148ae38187f0a4531ac48e7522787063942912c75f10dd488e24c87e6a443028c0a1521f85be0a2a90ec7cd243736ec2ab520d801e0034005920d14454866017802b242f179c90ac50b0a8d484e2ff880d2423166c1d2813306f523e642588f8a41f177c3f3520d801e003400585d71276142c4d5520b898648261f38466a40f37441bd508f8c0e423a902c38313a1303e60787caa4070ccc12b4fab93ea27bc00f81cd038e3eaa900c3a523ff17e44124f4787663d1a8fec3df02e20f6224ac493092a368a8fdd1f907b605cc0b78d94a3f305e40ba8d94a3ef1d543048808a3eb0e243f451f399ca1fa28f8c2850dcd24ee007800d001617042eb893b135547be5fa87e717aa23b43338524a3db072c32251eb8fd226728f4c7c91329479e0dd81b506f947962fc904ea3c7073c1ed8907186a35728f0c7710ede022a8efd02f116607f2326c64d0c9e2d0a8eec2fb0475476e3a78ee89c87390c4d241ab826204b40d581d0a1db1164876845ca3b3160c68b51d793b2396c6e051d58d3e039480d51d38bf220828e8c7030039473e4be801ca39b10342058b3ca397377c4e751c989aa16f28e3c1af03a14716387838f0fe1470e392872300d547061a791bf81b60c628dec06700ca1d021ebc2f105a641941eb81f523770e0c18e51b98aae46de74f869ea36b1ac422e51b387fa46c62668438a35f10ac2168b2aa35b0e7c1d0806a972b1ff43fd839f07422e5265ac7fd0ff61a340c68cb4a3570fcc21c51a992fe1a6a8d3c18106fd46961bd82ad0701468e3c58bbf977e1f2a8d0c2c903be09c28cfc37b06fe0b847a6519d84221a328cdc6470f8645d43365199988a26928cbc39103920f8271ac80f1c6a36428cac34317360ca405783b90201464e1dd8378a32312342075161a2c219b28c7c3c3020146364059189842e3a9a592c70f0fd125f638186490e9e2c94405897d0d3225fc6f48bf5134e1fa41e4878c92fb1d3c592880b12fa0e9440486490e0646244d389a51a6637a461a8bf5172619b463c8c690fce))))) (q (q (q (ReplayFast.packedGroup 6 0x215c6cc83da9a17101c3e689c71cb630fc4de8c9b138a2d8460289bf188a073c28e8a2b011a01ec03c89f300fa151c05e8115023603940718d0b14ee13fc2fd8ecf1baa441424c85c9081e247443089f50089342e20385410a8e342c0e787cd138e30fc05e811501c626f464d851d145627cc93685f91baa1264882840f122a2d0c0eb80d514ae24b2882c3e5220949b666e85b70a8e150468580b108fe18bc496515180f601e403e84f30a16154c2fd8a768aa3101c3e889c910ae073c68e89c71cb626f464d851d1456023403d807913e601f41f28551017a151c287850d0a1624b453b81d70bf6374c84f911b22a115461f287d1138e30fc0e78a2b13e6045408d855101c6374c24c840f122a24745a1886103ee0112935c407222d49563778785249720045cac38307c1002e0058b94a35b002c8d6517d801645f25ffc00b17fd470e00591c29ea7002c7a94cb5801632d2606c00b18193b660058ed8a10f002c8435049801641227d1c00b1f453e760058f9c9f5b002c7d640818016020252fc00b14bd3e6e0058f9a93e3002c4f8407f801601fa01ec00b0079020e0058082807f002c01f4f9580163e52020c00b00813b4e0058ed28e77002c39d4c81801632027aac00b1ea93ab60058eac99b7002c66d4c438016310a5a6c00b16992dce0058b72970b002c5c2406b801601aa5a4c00b16912cc60058b309697002c5a552198c1e2022906c64b1fe147a64df8c4524ad478e2c28128a3c3128424051d985660c1a8c0c33923c545e60bf815aa247108c2a350fd966e318a845c9e3186a47a2832c2ab051130be1d28c2e9f8b1ccc3fe4f498302057277fc4bb230139de27b85ff174d345e0058a13132a24b459883a11a2e1f444e488570e360074005803f007a2f74198832d12a20e941a082fb1a6f44d44ab4d1786660ce418c80d712ad289e27b8fc49427002c01f803d1735282e18c831d069a0852503c619075e20424fdc6050c7927d6324879d07ae27bc4fa43d7972626e41eb49f5a0362ca411d829f107d27be10d90650d3524ee0728555033204523cec1fb07af07dc59e408b8c1e308a031ca1f0655018607f832a805f20a440f402d85ea26ea015c1b1020100a60d8815c801739dc19f800a803f13fc2fd8552801739dc1a1800a801f085c006c0e10661002e3ce84f31276284c007800d001625443248061141626543e489c516c226f464d8bab1392215c4e38c3f137e2f54622926b005600b400f85fb0c0e24d42858a072116255c0e78063063a15441c18115023226ec06280c10115007e3ce84f31276284c007800d001619240308a0b132a1f244e28b61137a326c5d589c910ae271c72d8c0524d600bc01580290aa61554213842b01c2289c4d5850b126a007c4fd858522f2115409485c109c23d2200fc93b1426003c006800b132a254432489f513de00ac00f81cf1baa039407185c90b8a406c34d8a0307ae2d1a513c00f001600344ca87c9137a326c0308a0b0f3a13cc2a98427138e396c01780290a3a422c4ab858b039e3d2c22a479d80c2282c007800d001600bc0148d170a3a13d469b89950f9226f44e38c9b1cb6422c4ab858b039e1e742a98eff0c851e76007800b001a24ec0308a0b1a2e34dc4ca908b12ae14742c5802f005217e430285fb144e018c213845508b21ae43d5879d1039345e007800d001626ac8ec800b001e00344d58061141639dc4ca87c9137e271c4e48bf51cb6215c68b8935243226741a0800f001a002c4ca895124d627d44f7802b005a255c0e7920d0c8a0c746ea8c0709760e0c302860713760f6c17888fd91fa0ed268bc00f001a002c4ca802f005617ec68b858512ae211c6ea50cf81ca1844827508b868239da501c2f503f608ea045c93b142627d44f7801f05ea0bc411c908b219d018e0308a0b09ea24ec509800f001a002c4a886490f9227145b089bd19362eac4df8c45138e49ac4fa89ef003e155c764869901ca038c10d901b1652102c45888f50cda124435e846a80c3018c5138a0300c21d943b18e771276284c4fa89ef001e003400f800b06860d04925899512ae26743e481cf137e271c5fa8e5b241a375432287e7238a1fac305849707222d1a030c063144e39dc007800d001601842fc83431c0e2652030ca0300c2144473b808b25220c8c50dc4350ae9022e0318a27140624ec509800f001a002c4a886491cee49ac4fa89ef003e022c04482290662038407b8957039e0d0c9258995133a1f244e289bd138e27245b08bc9187e215c34d86991016202408c821b230608d4950919721f9022e9368063144e280c030893b1426003c006800b12a2192473b926b13ea27bc00f808b057e417c4ab81cf0686492c4ca899d0f9227144de89c713922d845e48c3f10ae1a6c34c880b1012085c8c1833125420384387870d023220fc11a91969407003c006800b1cee49ac5018343068226544ab87c91392215c50d8063144d286e92a8d7680c749ac92a800f001a002c73b8061068626541a089570f92272442b861f001e00340058951039e26ec1ed82fb074a286c93691e11049018692a800f001a002c4a88935253a280c9518e7706860d04030899512ae0a7c3e4912313910186007800d001624d494e927d1cee49ac1a18341132a255c3e489c910ae018450384f70b8630ca030ca0300c6) (ReplayFast.packedGroup 6 0x34b4545930b8bae3822983d3070da229ec32c8a7f0d56027404b865b00fa248c2be843908ae19f49438a830e8e3a1c340840714e61e5c3e190e714de13d42c48a6300be120c04d807b00f216dc53b85c31c122a2c6de87fb10022a3c3eb8383101209844f48a672613215c8074e098de63822983c9230afa29cc02f807d0da229ec32c865b09061e5c3e1807b00f24c162fc85fb25d94c0e5fa92fb8b9a1f9a943c09d013601ec03e87b30f7220ac3bf46d19246160c3688a830cca248c04e809700be4bfc2be86b125f537fe3028a8e8da31e046ff86d115161c0c4be8a8f14e61994491809d012e017c2c192ff250e4bee6b383ff08ad4a1e491858314de175c2c48a630f2e1f0c03d807900fa1f643e993031b8a17e42fd881d14ee1dec758c6dd0b6d1b466ff87810cca1e5c3e1807900ba01f402f8eb10ff61cf436b86d10cc2197c68b92fb151e36f41a1862d0fba16f405a9286a5f71e5c75887ff073229ac3fd86ef0136025c3a78e8513c627946f48e9918d2364410b8a670d6e0d3412f4eb19bfe29cc3328923013a025c02f87d3104e2a3c3028c2313c637a463984270b064bfc22b4dff8afa248e3e18797124629bc2a083f90a8637fc74bc6611c0303544964dff9d6229ec7008a830f861e5c4918a6f0a82101c6288a7f0de21d1c6ff8a8f104e2a2c7bf8c45134a36446158a669bff380454187471d6229ec3788797013a025c97e8d9d13c627946f48e991d2e36442138dfe9d631f0c3cb892321ce29ba700c7c30f2e248c537854118a2027404d807b00fa20ac7588a7b0cb219e433e8e009d63017c3e18797124629bc2a083f90cca1ac4628882b105a150c04e809b00f6017403e80d5125a19843a08e00930f285c1ed4923813a025c02f851d130e4bfc49191b5150534be2eb8e3e92474bec02f851d130e4bfc53d8c510f2e027404b805d08ba11543ea86b7084e0ffc5338eb1151e209c54585d7260624144bf89a512463afc3a384e514fe19844968215260a2d5c4eb8d2f0fe14c1604f8a6714f6191c515808d13e619b420583d713be0e44066900f14c54c0e3238c4517ea19bc3f8930183ea34ba758d2fd1d622d844f28c22a5ff0fe42124eb1813a025c7588454a5fb1f0c03d807900fa017c2fc860514e615b42b785ff19f20ffc53b84830b72198405a892ca5f7261c53d851d18a21e5c3e1807b00f201f402f87030de22a2c53f88270cc2197c547892d084a1d3c7508c7316c227947428a6b101217e42ff8b5b14ed33e63e18cf8930f1964628809d0136025c03d807d130e2a0c41586a50efe1ecc33e91b4a5f329ac877c1590b79261e32c8a7f130e2a2c3558747013a025c2eb8e3f13aa116c6f490ee930f314435587e10cb229fc32d87970c8e027404b807d104e2a3c1a38a6705f6117422d867d084e10e44008d630a960e0c4c3885713763872725c09d01361bbc37c8e4aa5ef1da453f4cf39c8229cc7468cf314f54bc66228946a5d7295c3e2850f12594ba604c8097068204ba187c845061d45d637787b2962b027404b86050f9226f45e48c9b162a45d453784f50aa6109c22d86a718462a0a58aca7b162a170443292e7151545d62a58dab0d4e10845418ea10e9e452258ac6050f9226f464d89bf17aa152c402807d00f218cc58a8a6325e24b9404c809709e645442aa8ea101c214dc8f14b1594f61f244de8c9b137e2f54402854b00f201f431992f125d24bac8ba87c9138e396c4de8bc9137e311461a86491456023403d807913e601f433686710dde0a8c9798a77162a2a2c4ac897d19ee1c348bb876525eb016441f8937165247ac8524b1580ba017c4008cdd07322c52979c7c9137a326c5e489bf0c9228ac04689f309fe49fc9458e8b11da154c16980e501c607748d752f180f601e403e805f14de13d42a98ea1080e109466f852507ee4bbe2e192ed8b6e29da975c54325d31f244de8c9b179228ac046807b00f227cc03e84f30a1e142c28691510aaa24b453b80e501c6075c93f8e8b05a646ba973c605145602344f987c9137e26f44e38c3517ea2f2472d8cf70fce25648bb8c630e1e1c343b2908f168d4b9606d8542a5c7116c8d5845ca5c310e41ff83fb0dc94b7e2038ea0a5bb1c8c20c86e509b6101296dc39906f14b6637886c680c7018c19652d78032037a86ad0d506cd4b5614386eaa59b0c6c18b818925994b4e18b92d1872a0e5c03552cf8cba0c6c18b868d0d1e062425792cd857601aa965c28506f20ba437352c9858a45728eacb97193645242a985590ec61eec280850323a945265cb8c9b22914b1e1a6834f00914b160248456a58723744f352bf8a124afa960c65d0d214afe2bc8540a57b12c40c6806aa053141481444c391d616648b7880d09860674051816905a621a473e8b29113e210483e814325770c2c4764fc387361ff20b6c5a10b3206740b68fc2a5731ffc3fd839d18854ade59883a10ffd4ad667f87eb256718dc91752b190162f448f582c716514abe01380250ce94ab64fc8a6110d51c4602c89990e214aae3e58b631a514aa606a80dd02b9472628591c919b94a9e6308d94922311a4488889ea54b02dc52952a394c6004c00a801112ad4a8627285d513f54a76194832d036e04028d9c45d23661162948c82114a60cc293ec31b01663ab2936c66510ca0ce40e787d11392)) (q (ReplayFast.packedGroup 6 0x10ac2f38a6f1b461abc88f841114ce24548968b428a5f14bc3578a66964f070c1ed452f821e2a2c33b88010706191c3688a871cae1f244e28b610cb229fc3a3869b042e1a64483865d0cb624b404f8a2b011a27cc896821b05f60cdc1f083d9032e0e948d7833101fa29ca087c10f0d8a1b44543852f0b8201f402f8b2714f6196432d865d125a34445358cc7a1761f22593c6d1150e043c2b285c125ce1f2454789bf17ea2c9c3f34be182b20dfa593c10f0b821c0c5418eab1c95043e3688a8719961f0c593810f14de15046638a7b07f2101c5f0864725f1331e3e19092821f2f8405e810f0da22a1c3e1807b00f201f402f8dad0cb2196c24185b714ee331c9224e13998e149a6d6c6d1150e175c28e8a7b197e27547ef87e697c32c9c3688a870f86191c2a18a6f0bae36b45318be106660cec533831906360e0c0fa821114f61fac71e89d514fe34cc704c6f90cdd2f866d68a63021e2c9c3e1854314de175c3688a8700f601e403e805f17c229cc27a87cd137e2f545fa85251c9a425470986591c12120c9764e13964e384c84ac407013a025c1ff845497c31b445438be1021e2c9c3e1856d07fe15bc6d68a630a8629bc2eb807b00f201f45fa8e4d125a02d42dc8a771c121f9c53d8fdf8df238f453f4dad821e026459387c30a8629bc2eb86d1150e025c09881290666038407787cd137e2fd46d68a730ada0ffc4968e4d8cba19847268a7a9b5b1b4454387cd137e2f5427a921d25be368a593c10f0f8601ec03c807d00be2c9c32c865b0cba120c49685b714ee4c3c5398dad14c63f7c53780cf21293f7e53184ff0cb61974496809f0cb229fc3688a87011a27cc2e680cd261a1f344d889bf17aa2fd46d192470fce126c8fc87011fbd4c4643f80c6a61b026404b833301de049a6d6cb270da22a1c04d8097261a01e403d807d0f86043c02f8b270cb2196c24185b714ee19744968e0914de10846d6530f80f201ec03e87c3021e017c59386590cb6120c2db8a770afe298c9878e090aee29ba987c6d1150e026c04b930d86660cec533928784221abc1304e0989ee173432c8a7f0da22a1c323809d01361f344d889bf138a02f45ea8bf516c2149492387e71c7e126c1c182a50dde2a0c18e867b04221ecc5338745225a1a641f28d349a731c343f34b2794f61b445438b270f9226f45e489bf17aa311432f8661125a1f0c323809d0136382471e8547080e19b422685770dde1c0c5398a830f661d143b48d389c7b197c3308e13925a29ec3688a870f9226fc5ea8e0917ea043c3f1807b00f2017402d807d00be29bc97f8e13042a38f275bc7031505384e3688a870f9226fc5ea8e0917ea043c3f1807b00f2017402d807d1c2607d471ec31d07060e8c71e924714ed38f63e18b5a9c271b4454387c9138a2d844df8c450c8e027404d8097184e358454186ef0d6a115c6cf87b29c13043c3e1807b00f201f405e80b101aa16e4537924514ed34b607e8574964f29ec3688a870c8e29fc27e86f91ac1043e3688a87021e2a3c5938a7b0bf21f8c04e809b12fa1f2454189bf137a31145fa8bc91012203463e87450eb229fc71783a50c8e28ac04689f30dde1b643f387e90cda19bc1c18179054212641bc8feb14d52c9e3688a87151e17e470385618cb23ada0b7c7c90bae2c9a087c10f0fc6017c02e816f0ac21d0432f8661125a1b445438a7b0dde191c3e489bf188a2fd433687e7080e38f22b0c09d012e196c353867d08ae11742b08f9082df017402f873f0cb21d0a087ce09021e2a0c69687c30d4e05bc2eb8a6f1c0315042a38f810cc2197c700416f8da22a1c704810f150634b435a8a670d4e29ec2fc87c302de29bc2a085851c2505be3688a870bf2191c046807b00f227cc03e87c9137e27144de89c7188a2f545b08c9b1cb642fc31e863f250e29dc30f8a7309ea365424a8bab02de454e8a984e6a50f1b4454387c9138e396c31e89bf11d62fd461a808d13e613dc3f38cf71866166424d883f096e248e49984e6821f1b4454387c3021e150453785d71245395e3688cbf150d248e6728e3f14fe196472b410f80fa017c087928714f6196432d865d0906248c49652878da22a1c38187c9137e31145fa88950cc2197c49687e71c7b1f0c2eb8a6f1b5b03542a3410f8bf21b44543807b00f201f488b861f0afe29bc53b8a630bae36b453d87030fce27544ec8e05186a396c92287d1021e18fa6d6c5d70da22a1c32c8dac9c1301ec03c807d00be101c71e861f14ee171c9438a83261a15dc53792ff09ee19647048a7ea61b171c20386d1150e191c6768a7b0cf23a54537930789ee30ca676c70319d94a1e71e807900f601f430f8a770b8e0fe420387c300be34b433c8a7b25fe15dc21f85430ae202bc496866114fe1be46758f7e9c7b0fe420386d1150e1f0c323805f1c7a29ec97f9287150634b422685430f9226fc62292f98cda1be474b8a7ea50f1b4454384070c8e1c0c67d4e3d87f201f432c865d0cf227044968d2d1506248e04f865914fe29cc2fc87c300f201f4316892325f134b604e809b0f6620543dc49238da22a1c3238a2b011a27cc3a386f30f9226fc4de8bf51316452489f86c9085609bc5a146d18f86027404b807d0f2e248c3688a7b0cb2196c53f90e70afa1aac5378a73087213d422b84070cfa4a1c54193071c7a) (q (ReplayFast.packedGroup 6 0x2a1c2bf8a631a222a0c6b98a8f100e0ce46ba4d118aca29bc2978a7b011a27cc3c18707206e47b441f425b8a5e29ec3688a870f9227145b089bf17aa31142fc89770a961f0c3238a2b013a026c04680e1034615bc2ba842707fe111434c869f0afe1d1426482d114c639f4444825b1ac21bbc3d980eb1506027c44a86611259096e10b856514de1b44543852f14f628ac04d8097011a27cc0fa81d904b6299c19d908292ef01f461d852f14f61b44543856514de29cc3e489bd193626fc62284f500be4bfc0878a8b10ca1f0c04e809700f601e422b845512ee03842aa85f91a222a0c44a86611a36197c4968a77016a16e268dc56514de13d493b4d118a5e29ec3688a870f9226fc622810f1516219468887fb0dde1c6c6c04d11905237fa682c52f14f6191c03d821703de1a6c11487450d6a0c9c541882518d22a3a61dc3ff087125de2978a7b0da22a1c3e489bf188a026404b897706660cb419581ef143e1ad454188950cbe24b419c8d0514c525de2978a7b0da22a1c2b28a6f14e61f244e48857138a2d844df8bd5021e2a2c4328647011a27cc4bb8c3b0dde20041c18d2523f60f6414f8d111b4633e424e84fd10ce016435d88b713321c4c36282fb0d3607640fe4d119876043c545852f10ca1bbc40083830da22a1c2b28a6f14e61f244e48857073229ac69283d9053e26fc5ea91fb0c8e13d4688830d11d934462b28a6f0a5e29ec205840d021e2a2c43286ef10020e6453586d1150e29cc3e489bf09ea191c515808d13e6219c95d88409a0b03340934cfb853e0f6261dc52f14f61b4454387c91392215c4df8bd5188a191c3368b93066214bc53d84fd0cc2197c496809f03ea1594537840b081a29cc515808d13e60e9461d8a6723f61e7261dc09b012e346a4bbc6470a5e29ec3688a870aca29bc3e489c516c213d44de8c9b1756272442b89c7187e26fc5ea8c4500f6085c0f7869b04521ad4124824f15060cac44a8753074a197c496831b0aca29bc8fd84f5145602344f980bd1b2a14a424c80cd062e298c1c1893b1d060f62362c6ef0f0a20041c183d88acb14bc0878a8b10ca1f0c2b283f90d8a150c74b8976948f0cc4127832a92ef29fc362852f0aca101c53d809d012e33ec5398a4708b6109c61d8a830e8e1bc44bb4c3b8da22a1c362809d012e116c2138c3b16c227147354c3b821e2a2c323809d0136358c34c8a8f0e8a20a43db4a4799f629cc53f87c3021e2a2c29788650d8a150c2b283f9080e1b44543843f173a15b4057892d03d607bc68886b514ce291c5ab89c50f960cec61d4a478d8a1594203852f14f6043c54588650c8e01e403e866d0dde20046b986310732291a67dca7f0d8a15941fc84070da22a1c2978a7b021e2a2c4328647162a2a3c682866303d607bc6888d730dde33ea688c52f14f61b44543809b012e2a0c35c920325553416362854b1b551b162978565080e1b445438a7b0c8e1b1427e8cf98f922d8c33846c58da22a1c29785650aee29cc2c28a63089a101c53d810f151621943e18647013a026c03d807900fa1f244df89bd188a2f2433686710dde1b1454786330c0a308c9798a8314ee3ac43d946c5821e2a2c297886514f61b445438565080e191c3e489bf188a19b43778801070619c40fa89c910ae27145b0858514c6113404d80971ad22a0c19c81cf24aa0f8434d82fb042e341233ed117087115960878a8b0a5e21943e18e008ac3179c362452f80be01f432c865b09061f0c04e809700f601e42b285c10a5e16dc53b85610cfa10e422b84210b8629ba33ec65914fe043c54585611b5a2a0c3a3807900f601f43e1805f0cb6120c2b285c10a5e16dc53b86d1150e191c04e80970b8629bc6c187cb138a33e45b088010d3219f46c9452f8aca170472b89e30a5e196c03e8d11087215942e086d100be1964241865d125a1f0c04e8099012e01e422b845b084218b42c585bd016202d46eb4d118bf215942e08e5713c6269c3688a870cb229fc0878a8b0c8e026c04b807b00f201f42b08dad15061d1c6118a8f0c3e29dc2e18a6f1b061f2c4e28b610d36085c67c88010dde19fc3c6825b1cf533e632386d1150e196453f810f151636b454187470f9627145b0869b042e15942e08e57134e241c1c18cf914ce3a6c17d863b07c133e63e1809b012e097c12d86810626151a2b0c5650b82395c4f1852f8cee15842978a828acb395c4f1810f151619646888dad150638f42b28cf9151e29cc3688a87013a025c03d807900fa39342fc861f1baa29dc531857f1d2a11745378407260d393671e8a730cb229fc0878a8b1a2236b454187470da22a1c32e865b125a1f0c3238e4d0ada15bc21380f10d32298c5b089c51ab9393672b89e3021e2a2c32c8d111b5a2a0c71e856519f22a3c7438825074a29cc53f8747120e1b445438647013a025c2bf87c914c6271419c81cf16c20f6c34c8383084e200433e845699f3017c03e86590cb6120c53f8cf91b3938f632d807d0a9610e468886d1150e027404b87c9137e2f5422b84070842368c5374dad813a026c03d807d0e561ecc3dc88290efd344668886a71505158602f807d0cb2196c241810f151635cc5478cf90ac22022688c6d1150e395c3e489c516c226fc5ea89a70cba196c496809f0cb229fc332810f1516191c51589f30e8e1a6429785650d8a) (ReplayFast.packedGroup 6 0x4b7c4f189e7193a396c7ef92e7991e41ea96fc10f0f8a01ec03c807d12b24a7e539851125bd3f7e5398e1d039e4a7a6d9cfdf1b654b7e53b92bb8bfe20226d9c10f0f8a01e4285850f0a1a36cc496838103da0ca4198834902013ace2858a769b57192462e8a87257629cc302881113c627a464e8de910ae1a6c10b8a7325be29bc7378583150636ac35b8a6705f644d475952dfa0f603845cd52bb98ba2a1c2a58e1d039e202c4f38e5b1a4a4a7e03d807900fa14442848a7714de17fc2e1863ea4ef1be43258d3b260219ba92fc1e70429493e3838d08a43b278c64e904e9d771d3c541882d1d75480e85d87c497471d245d18d90a3db0e0c1c48f0914d542ee28c85171259425604e809b0f6e1ecc38d8830a11b1c6c3fd508382e60f6a7efc5091a493efe0ac8cdc9d63005c0ad4eab901a3a5e0d085549d2b0e442f087ea9d070bcc7414e938e160be43c64e8789ea30ca73dc5990fce39ae22f86ef0dc9395e19b87ce9c9b47bc2084e3d83da0e02706c5170f8938061c7870b13a137fe07286190aa9375e38587e9053a1e326d6c4c92119307e64d8bc9183d2d6e28c8b5a9b27082c18e4d83875a1d944054c258f92183c6124d81880e1a2a696c9e313c238145fa852519731f9c2038cb884b711fc12d4d25821e1f1268dd303137d34461c783d89a0b12ec264878a92ef1d24742495d88fe16da439ce0d07b11b4617d83e08acb1944364452f8e9e317212dc1d71259043e0878a8b0a5e21943688a8704b61f244e389c91cb6215c4ae8a8f0aca1bbc4008d7307062a0c4398a63039e0ce44ba487390e615fc4bb4975a49e190a2b2c52f14f61b44543856514de21cc3e489c910ae271c72d8c3f137e311412d89770c8e28ac04689f30cda2e4c206840b09fa15fc330865f14c624b404f9019039e0ce46ea83d71a3a148c433811b10be01124aec52f14f61b44543856514de21cc3e4825b1392215c4e38e5b187e26fc62289770c8e28ac04689f3203215fc53181cf067237542ea895d0cda2e4c205852309fa347408d86610cbe219c496885f013e0f5c022495d8da22a1c4398977021e2a2c29788650aca29bc3e489bd1792096c4e38e5b203215fc5318339039e272442b8a2b011a27cc377880107060f6c1f083ad075e0a7c7df495b863602bc75648738da22a1c2b2852f0f92272442b89c516c221cc4bb805f25fe043c54588650c8e027404b8455084e15ac34f821712b620044ae832d14c60e0c19981cf1a4a0f6a4aec099012e04bc189812892b7191c29786d1150e15943e489c516c2017c97f809d012e1154213869f0d3221cc4bb856b07fe11740878a8b0132256c531812f02522574331871b12e925760878a8b0a5e219402e805f0cc21cf418987a30ffd256e2978a7b0da22a1c2b28a6f0f9226fc62286ef17260764323866d081610345ea897700f601e402e807d00be256c3308a7f0e7a1d6435a8a8f14ce187c0fd8a771a6a4a7a4adc52f14f61b44543856514de1f244df8c450dde2e4c0ec86470cda102c168810f151628ac4f98663125a1c6c04f86b9107a08ac92f487392ee1f0c2b6856f07fe21cc4bb87c3203921ce4398a63021e2a2c297886504b61b44543856514de1f0c03d807900fa017c496866109064bbc6ea487381fa25da12dc52f14f61b44543856514de1f244e28b61137e31142fc89770f86191c12d81f510e619b4205895b1a0a13f44ae86610cbe0764496869f084e34b2682c7450aca14bc2fc89770da2017c97f810f151621943e1809d0136025c22e92fd0ade2a3c682881d104a20a435c832304ad25764e28b6112b613244e488570bf225dc2a5852f14f6043c54588650f86191c515808d00f601e44f9807d0afe13f453186610cbe24b404f883d10822484217869f05a239f43008d1114ee1b5c2db495b8bf225dc2a5852f14f61f0c3238a2b13e61a6434d8427098a10bc0ec856d124213f441e86610cbe027c496487384b614bc53d86d1150e1f244e28b610bf225dc3e1864712b61a6421385750ada21cc27e495b821e2a2c29788650dde096c1518a7b0cd61b44543856514de1f244df8bd51456027404d808d13e61d14264895b00aa1c1424e8a830a4a1ecc6b986b509f62a3c533860b0eca07dc840495b8992096c2978a7b0cd61bbc3688a870aca29bc3e489c910ae271c72d89c516c226fc5ea85f912ee152c3e18647145602344ae869f084e15b42bf8d1b14c624844ad8d11085e2ca41f787650a4a170c30d425b8a5e29ec3688a870aca29bc3e489c910ae271c72d89c516c217e44bb854b0f86191c67c8d61081a102c12d869f0d36109c262842f0ada346c490425b8a5e191c3688a8714f63584377856514de33e4205840d04b61f244e48857138e396c61f89c516c226fc5ea85f912ee152c3e18a2b011a27cc4ae8699084e1314217856d124a2e942bf886114c6344473e821d0436002402280c1039e044a688c10f151614bc432880107061b4454381a503320ce41ed495d85a225740d281991a22182c5474d11821e2a2c29788650dde20041c18d7315061e141ee495d89921d140878a8b0a5e21943778801070617e42a5856514de28ac04c8097011a2ca4434895d1a364bf4547861b1ae6209427b85c315060e9429387851a220f6405e8e929a37043c545852f10ca1bbc40083830da2)))) (q (q (ReplayFast.packedGroup 6 0x29fc325866510ca05bc531809d012e1f244df89bd188a326c33e8a6f0ff61bbc336866f080e13f422a92df01ee4ba20b7ca370aba2a2c677816f16ae275c2a84cf384623492677c0ab151e1c0c7258a828abb05bc5ab89c50f921572642c3430fb928de0b78b57138a02ac5478a37104e33f251bc16f16ae275c4e280ab151e2a2c3e48a8710562a0c3818551821e1f143f3823180f601e403e85d70b8e3acc537416f82de02ac5478c85151608c43248551150633bc4158a871ac21be451b8a7e99df2a2c0558a8f1c9619ba118c0ab151e1544541816f190a2a2c1188a379a4a01ec03c807d0a12142c5398a3714ee17ec65185c71baa2a1a669c3db07c20b1417e4231990a2a2c53f84fd04621be42e0879719dd08c66428a8b14fe1be40b786490cca027404b807d1f0208c43364c8582de1544541867d8cca21940558a8f1ad23e0441487fb0dde192404e809700fa2e4c33684fd0463101c33e845482df19940b7886514de154454180ab151e05bc3248cd3150e0ce43e789c7187e27145b08d6914fe351c04e809719e62e4c33684fd080e102c22e84550d6a109c533869f137207dc1188d35190933ce0558a8f0dde35ca669c0ab151e35a46798c758d621f6a0b7c551150602ac5478a8b02de20ac35880ab151e199404e809b0f6e1da4669416f94de175c2a8808d13e62a1c3e489bf138e2fd472d816f0e1e1c3474a883f1266494a2a8c10f0f8a15445458703184e19243368c750f0220dc20381f50206026c04b8d0b14ce0d34130825706361f4c10b80b31d421a7c756898511b640e2685c1cf02060bec19a8343062e0c6c1c180b307c23ab44838531193a3a8481c4c7598ea2a1c2a88a8b0c921c0c3368eaf0672101c03d807900fa17042eb85c714de29dc88b850b1a1531d6324855115161c0c3368c2703ea31ac53390bf03ee0d0c63a51e990ae44d263ac7df0afa160c5398a6f062e103420585d7070634d46ca8c75245515462a8855d8aba2a1a635c34718d515760558a8f104e040c087834318a21f143ee855d17361adc03185831b63005c8f4455d8abe36c22a8c3390f92272442b89c516c2199443286490aba073c92a92830d32085c2a886ef10020e0c1f083db05f60e9492c8a668aa319245c985510cd949562ae87c91392215c4de8c9b0cca219432481cf24aa2e4c336840724da15462a8926b14e549b681c91171a17342c539455d8f92271474c855d0e8a410c5b086490d324a0c53789c910ae271c72d866510ca02344f992710dde1c1c4008383039e25d492d926d07c246143c485d90c8949c63e489c516c2192434c8427250629bc74c87c70206027404b8b930cda1e2c3c68ebb080e102c271829b045a07f422a88b30b16247c2a5842e8abb1f244e488570f8e02ac547866510ca1e043248103013a025c2ae92f9172619b40fa840708ae115435c858b112a4bf49389303867e0c5a938c3830fea49c440f52fd821e01ec02e807d00be200437386e507320a2400d862f0a22120297cc7c70cca21943c08103021e027404b807b00ba1bbc378880114fe0e6437386e50512337c00b81e908ae3ab419f86b88abb29bc3e489bd193627145b087c70cca21943c08649084e1a7c10b92df0cca043c04e809700be4be421986b9084a11742ae87c4a5bf29cc27a92dea5f3043c3e2856917b94b7e213807b00f201f453984390aa60ff41fd9304a3d3079c75651b58a2a144c4964f419e8214927c0c50d08263e028a8c38318c944e647585989f0315047c08546a12b0e3c3f450398a1245445394ebb8c9e07643374e6f8c961bc46b04de78c1231f26d5c76510160b3c9414b2587162c926b3c1f510e31f2443889be966747a43e44b159bd620421f9ce31101502ae58a8a73021e3a4458a8a73015636ac332809d012e017c3a78a830afa1ac48da845b07e6109258ac54b015636ac58a8b3314c6073c3028dab015629bc6f383431acd379e3a2809d01361adc3a78ebb15062a2c3d985d70dde44e431f4d679666152c6d580ab0cca01e43a78a830d62359c00c801b0202018a599c0ab0a9636ac04e809700fa1d3c54185890d6246d48d5845a962b39bc6f340ab966629cc3028a870f92271c72d8dab0ec61d943a78a83100a1d143ac8a7f212a271460289bd19362c5481c80ab0c862f2496f92f3875e318a96fca2b011a3c2a34bc93709cd02ae515808d13e607340e781c71cfa21bc4448d0901561a5c35a8a67066e280a81cc7c9138e396c86c81cf14c6161453784f50baa350e2068c3296672a1c3e489c71cb626fc622864925be298c0e792f30cda2ccc24c903896672a1c3e489c910ae4b7c5318339039e26fc62292f3172634744e38c3f1b561d943b1874f145602344f98b330c16201c03b886f07be0f6c4718d0905fa05d46a14b33950e1f2496f8a63138e396c6d587650ec61d3c515808d25f22ccc0e790a4a5f32a1c3e489bd17923f7a979ca870f92271c72d92df14c6073c19c89c910ae26f45e48dab0e9e2a0c3b287630eb21d144028a2b013a026c04686ef25da1ed441887e325de1c4c4c98fdf10dd4bbe14f82a507c14bb624e84970c894b7e07b857f25d14a7e14e82fc9fbf182c788c3af101936ce10a83169b5736ac54387c9137a2f24692807b00f201f4788929e9b5736ac1d58a6b074a043c6d98a6f0f8a) (ReplayFast.packedGroup 6 0x73c42b924a80f7017c53d8421021e21cc54187c514761434496820b0d1e1abc3e88a67138a0bec74c812e80f305bc5438a6f00be29ec08780990d5e1a9c3e88a67150626fc4e289c905f62f5474c8857025e2a3c03c807b013a458c348412f8dde04bc428878c80f729cc0b78a870fa2272442b89bd1936017c53d86af14ce1a9c54182fb00f61a1c1058229112a0d040318d0d00f922565398a630b1644d475083a5001a155a03ec31906520e0c1d283d880f32a3c0b78a8714ce017c53d810f00f601e403e8b6d14ee170c4d880bd112a027618d831d06820e0c4dd8a62813305bc5438a6f00be29ec087809d012e01ec03c807d013229cc5478b6d14ee170c3e689bf138a2f545b08525080e1a2c22b8873025e109c70c8a82951f043c72a409982de152c04e809700fa02641a0858b25c502665378a870f9a26fc5ea89bd193613d402f8a7b013a026404b8a8f1b02082c6928553209e109c070845722c6049a6c0c05f14f6043c347916306352a3e5438a6f0f9a271c72d805f14f6298c75b81cf1c9505be02f8a7b1c4e1aac0b7834314de1f745338f73221e29cc53181cf1d6e392c4b3896f1c0a327442b8d8115163a344138a83151e0bec83d8c932269360602f8a7b021e016c2eb86ef1b02368a75bc01704163ab2725c10f00f601e403e8d250c7e170c9018a769c87171c6034e298bfe3fca690c1c71a413876379805a9bdf14442db4dcda2823faa6dcc5ff0b8e18f26a2cbd51b4534ae933878a9a4b01ec03c807d0bf629dc85d8d249a2b017c53d820b01b6151c287850d1259343e2008480825f017c53d86ef0e4204ba67ec3bb065133be19b8a6694572ea463149f381ee0d04196489584162252439c05f14f61bbc395812e8aa33ab44ad801700c504be02d8a8a811b1a9c345405d93aa44ec4ec405b90e615444ea8c351b7215444ed885713b2396c4e788e713aa3814439812f14de175c3f1805f14f6043c03d807900ba016c03e808d04160d0c44a8a7309ea149c05e831907460d4c3e290bb14ee17ec80c863f22de073c0e380a3018e3fec0a14895821e46d43e2408d82de299c537810f145602344f9889507061f142798cef06360d3c53181cf1376149c29286450c7e0f6c17882f5018a124c41f8efe99df13cc5af8a6e912b043c02d8317063a0d3c06f80b30f8921ce0978a6f0bae1f8c3f389d5186a33f44ea8c9d1c0a0ccc02f8a7b0132025c03d805d00b605bc533833514c638746ca80bd024e0c6c18c80e104160e8c83d8a8f07764a22432ce7f0f8920e62eb8e2c8f2f0d24887416f80be29ec356809b012e05ba2b4c0db06960c6a12dc383260505be1088d14825f04bc0b78a8684630a8414e823a82df34941188ce6825f017c7138a7a80bf05bc531825b1c52017a055c3511de5017e12d886502de298c1a787e11bde096c0558a8f1072209c5458a6f0bae1e5c675825b01562a3c41c8827151629bc2eb87971c86096c0558a8f107220ac541882710ca05bc531834f0132025c097866500ba017c3a18797021e027403e8d910e8a19243a3866d14fe101c22a87c50ad24b82432c25b02de351241cc25b02de3294531479784b61e5c377883919de34aa41cc25b01562a3c413882b1d6e2a2a27ec0e124f1096e0558a8f10722a1c27e825b0f9226f464d89bf17aa31144148a8302de298c087807b00f2017403e87c509e621943fa839910e60c6c05e80db14de14a429384070b8629dc2888a731a1a4ba4195832d112a205c83986e69a1b027404b80e1024237342ab487390ca096c0558a8f021e1f14279816f14c62a1c41c84fd0f9226f464d88290cca027404c809700f601e403e805f062a049c07080f714e649e42ab8a77084e142c28b8873084a1ae422b486584b62a1c41c87c9137e311433288651002343c18b4cf383d20852535c399100128de6868800907305bc41c48f991f20e4a12dc4fd04b61e0441b425b950e096c19b8e4b14cd096e5418a8b1c962a1c27e816f14c61f444df810f146e1be453f8cf314b61c34387825b14d617042eb823114de3ace2c2854294d713f451b870f0e1a1be453f810f19e6296c54387d1137e096c5fa879b0f461b9c332805d0fd6301c1c18a6b050e085418e425b97ea2f540b78a631456023403d807913e601f405e80db019a29bc2eb8e950a4e4914684902f04b629da725ca8b15061ad46794dbb81b6151a69ac2870dcd33ce51b80ab151e027404d86ef0df24bdc3d94a37950e02ac54787c9137e2fd40b78a6300f647d453583bb146e0d04679832919ea1fc453f91ed045128de5fa816f14c60d2c51b44fd950e13f469a8a8a9ad30e0c8f94d359a6a299c19b87d119de34d45338337137e2fd4622816f14c62e4c0fa89d10fce0e0c2eb8a6f01b60c725dec511177934d6677816f14c60d2c3e489bf17ea28de0b78a630fd21f9c1c185d7237e29ba27ec4fd150d19f65ea8c451e811576111832889fb13f4541866510ca05bc531810f013201ec03c807d0ff61ffc37783830aba299c1a5867d14de1f1451b8f210636038407b820314e642ec53b87c91a1736ec93c4a3789e6026c04b807b00f201f405e831504ae1f2411189bf21762f548008a7690e7349418d8203217519f61a5858501b63d8a2aec0ab151e0cdc3e582fb138a272474c885710e513f60558a8f1ad2)) (q (ReplayFast.packedGroup 6 0x2f245748c2f15c2441c6ce536f88c22d1a7d0c7c300d632065ff8fa0985f1424574850b15c64d6c4de8bc90a1e14343e18c2f136a0a1c1bc8381190205fc0ae936d810e3de29b5c4a50e852a2e545935b137a2f249b4c50915d2142c56e850f0a1a26d43e18fb917d620241d287451f5a3fd29afc1b106612a2e284935f15162b9c9b1c3bb25b52a2e9af935b137e2fd4284850f0a1a26d42858a8b15c61c0c3f4838323253c9e203854895174d8c3b787711516004c3f483bf1e4d4d8e56e87c326c62b8437393678dde3c5a9afd35b137e2fd4284850f0a1a26d42858add050e2b849af8ae726c71be478b535f8a124d7c574850f0a1a26d41438ae104f6098c9ad89bf13163b4c9b28ae326c62e029b2c82925714d8e284935f15d21424287850d136a0a1c57083bb0e8a207c41493618e8e2b8a9afc5090a1e14344da828715c24d6c4de8bc90eb220148838808a6bb192c69d86f91a0d4d6e3e5935986661424287850d136a4d64196929d01b64d1c9ab535984464d5e19b8aaa99f70a9467d5241854249029aac15d00d606cc1cd827b06f14d4e3e58bcb97963a129a8c81f10420b8c26e8010a69f0ddc983534d8ed61db40084eb3819e3aca95ec5c315e1016e02d92bca58f016c96352cd80b64b32969c05b25a54b1602d92c4a573016c95c52cf80b64b3a005c05b001546b602d91aca2fb016c8be4bff80b62ffa8e1c05b23853d4e02d8f52996b016c65a4c0d80b6303276cc05b1db1421e02d90869db7016c76d4fa380b63e8a7cec05b1f393eb602d8fac9f37016c7cd401380b6004a008c05b0021005602d80149f67016c7d94ecd80b63b32769c05b1da51cee02d873a9903016c6404f5580b63d524b9c05b12e5336e02d8cda9887016c6214b4d80b62d325b9c05b16e52e1602d8b848093016c0244b7980b62de2035c05b00d52d2602d8b489663016c5984b4b80b62d2a7a4c37f06f206cc7a44de1868a37829a5c71b0dd14d2602d85e90bca01aa9a3c50d0a1e0c6c101803ca68b06148df53358682036c99a413590ce04d473e4e098c9638229a1c17f02b94d061a29010a67f196c32e8994a67b016c8d687fd26770ae418e50a780b600548534c4f80b6188c3128c4ea673207c62b8330a66f016c108919d0d1e12bc96652d180b64b4299ad1bf06364cce15b9331831a0e8a997c2bb05720c7a996c63d2236454a995c05b16621b9a994c05b0a2e01ac5a684730b6d42a602d801521514c9e02d91ad0e563b92992c4d7264714442df8bbd0b6e4c860c08f80a63f0ef41bc82e310493d660dd8f58a63b192467c531b902237ac9414b158e9e2c546344ed195a22bec5758aff1da22a6a98cc05b0022005468b53178dd61b941718288a25f0be4897531580b6004c008801512994c36372930d0dd14c4e07480c710fa221a987c05b0ed23e6c374881f261b1984983c2e105114c1602d85eb0bda46b47a952b780b64adc3fd52fd83160c6297cc05b0842424c345868f147e12c415c806aa5ef134c1fd8480a5d7006c23d828aa5d303f419852e1803204027c0c1b11f014b7e3058b28a5ab06ec96a52dd82a20dfa96cc4350ad94b560d985b8a5130e24923528799fe47d245ecb611d3219243a386f11cde4a0c3c686c91d760b2417c8e9916c2364494188b383fa087c45e88b2a4e30be41ec526da342233468452218b3e16640cf9220a4d71dbc40e526797864a0a92ac0fb00fd494e0db80baa407175c30284f513c627844f38e05193a2fd472d8da31b2a154c3f387eb13f610340ba842d0e1e454a8f6c05b04a601228e5c0ad028546d66df863ea35f05a45145191838e43fa8c1c2630d91458e7428c6723e944ee47689e1102542ee6fd8cf48583175c67a89d7131e2e045be89cf11ce3a644ea8d3313b21be43258ced1a8e19bc3c5878d0816076c14a84e3058243fc59488cf11ea41e441e8b8b08ce050406190df071a18e443a50739a12233413850659f7a47d274fce9f0d3541262518482a07313d480dd1cb0fcd40062df85b70302056a7fdc0650bed3e66562870315813e0605a815a99df016c4108cef10393d0602d801122f93bfe3248cec9d43085c17682589d1b392c2df85b7030212a42fb4e4b8996127c2784e2799be16fc2db8181095a17da70ec225065138660e881d30306011c0964dd3868e0e040f682289ac70f046b14d818c4e1dcc40e4d638eea207a692c2e90ef5345602d8013002a00444ce4d0d88b2116c253842499df06dc5bc4c5785ce0272547c0ff0add027602d809c95171be43818ae10ed22b8a543c03f007a0cc2541cf3b0fcd29fe19b8dd288db197c236477980b605f403547778eee02243bc479d804a1e7253dc039235d29ce01b901a88db11b496e4a6f8c964b62533c4dd1f31298e3288d62925b025477f48958072460a439c66125a921461f391908ac30b7c839416f83d24192097c459099a1172015c0b50055043e02d8c56813b004c824409b8bae2fe204ccad9162641ec57340978c0e0684827405f880e1a4a02dc05b02de2a1c02f8cee80f726f45e48d5e80bf016c199805f14f6026c04b928680f303f4031405b80be29ec087816f00f2108403d8a8b00b61bbc34586910d4e082c5418e1d25d629fa03dc05f14f61084543810f0ac201ec34586910d5e1a9c68a87d114ce2a0c53189c905f6) (q (ReplayFast.packedGroup 6 0x459457e543795a22b6c569916515a950d656f8ae31a522b82a19d3692863215c4bd542f959a2b8c9858ae0a6f350b42379378a85b16ec1b9880099d3175c674542b8b6e142c21284a7087e137aa14c39d00d5509e0149092a84b0ccc19654239a2a473e8e78952a84312c4372541f80d611dc7cd541d8dce1c747aa92dda5a24b72a0dc1b703620e025dacbb52505506610b82231572499e9338e5692bb145c4ae5417931625faa0ac1c50c7e068c08c5413843650463ae869aa7a7004c9e9540f8e0635827e2c39f1f89408e3778aff19be109437284a7160e116c3789022a81b142c8e489c10b79502e2f3850b210e1fec3908bff02fe06248e485bd1382151aa04c76b0eda3d02a03cda30a4a13dc56e5405810a021c3bd54038d524cdaa00c30d1bbd4ffe01493fd8af64b9247fc57b216e036c2a184ad1da646b4106831e876b23fc1da50b781b642da8c8d19107bd3f8e09c8fe2a7f70cdc80953f982fe057a9fbccdf08ad4fce31493f2a7eb20a49c253f38c4e02729f8c1b507023d64156828aa7df0f0499c53ed807e0cc29f5c89902854fa61c093e785be0cc2017c771005d4b662bb92d8a7cb089419853e387820f0c00a53e18a8e04842a053dba79e18a49ed4fb3802a10dc7d953df878603e419853dd878603cc19753dba79e189c008529987864a629eccba510cd4f5e16d87b4a7ab117c2cc53d3802200544b653d189ba06ec1748012a113072484453cf81fa14542ba47b78f6e1ebc15a8304a79b0e0c5dd53cb88fe4c5a8c1d18306f14f2617d8ee8a78f0054008801313694f1605080eaa7870e1c87f53c1906e2082616cc2d26d1419e2e0906697e70e248618bf312094efe1c1831ea77b012422d53bb9e820f0462b8824a773097c12e82b1060d4ede3b98824a76b0cfc70e53b3884615029d8cead275f037c0328214a75b2fd478b4c418fa2310408b53ab84160c6a9d4c3c106514e9e10992cd0d213ece7d985130ae94e961dd8824a7471db418087b2a7431ba437281f1051148963b09224a43713d490d87c8a73b384440f876f1e811fe63fc939ca73f0e64535939d8632035c6214e698c0a175c73487eb273a1f344de89c71792396c6facdf518c54e7630283c707a6398c6314e698bae18144ea89cf13b230d45e48e5b1cd14e6e2e6859ea7331eb43d182bca72f13dc2e189b0a7274e4c2dc53958a1633749c9c5b702a211dc03553918f861bb44e18560a71f15e47444f5187363d429c6c6b70b062f4a9c5c33f25994e2619c8a9ca70f4a74111803ea70b336c8a69380a707160c63a53818ffa1fec2f791aca6ff07cc18b937d855a0a329bdc2050d1d37e63ac8df910c54dc6731880ca6d30bec89a535984060c5a8b5c7ff0ff6453639891ac9f4f082c3484fa186b61b2203ec04908a900a6284935900fa2b9c0148abd0712142c56e8cff99fe2eea789cce51e7922f614180128a6b0abc3fe407d8a1200a455e853515d201f47d38ae3117a453229ac07d0a6a22f62848fa08a6b1424286850f00523e9c571807d136a1f2c4e389c9187e215c9b48535070622f418d822322d522f62848383017a036c1898a97039e0f6c64981148a6b14247d38ae300fa3c4c56f87cb137e262c62289c518720c7429a8801166222f457053698a12143c28689b50a161f0c0f99369070630e418e853510020abc598828d011202147cf82e10c5a20929b4c5090a1e4da41ec82fb15560cfc18d80db25394da61d28329067e45ae1a08aab201e2a5a51bd16b13c501f6284850f0a1a26d41018aab040e3b4c0f38f1315be3e9c57183370f9607d44df89c9188a215c51b82fb06220c5403e4fa78a12142c0148abd0a1e14344da8fa70e62310c2f891ad18721ffc10188291f722aac8138ae89f4f1424287850d136a3e9c9b3ced30a6a4d6e103839f06393e9e284850b15ba00a455e850f0a1a26d46b98ae907562fac4f18c351cae2aac10187cd1f430ccc19c831b01b62a5a789c5090a1e14344da820b185f30bc1cf83a11f4130be18e8c390a6a2ffc4004029a6b626f45e4802926d12a2e1bf81b302b914ce1db8012805314cc2848a8b15be4d6c4df88eb0a1e14344da850b15ba13cc0148c2f26e201ac1dd837906f60a04099818102924d940098ae70ede20942fc85c70b3530e606e831c985f0eec1c1850915162b7c299802926b627145b089bf17ea143c286850b15ba1f0c617839d17762b9a617c9b50e7601ac61c8209055a2b840f98381042e3e9c3288f130d3500a6284850f0a1a26d428587c300ce01a47d181e703d20eec1988029070114ce284935b137e2fd42858add0a662b9c9b38c2ea6eb1dec412537180ca09ec1bc837f077e0572617c50b0a1e142428689b526b626fc5fa8a8b15be2b8c617853315ce082c3e18691084614dc61c8ae123763cf261cc2870dce21cc3b984808a6714245718a8b15be4d6c4e48857138a3a649ac850f0a1a26d428593710a66079c102820915563b4c17d8c3910020e0c1ce83d913760e9454b8381066203cc0ae4c398dde1c849ba878c8a6730e43e18691084614cc9bcc80126ef0e741cd806a98731424377872118724dd63a38ae0a6e71ffc3fd839d17fd4dc6284850f0a1a26d414381e904f62b847698fa1073a20043778747187314243e1878d05f62aac3578c38985f1424571935b137a) (ReplayFast.packedGroup 6 0x2b0456392ab158950b61a58318a267338ca0681b32996142ca464ce399c6337c899942d0ff6206418394d90a2e5262a6cccdf089a5364288851914bd53662de81591f2a297a899cce3060e44cca6c54db80220072a6cc3bb29b2369e28b8da6a9b3198c3e28519239d535e01e8062a39f26748e7896ca2670c1c67186b12265533618287b4a2670eec1d2840722665332a6ac3372151533666f840716b616dc28b899d132a53264af89530f922d8c7bf549fa93e3e0c40689e3186a1f2ca354ce399be526c18394c919c60f1466f949b29a6283ca6685ba99c7337ca4d83c519be534c2038a0f19c5534e31185b72857145c28c808299c750ac2de80150022345427989ab12be254c2eb8ce31efd283e00a8011141e1092a68c3a5080e44caa67caff160e34a458654cd90321feaa64c3072991532e0589492a99353041e080850112337c2db8633089a337c2de843f0ae202d46d3803ca98f275c8fa54c59fde51c6a2087c9137e3114a38544195ae2c3c57284f52881530e40c8830a983145c28c8080a8e32fd46938a4b28e1349e57e8b051a4e2c2aa5fca4b0fd152f62b88632a977021404494ad0ac618caa5cc97d161152dea349463966e529a7c1cf8316253ebe033806907450c1ea3183071f5e52bc29954b5840e0af2a59c7d5149d52c622692e4a8c70c1c7d794af28c6004aa57c1bb03663372a56c32310661f7aa51cfff228d524652594a315f9518ea3186612949518e0428faf0a16005ca48940c9f5f0c1c7d794630cba1a1ca5494ad0026055c0dd85bb13820a1c37386a70ef952b617294ab850207caa54c3bd077e004aa31cfaf060e337ca3181bb0a65528e58286f11615526640083730b79519e589946721d5518e2dd81570a6543ae72b8ab89f5f006c00b8faf0f8619e42128cdf00ce43ac2db4faf860e10fc226840729461a1c35786ab0d4e52644e094a5002606eca528013036606dc2b985b909e6525c3be86e703da06dc1d2832d106a0ccc3fd9463294e278c4f48c3510ae1f445848ab5158e2c3c17d8faea94f2034405874f28ad529617482e10dcd528e183801b084a337ca4d8067002e056c2dd94970b7a144431954a195722c4c57f8acb160e2c3417d8747071238ca63fcc7f1621527e4b88b571792271440687cb1621527642b9368a9335264a4dc1bb036616eaa4cc013021e0b840f9549787860f04009549595962b044be8ac4a92705f40ad5473979240aa183d4730a160c1c0438017239252460ad817d291b11342a1547995fa2c2c6948b04a8e70c1c044808728e61974343947908de135c26a910b0d4e52341e2548f956a2c0c58782fb0e8e1bcc774548d9122522e8d68800a913194434d548795aa13d457154858a2215b2a3cc3070112021ca3c83c4a90737e45695481957a13d455d547f851a07caa3ec44d087e15b2a3dc7c9160551e6a398687060e021c00b9477a85651d60ad817d02fe0c72a39c3070112021c00d8017084a337c033815b28560f12a38c66d0fce51be2eb8ad0a857188c2dd51338bf251b2183d42b0a162da418386b1285647241b98801074a101c1dd91330bf21354439946da8d241b463f546b96062bec7bf8b0ea2670c1ca1591c906e60eec0a8850b0b6e11bc23e84d709961134035840710020e942a188310f6a0bb4158946918fe036c969833322661f4263fcb0315f62c3c8158c7f1efd44ce4de89c91792215c8159133153951a65888b130f92519e5b18f82a8cb3fb4405542b860e1ac418386a72855518e5888b13288e2b6aa15c3070036109466f8069094e1ad4a30942b09ba02245358e2ea857006c1838cdf28c2101c212806710e63fbc1d285bb28560dcc3a2946303ea517c40589e31a6630d433887c915f5518e00b8da0a8c3188c3b7942aa8bf2c44a22ccf915fd38be1828e2e9b430c5c18e834101bd0c1e18394450a1647241b9815106ee1adc20e8da100d551761a69358a8ab0d3418b4da19b425152a2dcb130c0a2b9aa2cc60515bd515e586860515c5515604483090579511618386ab2889514e7ff9368a89f0384196544d961a37e45805445860e0eec00d8407084a337c2538873089a10fca22861d1fde5134535944ea8a337e457b544f96162c4c5738b0515fa1bc43368c7f1abd51363f1944a9fdf19247f7544b906631429bcd44d15d10c1e1838421060e19741dd83a5080e4de430e84d510e6510ca275441a8962c229bcc3070cba0eec1d2840726f2510421f844b288a11f4a27c7c509e65126a248b0b16262c3c5738b0500f701ec3e45449a85e5124a2587c9137e26f45ea8bc918c6513693a8adaa8972c0c9858ad6a8932b5458494478bae30caa22c8730eee137aa20c65d16d950f63028ae4860f0c1c8e4837302a20ddc20e806b0d72080415e825525a50c1e1dd801b080e109466f806700d2114418387c3287a16c4a205443906a1feaa20c0170d7251041bf81e9287d51061b88203044607caa1ec3bb19be006c439877728550c1e43985b70b7a18741bb8373100217e4a1c86b90bf250dc1d2943d060e07d4a22864919f25102183c3a50bf250dca1e80890446292c0f98647060e095c1999443288b2bec57f8e6915bd510e3368b57138a1f44a20c97d162150fe18b831d0696037aa1ecb0d15022be450c8ae324062032a1dc64b19f150e65858b13160a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1924a5742dba8c60b6ca2f9051078a44cc04094ad2a35518e04380852a061df482842db85b6517e17483c49edb09f400986611ed90b6e2e083a51eca4144a8f810f05b6529489980810c8e16b435c80bb0646095c0fa945f28c652baa8bc5e70a161ac4a8b862f2a0706dc0d995189dff0c1c84592290826112c21f84072a063bfaa8fcf6520a23454008899512a65476757801c9dff4d242f38efeaa3716b405d5519817601fa77fc5c107860f04a8c8773292e3bfaa8ccf6520a23bfe68a8011003a3bfc4a95503860e422c2258451089a12b421f85c10ed22c8421285e90a7e179c7b2876916ee1ad4a5b54bb980e2b02a5bc3a507860f04a4b81d11a2a004498a90a72152363c4ab8389066e4ad453f546da1160c1c256843f28ca06ec2d2861d226600547a08b9d0849519621f844d2909422ea8194b703765194a3694b703760c1ca81908b0bce14e4285843f0c3a15c47a094bb0d6251b6a5b85f92a060c1c84585e728d9545e1e2883127af0ba49eb54b7aa060c1c84585e70a7252dc358944aa96f0c1c21f908b0a72540ca4285e7074a101ca5b908b0896540c18384070bce4d2429f9469074a20c4a35d46b2a231ed4158c2b105660c72a35c74528d6202aa81c3072116179c2e084072a0606ec311844b1fde54441e080150022345400989530d625456676801caa23188c40d881903765444a64cd15189e005400980112991544616d87b52a19540e845850b060e540c00c950b87ea53c2a81d08b0a1652c418393490bce14e429f85e9080e114421f94850782540ca88950aaa273b8c0ad551183a2363c3e286631bb207bc0808b9aaa1f3fbca86d4af198634dea488d36aa1717041d281d10f8a363ca85889109ae3764a78550b8ede198c40e81f103d61eb415e83832a0a2bec5638b03161e1be4a63d4c716ae3dfaa82c7c9137e2fd43f591811545540ea5889c1002253c667185bea963021c0d989c10b7d52be57d8b0f19da2c22845c307095a337c66a92ff0032145c671908b0b7d5196319939981120f12845d08b03760f140dd808916da18ca985cad11d0e2bea4bcc97916ae2f6c4e287c915ae368c572522999be335400c8ce30a2e16fa7c1cfef1f05466e56c8ae71d0e2c3a7c1c7e713aa273c6998bc91f0619b4a32508b8c464f8a69bcc4517ea1f9c6934ce3830206cc0ad430799c634dc33c94a526160c1c1d29399233606eca7a86ab082a422a8cdd39919c634dc33c94a50d0e4c2c18383a512ba2d6ca7f808312da442c35390a70a5e0072886d2d1063934de98594f10a1634dc400839b073a0dcc886806a9a6f4e64a7894af261634dc8cd94f5060e0e94209895312da2674914896d010617e4a81519b876e4c2a69bd4f1295e142c9858ce3060e0e94203895d16b64e5466e808112a6020c13f8373100211342258d15273225b4a8286e70c8e25f400e86b10d6a429c4a88d3723362d5c4e294b11b86255aa82c96d0102020c1d287452a123174853539987764c2a8cdd19b0ce21c0c0fa9399003953c69858ce3060e0e9466f949b21de53c4a8295071036137400a85f9010653eca84c6b10ef9541e37286e90f860ddc2de550585d22c8404054f18b6e16ec3e183770dd54c2e985842119c64c2c33c94a5060e101ca7881bb14ce1aaca838d152a0a1feaa83c1bb002200542fc83a529f6537e00890a7002a26ac30f94dea9e3338c9858679294a0c1c203895d089a10fc20f86ab29fe3dbc01e857329e246b48664f6f8a323dbc00854ff836601fc28c85b8a9e326ac4ce899529bf53c44da530b99c60c1c98594af29fe537c3fd95012a0b20641e254dfa9fe0c1c671930b295e537c1e25503a0da429aa6fd4ff060e338c98594af0a162cbc68a830719c64c2ca5794ff0a162cbc00a801112a6043c02086491e822ef41d284072a02206c40c844b089a34dca6f89949a6f005400887c9137e272462288570cda1c0c00e87b50d6a0bb44a892e51a6d540628585b929965232a7fc30719c64c2ca57850b01120ba45908081089a10fc2a194cb015e33745ce83c10c6552e657d8b1129722c3a985ccdf293644cc507942b0b6e299c26e92ff00d24c32507ccdf141e00542de84250f8601a498b513385d23edc9864ce399c644cc985880107360e7420f806aa617338c33c8e4f2615422e4b685f9211553f66f5902aa6170c1c9858ce2a9f72654836896ca9f31f24a3989bca117422c40654f796b6538c2db54f58022135487754f3a6f22c4a985c679080e1a9c98587c4a1df146487754f189ea511aa77c7eb0bae2b4c79e8ad4a9db1d3c56254d18f922f0c5a25133a2660c1c671867929a20f14a6087c4a9d7256c19650bd95b642f4565509ba13627e2a74cb070de62c32899cce30cf2393c67186870cf2442c899530b89e6145c28c899d12be26ac985801ca26744cc671867910321fec183840729ca1f12a73c6790f89539627985170a3226744d594471329534604389c1293544ce67186870cf20c1c1e187c50a32538ca3a85ba99c7338c2859133060e50340ac94e30b6e0dcc40083bb0a1653443e283f914be15e47ca546d874a101ca3654e393820fd404154b7a96e31faa70c61d002a00447ca546b93c634cc61a87c928d52c7e58f8574a9bf150c5cd92e501aa0402a6ec3470fbd528ea518f8ca9b302d408054999586) (ReplayFast.packedGroup 6 0x113416d9483083a150caa095452a96551c3a286e10dba506406a8a5f01ba40340355419883a16e43bc80b100fe403610381f3042e50645638afb162240349415419842e1f244e289bd16c22f24a0c928315815066742941915fd551ea9f85f92a8d552e99a844d087e508caa282db2906150caa0847d0c665402aa4c76d269a4f4c8549315204e429aaa3c0dd01aa01ac828896d12a225348138994aa8b15c4aa1c7c501fa198401e55418b6e54d42de5483884a337c03380690b6e16f40da8f851f024d3437485610661508e99a9483087e112c7b282db19aa4d243b4915b0c4a16947db9422aa7f16e4a808779016254ee828807ea9070b6c99a915b0c4a1da4226843f28922cbc3e28661290653842a192e501aa294c9f654e199be283c37485bd05be51aaa41c067084a03742a1546b9f020cc299ac2db080e538499a84f30a16144428c8cd5084a112c66f806709121ad47f7948310020e0ca9d85bb0bf251aca9f82172a430cc4a908328a8d72a3452e8aff15962c4455c8adb15d243aca228c33137e26f447685d919360c34a35879caa77056c7c0819100fe075c198832b042e0ccc1a0953b2a7f54fc5818ae50c0a37e2a9fc7c9138a26f45b08bc910c654f6570952318c554ee5468a2515fe2c4456d8ae9154a2ed47648cc9230203041698a7aa90701a4033953b290651a2a4fc32b065200f41138f40a90717e47f78a5f293e0cac1948217064a520c05e953115f62c0c58786f917b154ee2dd815b2a5b021c042877f1c5d4cd699a951f2a56547ca9655399ffe35daa9bd40d222654d60da94caaa5b20048d683a1094254962de8ee31f0951ae2158552a8cf519c5885335a8d6538416d844d087e112c35a85f9080e54d4a9b949f2a5a4cd4972549fa93e5492a96cf9513da297c529832f03ce0c6c29f80dd1f0a50327cac61d0c4215c45198f4121ae3e52a4fc333293e1f2c4de8bc92a5954de2039468aa6b33542128cdf0b7a019c0348f81036a15c4a99c6330112137471755318f9233244df84f5188a2b7c5738f7f15c154be406952d90121d64a91552b8b6e542466f552987562b02a35ce2708965384418840728d25494a8485c10a7e4d243e4946b137e2fd42d1952787562b22a92cac7075631faa91c3ab1585538616d840729c2142c288915b19aa35cca8d94c121ae089c198952186824a92a8fc5e719a9546e311862529915466008815aaa1316dca808087138151ee6998c351efe51eaa70c2db22b6189431194338f5a1f12a11c09d23c73d0419847ad8cc607c400981ef0ee2207c3d682ea9f072bec5688adf28de3a1a7b6c09b15a5168ea5d87eb19ea3a92183c74f0eb22c0216dcda70b4653847c18307095a168c35882db080e10fc212850b0bd214fc2f3934908a2112c35b827f1eda53c433091e308fa0ee41db93d30022508a8f1c6e905d2542426e8c9501053db61d283bd077e3d940e88f6d00223d0468a90a9003a254c8f187030c9219b4a1992a29f07168c7c194e18cf21a1c8854f83860e12b42d186b1089a0b6c2e08407087e109428585e707763e0a985c66d15ee3e1c57c4f839fde52441d28d3713c20edca7094a71f062c4a918c3b7246125e64bc930b15a22b546948ad2a61725e4a1a930b1d0e2c0c6948b08aa2f09fc37545a39b4e168aa58c60515c14c760dd94b0a0af415c56f45a38b46108418384ad0b4614fc16d8407263954563309518aa173d04a04847d0dd153861dc94850c3a004ca70531da6924b4488681f50556081c1bf815912a64c744ca4b798c3e51245bc881c9ecb188c3b98f64aa071da437354498c3e52122d1c30705b6335433c86a70b465122a78d4a504fe537e37386eb08fa1df2a24ccd5080e1f1427985110a3216a4a2494a510e61b94041877ca8930e94a369448a96f0ddc2df54af836e3d02a36cb4d0736422e41a90868b470eec16dc2db0cf21a1c885908b0b460b6c3438307095a52bc285946ca95f539c16d54ad92b22af2a36c6a71b1e20d4a36508b8b460b6c33c8687060e5094885908aa8cb285c3f554258b4a206c372508b860e168c590908b28492c8628b8b20a84b51942d182db0cf2529418385c1080e1f1428c85a90dca1dcc1e1949718ae3d049e390a7284a2f8c4d5546da60a17da590c01908fe53c22d1cb21060e0b6c33c85a2a8c72b6427a8ae6a6b7363c2fb45a38b461f1297fc08129bd2c861838b210032145ca85522993aa273c61a8bc90f92202c5884d8f8316363a590cb212117108416d4b2185b61a1c33c8307089a442c228843f0d5e1a9c590908b106a002a845c4ad2116062c2fb508b895a17dc6c7c18d06392c868858b210bda2d3425685c1080e0f0c0e887c50a32363c06f91ad1dff0d0418b4d8f874a363c77f4be397c6368a77fc4f31dfe4d6c4ca4eff98662b545548a95185b0ce46164b21a216521425685c1080e17dc0c5818728820e946c787c509e630cca828abb07122b6216dc30721160b6c0dd85a522663bfc59084dd00293bfe845830705b6169489981bb1dfe4d247b685e70a7214fc2f485c1080e114491483c50bce06ec2e0881b0c4627c40088d150c8e54544a9522983761ac435a83c50c4652da77fc4ad19aa4bfc00d8a6700290b6ea36908b060e10fc203844d08a2112c914850b0a7e179c9a484131dfe545c16d545f95f6)) (q (ReplayFast.packedGroup 6 0x2b6c8118bd8ab4353cc0804f7581123dd2acfc50b2a82150aaced4c500c5566e3a786a0aa13142caa0940d1382442e04394ca8cf34d6c50788271db61fec3fe8cd5169a0adc33c910aa6b7564c16d8a0f26b61adc28595090a7e56661a1831b0f8a565e0f589deaa13113428595090a8618bca628c08a6b70b6c507959319aa109466f86b726b5252627a8948a6b73ebc034959700d21f1428c935b042a079c8c555978f86550418e81eb141556564d2878cab271aac5075591a5fe2b9aac7c5d716154d6e0338faf16a30c7418b834f01bd283e5078b5126b6179c2f68b4d0d0e19e4ac6c39f1ef13ef67de8c06ab172b1cac4cc0718ce3a129adcb51141e1084256868726b5561e3f587e71d4a1bcc6038ac49ef31f1428c8da096a3283c7bc8b510ff61a9c41a4b51941e1a9c5a8558595862c1455891471539560e0d08b28ab0340442a8557f811208a2abec5bb2afa056a7b6cf6d160955f628c85b6aaeb02747a0832ea8831bcc3c64f95817a04525a8cb511ef2283c16d94410a22113421f86af28fa3e5419985f92aea0c1c623948fa91e2c22abdc863158555e6199832eaacf1464ab35577816a00f2a20cf7916a2283c20384210d5e5102a47d48f158e0e24587557595962c445898ab929d20e2419b89d0aae72b242eb8abaa9e706e4a795571a87a2c42a79c1b10b7541be8378adaa88353cca20556f9d0a52b25a8ca0f0d4e2d42939c47d24e549be23e926eaad70eac914c60515792d469148f79141e1a1c203844d087e10843578317066655aca798b11287a2d42ab6c5b9017617e407088090aaa2ba2914cf79141e101c226843f08421abc914956b8a225512914d4f3158e2c3c5888ad716120eac3a785d724523742a79c7c9137e2f54a7987c9137a2f24ab594a7066e0eac5534b51aad62b1c5878ae515ae3e345a89274aad71f444de8bc9294e0eac5648abb1cd22af2ab4c36d06ce06740a2556786620274aae803e9ef3283c7bc8801083e46b2ab2ca95201e2aa27bcc2db1ef21894aad93c0aac72aac3688ae2aac3052c035555b8c4a0b6c8ad500d8022053ca87806a9ef3283c2108a0f05b640347bc5447a14e004c68a94471355403628c86870cf2101caad86230d4e40340098f9f2abf20dc40f555d844e0cc2aadc82122b620daaa9d489160953867cf94c0a5ff175c566500d8c464bfc4ce4f79a9ce283e8068a0f0f86142c66f94e1010e0214aa986e50efa53847bc8a0f0f86142c66f95530dd6547c16d8625283216ea0bbccc902ee30caaa9cf792a3e53848069443010a021c16d862526e954de17d8aaea9c3283c285842500d2019c66f85190f863de4a8f94e10dca1bacaa99316aa570cfca4f54e19ef2547c3fd900d106a3de4507850b19be547c28c842500ce056c2dd85f90a2213cc80682db080e1ae4a7093b5189d538635c87c9137e26f46228c9b286a15540708a46941f3de4a8f8a0f21b6021c4e084772915283ea958f792a3e403416d844d087e283ca888800a98b02bc01e4a0faa3e109466f80670b6e16f40ad94c5002e188c507877529c154ae7bc951f2a561134a9b842519be019ca8985bca86f085c6f64f79a01a0b6ca1b8f790f86142c28c8cd5084a337c03380690dca1baca2f93172aa6021c3be86252781554e0ad88bd09ba16eaaa8cad1297b554456c545f8dca0b8c3754f7985b652f47bc945f0372291aa2fd00d286e113421f8f7928be5314aa98f770c66022423e86e50dd219840b78289055a0c7429f9540aaa750dc226843f2a89531666a842519be019c03485bd21b63e047c280170ae23ddc31986e901120a22a2fd437201a113421f8f7908963d9416d8407298a554ca2f555999962162a2fc625189e517c3ba85c12846150c06a8994aaa74034a1b94bd05b611347bc843f08963d94a62841d0c4a554aaabc7751f6d555611282ea90b3004442c5553880e554c2a180d501ba01ac3e489bf188a21643ba90510101216668a801312a6216400e54c58c4a33542128cdf00ce16f47c295190eea1ba49a8c83726a13de68069437297a5314713841d089a3de4aa9c53f2692553e1069260aa7f08040f94f798b6e11f42a195011ef254faa87c77504f21b9aa86c15500fd531680682db278150de8068407286e142c28894c4a86f4034203950f286e1134a845439841a0c5aa1bd54f080e337c2db85f9286e50e47f785d72a1955464be8ad4aa9f101caa7950f8b82543aaa7d54f266b113499a554fa922101c21f844d28923fbca20950d0f9226fc6228d270cda51baa84d509281a54d42a1554b89ae2702a9dc2ad063952f680686b8a66b5424a0685430c4a532a806d335201a547ca5e87c30a16423466f8a5aa97b4cd421f844d201a547c6b9908d10021e6ca5e9511883a46b2a5ed51f084a337c03380690b6e16f486d93a11f0a02d404494bca01b4cd480687c30a1614642128cdf00d21bac98b81e900ce3ebc6d054238cc222f4373500da8464cd480684ad19aa14fc9a486b508965444a9d954b2a9b1b743e2554baa8e01fc0aa85bf2a9306e405d55478cc209f4375553baa2220c4a4190510f6a01fc15486e701f25452a88c8312a221db49a6876b002625b44ce8951129a2654aa48389066e0eac95a500d8d6a4032a41c14b02aa54ec03554198362055419881ed00fd4036a119335087e) (q (ReplayFast.packedGroup 6 0x1ac3be8151294a10fa889d1130a2e14644ca51139ed63f2c4ca45b5909a196435382db0d22082c2da8bfc9c070e94a7d45b58a2e1464889801d0f9211dc2da874f137a4b445e48e7306f516be937902308fe16bc2d284771c0644aa7e5c1592b922d6c2df94f1294a11dc23e806b2b8200427b5c47f080a1b9426d90229b9721cc14381f308fa1b9c173877c909b1a9c4268b111626372c32d865d12da330c583865129d22c345fa898b1c7e3e242e0845f21dd372e1a98b1105b61a441088ab90f922a1e5838b0d0e8e1944a748a25151a26fc4e28bf513163a645b08e3f1e7a3e2436482f70d3605e4247926c909b1a9c2c68307109a191c54385f926b6278c4f089e51bd2262c74c8dcb143a29545848b0f16064cfcad78df90de6027c36386c90f1612dc24583ed08ce077c7e54a878f860c1c54395d4995332a44054a878cf6197432d87c3150e0ccc96980692bb2020c03f80810d5e5352543c3070f861f2c4de8bc910160e94ae495c4909b1a9c183835305b616343488211150e17e49ad89e313c227946f48c3513163a643e48ab516122c3c58195af225a1bcc3288c130d8e1b243c58b8b096e122c1f6884c950f0b6c348820b04261a9c5438b09161e2c0c3798f6b0a3256ca7b5cb0f2bb22654ae895d9132a1704ada85ad0fce10144ea84271bd256ba543c3071ed62a1aaedd3490a8d57660ac95b516b52a1e10595d90a2e146454355d98416572459682132bb216e42db815102ae01ac239808105160de41889574abb317049a487c9137e26f45fa8bc926b62db4a2d94570fce1bcc5698e6915c1575e2198404abab2c245878b03267e57245ad83a50b823cd44054dcb8bf2372aae9c5172ba316e42db815108e601aaae7c5c11a0157365828e171615572e2e0845f0b6d57260ac8b5b234a0dec2df9349031a571e25185f6ab8b197432d95b127d92cb65968082ab870b6c34855c1836e5702853c011214d57060c580baa3e31db48f855bf88fa1dac37255b7a79e56daadec479010556ee23c80149ff701a47fd55b99b1e3682adbd5b10ae956d62df84a325a248c6918837aab674cfc3e286910a2e082c4ca55b18cb6197401e55af94c62c0aad6c517002a055c2df55ab830216faad4d1ad1b41112e8d6844aab17562c588559581021deaac0d2d116a155e6328869e84430884a9f555b808200f42b9555593c24d6aaa4cc611b452dae1cd8b6aaa671f244df8bf50b4654b66ea8aa2aa57169c8d29348a9cf364455b54e58452462aa3dc3012aa951c62eb8fbc9b97372c3e44da7976e087a16dcda705b551a626784dd0f6949ce28b90db24e6517c00a546190563842371c5b30dc5380ea3085b3087e17e41c0827f050a01ac0c48e032a9253d2895d0230b660dea701c995003a25b4701912aa8c316f4a23c3750dd550be6628b0e9b970c1c6e5535b860e202278acb03161e331457d4e03807a00fcabc4c139b3a1d246094dfb860e37ea683c6f31a0e3cf26f6d42f15cd1b46ac78ad48cf3262c364444d96021b44558443f850e0e0216dc67905b610fc22684ad0a7e4d2469bd2d11e2a4432226c44d087e142c2a1867905b60374a73841d25a201ac1bc87c504f609fc3314cd58846443221fc67905b610fc2568cd525a20dec0ac8dec887f113421f4a0f938a2d84531444b863a049418b443f8cf20b6c50790ef14d6101c9ad8425087e019c22586b10d6e34dc8e794491c0534de439944707063fbca488d370cda2d5c62289d7134a52fc55b8b0b20422c12a23c37903d22d42a19c5d715a534de7f7949115fa2be45578af728de1d1c17d8d372b29380e4d58953003a26744da86490e06380c93a4f9f844e0baa7b6cbf5297d112e9ad8425091219e4535844b05b6283c877840728e21ad4a23887328663e7c28885b721b617e430e801305020de41c1946724ce3db4a308cc5998a3dfaa30cb0f156e1d64ac04f6d96062ac419b8f6ca4cf2bec5578fed2b013e7e535840721de1094244944700d2019cad4887314d654b47cf87c32a6616da7cfca6b10e654b441884071f0643bc7cf92671b413e7e00994ab1f3e0b643da5267870621cca3480891c5e1d1426e85bb06ea07cc10b9461161e499c55b5461a8f654ac4f1895915c150ce9ad82db0cf2283c2038a6b21de109424494710d6a511c43994612ab65394a19552ba8f6275469d4f839f062bf2a23c995135625440408953006224a44ce808300fe19243e485d7288e26fc67c84f909f62f545fa879d0a5a05d43f55471a6b619e453582db141e43bc20386b92b5621cc7f794710a2216dc86d861d2a5556ae4ca8081010601fcaac55a9842a497c0f4837906220ca2ad3cb031cae2ac2ad2cdab168d54c657d953115a1568e5898b0d15722c1ca7495938e8e4f22a55d4ab0025560619b8c46a9cb13cca72915b0c4616c45b89446aa3f1da4a0f535b8cf20b6c50790ef1bd9444e439808320471b94a2f877c9bdb1a1c20f92d106f605446d04a0f8942337c968868706f20dec88681590ef209fc13d94e28cf3283c9ad95932a3e1fec3e98801235a128433c850b2a82444a33cd35b2b26547c5078801074246b4250839f0ff620b43ea87d30cf20b6c21f84510d6e30248c58f81042e497c2dd85bd2b020c6c2fc8f770f8613cc05e93911fde513481183071bda308a811c40715fe) (ReplayFast.packedGroup 6 0x381a47dc80913c2262c5fa89e31a6642ec7048f7f1a762df424c82a102f212fc8059208915f299451a804f06722a443e489c516c2218c10b89f30c0a2aaa027c7590f962ed44df89c5137a2d845e48a63205613141d681a500ee39f44618ba5043e0fbc0f088ec80973fbc19b804a809b31145fa927680971d642c687cb176a311c4df89c5137a271c4e48c0516c22f2461f885714c622bc3f19041009a012c048804f011e024c83483e11d0a07d41c1839314d2492418b88fb017a0d0408d92aca08340ac0d284c51316086410d80370eb2225473e88cf174a3a141f7904111d922be3e589bd179240ac4e28b6114c626fc4e488570eb22ed410c821b188e579c457850b0bf21634a9895cb151154c60d284c513162fd401b88951cfa233c5d283ef11da54c4820d26700ae09c482043ef898a15341f7842eabcf40ac0d284c5188a31e410c821b0eb2351c1d2898b006e1634af38b290122024c54483e11d0a1be41c1918314d1579e4c58bf5006e41e447692672a630d4c1aa8d3b2a4d499e47a88cf2bd922be3e589bf17ea31143ac8ad914da3dfc67a84992bcd026e3ac839d1fde163453c8aaf0136499c19b87cb137e27144de898b16c22f245319413205613141d288952a5223d496d82630d9e411c1f6846681370e7455787591fde026c19b87cb188e27145b095e328b1026e19b8ad115fa292453c8a110eb23fbc3e58c47137e27144de8bd516c22f245319413225a40ac2628895034a245c83c8e7d11da2e94a9888af06aa026aa98cad115fa0014052842f0a963654a9885df082157b6457800508ce1b1c36786fd234157ae88295e9923a103aaf3c7cb137a2f244e28b61188e1a64405889507ca245c20755e3988e578c34c55e58eb225fc4f08a631012578e21385f92bbd57863e589bd179227145b089bf17aa311c34c912d101613140d29084abbf15dca4255cb93162fd467a95cb16f946368c69488abab03f42198040aadb218c58053a780d24e9a9c5d38b1f5e4c0a426c33706722a4239fc75915850e7639f8683109a0e728f2d4430d21422e8f28bff0742422a984c0d5242949a61cc9302873b1abc1ce86a7161a2c1c3a38b1115720bec98486ef24d1510ea21956c873b1a0c39f839d109b1c8432c86910d4e2132ab6c213169a4332426c7211099510e15b87210cb2082c8d68477262d0e76a21839d158e1a9c1838e8513ca3a643578b090e7e2ad417d878d0dde4792a6cc213169a2002a21cb370d4e0c1c1ce873f2a5e53d42fc95230ca24c243778bff0e6a1a142f683a1259a0c74199817d0b761f4422f94d5137d4c26353873f23cb422c8d685eb288516be7428aba873b1a9c39f85af17fe0e748454f6b9b222ac26e1c45f0d8d2f2e4c789e48e7f1abc5e58b130e7e2b2c3538b0d162229745128a8d1572577c98487450ea61d446e1833306821f2c55289bf13920e2417d8bf510ae1fa48cb83d91c021c241d48b469b8719645b68ae915721a0cae28f6b2b462a1c37386e50426082c0b7930708ee0214a6095d5065e01aca6c8aa501c25314a7d8dc306322b6c4de818d193647942dc530995722b2c586956d06660d043e58aa513920e24984556d8cb22db434195c51ed6568c109820b262e25b423b851900d653ec068814f20de0c643e4818d137a2f2464d956cabbf2ae45898acb161a2c1ca7495db8e8e4f2276bccbf13192f2e357873f17962b1c58786a716122ad4aef89e910ae576c19983891dad576eaef89e910ae2f2c353873f158e2ad4aed865916121a0cae28f6b2b46084c1059317132a11dc28c806b01a2053c18c80bb070603bc55082fb07560cd41ec55df97961a9c39f8ac7206a2c22aedc6af0d4e2f2c587873f2bb557760718a7aabb72b1c55a8b0916061bcc3a793c987124f22a56c585162d2f2ea5686a717961f22aeac6591ed6568c543820b065e5746077803cab471a4418d865b0cba56725e5cbcb2b4555ee585874f2a4e202a5e5c65916da26f45e48bcb1f1a201ca5354ad8d5e1cfc56486a7154e1f24562874f0b1a26fc4e289bd17ea262c5b08bc910162024abd865916da52b2abdc74f14d255ec561821b0ca21bcc5318e3f0d8e2254a6f83ed091e23d423355c58d0a1c8c96655c18ca61a6258bc50b162d537e68284c5134e37a45314a87a46e2a1c11394deab7b15d4adac4450add568e1838bcaa9f7142c06e95da9c072d044ca4a8783da48da341c68305b51cfe2d786850e7e1c8c8e1815125a2363c1bf8a870db617e487785bd0a2e0dfc1bd82871c052a1e2dd86db06fd1cfe35385af0d0a19dc3778b6d0d5e1cfc03384a509622a1c5818ab516222c2417d943d18252a1e877835329f6142c2db87c90bf226f45e4935b16262a1c55c54fb9b420e0cad187c9137e26f45fa8bc90fd2516c9ad473f8e7e4b4488692d300ca0abc1a08be11c9e037aa7ac307101553564c586c6a8db2d845a2526fa6923372936c065234a0e540ac8da0a25753d45ad5113ab7a534a7e5c62324d5372e1bd85a722b516be35385af28da510a426d443109a2d32299c3b90a65213615b908a8efb0e041758157002516d65358213169916be16d86a7109a19643be8dcb0b6a3dac4b685191f9649bc2d794a503764f4a7b5c5171ed5372e889926f0b5e52940dd90a68efb196443982871b9611dc23e86e70412)))) (q (q (ReplayFast.packedGroup 6 0x22baaefcbf52bbd417e19b89c910ae012c82f809101260f7c96883a52595417e4e28b612bea1924af089bf188a31e45fa877d1f7e201c34c842720be42fcaefd2232bf1417e2fc95df28b53efe16d804b0efa202c3a2885b8bf24b4442d8fbf272a445c30295e690b74d2413f96050dd11df63be839d0096417c38d82db2c02216c3e489bd179220341d294292a51216e38d82db2c021e0442d8aa90f9226fc4de89c7188a2f2472d95fca153004485455fd94ca28d4324880918fa1d94afe85c12915216e38d82db10b5581e25c8698ac0712e431e485bac02216cb0156058b5a0dfab01ce57204e26f455d8bc9101a0e94a14485b8c920cdc72b8c47137e27144de89c70eca31145ea8c0516c22f2472d8c792bc23f7442d56018e3611dc27785eb096557f631f863d23d621bc49884e7081a125c336485b901a31f438d83af10b6522caf6c4772b6b13bc2595429a5963d44a14485b90de216c19b85c1169a18fc53f829107a2010c84281f70485417e3be839d0f02417c5088a7914922b4457e946f0f9226fc4de89c7186a33dc5fa8bc91cb635243f5880918fa18f41528765092e4bd282fc77d0f02417c4fe8a3514ca2aa455b87c9137e27144de89c7186a33dc5fa922316c22f2472d8d491b5631f438792f4aa6324c4273547d81620c7282fc6490efa0e7402587811cae26fc4e289bd138e31145fa8b611792396c63c95e12bea3f7482f8ad9212a488c63e880d075e2ca443789312a61417e4188e57066e311c82f874500d21c7423b84ef1c5f38bc3da82d70dd1417e4df8c45137a2f24406905f217e57ca96fd2d125970dec1bc81512bd9417e4e28b612bea1924af089bf188a31e44de8bc918fa2034af9895197ea488c5ed477d809656d4a3e85f90f021df44fe8a3514ca2aa430287c9155626f42888bc912a22a9cb008e850eca4b2c19c905f15214b2e3e489c910ae26fc62286492596490467d866ea597182c3048b2910fa272442b89bd179226fc5ea95fd25be40dc02a80032496031c83149518e364e4c13f839b16822f844a886612b7e4b2c1bf8157215158061d283ab2c022a9aafec80b0eca2ca4437883f11be0bf48fe477d866e1f2c3be8605159a1444536871b0fc617e435d87812c0645f4afe88aeac070e941d58abb2c033d449c955fd891246b440085c12bfa492e4e38e5b137e31140e792ed0c8a124c92b48af8c1627145b095f50c9257843048b29121e245c4df8c4518f2272442b8713107e495c5c981cd081e0f9434c869f100e08b41ef477d9392215c4e38e5b0e361df404a8091012619142e0924a8efb1df44df8c45137219244e28b612bc231e44e48857180a2f544578cfaabff410441f547dab6a51f44fe8a3514ca2aa455b87c9137e27144de8bf524462d845e48d491b561c3cafc50958e1e4252a3ec7c928fa56d2afec5f9152a181482f8accabf7139c32249d38cbe274aa42c511290a15bc21a843301fa508caad477d938a2d84afa86492bc226fc6228c7917aa1814304860b25be1df473e547d938a2d8432495e1137e311463c89c910ae26f45e48c0517aa57ec544947d15b157ee4e38e5b2bf602540488a6d0bae1912afdc9bf188a42fc91189c516c257d432495e118f22fd4afcc6090c162ca441f95f78bba0e443f555f584361d9494155f3874a549c96883791e120dec13f82150ef20c728bec9c910ae26fc622917cabe32b64206919b2bdf127433655ed84fe01aaaf3c27f20a22d044da50839392215c4df8bf50722420c3f5522397ea3114386922324ad578601c80370d3d56d62fc839d009651642888b6d0c5e197c4a980fd2b6a4f3a9c9cb4d272556161d6880aa70b11dc2594d1185ea3442940c49b0fcd1df65d292ac80970e743c0804b15ee2ac43be92812b4e26f45e495850bce4e143d18f8d14d62b0aac2c9bd17922c14404876518fa28545268a7d137e271c61a8c4517ea396c85f8cf725ea34e62ed8d389be7101c6f982daaa6320fc27385dd039a1902940cab115ee3fbc3e489bd17924a047c68ac32a6241b2826c83f11f24134594553187320e9496d8c1902a205646d094b1855633ca940c7c9137a2f245698b05101a20243b28c7d142a293453e89bf188a2fd485f904117b73a54940477d80962ac41ce8af7142a293453e8fef0f9227144de89c7139230145b08bc90efa2d5c5ed88570c0a2b84a58947d15a552c62f39385222e1e8c16d547d866e182c3048605115e202c3b28e7d174a4ab4842917d99f626e2457c3370c16182440383ad225a4b7c73e89b903f60a7c152885f048626ec021477d8f9226fc4de8bc9160a17e455888af0c0a2b843be833b203e2a723bec5f90c0a2b844e28b612962202c3a2850b1392215c2bb901f2bbe51f496c856f084e10cc2a080fd01fe3b2401e934922fa085c17f958504f60edc3be54b1900e578ca5848af938a2d846d58c45217e2fd45ea85f9142a293453e8ad3208222bc199833b153a57845e8953120be2b82af0ca15149a29f41d2880720221a6457084c52a631864594900b107d4b7e3059084a01717848fc87ea915f31145699041138a2d846d590bf115e402a956c007043210bc34f5041881a1c34336500b97a22fd474a8a15149a29f441f92de915f2b4c50a8a4d14fa201caf0409b839a1912025c39d1fde1d6404d804b115e) (ReplayFast.packedGroup 6 0x56b2447c1510b7d216e96e806a84e70e541818272871b00f401f8bdc84e709fc10682bc8097216c3d1804b0e661cc45a691ad0ffd012e025839d15f61634587888f009623ec5638b0f073a216c3778afb0e3e3d5438e906502ca2ad44fe85f9158e2c3c3248a8514aa287456b95710c0a182430595d7071a14447f5827291f7012c587839d15f61634447804b10b61e0438f8f5513fa0e7457d8ab5161e23ec0b286ef0c922a1452a8a1d15ae35242eb95d7071a27544e789d9107e37a45e48e5b126657d463e8bda91f705440b286ef0c922a1452a8a1d0bf249bc56b86090c163524aeb838d13aa20fc6f495f51651216e0258ab5073a0b6c42d88fb16061d6463f8ac71c0620244f488572812142c2f388010a820e0c2c28aa1066a35daa04cb030eb220244f18de92b5e34cc55a8df90432086c5638afb15ae351c56b87591012279c72d89e31c0a27945428a55143a1e0415390191a12212c433902f11022e9c1868841081610a42948d8d018d380e70185e7222e55c2701cac7156a2bec56b8b030eb219245428a55143a3a144f189e513d234cc6f482a710ae351cad788632826131410b95710c1627cc5948aa1107e0cd41c38d7698ff216c63f85e714d531fe02588fb16061d6442d8ab5073a31fc6fc88090436278c4f38d331bd2396cad78ad715f6351c3c08ad7150a295450e8a6b0b822d341488deba03235e631e883f097224ccb024c7f809623ec42d85f9073a0e6453595710bd62d342f6851116da56f46ec80f701be35e469b48fb8096216c47d82db2c0231fc5638f8d13ce46b4a4587fd1cb617045a6879b20a237ac6e08aa09bd70d0418c8317019a0aac7014c7f8096216c16d960118fe50a40dd83b7214e11f43b5934b2a0e09fc5a64c7f8096216c16d9601285252141db83b90f8656fc85348fb8bf255c428882db1f7e58048d6948b0ffa2d343cd9051132a502407e84450ae9216e025839d15f61634587885b111f23ec447850b0b1a23ec2fc8b030eb2572caf2943c91f72c0c3ac8a85143a23ec4048deb2b5d223e56b8ab5073a2bec5878b030df21d648b18ac7073a2bec5818759161e1df42fc8649150a28742c6835318fe2b9428895cb2b7a223c4bf89e101c203dcaeb95af282640ac5509185039e0cd4933c0c5022931fe57d8b030eb22c3c3be8649150a295450e86170c3213d463f83ad1652233c9338271225a078c4d9897ea4cf1be4364935d131a0e4469995fe98ff2c0c3ac8afb0c922a1452a8c7f205610344f189e11bd223644c58863282644b49338b28a90b0ee41db90a708fa1daca5b86e8a81356f407f940929093eb63308fac97b72ca427391eb0c8122be1d68bda90b7012c587839d05b62bec55a88af295a2a8442d8ac72ab6528a6c6c059107e24dc6c655eb8ec610b434c4d8d9652139c6c6555b8a1617e4ab885771f7e151406a8e2f8c5e556a42dd5e30c924b4496f83a510b620344f189e713d234cc64e8e5b10ae42fca568aa10a3a2a1450e8335039e44d41ed82ed072238bc572863f21b21f9402c95eb0cd938be28585771f7e445c2a2934901aa09fca5a899490b7578c96f885b0ed61db41dc90a6915f012c1ce8e2f15f509ce32482730eca2604afa4273965239f45d28272871b42fc38788ae84e7233c35d883f02ca45041c685f713aa273c2dc8de911e604cc956827306d538be56b8b0f156a57cc7179471158d38be55a8b0f0efa19243c085d72bae582c96f806908ee13bc71787450ed61db440490a713c2055c5fa92069c5f20c4717560b8bae2a1452a8a1d074a20344f189e113ce37a45fa8e5b2bea3a5402c883f126e581425a960987720edc85356059652139c0e38640abe72c3c16d85f92be611dc27784b30b8255c42888fbf0b7e04ccb028ac707560e246039589139e1d1447986e904c60daab02c87302b22652af9c5f9161e1df456b82db0c922a1452a8a1d2ae2175c304860b0a223efcaeb96052be62b1c60389db10ae451c82e8aa0abe74b7caf98e72ac0b1df44f189e11bd22fd4afa95f8abe72a1452a8a1d0e8a1d94594883f02ca01ac2fb905116b62652aebc70d208222be4728d488efb42fc47290948097012c3be948d00961df4af188af0bce522a9cad34927293efe32f847f2bad22be1ce88af00961df416d94ad0f92272442b89bd17922abc54d833b15fa578c8638ac125be0e947df880c915f012c3be95e3115e179c38d948a915f012c3be88af291b1c7c7aa89fda692142ca7d80dd291922be1ce878100961df4af188af05b627f2813c043048527f681389fd146a299455b92f5295a2a42813d4ad0f9219244df89c5137a31145b08bc918f2578440683a52be64b7c8138a6915264bd63e483391baa26fc4de89c7188e17742ed8bf51792396c3b18765212a4bd2457c04b0efa22bcaf1c71d08ee13bc20e85e5096522be025877d0bf222bc38f934924de1de466586491be64852457c8af2bc62adaafec29100d5578e5328a3513fa1f2482fc9bf138a26f45fa922316c22f2484a8dab2bf122be59b87c9138a2d8416d864900961df43c0833720be22bc40395e32add22be19b89c910ae202c8be87452bce17e428e86bb295a577c2e088aeabcf024404983deabbf33744ae9493a6124854a419492915f0cdc4e28b612bea1924af089bf188a31e4aef8aa32496)) (q (ReplayFast.packedGroup 6 0x87a4a8c951142229e45248af915fa51bc3a787c9137e27144de8bf51d322f243f38e931016202438483ad2bf12546a5e895116161f244e289bd16c22f24634821716161d3c63c880a997f19840f94c79874a49624a8c97d1502286452887c9137e26f482f8bc918fa311463c8bf50c922024406874f0eca2a0458595ff12a1265e0c18185063110a65498c0715450fc6571897d15cd012e35a804b073a2c442148cbf157217e457f864914ba2a3419b87cb137e27144de89c7139231145b08c9b187e396c42b8df307e2147428585e70a8e4ab488b8541017a0e0c5748585154a073c8c089bb21b2190c08d811503420b1411c82350ce21a6c88284bd202a103a1f8c39d00962bfc3248b1115720cdc65f87cb137e31146f98adb1ca22b2c4cb9615255a2c1c1c191ad1a8e0fc439884ef08be12ca4cbccbf2be6265a728ccbf08520e649138b4d0b4e584c7284cbf8d6a32faa5ac4fb018d32fe1ce804b15722c4c21485f915fe19245888a25151a1e0465f90eb12ce26fc4e28c4516c237cc85f94b5288a52b455254459baa073c2ed85dd288a190aa5ac5f90c9228945468adb2082175c80c863d288b20fc49984e7097a581aa00c58525c94b76817940116854b562138c6e91f71c7496e479f842a07ac0f48c7e88531e7c47d95b92be646b41d0873105b610a42858cdd242a3e04a65831325aa0caa214c8fb0f3e46b4025839d2b7257cc39882db0ff61eac259845f091258545838acb07062c441f8cadb0f92272442b89c516c226fc5ea8aff0c9229745128a8d0d6a2ae419b82a7282652d42ec90371a12219c43f95fb288a07dc817852911da0c343ce80c707e2073c21483db2c230ea459455fb8816147c476830d06162d0aaf9c5eb235956e63cf839911f71e7c47d8997255b4ab43ff499780962b2c1ce8aff0c922c442e085e7169a2b6c14887c9137e31144cb8d47296b1f244e48857138e396c4e28b6114ba289454687810d6a2ae419b941320e635640e683870c8a52d41ed4d599a1220fc4378933038e57ea4cbcb1105222b2c3f18adb0f92272442b89c71cb626fc5ea85c115fe192452e8a25151a1e0435a8ab9066e265c206924b288a14b455281f51ab1265e2e08997203207341c3864507b612ec1d394b587523c2a4cbcc450b8221ac4cb87130cfa19bc20581f50f3a027cadc48fb8f3e012c47d8e51244d4ab63d18800a44f29ac3d192b89ca3012c58385c10bce17ac5a6804b15b60e7457f8b110f9226fc6228d471392215c4e38e5b138a2d845ea829106a61f8c728922706f60dfc1d282ab25a60ccc1ed81cf06822a92913c04b073a2bfc1a98adb05222c443e489bf17aa27145b089c71cb631146a38e510c9204cc3e489c910ae271c72d89c516c20a441a98a5d144a2a343c086b515720cdca099073244e073443a83db017a0e9469b52279a1220fc826886f12660694b0250738eb61a642628dea9ca3192452e8a25151a1e0447c901923f205d40e685270c8a12ec27389310d6a247c81792ad157123ee38d9611169a58943cd87fc8f3f012c1ce8aff16222c4c65f89d50f3e0e0c69d8b0711f63ebcb1387eb0fd2142c2e086ef12ba16dc16d95df242a4c243a286e10dba036c18a896d154a07cc19c8c95842e2ed247dcb13070634ec5838c95272a1c7c47d8e5116b63374af9896c9ca339445894c9596260e0c56d8c9520e61bbc2eb87f0a0e72c4c1c18d3b160e25745ad896d050e52140ab83b9070132569138b128f3f32fc4ea804b16260e7457f8649192a41cc56591f50dde3e2cb13850b0b6e11dc66e895d05b6577c3cf86e1242a4c243bc94b512d9589e0258b13197e2754ae3cacb180e175c56d546780060c2c0ed9568a0e70e740258aff0c9232fc4ea8c952c220e7402595c7197e27545898f8b0fd205e41c78b0706a6263457f86491622289454694670a1616dc22f8b7d0d9a35842ed875d03b641caa33d5c716260d4c5128a8d0b1a2b6c2ef8d09119a249c35a8b0715fe19245888ab921d6519c4e28b612825519e58985df160e3e2c57f8649162243aca3389bf0816147c4d98d6103ba09c436486cd0eb6119ab08cb5b12ba25b41438f0906fe06cc0a88f55290932565898aff16221704ae38c07192a2b2a65fc04b197e2c42ae3cb1316223e2c6734c95992a1bbc7aa818b16fe358264ac8fb2b8e5214b13896d08fa50ac64a55c782ae571cb08926eab8f055c1bd837f036e0a1c4b68519017616fc0c595c6ac4f52149e9896d050a2f82b12c27f11f641445f0896cac470b841bd562185b612cab0fc0bd1b29587613b8378ac37179c66d908d0ff6310c4b9817f281a48526e1c9891b853ede7aa876d1f6d586600b80de996332c44df404b8d6a012ab0bcbc92a5240aab0ac71b05b6522c95b87ab2709584e1cd961184fe0dfab07c1cf018d58065a685eb2c01583604a80910c89582e43c892507dd58068d695ae82e705cc66955ff8e1e358415087e8abe7055ca424dcd964a3732139c71f04e557962858540abaf0e54a1c55af841a4c0aaadc083090552dea3794baa90b1984adf948500254f2e00d865f279552163b694229b3f197c23f84051b3e3e6aa1ec65f08fe270aa04cc0712994b7623b8872a4a711dc0c5806a9fd7175c4d54e03ab92494c0084c7f90b62f6e23b86ea91f7197c23f95bf23e2) (q (ReplayFast.packedGroup 6 0x1e94af18cf313fb27f40354cf38096589c3d282db0f92271c72d89c516c226fc5fa95e30ed20a448288cf328fa17046ee881f103a3f2ca12862527bd51f6a5695e30a16589c3b487810a8e4c24aef95410bf211fc7ee8957133a24044a98649288937762e087ab00961da482882db2c4e3774931915b0c4a27c49efc5a50cbe555c0088dca9bbb1704285804b1032287c5908dcb01aa15149ef83c1088a3d940084dcba8122672679c3bb25bd1e9635a804b2c4e1da46e587a30e3a1c7c7aa87a528fa33cc6ee881f1f96525a6eed5070f923774024858b299a1094b1584550a322cbc21c4ddd9bba533632f847f0dda4c1c40f4cf38ed2584ca668cf30dda169440e55078c3e20726eec0d7137e2fd4b178519029e3772a66d6270ed217040c5818d063e0ccc3e589bf17ea0d0440e84290bf23752a3ed6291ea9274e28b89d29b971ad46e5530faa3e2b9a6e5c04b0ed2372c37395bf2a0e4c3c03293cb05b651f4a6694850c4a525c8ad54cd8092019498394cca8fb4c3c032804b0ed2372c3738cf328f9547eac88c071579372ea83930f00ca4f2c6e582db0096589c3b487c30cc22cbc35a951eabdb20649da551f8096547c3e480492bda26faa8fc065042a51f606b8d52a61f541c6e582db009651f40358477270a1eac987547d8096589ca3e87c9137e2fd4a838dcb0ed24144b1887c30cbe58b4597962f2a3e456c31293b50021547e3e4951f137d58c63b490512c4e58c2b16c04900961da482896270f9226fca838dcb05b61f0c32f8b2f2bdb5334a8fd51f17ea58bc1e08010a99b012c8ad881f1e063e443d594ccaa3f1894a7f547daa0e372c02596272bda1f244df8bf528fa547c03583a30f8611dcaa0942ca8fb589c3b49051041a58b4adf86e70dca543c156947cac5b0d2c32f831b019a58baaf6c04b0ed20b6c6e595ed00d64144a8396270f9226fc5fa962d2c6356fc37386e52a1e0ab4155947d88fe51f4b17c99d1fd65022a3ec51928fa004431285b8ac5b012cb13865f2c5603341a089deac5726744a68feb198d541e02595072c530e5c0a88c64aa0f372c025950704fe0e548c9550785b61da40358477270a541c3d5881e9b97012c6e596279052489ab12c3bf2952005400889aaa69f375495140f181e200f26e5cffb00961da435a8dcb269e5894b0995bf0dce1b942d2915b292e4c1ab12cffb009617dcb128477261d4d3e35a8ffb00961e7c9a796250302063463256258f561ad40248ffb05b6012c3b4951f0bee1f0c330865f08ee1ba4459915b1e063e44a66c58b08a9372e35a804b1b9653340c5818d2c2b0d0418c56138cc208546c754cd9ff64f2c3b4951f0bee0e8c3308477042a1ba418e8289019a02026e5c04b0d6a1f244df8ffb0f3e372c9a7cd8f1ff61da42fb84ef1c2253326e5cbf50d6a3fec3cf85c100961da46c7951f0bee1f0c33084770dd20a14459926322b6372c31283830fd63452890cfdd178242fc5d5932c916720649a785be873b2d8474c875325060b0c3c6404f8ea61e0c8908b288097210c1ce804b009e1ae41158835244e2c34583874715fe1bc458887c9138a39bc74c8b610f1a2d1417982f903b222ca982c5e70a161ffc3fd8399235a12bc2528defaa824852421c39d00961ae41158def14f2292457c8afb0e9e4c147f78af70f9226fc4e289bd16c22f245318b451b0e40ac8fb860b059e210a6b2cd652055582e59885ed2bff2d2c3ff4843ac16210aafdc27f17c157ce2f593770ff956e60ac8082aaf71efc29354bd93162e02997c5eb0ff54a1659888009e034a144f14defa65e3c04025804f073a1ae49829601067e20d43ff87fb073246b41d084a51bde0c6caa0851118f14c1602594bd009d37be377864903ea0834337806b12e212945e4935b0bf237bcab84f01873a012c35c804706964cbc584874f0c92013ca5e8b030de24c14a928399158e3a144f189e51a6637a474c8f00aa4b20d43ff530580960e7435c9305009d52f641a92269ec305447b0885aa65f013c1ce804b0d724cbc41a9227060e489cb0087ff07321f244de8bc92a5e3a14914541592ba019ca4583a1062e0c7412780d102fa345c2dd86610db607ca9dfc46f08e610e29c3c0d716614cbe027804b106a0e7435c92270a22580476c87fb0ffe3b741cc91ad16de5492982c34b0bd62d348d69438a5eb13c422a52598a2240744f990110c3a18840875227a60a4ada80ac20d00d5096e4e19394809f013c0258b0d073a2bfc589864929721ae480a8aa50672503c0fa870304b627428a1c04528294056027839d15fe1924589804b161a52e435c834b202a1f24a0789bf03ea31145ea8bf51be652b456d906f0bae149c91580bd277d405680a8cc2a0bf4cbc9a450158e0619246228bf51be642dc6a48ada9ca3575c9a44c798a2e14649c34843901623b416781e11085254614381f2809f012c1ce94b90d7225440278af90e9e381c3a78afd149229e450887c9137e27144de8bf51d322f24749880b075a450cafc404f8f9231e4324822b137e26f46228bc91be655eca568aa306722c2c3a7804e98f31f244be8a5114322a0432489bf20be311497a8df3295a2a7a4a8c04b073a52e44a886b8809f20242fc8b0b0e9e2ed45448a590c9220245e691f70c16516c02783a5075a01dc2888b052b92230c7df91cf03ae) (ReplayFast.packedGroup 6 0x96e23e825a846f1e9402582371b3e456c0178c4e9b3f1e940258237105227f2170c2e1269616948464d59905250923d6cf552b7d08de3d28ac7161e0e2457d864914aa28743c0804b0f5a2b5c2eb87eb13aa273c4ec8d331c0a32746f48e5b208208dc8428ae524ea13d46ca840b1bbe2eac052830b107a24cc4fe8d58846f2c3c56b8649158e0e242eb87eb13aa34cc82089d91cb637a464e8e05139e295450e87810f3608dc7818ae524ea13d46ca840b1bbe2eac052830b107a24cc6acc4e722b617e431e42378f361e8c5878ad70c922b1c1c485d70fd62754699904113b6215c4ec8e5b186a37a45428a55143a1e041d288190d6a2ad485f83c30782429c25a8d9f2b4e504c7048d59039a08da6cfd48508fa50ac9868ffb0b6d33163b8881e93fb0f0c1e08fcb214d1eb64fe87a5161e2bec56383891a76276472d8cc5080e1aec285804b1b3e456c2fc86230c4a3774a5687c5154237643d681cf02b6100c31f85c10b79367e4fe87a5161e2bec56383891a76276c42b8cc5080e0e9435a8ab5295a2a8419a90c293fb1e940258b030ed227f4a12881f0f4a012c1e08c4e93fb012c3d28b030a162bec32487a305b651144bf90730c4a313ca4295e31bba27f46cf95570102169498450738096456c3d28b030f46012c16d87ab0ed241cc9a48b2120a22654a4683c30782429a839d273270a41caa22c7a305b61eac5638b0f17ea301c2e09273270a5114312948526122652a22d27305b61da4839d49319b92de65668d5715cd1e9602587a516f241cc3118625273b0eec9ce9338a867004c00a8952a2434d945a68733073635c2842c61f210941ce02593df16f13e0e3a293a48f4b2de41a987a51fde1e04025858d105241cc2fc861f103245f43e489bf138a26f44e389c9188a2fd44c58b611936396c42b8fdd0d6a44847c18a2114b22bf456c8ae72be22adc80c84f5209e0cdca098bab1fa220fcac1904c9f07482c5088a49155e2b447c18adf28de504c27a8e950c7a1fac3f38bab09260a946ac520b99ea3dfc69d86f91c12009c24c838302f20a841bc8d0904c6249c364920b0d9944863e489c71cb626f464d89c516c226fc5ea8c451fde2bdc5828ad315622b846f9904109ea0cdc8908d94a2fb012c40c86250c461e8c16d87ab0a161f143d68403002a54ac25989fd25a25872839c04b0f364e945bc4df3a8662c125bcc04b20e62de48be8df2a7df0f04017517d9f8a2d32842c5112a0e56f47e5915b0ee252ba6f9cd73229a4ab26bed519002a35f25bcc7a520e63fbc0258b790f9226fc4e289bd17aa2fd45b08c9b24ce288452c8a8915fa2b245828ad91be64c3c27a86b51bbe2eac55b830b28260a9c19b8fcb210a06446e48d149be7144430f950722b63f2c3b8919b1a292de683987a51fde012c2858b7922fa2bf43e489bf188a37cc7e594ad0f8a3764a22862514a64fbc68a5445903a456c3b89335878634528bec7c90d6a4cd42fc850b0f4a3fbc3c089bf138a271c6228bf516c2396c2d185c1280245f299ac04b0f4a1f244df8bf50b46170428593352a3d2de6285861f22b6466c2bb8b78a337187c0db95bca0e71e947f7804b105241cc2fc861f23361f244df89c5137a271c6228bf51936396c933930f1fba288452c8afd15922c1456c84f52be240646ef85530d6a0c2c186842b156e21041538866a337012c83988190c4a188c2fc87a510521e8c16d850b295a54cc2e087c50a8e1eb42019540a2fb3f748be8a1115822bdc54d91f50e0251128becfdd2a0a466c50a8ab122fa2a72a82ca01154e2a4c8bed0bf288941ce3d2804b10523fbc3c0917d0f9226fc4e289bd138e27246228bd517ea2d8464d8e5b10ae499c5108a5915122bf45648b0515b2351c839930f09ea377c5d5830b22b60e9435a8ab7066e504c15391fb210a20fc30381c712664292839c7a5009620a48be87c9137e2fd49338b05188a2bf456c8d4715922a2452c8a21138e396c61f89c516c241cc7f787810a2216e48ad95bd036603847c080b5299645e40b286b5156e03dc1e08323066e504c1538aa31a2a0c7c0e784b503ea04546ac85230ce1499e2d1957328de50cc8cdc6f923e945f6839804b0f460b6ca8f50738f4a012c4148fef0f021704a8287c9137e27144de89c7188a2f545fa8b611936396c2d18a2114b22a2457e8ac9160a2b646a3907315ce466c27a840b1bbe2eac185830d0d6a4b7441e8ab712620cdca0982a72c0a181c84250738f4a012c41485c12a0a1f244df8bf50b462c146228afd15b2351c5448a591442271c72d8c3f138a2d847f787810a22456c1d286b52b7a2adc07080f7066e45f4a098aa320e6073c9338d58aa0b1e9402588290b821f244df8bf50b462b2457e934905221e8c16d8fef0f02456c1d295df137e2fd42d18ae7160a2b2457e8a8914b228844e38e5b138a2d843c086b5295a2adc55195332a0a504c301838724963562b09c0af0201577e5448a211392215c4e38e5b216e2a8c6ea81cf24960ce41ed8645070e12ec8a9551f99ba4854a6581b322b554061de8fad010153eea8094cd8a1616e4a6585469b97004400a8dca9a3f0f0468f548d8a160b6c7b2847d088a16fc0588544a8fb0eec68f54258ed22072939c65f08fe49ca9efc3bb22b533ce371915a8f4b1e94a4686b519e5377603294fa99e7))))) (q (q (q (ReplayFast.packedGroup 6 0x3e1c4c68d33172607d4930504b846e31e42c6868516122b1c35c822b2b7d31e61c682370d72012c3b98775209631e4b00562b969a16a43949546ac03412c342838d00961dd43b990a7046e1ae4913862f2b0654364ae950d0b71412e342838d00961dd43b990a7046e54ca1c6c23720961ae4025838d2c0150fe5a685ed0fee0804a1f5601809608dc3428ac70b1a2c2435c822b20963c54b15858d0d0a08dc5848ac70d7208ac82595bfac023c52ad3c78d2b2b26244d14f1595f62c0c37887470c922c3c8fa83891c6627544eb8f151a0e0be46998e99131e09bc613878b1f0e124c25b9209282b24bc45dc8bb03f9412e11b86b90d0a523482587c30a2e1464adf89952bbe080ca0a8b30aa9b586cb1390a6a097523402582372b4e1ae24ffc7c30b5250844ff50398bae40e2751d04b15c9231617987531c651a1611b88c52a9a56543418ea30f861a14a02937f04122d34b1fd325041653843bd42098e6e082434846859d46144428587c3118a012c11b954d2b2a1a0c40e9647071a59345ff86850e6a1fd4b1f831d0b762c6406b8e4b09a601f2b26c5190a2e1f0c400869104160c44a6b5647969a1fcc76cc2130d213a8e462804b046e5534aca8ea3280a591c76c85b90b6e205c26b8c572c7e05fca35564b958a59266c88aa6ac8f23142f58b4d046e553475194052b2a1f14109839f0cb60c74b2294cb0b7d591626b8482ac7f20045ff86852c7d590e90a8ddd17fe590660b88009d47231475185b9009656542db961b2c4e1f1433b880122f2004423791acac7f05f418e563d839e2a72b1cc21124c13a8e11b88c50096565434186af051f2d3439b9627103a0c243fb8ea3051d466e025919b2c7a16dcb1c95bcac7b012c8cd85ed2b7a3e042df9639ac4e03f4add8b69007958ce2f394ccab2b08dc35c954d118a012cb1985190a161f0cb1c838d280a4dfc847c203211d4dfe28c8517285656521c6c5190a2e589c1c6833f0f86080c111937eac732d342f6820d073e50fab19c2372a9a58e435c96330b6e135c69293b50ef558ee5608e6f158958e611b954d118a012cb19962aac6f460454f563595be2b8c9b08a6eac6708dc35c9601118958c61cf95aeabe357c4568562d95765204293562b8b72586c771917902b658a676e8800ac4f0f04412519ba3363c0ab0dc3c310495816043801908f2056c2df55f18e8e29baaa6c8c5046e553435c87210cb21a0c8f255ef856e56ae0bf806aaa9b012cad587750ee62314aa68c79a44e205c63c54fb88ee55f263cc511067e53ec63c554dab5657bcaa685b6abdf2314ac19226ab572314ad587c30a2e1464adf95df1662345c1019414abbf522c23b86e4ab931264af755bf8f862d342d489c2ab57012c46295a7a44e560c4128b2f07820f0c0878f4117b9560e5a687f72b5d547e1a08100a64b146426b942b0b76082ca3a50f99f5e120a847d47529c216ec26b877a880b136c26b840501053e862df95472a193da63b98f689c9f136c99248c59c9e523411b804b118a55d279ec3311d8b02d476285bf094616e2462c2372a3e393ca468745118a1a0c025808709a2136c26b9323211e01f43e489bf138a26f45b08c9b1e7a2c2c5108a8915922b6455b8b0515ce385ca44865109ea504c896821711da0c3453d83410c0e43e41964f3d93162fd426b80870e8a1a0cad3958309e650acad586d12ae637cc79e865113661bcc7d055ab8fce1bbc7d35583ab0616daad3c7c30cf616fc2db94cb0b8246ec3f5508f8d06142ca6685bf0b8217a409994cb02b6151404f85850f9226fc4e289c7186a2fd45b08e5b2b062c2c5108a89156e2c145738aa31c2e1944a09912d14f6181c84780e5038a21daac1c5c12b0d55d669293c0aa3f1abc462407d8b1601f2727ce4f291a012c3ba8773046e547ca99c3c32781547e00a80132a330044b154e4f918a1964727550784264112a82c45f1f0d4036a11900d01013e1e3288f86a7bf17a49a491c3208a0aac3734ce388fa270a147d0450d220a3c15e48c5a7be08dc35c822b0096338c5858afd0f9226fc4e28c4513163a64448874520864cd457e864916c21d149418b0b0b1a12d43b99491160a51e41ce8ebb0d8e087c4629208a66b20841749334a91b08dc448804aa84b52446734feb88fa27fa671d3df046e012c410881d05d2338c3e489bf17ea50943b993e307863faaa12cbf524cd338e025823727be208440e82e919c650940d98cdd0b8252343e44ce38a161dcc26b85bf0b6e3b8c67154fbaaea03cc52354af96920ab41d154938e0647d28e8d31523a247d2a46c9bf17ea51163f387eb07123e627f5c011002647447f587e6a3a3004400991d112a5508623b9420a84b0054008801312a6007475785c129f52316462892ea7bf08dc41b520b80ce12c4abe42378d4e08da8bec8292c3544861df807f211b1464ae450858cb256fa679c17f07451e9666e92150366532a147c65d051d08de025823722421e940258237210a313c6798b03077a0afc30f86250c4617e45878afb0c922a142c69073211a45f49ce508d92ca251c37c8ae50c922a1450e8ad709ea175c6ab904f0aa618fc80d89d50152065469986b514f638240fb8ab499e733cc3d18e1099e70a143b883bd23e233cc374508580964f7c11b5073988a2fd44c5920a9b3f11f43d695ab165d) (ReplayFast.packedGroup 6 0x269c05e91ad1a66381446c8d9517b2122418685d908160f5a08ed63f194a16241a18fef1d0a278c4f089e5193a37a44c58e990d321a6c213821717360384b26811d155241ec555411d81c20bec6c887930dde138416d8455023a0c643fb91ad0966117caf8907b2c695936569907b15c128dea29855103ea28daa29cabd15962b045538ac30c0a0bec3788c12946f514c55c8aaf15623a143788a36a8a7593457f95291536514c742564dac9a46625d1c6f11745466658386f11b2246645c9564d87563a144f289e91d32215c6c893690de22a72ab6c28f045e50ccb1f8ac5161a2b5458083071d0a278c64e8de92ada298c10b842717365934288857d0ad95936070907b15c550ce147822f2866489c3ea86d1a44e58fc8f287c30a32145c3688d170e4e2cc43fa92cd0632079c06b929cac7f20b47e28b4d22d545368a687fea9771ab41a194bb0f893c161a18d530aa1349e7828d26ac5b20743b99334ac030f0486b55db8aea4f3c01e55bf96161d3c58955b395f21d3c57f55a189621d0aac4c98b1f0d54fe109831aa74f01fc04180811af94bd6020808325e943e61838747160d08be117850b051e0d0c87c86830d5a3774a5d93a7269201ac95f93090a82161c1d183170416018c01e84732b4152ee33d86772b4543e61478343045e142c63c944b21f21f14a5d87391bb20b6c6ee94e10cc607bc0f58b9b23160c6c1e180db020153863e2960508064f8c29a8c08a977142c35b91e4a897160ca25422f851e1aac11754a58d5a0d0ca5254b38026536aa52c6830cb257143e295a30a32145c10594d6a6ff03849bf54a181c2018a9bfcb9b1812085c1d294fd16892a1e32c86ad0d060d0c3e295c50a32145c3488a87041600f45cd422f851e1adc9bf8afd0c9231e4585822f21f22c4c3a78511051e50cc2be94910ada109c638897f188a19bc0fa9071868641c29bfc22f21f231e4a4a937f15f22bfc3a790f915fe51bcac450f9851e1adc288828f0afa56f42b68535086a10cc67787c50faa523c33090f92965523ea6289dea6ff0a3c35b937ea91b1d648b1537f845e4dfca19c51123ca0a3a9bfc28f18f24dfca50515f9e822e6a7f5d15f0fcd349e9e48aa88da32a1c5cd918b036e0d7ea5283c4845f31e414786d115922b6457384f50d6e2adc7f58b0b160a1d1ca488afd0c922a2452c8a2105f636444d389a5135e34cc6f488d91316215c6938d470cde4a0c18686c9081608bc1eb835f23f93fae3688afd18f20a3ca1991e50f86146428b899d287e021c3b9847d1ed2482c7f5543f8686525c604918b293e079c0798550a8672c2c589945b0e9e20244f18c9d1bd2026463480e1042e2e6a368cc790da25244a198a0114d22b145618abd1576520451c8ac12ae61d1c16087e70c0e27544ec8c9d1cb615540ca863ea8670a3c35b8c790da25244a198af915ee576c557543398f20a3c36894911fde499c4ea8d330cde4df60fa834306360c5c05e83831e6a41aca1f8aab15c24d849e4506b95a6576c5544f3595c61fbc56a46d1851e1adc36849ff802250ca368cf3518f20a3c3688ac515963e64ab98ac1154e0d0c8f287c30a32145c4a689ff1a6638146138d3f2c5927fe4d389d51b2248ac3a28383104a0c5ca4b81e920d51b4663c8f35051e1b4457f8ad128de2b7c1a191e50f86146428b94bb12a627547028d95017a0c6c18c81e7040e3ebc8c587431ed2525a368c28f18f23cd49be834323ca145c28c87c30da22b8c555930f136a1c0c4ea93c91a661d14613882503ea525c18b8faf1fd51b464ff85170a321b44a1fc5d7288a27546998e05184e34fc6ca46d18c9228645288a8115661b4400e944503ae27544e78d331c0a42fc82092751b2a102c05e92dd06360c6468482071f5e059403549ff8a2e14643e18ad5155226ac38193c90e8a20944ff83c3292e11f47f580672af94df65868adb20de1c0c2eb87e713aa34cc7028343184e149c69fc1f51a7d3cd663c828f0d6e4df479a937f86864dfa79acaf915ee51bc56f8f351abd4dfe4be919b16014df64028833239f47941a18ca50a32145c2a8929d03ce473a997c60529454c860f3803ea3cb0d0c31795990f8a018c32f94c4a33701344bf89e110c640ac10b83a5231541c683885509feb3fd4574508f9fda2bfa79ecad30eb22b6a63cc6b1051d1a1640e868510410e3639a932e851f0e34357828e8d0b393c69245358b6e4c842df428f8d0a08dc29a948f071a1abc342838d009608dc29a868318f20a3c79e8e4f2b7a3b14825d33f0f893cf6a0296332096349462b87c51e7a4cfa825c4db09ae13442db85bf00fa17b47c0815b002e3c561a08062851f1a1463c8237071a012c341919b2c360a3caa694cd0b7216dca6584cb09a61f1403e867b1aa531e6342838d009614d434187c30a32145c4ca820918f22094b13828d041656cc0f9873506424b3263cc38d0d061f0c28b86850a3226541048b4d046e14d4a02963e8a6b0e3434186590a6a1c848f24535871a1a0c11b8685161e14d428c8c79291a1d1455a8ac716124f2437795b298f31abc1c6453597fa0e361c682370d7208ac3428ac71612163463c94051e2a412c3e1851926fe423c28c850b0f862d34a1f820129c2088ca9f937d0a69412e342823718f22c2435c8afb16061bc41c69405209616e42db94cb08be)) (q (ReplayFast.packedGroup 6 0x4674319841f082a082c109828f037206bc03f806b069e1624065812a9e731a9456c83430fc2443c1478f390422113c9c58cf09db71e0456c8adb0cca3b6c843c34322113a8636886230c4a5a0c7508ad9104e0f0494b918a9d431b4431286232d0633147508ad1210e0d0c5fe968da21e4a72843cad5071253bc3cb89db07824ed48434ea195aa0e2436886250c465a0c33287030fd227544eb8d331bd23a6461381f51d420d0c1e090d7298241ae9da91e49d432b4c8358747288252241a686b71d415a2e5378d4708cd0b868718994805f0b840175689829e063ab43c7212cd205bc3734cc587823312b41c011002a5a0aac4c45f2b1133164158cc49e33162402386b71f6218cc0dc81af1e315a164138ca4ad07004c4d556818e8e2b4ab3fc82b1b2d1f6e35885890fb559f625584f0acf7188c312882b1b924c52b3cc7e32b223ef457456778a0210ac4a2567592ba265428c950cac8f22443ba90a69bd700e46f544c389ee130a996c0232659529e40294a6a77703fc9dd5355802e4d5294ec511253901e600b8078ac87591cb2153f183764fc2993c6a7264d545632f951491ff0d2c47f539b89ee4e6a87cc78121f14136af3904c9bd73f746f544c38046130a6c6cfdd1b194cb67ee932c87af4abc1eb558d80ca563242cc01510b14c9604393249ec33d840354e0382b2380a958c09325613b362c48ecc9dc34abc77052f580764bd29aad35502c1327e2168c9ea3bf00948ef5419836650629f8c08527e14cf6034933cacb71954b2d53df8cb24f7a6cfc6231b3d591eb23838c965b50ac5964d3780d234daa84c53f2a1153fe0dd94feaa2b1f0ca8a55678a2e559aa09c651282523fe28488fea633004c98c4da58b863692991c61f264549661a092589f6f01947db55018eea54027dfc5171f7d56de3e195b696432c844ae4eb38a1e3acab39c50925b14ffe2a593fe9f3b19847ce42098cba0822af2c5e72bc94bae04492eaa413123490452a58ace4a928f0c3f523c1016e15d805aace320fc6848b292cb62d0ab37d11f082159b68318e7d03f22102917c3a9038e48bab35c09101260f82b34c72120ed599e2ae822307824ee2b31c6072cc3071c31f565b8ea6087434d56598ea6496c34d48b18ea22ca2235c8db1162154c301846aaadb175c663523383260512842c3ad24653c163028ff293fb20a44fe927a99e71c6484246d1845e596c78286d10a2215f42b787e10a6a392c6798cdf2ad933ce32c8b6c8da308bc62f822f19e63c1483892272cb21b42838c6590e42510c34646d1acb60d0c94e86d10f8a560c2db8e4b19be1b5c8384f059e0a08bc62f53bf9fde23b2782cf052cc64efc28885b92cc202d4ad88b6ca77f598c7828cf32cb608bc9df5293884e4a4a9dfc343253a16e42db87c52756392c18d831904221a048d693bf258959963fa8f5d2359598e78296630a2216e42db93ab0686566418d8b6d0406100c33156639e0a0d0c94e85b90b6e1f149d584030cc607ac18d56618afa15bab2ec4a50e793c166798f05045e59741a787f7169a560c3f083170632081c0908062acbb3c1467987f30fee2d34b2d822f2cba084c34686930f86515418b831d00921f5c9d585bf1c962704b2fc4d308b559767828cf3045e4e143fb85ed06864a743e283191bb2037aaeac57d0ade57542b6565bac7e33cab2cccf3045e595e4138c84a8a722640a250c7980e285c8634cf3a8a61444679822f0afa15bc2b68435086614d45fe8ec51382120cad896569e732aec54a8adb15a63cf41c483ab1d0a073c6b289e9066a215c55483dd04223ce2b2bc4a50d1534b669689e313c2191c70288d917ea37466e8932eacab084498145e38a06178a967c20b259d514ea298cf2aca720cc64256518d1e101c93a545fa8be593e0b786eaa8a70d0c3cb929d28a64bf697e85b89fff3ffc63155ef8cb61a2aad1c18f035a074a819c5c1206550ce21384e108a533ce1a1822f0fc21624a19929d19e6514c97ec5bf1ff6128c99892fd0bed55b62be92c708b952ee1e193c6a9372b445be8ad2a86708bc6f84edb95762b445668edb071218142ee85db20ca1c3ca195453a7560c6418d8faf2bdd50ce5028a6d00b224dc43588e315b656443028f8d13d2215c4f38e5b075616241478a950456073c03ac64307ba139c03a82fc99e716e49d5831b063256641068cf2a53b146428b929d26423ab29d5c0b102fa037a9c2c3431be14cbe3df8b5f06313b6e76d8aba9e0b08bc6424edb95b22b6c56686051f790a3e56c8adb15522b349978a94845f0a3c1178a370a163b6c2f387d30a8633742a0817d05b62cc4a844a37851e1aac51b4d2580321464b2285be946f28dc117828f104e20846de963f244e349426b8f050bd646648d69303045e0a3c51b88272c7e489c6de88211a4a135c7829199194a0d0c2a84f05904e20843fd8edd1e0946662f58b4d235a0ae43fe4a37851e1aac51b508790ae55921c6d087071a46b2341c6ad0d060d0ca5d85190a2e535c1058eb72756568c06b8bfea2cf459c2924a37851e1adc51b5071a70a522a782d49b2af92f6615c8316946f50cc147822f146e0474ab64a37851e0d0c2888b6d20e256f429a81eb0806523a08ed63f21f20d0c7f79453146e04745128a5d151a2bfc5748ab920de2b6c58391990de207d46c88f05062e) (q (ReplayFast.packedGroup 6 0x28dc2124949809204742c58a3715f62b9456b894912ba10966868439010e134c266957d08ba019c2124949a44e01242f687f30fee252418e8da12756146487185bf08fa3cb24a4c1f5296225245a084071a1a46c422e48d7867e2ad457d8b0915ae2c0c3a386f11eca36444bc89ad080e396c58c42e1823a23142fc8ac705c2235c5ed8caf21ca532c8a685b910024e1c94e4cafa44e2d343f987f7062e52c41038b412b392f6e913831b13be0c64a588661235a1fd45ed48d7a44e560c7f042e195ca181c30185f915f62c2456b84f514aa2a1450e858d16061d1c3788f6512f20b842058ab5195e364446b89a7061a37a45398b449ecb1bc43a38ae50c0e180c52a8a85143a176431a878b134e26946998e051bd23a8c4c5866d0cde2d141868b810816148c164966c85c32c0c57d8b0915ca2b5c27a8a55150a16344bc840b195e24fc46b8d95265e02f41d0839f06364ca4101866305c132be378874716ae263c1ce907f2d1532ae08e8ac7051e2c3c462858d195e489c65588190c46189462793b50d723a741a0858b00923cb487187c514a6559a796c65f1876343274ed3b50656435ca4794c11bed32ae2c6811d158e2b5c1478b0f118a2b9450e8a55161232bc27a8a371e5a0d0419f8aa10b16012455a81cf05f63d94186830b1d3a17044ae8d0d084e10e42a984db129e32ac8f44e9d89ea3ddc31f8da312ce101c64e8e9d08b13d963e089451cb6109c7754f2da44e2b5c7968f650b823f84872914d10020c5c18c8b310e52085406b929d0c5d45361d094fb23594396b3a83c30c5e0cac079929c9fc325747f090e5299616e42dd851908fa2654a4b949ea1cb59d41e1855c9fc30c6c18c8203074246b4b3a94fa9ecb2b1c185830d244e295450e8ad71eee4cbc6ca83a1235a0e7c3fb80bd08ee3d9418d85b72afa497c9ee929c9eef13d449c8bd51936259482785532cc618fc21581cf1fc13d969978d95074246b405e8477063655f410196749e5b13d43e0894511b6396c213904f01c20cb419582e50786205c04e8f65099613849c88f2d0c7932be56b8ae5143a2a1452a8b0915f613d458187472d261bc473c8ab5085a10ac19f8caf061a0c2c5a1884110f624ac7bb85d90baa342423382f92b4e29ba7bbc979241229bc4c689911c0a396c6ca8f75a032583c31f4caf89ea1f0446b88db16c2413c6578b44918b20a47e28b4d229a35ca147c11d15ae2b1c57284f514aa2a1450e87e32cf2175c60385f90c06181c4ea89d9146e38147518e5b24ea3654186830b080e02f41478afb1eea4b3c4628bfd1d3e50aca9996469eeb101c58c4e9f8cb2439258cc341067e2a842c58049039e11742708644918b4cbc967953f1f5e0e8c998817f25fa50ac58c428f8bae301c4ec8e5b13aa38144e783891f9e102c96e883d10f624c459488c509ce19140e781cd018d047608e86470c920a3c5608a2b86865a343e2428f823a194432486d10bf23a7c7bb8f751d960a3c8af86ab20e23bbc5708b07145654ba8afcf751d9617e45688adf15fe3e34515c9e3193a4b9a147c6d10c9217e4419828f1db628aa7bbc6d10c4a188c32383430f8a438c28b949f021e0f048af4ea18caa194c32487bb0712175c3f589d513b2381464e8e5b24ea302c6ca9159209e18f405084951fb13a7e32486470da217e494b8f751d9658fc1478a2b0d4a0d0c8c592cf266e08a2515cafd28e22bfa08ec6d1023a2af4a408abb14562b147508f7515963b2c3a7918b1812085c0708e9f20f53a861a186d10bf2188c312931507824ed486b918b1812530417380e1103e15544138947159255cc5fa96912b0d28ae1a18abd15765204b1f8ac92ae659ec7ba8acb1d963024070968f20f5047636885f91d4228ac9be8f751d9604745748ae323163e343a79436823b1b449be8f751d9628ac7bb969b2d3a0d0c8c58c090452005c0f781ed064a294c06b812118a21f84419868326560472b4ed37d0da23dd476583470aba30240dc8f412856038427a85f90aaa32744f18f8d2cf22c4c0dc8f751e8213546358f192b0600ac2de569b961a30241d58c632d330384b4bc9e3193a41ea9bed37d104e5a541c69227068632942a8929d23321f14acc87ff1bb2062406f5695904e31aab49c6f10e8e13d473c8d910856269c4d68d3311b2396c6a3866f061a40643ce537d8da218943118a2b0bf24df45738d15161613d41a183c121ae4ed48c58c092982085c070855512962d845a2969116094df63688a2b0c461894b4993c715c64c3c1a183890782435c4ea89db276a5304699885715560bec4dd8a970f2e2b7c835870326fa309ab49c6d10bf259e2b48cbfd23c95a3e4a38dd197aa2fd46e888ecacf3175c27a8c0713aa27647028c9d11b2396c60592751b2a4564882830d0616406431f8b43039e475e43d80c6a2eb475c6034a2b8da24a5cb1f8f751d9617e460480e103723d0426784dd22ea2b9c5899527145602628bacc0923160d0cb3c84f501c21ac43f085890aaa256c4a381e717ea08a48fa824522e94a5e36886250c46331479ccf41013a2e6a750c6d11d423dd4147963f1d963ce456886ab06861e5c8c58c09259e08a4108895a9e733dd47658ad515b60eac2fc8b15042e462a147cadb051e20ccaa88edb8d563212147c6d11db62b443528f390cb21c64679868b0d1a) (ReplayFast.packedGroup 6 0x2f4740534d95a22b5456d8ad317462aa2740cb5528ae365449c893f16ae41ac57f8e81160d41ae5e494f49e331acc51588fb0cc61f1c08e8399069a515418c820d169a48c4ae98f19275523ee3598a2b11f641aa8e7c307102144ae918837f00d20194a589580a0d70d0c3e280630a2e523a47dc7c7023a0e641a694550632083491880ab27551ace3e3811d239e224c3598cb91056328c7e586251279224e33082872a6650743b5801302ae0dfc47d92d08d6728aca5287c323ca52948e78a2b048b197c3e1963f0f8e04744498245076e41aa122cbdb269a0d3432f8011225611f412294550636016ca6286e906e23022122cbdb002205643e1847d0b7e133c9a686b3069a197ca858be106321b64a6287b3048a2e6aa85cbdb0022056423e85bf099e44ac9a686b3062a016c05d950b0f660dc4122918a97b70ee407c8c0891271e045ed896d010201fc4494b5389ea2d4a076c0cd01da02eaa99c76d050a5072a80c1cf1549473e51587c7023a473c65c94d706ee53c4706893ca9e332e400994a91dd5535e4139226a39f28ac3e3811d29ae1f0c32f86611ec220cc63591ce9ec30e647b095fb14253d865a68a6b0e4e3d82a6bca2b0f8e0474a5280170f3e20cca6b91cf069a329475654d78f8e047451594a50f3e20cc10191ce8f3f0a1c00b839925b651741bf815116622d44a78879ea843508403554a5a1c628dc509549f9056321290fc72d1dc928ae3e3811d14be527c1a183bb19fa3024515865b0cba56c4a6281591a6e487c1c049518cb2082c4a8549f8cb20d0ca5292cf29ad297e5438a5f293d53ee0328213170953de968806b02a248c2973cdd113c1297e35287c7023a0d0c96794d70f86196c52f92e70422084c340804900c600acad892312bb24b447c894d989de115a973d2d30e5a107c6784a5f8d4a0d0c96794d70cb61f0c52f821125ce018a52fd4710e5a1a941a192cf1aa633c406684ad14be53daa6bc343286e1f1487180630a2e00f2a4fc7c7023a16d44198eda950f1f1c08e85b5150d51c61a79416a86f1ab41a69336a82f4b4496983190426035c0354c158e46216a543c65906862ff48718a37253a2a1c3528719259e4674a6b4a8790662a1c60a45b59ed20e641a18683259e0c5c2da8bff02a2467a7b4c6590e4216d434882db0d1922cea30882b1f964a5c9e345ad8cb232e42d683bf278e188c7b4847d0ee6207439288b28b5b32e49318eeb278d0df62d6837ca7bb1e5c54b4ca18b820f641ef83830c763284400493d813a3d0449e53918bf24e92459cb830dda50ac459537da34a0a2a994c6ef12ce241c2e0863b10020e0c4ba53278856570297ece5b13f54b9e07795b0a5431a9474f52978c4a47a61df8820a3631e3475e83e0a2bf12e43514cafa8c220ac7e58caf2d061894410514d81ce2102897c5d92243072c31f5109838e190a872c70721fd281e4b38fdd140d026e04d883ea1af073c86c8d8ca0ff37648714fe19d7e1e2c3a38ab09ef31d1c7bbc2f30f193d9601c8035006e46e2796d5f30ff53c561df8eea997332e40ac92349dd7055c21f8e0d810a18946e99120815716240554dd388fe56b265cc775050a540432f847f0dd90dde311926308fa1dcc5c1942b29a616fc7fd95a106ee1ba2657c3bd2c4932ae3248699208610ac2074a078c9213d473c842d12ce269c4f192a1210a281c437912f1a112f6e23e876b146e2e0c0414b418656374c1984b19901a20241d287451f5928de32f8e0c92f30d244a4c5892211223e23e888f0f59224e68a80112d0602747a0801500264f1c1988953120224a4901889291af11fc143807e90870fc456f42e1aaa22b6a09dc5d717aa2fd465c9274823b04745638ae515ae04ec58888432ae20b8432486511d422bec5819071161d0b865728b11108655c456b84f507563e344f089e3193a154c213907b01c2279c72d901913d2215c702858d2cf22c3c170838d106a1cac46b89490cba3c54550858b0092073c77549498e561a3499394d891af0e34ac182112cca2002170c42b11d22b5c27a8a55150a287457d8fcf11da0c341858b431082342444e838521620dac149826507ba071c53d413b823a2b1c5728ad70276191c324865115f62c0c1478b0f0bae3a8487187c5180e17e428b89d5146e2654702820b2ca10a3e39094432b8641c209dc11d158e29545428a1d15ca2b5c2c6828f161e231458482e1071a235c55a89490bf2313c40c8815057e25e41a08aa102762c0c32c8721084a577a09dc4f50e8e04ec73c80e501c610b42158b2914f623d4137912d282e34624bcca55150a287486b832b298203845fe813b1605252608e828f161e0b8446b8ab5146e41c44a4834100920d042c58b03118a2c244bc8b190622200433f868923661f1258cc747071a5994400831d0dde4eac6c885bb2b1226924bcc38d118a17ac2f68b4d0fee084c7bc8da1063a1f0c0588d250b7e5534725965e92934b3c031894901de56c470689949293154494e802b042621de5a685b882771d1c17d84f51cf21554215894b193a3a645b089671b221e4ca09912d2032125c37b8d0921fe2d0c0e383a9027621da46bc38d04224c0c8d687f511ae57b462748d7946e3d72212c5a5169a1fccaab42e1823a2b1c1478b0f118a32ac2fc8a3705c20d0419f858b0092235c4a485c112ba)))) (q (q (ReplayFast.packedGroup 6 0x55c1df94e6932f265c0e8550baaca2b52a7ec4a909e1539e042937c9c6338c440454d7a9620dfaa52c74917014df69be83809a97352c56a549b961a364455c548f84fe1c7c373546d84f60dfa809d013157151563638bcb1015511e00a80132071352e3a48ad286fb17ac9bb8b4d0bda2cc413f837c96ab50a439384771002511c2dd47f1a9223fbc3f88d4b16a9101626b8b690b7e056498d84049dd751247a08eeaa8930d1c62c543f89a6114a6e9cdd3154550761cc87fea82b159458053af88e612ca9a6c65b0cba020298dc65b0cba020a936c7190cb247c292ccb5b050209dcae98080a0ab2b045658ac512fa2b22775c3471a62043c1954e8d99de1a2c252806a9ba72a7c4be8a9a99df1a3c15c868a8f3f1b440ab908d087e01fa368c085010e374a122c2450a2201e430f86d10afa51242b78435086633bc413882b1d1a3bac7a083bd1e06423462b903916d2389c3cf4b55a9222d5457c479f8afa1e7c6158cfd00921f5482a4eeb810e2d741df8eeb280948761dd8820a39f2c343818afea2570b9c3764dfb9bf61f9a835ca15149a29f45a350499422292453c8b46a073010401e85748f3f03dc1a4879f2021097e180822504bd3fd62eb8dc108513f2eb11837e80f309142be908700f10b763dc87af05ba0c12796c65b0cba26aa77cc7eb0fd237cc37c946e894f116c22c84a709e10d461a888c680f3091403c86839066315203cc2450a223be42be8f2d068615443418b6d00f256640f593ae9ee30ebc87f4f2d8afa496272cce5917351a0e1a186830fc13be61228e818afa30aa72cc10f181138761a38ef89c1b16fc82485b89bdb0e948154deb93c637a46384d9783de0cc2657c2df25b531661db8e1c97c353f45314b798de23642543c80109664dda52fc643145731646c349b581ee3302459d60b1e591e7e087832c8d6700f401f832c86fb0df4a8b45b588321a2a2d6cf7129610fc657f95b312b10dde1d2931a864b48746c342458f8e04742c68325159a09144598ae307e22b7c324837715c22f84a4893612b222b9c5bc8feb13aa275c67684e509c634cc74c898f0816309c6c88e931f0e2e0423381db28290dde4598cb929ae0ddca788e0d278d0fc619287c7023a09142da85ad15c22b9cac886650b1a2b8c3798e3f0f2e275c4ec8a97131e396c0e78f870c7e117c2fc84c1171237b42798b690f8a16fc32d8159136909161928acd0f8e0474574824515c23fd432886b32b222b9c52f8adf07e2355c37c90bb13ae273c2fc898f17921b244058263074a42341c08157068630244a481008eef0844a2a46b3864a09145708ff515d21f1c08e963f0b6a2b8c56f86f1073219441a1831703ea19bc4b8898920d62e041d2826325b509161928ae90f8e04743598a8715be0fc43e3811d112652943e1824523c91ace3bb94a50cbe1aca3bbcf692c7e19843cf46b3936a14647b043258f8e047451586b3064a58fc3bb8ad115a62b646578adb1b360d0c02689e08eef0c943e3811d0eee51844158fcb252e24f23bbc3252c7e1acc6cb8a2b0f021f1c08e8353068616343bb84f51fde37ac74085d720721f9c6e889d5128e38148ac8c0b24ea365420580bd014a277c0eb830e9b2f28ac192963f0d663fbcb3f8d97140a29b45688adb1e7a2b4c56c860512b21be485d89e313c2176c2ee8d3317ea262c3f4909529360e0c4339455123207d442886729b2f16343e3811d06a628ac35983250f0258fc1a68d97105637ac3bb8fef1d02175c3f389d51a6638146ca80bd1cb20c6a740c4f514422c4ca2d8a59160a43745d38d9b13c6278464e898b20f6154c36480a90856078c1874deb8eee13d47f78e811f161be4386870f0bae181450a8a7d1ba2480c4a38965210a37ac2a94e8189ea2884589945b15122c1486e8c9f10122e9c37e86fb13c627844f38c9d1316396c83d8553203202a421588671a1222b449381e31a311dde27a8fef15fe2bf484785d725ce2562192ca2b0d663fbc3e3811d0b1a1ddc5f094911d020c945368ad115aa2b4c56c8aa90e8e36444d283bb20e53cd650b89ba889b58f42264b55955e2bf4ac98af6864b3a043598a2b0f8e04743bb8be10e720d0c1dd8cfd18122d5400b801b03da079c0f78325287e1f141c092d30aa2188c23785ab02424e943f084d12c412d563e3811d0eee0eec60480e1068633f410b8e810d6628ac5f0949113be08a405e82e705be4e948c985f907062d5479a8b0a96ab13d42aa8b55129651b46f94e818eee1f1c08e834d1d020eec2ae4e818d663a043bb4f1996b6574c4af4e818f8e04741dd93b51d020a2c155926c9d031f1c08e83bb18120e04055802a97c30e6441387fd0ffe3b745a69199055e2f845a847778d6628ac3bb949105c23a0478c8aff161a2c4c5838ab921f2355c7738d909e3352441838605101227844f28bf51d32352447dd4e716151dde47d87c7023a0e64359877714560d0c527831709e6081c0f481e7169a216c96d837f173629ac25283a50a6616c407084ab09be109c2ab894b193a2d844f18f19161a385c5834f19860e473c638945891f728ac3e3811d11f620cc740834300c6277c652895b005652c418a837e9d0320cc63548fb94561acc78c87c7023a23ec6ec8399225605445a894b125b60e949a68215057229ac2e081f50f860d0c031959901c2) (ReplayFast.packedGroup 6 0x1074846949104aa4d2429f8bad221a05640fa82071ac2254a12ac41d0826272c28592430b6d04bea56908d0e721de49a485e516f604bc26881592aa104be1ca8f1904f6081c00982bd25a6443418491ed0a76095409744d18ef24d241ca8f1916f617044e5908d016a52b492c8b2d01060ffc44884d12b5e4b1292cc0152a093c661de961c8ef342344e580b50a1616dc2dc81570f9226fc4c5877900d20e5478c95bb248759144484f19a4b2490a3bcc50b0b7216dc22f9215261252444e5877908de3c64a5493c09e33574c78c8f870039423605a8b72880b10844e5850b11220eec3e284050ef642349a653af802a4bd2849c50b26361f12825c64b1c7e33b44eb898f170e2df25bdc3bf02ae46924abc2630d95208e41b8822929b1b1c5bd94be838b552c9d240b59396142c2fc80b5084207145818b09295a2a844a685c12692179c1098b0f0de61f1499f8de30706073c85087ec929b10844e5850b2612412a0e2c0b5084217e40e285c10bce52b44a687c9137e2fd46ea8428929b169c2f29349175a55441ca8fcb0a761894311958900264bd20e2c0b50842142c8498585261207149d787c50cba196c4ab899d129a0074afd895ea75f142c05a861f038a424c2c284212612294c3128623139616ce41b893d077a4ce20e2c61f0a16424c2c284212612294ca0596431032197432d93ec816b272c05a8b0316122bec32581c5080e53840e2903f083a104c20389cb016a2c0c57d8b090de250bc56395090396531c58741cba9165a3439e41c5939602d462782bf15f62c245818a55143a17e4a568aa10b6617049a485e705222c3c67a89d91cb618f431f81cb038a43fa2d9d4ad016a272c30f8b0315f62c24378850b242a16cc563954108be392cb3d8f87258a263c4eb93af23ea2c3a9d7c9cb189e57b498245b393962c0c58487470c3e52b49848a531bba2bec378864b189e2a142c683bd27ce2c3c39c9073134a1e2c27093af07020de42d984b325a14ebe13b828100d64ebc4ca53e79396313c1de93e725b5546e4c58564a9c317042f38ced161d50be57d86250c4643bc4ca959d07064ddca174f8587820cc205ac6250c46272c28e858d016a1d1440a93051f0a5624008801313fe00744af8d2b29c2546c2718b8790a22e1c9044f85816a205498286250c46142c7c284070826107481f951d0b7a54fe2e0953f1985547677180810f8a07aca3a9017a5a256727c2c0b51fde0afc40a930529221d1430f85f90a3a52b43e489bf138a271c5fa8e9916c2396c7ee951d0b821f9ca9f8f852bc22c2c5738afd154632ac31f842d202d547630f89cb016a20549828625295a206c311930914a6594205ac6250c4602d42e085e72d165624008951cad17272c05a85e72cd954fea488c4517ea1f9ca3c551d802654164ff951d1a293e164df89c517ea2d843f395cc816b1894311850b2a7e02d4ac48011002627fc00e895f0de2192c3e489bf188a262c3368407242a5414aa040b58c4a188c4e58f852612035420e940d029e02d4035968b2d1b522c8d6933a9f0b142ca0086250c46187c4e58a531f0a5a2e1e096509f0b54fc312968b1f0a5032b45c50b260a2064a00953f0c3e294c90a954106621f141138403007d59ee1fd8f90acef1264249863caceb2c143258afcacdb0f04aaf52c58d724b12a9fc6250c4654fc49e565f8e8e2be2b28c837267154fe4e5953f077a557aa9fca6b077a187c285873928024b6c60c802b27cd54ee828850b011211f4a9f80830dd203540b7953aac8f25742db85b908ee052c7aa9482ac7f06cc412562982aa16fab12c65919dd096e3b9847d1706096a329c6532ced588e65c893c85531ba415487b2ac4320dc6b1560f86820caab05c8151032179c28587c528521b8c39386e90b7a0dd440055fb87121bcc19c89d0a6c7084c397869296e7142c2f385b70b7205445b99362ab730eecadc55f39e061e6441055d9906e4872aeac303041a0982ae0cde3274d017e109805eab734e948d287710ede56b60ab893c96e70dd45b98800ab431f2483989beab3b004c14094a906f1564e1a59336966b452459a4f859dc645e4b148f849edb3db44df55818c4a188cac480130cc534ae3788d2aaaa303545d654e193fe429c68a8ed716f94eee5818afb0df22c3a96cc535090638340338f80975b44341ca82ab06fd2e360e78a9a9397142c4e5861f171a4b64aea9497162f4eec8c549cb975a20ac285938d1396479458b51aba356129a8c7d5371ca32a6c4dd8aae9397160c4e586ab08424b1c09795509bb300ac1984b17962e142c1a187c51bb2463c0f7803f0806560411283f91bba5624a708e510b6d562631186250029560611482e7143e018c5298824a31f0d0c5cd918f0651096e285825aaafb34cc613425b8c461dcc23e825b0b7e197cadc41878022005401d418383a2060c0c38542aacb196497c505f8b7e3b8c8004b178b0e142c97280db069e417c2c3834f162e0b6c3f055518a16160c873842125f2179461d84f108a52eb6a6e850b2d222eb2948c9d3261202025d6d2910c4620841dd92910c4608bc5d65291a5224e0c3bd881d103e18947a0810f17354a466a68fe7010a0ba462b95511042187c9485551aaa2438aa6ec58329b955467fe8dd8a7634ec44ef554d8a2e11fc800553f8b7e16dc0c09604aa67)) (q (ReplayFast.packedGroup 6 0x1f344df89c5138e27246228bf511d22d8472d88571fba096caf0846b09a2394461f909b19f20a8c3868d0910ce22644938c3f21360f84a3381cf10822a5c28081c489a32a8c4dd8ab688d7495c8fa8afc85ff3d5403582ff1f510956285862f1972187c2a392912cf65502110d3490b4a3eda0e2c42b08d5034e0a780d2825f04bc4e580b5046e142c0e285e9269217941108421082614fc12a87c506120ac4268954b0ede198c29a94971b2d134605a850b2c4e20943d9931d09da35f2110c1c5269217a44e580b5046e088439d825e84431e94a5681c50bca4d242f4812f139602d411b850b0f8a08843b8876f1afa0f0c41087a109a2208c61d44d188a6115c29d954f009108862f285e9016a142cb138825078635f483f85e90a16581427694ad0bca4d24800815b274e1344110820708ae14ec93080488f4b07149a4812f04ab56e405a41c5825e142c2db85b904aa10844e08087038a542477194e322f21f140f5831c838b142c09785b7038a09562859401025e16e42db89cb016a08dc9848ddd222e00ac42c87710ede56b43d2894d1d1a197432d82552ab525363e28331080607bc3314859825e21643d2882490b304bc9d248238aee2a3a13ac4d10b7d09361459192844313b4a1f41cb8ee2589a097c12f0396108483f41cb825e02d40e586a7261203549a4830904bd072e83f812f8c4a188c05a917d1396088420384212992088420980b50ee202040e584130102187c2859401025d08863128623016a272c6ee82212b12004c0208187046e115c277806b26c6093212fc2130d25093628595810f8908866ee80b504424d3439d8e8e844352b430f8a531396188c2fc80b522fa142c11085c1046e09343e283c10656101461d83330092115c270825f0f9a2c3c31e8e1f0b45097e80489c6849b0ef4a954221a42a52b430f8a530a160884aa087c501f6100c0404221877a0cac198831305be0de20e5d34905fe09d41e08f9e825f294c07dc3c12ab903b61a2804704bd02d605a850b025e108420e81cb049a03544118b73045e21644a68dc3010e055411085b901da02ec29c80fb23562cb40244dc380223dbc3b9953b26912536097841d049a02d40e588231299216671b87429047005c28585e72a1a38ba126c12f03963acc05a8413083a370c1268421080e272c2858823214e332c42c4eb3816a104c20e8dc3049a1084285808519721dd404094230e860aec15c9475063a14fc2dc41cb825e107405a89cb0c4618940e580110eea38bcb364e3785760ae46f14e2f81aa179ca4591ad1d66074cb448b3083971894311812f083a104c2108407016a272c6e181cb2ab2313a0e5c0b5025e104c28581ca9b87142c2f3948b0c5e345a5b9ccb916e5348e3ba962699df463c57c425b9a462a4a126c50b04b627c2110d56124dd072e3178080825f02d44e5850b025e072c9a485e50bce52b4110801901aa15142bb824d045e58941848b2d19de1dcca9d4cef89e210e49624b2d81aa553a184c05b267509362858cb904b6380a110c12f016a142c11085771f7e38ba110d4ad016a04bc0e585e70bca4d242e089cb0a160c2411789f12c4a13c41108b2d19de114c29d824c99df30ec3e2424dac4a274c22b92c500fe0834330827d063609340f9499198e22bf2110c0852a9a10e411092c48613179c2f280b5139632e412d94f11e2a2644184801513fe429c68a853b0c920074a0781f522192dee71b8c6e96e7096c78a8010965b429c009925893e3021c23e9000932302d412d94f11e2a4eba4a6c9cb0eea22420e5c12f016a142c597895d0b72377498481cb2b5a5334411c62f00fd072e0428cb902b504be05a86230c4a04bc0e5894d269217942d284f1132252b44f8958900260044020882293e352b405a85a513224d24311861f0eea555c4f8805b0572197c61d8de3104526469a485e90cb24f7c8e190450eea593a4a6c1cb025e187c05a850b2802377498492152a8211fc23b8e4b2cf601aca8388238c4a188c05a89cb258a08846278d150f9226fc5fa91d08443020413c866104411de6357937a880b0f049f241cb8c4a188cb1180b4825f02d428585e7242e04bcaa084771bba2cc4a45412fac1622ca05ac9cb0a1602d4097877916062c2420284070842107457d8fef03961bc4587874719da3dfc2e089711b8616da3bcc405084202d4097841d0396101ca9f8fef2922142c2db845f0f9226fc622898b2615072ea8485e70395101609780b51396142c3bc882311221f14202907f280a179480084032c89208e1178ddd0a162da441193490bca084c67786930cb6016cae048238a1616e41e494cc880b272c3bc812f016a53343d284048ef304bc05a850b0bce16e41e496328e73083c12c44d189a60fec7064405a80a208a1e4d4052c7d0956033847300fe056a097c0b5025e10846ee825508090c2621093490bca084c1ca8b7b1e32424c886959d002a14ec97a427b84164b0212ac5e717fe29aa097c0b513963fbc0978b0915f609ec2038b73161e09542e08cec84f7272c0978b0315f62c243788a8514aa28742858fef016a14742c68b73161e1d1cae5897f134a1e343c5904309c6412c2e085dd0c6a18ec2db85b9222e117c0998ae51f0e25349938b45131a264414e82c31a66219c87f8ebb1082039c1e488a2825f3fbc05a812f0826) (q (ReplayFast.packedGroup 6 0x3654827966304b5003e05a85f90c3e034c65c811d078218945028a6d147a2b3456c8abb07121f2400789bf138a30d4216842b188a2fd46028b6119ee301c8fa85c10bb61bbc93994851356530404f93b517fa2aa45688337245e27d2007c0b50c3e2b341e085f90f9227144de8b611936154c3dd800e805f034c0178124884b13d43e489bd1936027c84f80811992101c4e942ff8e42570cb34425ba13e25aa092c0d30c3e02d431183c1024a196432f8c3b276a3a7435c83410b1604a60248d0c801f1564007869e824b358c21283c10eea187caef812521c628dc1138d16805f1dd4414802e824b54843e240d3816a0914069861f0bf202d411b8125023a04a49f79591261e37544ea8a97186a1f3419b80ed155504a630f80b5024a047406982370bf21634094825b0f9226fc4de89c7025e326c72d904f1fba0bfc5618b0509a33a84b3c42ff885a2f54605803917ea13d415f865111da0bfc2eb92750fd659dc2eb90192cc621bc1c78d0885ff02a407082bf15920c2c1e08a7b065603941a08aa284b728145368a3d15a63bbc55d8ad904421f3419b8339155203b454a4221871226fc4de8c3517ea23a464d8cf723ea1c0437f8d0904b623b42a9830d0616088212dc8990f7e140c2f1826f2ad104a69f780d2824b187c0698237016a1e0415f85f90252096c52a8a8516062b9456b8b0f0bae13d40928afb1aae27544ec8e05193a396c7e790f70c7a598c2168f0a84b7034c09483bd046e187c2c6825b14e22b845738651024a568456f425b816a034c09482370f0217e42c681250f920ef412d84f51fde0afc4df89c5137a271c6228bd517ea301464d8e5b181643dc82791591fba0bfc21684d115ee37cc80c9041238a35e2268cfdd17ea2f54839946f1d2a49d43f596632cee0e3c82442ff81c20afc5828afd203210b46a3840506560cc455b83330682085c5018d8d1545096e5368ad31dde2b64ad08ad0824b04943128623269a487ca7d901729ed08862158b42838b33949874129877a04a49b2412f937e26f45fa8c9b21ee4c3a092c771077a0564641837b05ae4b4427787b300b6129487740d3816a091430f80b5038a04741de80d30c4a04943e282ff267d04962fc80b50c3e2b9456b84f516122c0c3a386511cf2109c08e83bd025e2fd46228afb0de2355c92b866f161e101c0fa8124838b187c05a85f904b607145708ae326c21f244df89c5186a2fd474c8b61168a085c110838d10324ed41948aab06660d046c88e9b152e4ca46ea4221ab2238fc57341c584b602d431286230bf2071456987c9142a293453e8b0109ea27144de89c7139230145b08c9b1cb6215c2aa90f720320384216842b0782559c3e2832b06621014323934d06660d0410b8ab1013e113454e963d0462039486c9670838b187c05a82bf0c4a188c2fc81c515aa294450c94870f9219444df89c5137a271c4e48c0516c2326c72d88571756155480c80e107820cac1108331080a0ccc1a08ac5042e2acc54f81cf21ae09a411882a9a5de0bd468e88a6838b17e415484f50f9226f464d81c50aa91126215874709ea1f244de8c9b22b226fc5ea8c0b138a3a64476830d06162d0c53d887b122a0394063966f19910bfe0ac8c8318324d42154c25b0c3e02d431185f90e8e2cd421387c9138a26f44e48b611936215c5a28217055215540708f848553085c27983c10f8a0ca419893b52b620d04057858b0092542c25383830cf60c7212dc61f016a17e43e489bf138a271c6228e9916c2396c7ee825b14122b345708ae326c22b7ca1a90191c2e34ac82186f10816138c3c6842f05f24f6212dc0b50bf2187c3e489bd1936188c0c190f7209e109c07083c106564ed41a086b90b1601242534221877a4ce41988caf106d071607089c516c22d1410b8f84824b0ef40698623016a0e6460c81292492306c18b880102a2037c09281232cfa11520c1c7c9138a2d8474c89bf188a2b4c56a8ad10de239bc6948747168a32ac6c8878d1d76247417c88ba825f251c4bf904f001e2d12094cb4d0b4e2daa069c5b116e2530205ac1c5269202d409787690bd23d54828943d01a6578c285812900fe520c06a80bb036e2092094c183016a04bc3b489cb046e07149a485e91eaa088482885c1025245f48538d15030e4c5460389d5186a1f3419983372baa42a2110c4ed08fa0aa20e2c50b025e034c05a87692c8e04a4597940125463dbc009895d1396429c7a08041177a4f1c8be8d15125200c44808237067207140e787cd137e27245fa885704424c546e591f52282430c2ed92ef04ab20fc1d390aa8443142c09780d302522cbcad685b8830704bc06980b52b724e52094c0d3016a347c09740d38c4a188c30f85f9139602d411b812f0ed245f428580d3189e56247a08d150026061c7c881c52546036c2c28183025107160098187067237540e787cd137e271c4e48c451cb6215c32184e108ae4b8c203842113fe495c37787e51f520bb41f040d3825e02d4110812f1ac61894285940103a6272c30f812f19720afc2fc80b5046e578c3b486bb22fa1e042c688190c5e095420384210826020404f80d51476150c323844905fe0594069814f070616f405d86d701c24e8c7d48e9d05da0ccc0e28a1d14aa2bec5878ae515422ad44dd8907121634cc64e8e5b217e156421690d6838b) (ReplayFast.packedGroup 6 0x16c440e874509ae522480082170a9a4a72362c7c9137e31146a384f50ca223b4185830d1392215c4e28b6117aa0cdc15391fb00b224dc312941320e9189627386248b630cfcac191130406088c98191d904b111260078825010e1f244e28b61166a41fc224454f81de140c04380b503960eec5014503801e072c46288bb26e90fee9d283bb071b49ec3bd412595aa49ec5b383c32d0503be05a81cb001e16343c08a8f045e03bc5048a41159a2b849b08abd0f9226fc4e289bd139231144c58e9916c2215c4a68b45024a12d41fd8b35104a0e941c68aab05f63a6ca098337084b47f48c843fb95c225343288a4114e228243c08adf286a1bc4737840b1b223aec8ef8182824b1decb0d93c681df02d4547800f039608bc5b584b501de1f244e48857138a3a6421283fb14fa2b0c092805f166a20941d2854f0a060e345588d911a9e4fea1c6cb650719153e199833727124b3c55891130422033418d45038ea61f244e48857138a3a6459686c5091213947f091ad2ca9049605a800f151e08bc0e58b6b096a03bc1fd8ac30f9227145b089bf17aa109427a80870f023fbc57b907f1f9e11241d285030d36085c0928333066e4e24558854d808e4ee2092c7c9138a2d8499384f5137e2f547e78a7d1816272442b8e9923f61534741812507be32841ec821b2c7a36541c18ab1017a50b22a6c4f5137e2f547e78c0b138e396c4de8c9b188a30d4303922f2cc6189482785b113a6039c75d8b428a0729f43e484b50f021d143a9881d165a0ccc19b93891562011cac19667222511264128d1308910fee2c684b50f9226fc5ea8c0b1392215c4e28b611d32262c62289bd084a13d4007822f0f021f8c32887471c2e2d14881894d264e109c10b81830a060e3459a8b65104a2a9cb2583a5066e504c37a83fa8a071e0405a8ac12c7641fc3788d291a5607d4b25840709c24c0c9308bdd08a60e8409080de8307377c186830b224a140a077c0b5151e003c0e5822f16d61e045698183071a2cd441283a501de0cdc5b28aa881df0e343a380b5147a28143e889c5137a271c4e48e9916c2326c42b894d1c2e2d14993821701de15345b28aa905f63a6ca0991fd21fd153630381c70aaa0f7c07082fb17ba2aa2281c30d061620f400488bf125e3464136835b16e103be10b80b514da281425a84f30a0615342a787c52636228c5398aa917ba0cfc10880ef12b5228e72d81c72cc6419c4514b35871a02d459a8b4d0bda17ac3fb82132b520c740588d2496e34fec10f4b6b8f021dec41283c3292e4f8c00881870082129c35983410b152d9610896652605017e1c685c1169a1fcc02f8e86966b135c99285b6965b272442b89bf17aa04944e48857038e3b043124a8f8f02072c00780b5274a294e1dd94051405272e3e289cb0b7d280e1cc92db183205440ac84491b4207b44ffc2ab0515274e31a93289397056498d496b84220d2c18b4501885a14024a6c2f90dee1e3224ad10318161e343c584951d05242e1df882491770f0ca4b93e329b521de378874d04da3644aca8b8090b33f3c5eb8d468c4b271c72d89bd1936181c82781950c8514d6079960e8a03180c87b4425807200d490d8a4087f747ec826428f817a49220e5c0b5048a072c00783c1104220943b888368397072c212800f051e14045728511010a0224b1383c10eea315c11792e92002216472589c107f618920e5c00f1a46003c0e5853490b3022496c80fb01011e9655d8ac9158633a4562467b8b82149a311c6d721e514d60448085001e188c29a85110782589c62b92e92002270472587c9138a2d8433d934d16d919eeb13874507823fbc34c8427177a03dc9da92c48c4b2ef407b8457276a012229ac501010a02240078ae115c61f244e28b61168a085c1e085348c47003c0e58425077a003c9e04501801e072c0078d23001e140404495752c4d187ea6585b88b631f244df8bd5181647e468482a5054235822d2cb85041e01aa280c54b001e109411785010b62021404485a48b63021404487750cb21c847ad94232a1e4f2c80694c110ed1696b1383c118ae14d622483310a323b12280c00f1a461402092cc0b024a2ca2280c54b010a0224007962720fe315c1e084498652547c1984425877a003c94782e325b50a3e3b88b6484b7392c9fb4125a3f6579c741883f070a0f62018c385107d003e05a82450c4a188c007861f278e02d4b4185f90062345449e84d1262900c600786230c4a004cac480110062231400e4031801e313c2fc80b50c461894b41861f278e1f244de8c9b21ee413c4e38e5b127a4c5400980112b12406401889ff024a257c097c659051d04963e489c516c2004c00889291e82027432884492826034a018c0b50c461894b41893d262a004cac48011125200c47a0809d0c3e4f1c2fc812512be489c40c8330824b19247a0809d2d26034e5ee90a8801f02d4122800e805f00d44b5400f816a187c01780d3197204740e280b50c3e034c65c811d0f9202d42fc861f057e034c65c811d005e188c3129621001e0f040928781137e27144de89c7025e31145ea8bf5180a326c72d8039084e10ac82780e12ace038407d8fdd181613d41e084252032430407086bb276a2ff455b833115fa0cdc10b8fcf140640941eb41258f9255cc6ea8a69147226fc4de89c7025e2f5464d8e5b085a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x4be094805f025e097c23e844884bf04bc0c1c0ef00be072c00790a707863c0c07f8bbd08660df2097c0ef025202d402f85110396003c097808716ce393c40e822f086a2ef466793db01ee11e44ca8b6904b616c4024412f81de017c0e5800f214e09d4097412981de017c0e5800f07764e944108129071a003c0e5805f01de04a412f818282530eec9d280b50a2204a41fd84d709b616dc2df8bbd169a03dc9d58d36830703bc02f85110396003c0c190a6830f055c70640ef80be1444007818701de10d4128d5b70f89056e39787b281df11ac007805f030e393c78180ef0a22224421c822f016a021c0e58e2709d62ef499193db01ee0c8c23784cb08ae01240ad85b91ff64cc42fb8741031609420adc049299645e40ad91bd04a31ecc128831e89d7393c7818511112210e404384d320bd11ae0778187001e0eec9d28821071b1dbc41b40ef830e017c288800f01de0e34727881d08d611f432c90f488d7003c02f818701de0e342888b69010e072c2358ccf27b611bc23c955a88d7017c21a8186871b14449d284d7139503be0c3805f001e0e3423e80ef089310d4991438d816a061c02f800f16ce021c28881cb071a08bc342905f09a6132c66f8bbd27b603dc2d892c4871b003c0c3805f016a14440e583bb274a135c26d85b7177a4f6c5a685ed01ee037c69b4187801e017c28881cb030e0f0c02f8f030e8a003c0e58511030e03fc5de84270f9227145b08c4906610df628887c50c5e1b74b14903881eb03d482d42758a2206dc0d982751779061e00894468307055ca99801b1c1904be1c68f0280bf02d40c1811d0306017c0e5800f025e061c3b99263103a20dc21c87c306f910e623e8773016a27c459785bf1ff6053c7aa930c86fb11f43b980870dda367c3d6816f0a32363ca3b428d817a3c820c3c00f0396017c05a812f03060714590949707865462097c00f0396017c0c1812f0ee611f440e8087030e1f0c3118b2f0b7e1ba43fb94cb02de0c720c3c47d0ee6021c67186ed21c62d340b79476825f017c0c1812f00be060c1468187102e489a0c3c05f001e35640c1828d045e208451b8439030e11ac1be84770da6112431785a929150df61be85bf0b761464b15807e830f072c00780b51e8200440099567030e096c800446b8f86198436e86232a1a3e845a64449a1c601fa1bec14b28322cc4375428d801e072c1178d59016a20945909497078610e4008837d051a061c12d437da0021f0c37689c3260d0a3632c9686825303bc85386d1077e04a4485418380be072c007818304bf0eec931879f12790716412923d1041060e02f81cb001e060a077c77301de2072094c157087e04a403f86df1905060e1dd92631ea250a449e8b4d08ee055c2dd412986fa2d52077c47d170650aca6993930fe609fc374405f80be003c05a8129023a4e941dd8821106e1dbc5878b03016a2b5c2eb81cb001e429ca998157077e03bc1c08383072e098c0f481f10fd6275c94b8825131e20dc3cd87450aca2e149dd4129816a017c09481c503061f2212ac0cd2c7108861e193e300221aca0c1c221030604a4007822f00be26fc12a85d7016a2fd49338bd50396003cac38d951b461fac3f3876f017a101c1c186ef02762094b1c825f06321f0c98d83231ff602ec182814f0f6613ac2fb42558bae02d45fa92670396003c09d87c30cb61974706962f02aa372a0c1c7c9001e16340e5805f016a088457381291592060c12a876f104a0e9425a80870f022c1432884f5045e26fc4e289c713922f544c588ed16c2396c42b830d0616140c2e085d50bb21124235825f080e14a405e828d0f861a042db8d5309a6132c2c593bc851b1f14a7d942b051a082c967832103e5097e2a687c3263616e42db814f08de1cec12f806a8a9b1f14347820b285511ae19f93372c721f0c30f444989ea19444df88ed06160c345fa8c4514b228845448afd0d8a11242358cf90dfa461a224c9bf1316102c2248009126e1892281ca5914422a246ca8da32cc602f42248afd2c722adc19b941323f639f483a887f070a460406344498816002441e892f16524824136875d16e9095602f81cb1a2a0f0c12a8d5d0a6a2a8a12ac58d001e072c02f80b504422b9c0948ac9030634541e18821104a1e843a28b05045e26fc4e28bd516c214d42c58255080e27046d185c129e60cc410b948884ab2c143288ba108a5060e582865109ea29645108a89161622443bd87c90e8e12d44df89c5137a27244c58b6110ae522499381828443017c09480b5001e16345028a6d147a2b3456c8ad3157608bc7778cc70bb61774281822106720cdc54a8449155108861c487cd13a2088438082552569140e56c8ce524cd112610895931aa603347964129816a017c0e5800f274a0eec41088370f361dbc49e953302ae03bc00d8381072e10e40f481ed03e214d45c28cfd0b160cfc094412584221a4a077c157077e0dea02fc05f016a072c08e800f274a27f4529405f8396003c077812500be2b8c93d8b6729750496580927b16ce0f0ca4b93e30022257a02fc0ef001e072c32885030a9e11241d2822f016a04942a6805f1146005c28c94d30b7211bc0a78bff2915228e05a931b2226082c967958d064251fa2a6c0b5024a1f244e28b6116ce2b141178a1914a22a0425a808715f241fc3628ab3067e) (ReplayFast.packedGroup 6 0xd0461692a2803b3ce485380d32152004c00a80110f9200744ce83371392215c7a0809d0662018c1d2834125464da40e7822f07b620a45e7401d9e72429c0098015002200744d587c9137e2fd4007816d14ed007600e82579a2a24f479c90a70f9226fc5fa800f002a004c0088a232811007600a801300220072069c22b01a505b62e6893d2811010627f860f02da154c1f68468807f17345fc403ba516183c801401d8842010403f8083010200ec00e86a70e56116422b85830aee161427790a7278e4a8ca4585c10bce394c53b401d8106020403f842119724f1c00e85c10bce17bc53b92f50bf6160c2c2934f214d007600e87c308420104041803b0a8e00fc27884570cee522a01fc03d010200ec01f87351002476418a831304ae018a00ec421007a333400e806700d21cd445d86910d5e20041888062803b3334041807f0102108465c93c7003a0104494803b120213c497a84570b06161435790a72546012c854833b14ee12043e889c5137a2d8464d801f24f2183421580e301ca29cc5a281830e421a44543945e999b108476987371db132e688b85770bde4bd249ac015002600444068c6317d617e49e389350a2240e2657c349194a20641954b8f837204049528b8e99572b6c2eb8b12932f031429344c3898620220d6c34f1c3640440d68996994312b418e8d8f0a7e17ca5fbcbf70f91321e05e80db0a4e2b6a641c0290a85313e231875b0d8d312653a800f1519306e5fa8bd509ee491c3f38525054a05d424d884b00b2220448e80c7000a02947264bc3800a028c9cd916f177b13042344ba1839a05ac1f04b85a012279a5c1c0650be900c61c3803096e72c4c2ff8af296e33e945894b6b95ce171c56e4b5583660f125a8c9df015e4ec259ac18129ad2cbe3028c63175243da547d06f001e1cbe547872f15992cb67c58b1296432bac57986f915d92a3e3978eec94a7370454b4a2f87121fb20e8cb132b7e20220d4c18503520742501cac518e62b024fed43900d527de382924e93e3084c03549d388b2117426684f119b212a43e190e69397172489049c387ca10ba116cb930f1a3aec14d822d230d219656885c315d516b679d8af30b862b620d3c05b2701066e05585ad1616171c33281a716020d2427f85fb0336005c00d866110ca47047f380db0b0e0e0c18d87eb2642273c19488e71066166440b845f13ed2196330854b0b1a21920cdc6650b5a2c2c2e381a70692040c27f85fb143229444ef80bd01b6033456a86b31b2a0f8c49c88e70b32166c6ca893f16ae24e464d8b53209e424425f819b01d2221c47a907d208211a22d6c1a716020d242fd854b0b1a19940558589190e209c58685ad13c638148f2899515aa39fc2e18d95017a277a4cad1c101b61fdc8d6896d883a15222d6c80d1f1a20241d28ac50e8a3eb47a883991b65069e0d380ab1565069e4ca8c450c9625b433789950b12321c5fa8349188a49dc58588270cca23ac35d85ad0c9607d40fd8317034e12248d64995932a2c34b428b0b0b8e199435d94910c9613fc2fd8a1914a22a040558ab31e2e406c4ea89cf1a66239c337866d217e16642cd81f7091a0f9c7f180ad061d265635d89948b5b172427f85fb0b5926562fd955492db0d0c33286bb29221bec37e84ff0bf6192c4758589190e209c0d385c90b5b437c2cd8ac502660e647e5837f0b5a0c5a0d3c34314322a0435d8d0910ce2c342fd8a1914a22a049ad8307289a278c4f482170432086c6f48329065a57ac99383a501c221bc42081c7027a069a4afcd3f0a51242e2b0912a918b06e431648bb80d62ffc77248a395ae4af4397852690872b645738af30b8632ca3d6d0a11e2d18ce3e48bc318dd18b6316800f0c651e8625885f28e832c245a28b028097003c02546c58e5e1b14293472f89ee13d456e46dd95de49e457146d38b86187e2fd861e8d8b3cec2e18af28d0b210c57446258406088c12e462385e20e9c89a461f937e26f44e38bd51936396c6d1801f0c7a101c94945b1814a05d459e45a981ba160c2108ccd147e082c286850f12d904c606e834f0b0e4d14098454f89ee2bd22a6c64915fd140e615938d0afa091456d8ae91b4a2bd2275c0bd120e34f408a44db86324b4c06e82b900d511ae66d87991001112628e8244837b205440b81bc887319648e186910426082c98b84a300d50fee13886cc81df03bc56a437d831252ba193ce051b2909d638f8a2f0f61097e109868c845f0054a5940d39e82027406941cb8dfe1c044334183802a0044009895e82ab4c9c208412f8e12483a094c747234502d61c1826f06cd003e05a8245001d03be6938ad880bf363c5a8400f80be003c09780ef0252055428880b5010e498c3b9847d18062cbc4f8814f1ff617dc905930c82ab060c077c0ef016a2b5c0978b0f0bae04a4563805f0396003c0aa8e4f1e060e9412f8bbd264611e41178c0707124f6c07b8323064e276c4ca8aa110ae073c86183dd066a0bb455a820304b1097e02f843502ab03bc581812900be14440e5800f214e09d4781874501fe2ef42b7822f0ef61e04af9825f15f610cc21e8e0d0d260554990929884bf02d409780ef15ae2c3c2eb8129158e301c4ec8e5b13ae263c1c48191150a295402f8511001e4d745be826d08be03d42db85bf15423fec0a581cf00d6191424484b71e15)) (q (ReplayFast.packedGroup 6 0x2f544b2893f16ae24e44738c9b15ea170c27b8a8d14ba28945748fb92cc6007c2808da51bbe437c21584e5061a221c38383d69b971d44b03878a9b871e04a4d8ab9097a3afa6d9c7c30dce135c3754da18f86144c2888d9f8dce1bb425284809afb0d0c18b831929620dfc9d5850923c935e628a851300fd1536355854c9ab31f0c96883130a8612b42a24d57876e48ea6a7c08727310d6617d81cf15ea3ee431f896512de23ac42b916f13760d649b44d3f8b862bd25b2cc6b16ca4e3456d4b65869a3bd428e8b6500f23ee25b2c34d1dea2ba427a851d0d6e091457a85c301562a940e78b650c7e2bfc4b38e050a4a327441688271a7e0d1c5868ef515c641ec05580e1153e0cac0e783a526e134fe324882717b20d1c70284f70a4e102c0138d3f14ba236405288410616017c5654d3f9c0a13dc29380bd151a10340138d3318561624552831b018a07d475c886697b31924205840d004e37a427b8c690e9e31cc46c95e1101207844f089e511d6262c74c916f0b32440c05684bf1082234449584690de2304c5c08ce1171508b6383822c930b2f6404e4911acc618f40a188db896e2442443c83f2ce2221c4c280e911b649e2693cedd0ff934961df83bd0021347e314801096b717fc70a495d92ba2d6c03f4be586864b3c108812100c63234080855f0f8904861a18063010a06dca7240afa59e0c6c0318121015e53144ad95b108361a3a28bc51717c933ce143837e91af1964679871924da523c37286e70022507c46b851916b64e4c0c58e0287631d941d8880a9a2f171c68ad1691e2d1de6287850d00fe1f0c21087789a27562c5874d0d8d1a1a2c109842300d533a615c821499c72a9454c803b152d1d0e15c874299bf1f9c589479193521e4266dd2af1421336628c851700fd2d3e0dd8b4e81071d24584408195d62bb47378aee80ff01fc04180810021333e24f86e48297052c2de4ccd8b9a2b6a65cc60f15e532d635c94fd08b9318672b8aa6983b003c56e47ad801e2bbc3ee8827039e52443d68b0a97b74c344124bcf86824042545c72b18512a1e93f8ba9251529de19f95d71da629aa511c8e7139d06be023901d01ee37840d78e1894274d246f749ab8d5e31da4cec6590e421fec34584ad1969254e1a38ab09253207c58846778f0a0f8212bc3c30021074eb408ad4831f074c0c7405f8732017c12b80d5095d095e1cc86b31252209c02f85030cee095c1d2899d016602bc00b93ab142603445988a6b06fe26ac03584a309521f1432386df12a60d0c77a91e492a73ee4315872f12a62f6c5cd8e59042e137c21391b70aa519de281805f002e0e6433b8a231f96284c32c87c5002e1ddc11480b71735288e1cc805f016212ba509c39906fe48c403289aa93db318429349ab80d20abc2f98a6a933b140c02f80170732282c03480650be65a324a9cae915ba3ee456685c314a630744b1467780be24a41cc850f01aa378c18c82130fae3b4c2a1450380be006400b82450a16254c5ad90ef26123d8481f425780be005c1cc8c19016234dc50540df89fe166a02fc929105a209c359839900be29ac12b82450cee0d0c18b8319017a037c9d58edd06fe0dec36c86d5050e1b6ca5883a514260ee477587c50a260ff48ca862b09be085c2708fb9133a26ac56d8af50a06170c95349ab93da2bbc56a89ab24fd27b63a78b1510222b4457589ab93ce396c6d2499d95c62ba458a8ade926b1d3c01d46778cee017c535872107321ddc12b86ef125220b441386b327560dfc1bd8263074a24d45868b07157243e42b29595204124d6183880b13c227944c58e990aca3daca0a4677873212be1a1831884af017c53589290732095c5ff873501ba136c92487d70d12152212bc93500be29ac494882d073226742c1825700d61cf406e82871415095e49486b3095e12acaf28257009219dc3ea845c933b017c535839925b60dfc0d983430632136c95484af127b160caf2493580be29ac1cc80690686136a02fc9290d660e643f989531e92017c76982ab1181017e02f81e90556284c49e818b126a0c6432d87d51e0d24f650980df00d60c6450584ad0faa57ba494c3990ffe24f449489538bce091249ec3990ffa1ffc2588183002e24d47a9806b233e02c499e493580ca062c505492987321ff43ff84b103063d241578ed300d6017c0c581e914151ace1cc834f0632033406b91bf048a0c5c25381e905561acc03580ab29622ffc32d84190d561a2a253c399094d24065678d9515b919de1cc8317063227b4a5880dd094f2a2c96d425787320d34a2e94390632136c06a80dd0e4e467c0ae808503660a2c96d422f9f62129a0d6cbc911ce484a0c1c3990ffa1ffc5d78bff0e6e06046c7820b246105b63818f1681a743ec2c081ad01ee111c2b9409d873e1ff200ecf2315a100562ef86ff0fcd004604e8011074a478a009d6770a49004679c90a701a642a419b801127a61f444de8bc91269004679c90a700261f3c00889be8027034c8548f39066e429a008c257188a3ce485380150026004400e895301a642a472b89c51d3205b437793191726060c0fa9021045e20a48b58d8f188505b606990a91e72429c72b89c910ae004c0698f4100c60d04951809d06620e9479c90a721520cdc0b6822f249a35c20b6c0d321523ce48538f41002602741988063074a) (q (ReplayFast.packedGroup 6 0x3144d84ffd8f9a26fc5fa85df25022f8a00ace95002a3424457922510153f9e91195a49fc31d5cac24fd78c1647ac31f4c1b97aa306c9224fb3868a15fc0d74f6fa3863432756c57725f1372e03f8546989f03543e24b3dabc259c2116c0231679015e02b822c8fe31f8c3f84a138fc6284a362c51d0d892fde4be9202946719246e545b1804616c2287c5d717ed0f260da83c88a1b1944627416182a6539a0aecf6f2c56336206ac50d02b901fe06a807e829b053403f4147828e01fa0a9c15300fd03f607e807e8197032c03f40cf819e01fa066c0cd00fd05660ac807e817302e403f40b3816601fa0aec50f00fd02c6058807e816f02dc03f409f813e01fa00cc01902b9005e00b81609123005c0ae4163802e058a080c017020103be55d81d301dd043e28a88910c52189c0878a32912314544488bbf14670cac51995b10f89383e19a91dc977f0f0c087489184aa3adc0448435279e3ab4108822884ab14545e780f713e60f0c1e08fb316d208a412a807e8a2b142428a8d790a262244196832b01f64c84a4b93f324fa28ee21a857f0ae522466bc850901ee3ada12ccd4f078a0ba46d04205840a1abc12c40d98ae615c431486271b4101e6390811d161e2efc03c8af315b213dc38c8b0b0dde1f244e289c71d32396c06c85cb14ce30cc3c587452b7e22442fc967681b31c8438c811d161e1f244de8bc9138a3a6403c91c302ca1bbc51d811d01b21c643908837167d30562e1966094772c2c5798a8914b2288458995bf18fe45ec51d878c977f03642bb80d90a12470c2108a3e94cf13dc2e58493186503663908ae7023a2c3c06c8aa300f22bcc38c8b0b1512296451091c302ca1bbc79c88370e4a0ce46ae8dd5138a26f44e485c51d322f2464d885703a2183493c80e51d06383c3c640d98e42047458780791e72040c5798ae709fe199406c8ad90f9216b44df89bd138e30cc5ea8c9b1cb659dc88284110d8a49e484f96631fad036608e87190e4220dc37791c300f23ce460a962d0cb203645df8745103e0eec1e1862d09aa299c37681e91aa52efe5879639156e23ec19b8bbe982b2c2c60a8b0e9a470224042862d1a453f0e2fd8a989e732bcc2fd8ae683a32dcc0e84e3790123e34a764be590663ff251dc3af1d05242e0cd8a9e8e4b073c55146db95b22b3c55d8bf31529146651d8a5700fd047632c811d0f8a50dc39287230686571496692cf0242018c05b8be500fe51c420085190782242c71b451985123ce43b986ec823b1c8438c83432b8a594a03cc725001e146408e86db00f1047632c8b6d0e42003c38c811d16162c4c587945b1c55047632c8b6d0e42146439291c30dde04743e489bf17ea1f9c36d8a13a3ea55ca36dc6590a161b6c51d8a12823b04742108ddc98ff2c4cadf8c5c982b38ac5894a1396d201fa0a7c14f00fd1b6e285847f0836284a28cd1c302a21c9439192d1182a33cc36d8c7f0b7e145c28c807e98ff470c0a8872325a233cc7e58f591f86004260ac659182a31fa7e1d42b17f93ede27a8c1e9f6317fc9ad44a783163b4c2f380d50556129a7d2c7bb0fce3e8628f866c9ed7152c2fd8f6b28ad3e7e86c90a49f2317049424f8b865a07bc0314f8582e205e431f4f6f8a1a17bc76987292a8e09f46d984809ed7003c5774caf81b6354a5add10113c52d2e2e38b5a967b166c2cc816907ce2cf2359c3490b122f3c1dd8e2283371acc586800f15de1e5c57c819b15c603dc65780d28d671acc1a788050fc6162471146b396162d2c5718e0b0d66209c49f4b4b961616243cb8ca515f22654122819b15dd0e6e7b0839b16963b4c3fd4f618ffe17c47a94f5b87420c627a8c5870fbd3d2648a891d119a21bc5a180591716180428390de9e83036c0d54f2d8b06388a4c2c1cd0c8524f635b8347048a160c3f047d9873e1f643e989848a07091449e85032a1240f2791c3bf00211cde9b98ed30e6e3f0a78cc45f28bd3c5628885151af236849e8843f26863c226e9cdd315493c2e385838f23b53c1e313926a9b4335e445e8da09e071dcc3ba80109a7f34fc56d4eed874a474a775c0bd2c713b96231936e8443525c1104ee38e361b9a76ec5ff159d3b166fc8ae0905b1ac44164ec187562afa05dc0bb00fd2dde40f81bb103903e6008862d0ee22dda01ec0f9007920b64168c848a9f153c56d4eb3869a0c62750c39924920dfc058817d094d3a76353921e9d1b2ac437c8aae9cdf2f246cd4b1b886615fc58d4e5985be08a2729c65511da078434f4e518c1e3e32727c3a707520e149e142ff8e42196486582ff19413936007908a9c6f1f146918d792a411e863ff87a10ff9349e1d08d26970b2e147c64b3f9b02358c59f80109c5f5a5c6af4e2781ae42d270fd2c30b35386e1ac8aa49c330e845ff4e158ff640143fe4e0d860a1eca701c0d72c2937be91b8330994332844004baf801e17ca21cc1830e424adc5d7800b031a10e2068c0d100fd097e39b825e9bc7208440f94051bc313743164c878bfe297a63dc9f1062d146e35b824523ca0d0c18d855101663b3428d48bb8d5622ea50bc4d903720042443ca1707c1032634085468143046408d80a101911dae3b5876d00211536565893f15b6091457a85c309ee0d2455c81030f2e1ac42a68aff161a221c64389df1cfe566249fc349202227cc63d80d2910f) (ReplayFast.packedGroup 6 0x1bc0388eaa8b471f8c218905f137e2fd482d8b2d001e2c847f78cb7208a171c0ca90390b464034014838320fa4ffc85b8fcb095a06042fa507d9a3e59cc07a80108863292c8398f7120fa10c483e87e320b62cb40078b210b8e41cc7b8834b008e292c35a80ed077608842d184ed13aa116c64e8427086a007c80644318696011c35a80ed0c4a14d4008832b09da5744218845aa0fb1f8c82d8b2d001e2c842e390731ee2011c52586b50b0a15fc746900d0c3e1f22839c7e320b62cb40078b210b8e375430087e320b62cb40078b210b8e41bc65b904514961e0419c81cf1baa1f342fe89c713923aac72d885700de191497791529e830d2c7a0506f8fc6416c596800f07222c842e98d00a0b71f244de8bc91b0626fc5fa90451bce3f7c82d5067872217745fc505f83561f2a82dd5f71d550b4634f82d10d3141461a091be930f261c3f5504d8f9206562fd85c703293e1627b8dd0832b26fc4de89c717ea326c72d87eb054a065268fc6271a3d065647584ff0aaa3e1431f960d11da166c0ca80a91a120d749f5504b8e02361c815918514c5411638686ff15ed40f6310861d00213d9e3d88f670efd40e63f181ab17f1405e2e68c1a9d573aac57b870f20d53aae38086f92091186630c8eaaa01b2b8437c8ade9feb3e2c3e24e8d95a61be456841ab9fea0ccca488e8d03562ada746ce8d1fea0ccca4881ab866e25249dd413181b6161c09881aa9feb3fd474683351ee13fd655b833515453dc654e86f915353c464ea89cf186a2f243e6880d0bfe2bc2736ce6d03622242736d57703620062690c2070639026e31e863f092e3482027c7510f06026c0274c7d98fa1d8c91c46158c2a3c42720c1b702012f0e317807e845b182c88441719ee22aec1228abf0b862f0c3c081710d563dc41228abf157619947208a93039e398c5658e6d12ce25947028bf51fea15f455e85fb2cae08b27facf2502e139b67b88245157e05c43558e6d1919398e2ff8e631fe939063cb817097872b147b88245157e2aec7208bc2a0131aac63b4f7182e23d862c18f258d5632323edd3372c724b3c1bec65b00fd05c61be938d0fb605c49c1837c82e32a9c3ed817106fa3bb62c18c50834f3d840d392b68fb71f6c416837d14070d0c79647dba92a2b243ed8abf06fa142c9c68f708fb72b2c2ff837d15821f6c549938d1e491f6e5608ac5159617fc3a7880913c637a44f28e9913ce396c3ed85c91406109c8218c9d06fa28045348a3901562a9cb2582fb2bea44b45f787070f262af487f886724f24c9c8a647db95961d3c8218a0114d228e431f863d039e07340e384e315263a0c055878d154e1c1cafa90fe86fb2aec1228abf06fa2b2c7768a930b8617fc0e7863f12c62f243ed8e369f3317fc2e184f70116278c7028bd90a493bb6776837d127d3bb61be8acb048a2aec55f8ac1140228e455e860f0b120d246158949154e2b1471b874f05f6278c4f289e71bd23a6472d95f52c961e4c60a901921c901762fd85cd00ba05b21bec245157e2aec7768ac90b9a0d0c804882b158a3e64a2289d713b23a6472d8e6d18562a9c1be964a9cdb16242be8a931cda2af2804c7df0fba16242be86b115262af4a2281cf0bf64282776cabb048a2afc56084f70b8620b45628827140229a451c8c6b194a2a9c54981cf066a0bec7768d331c0a23247e785270a4a0314060840b0f3a0f5c707870704324732776c90712ce0f7c776863ea00b161c3f04ff58bfe38da6a1d5c91a8523f626482c710dd05c65608ac504560bec0b888fd15923e64b248ee9134e0e0c6998c35184e395c0fa88c1158d23f656282fb045620145008a6914721f8c4138ac71cae0cdc5da89c5138e272410b821b1d3230fc42b964b0f26410c38384e3084a23f41d283cb11f20ca419881750682038408a8a9282e32b143a8875306fa2b043248a3914d22b144028ac71cae272442b88fd0706271c72d89bf17ea0cdc3a282fb001e2afc500883702da3fd46c586ef0e0a1c1c3c1880111f217040b891fd240219027faca3914d2201472b89c910ae23f41c189c71cb630fc19b800f157e28040fa81fb062e0c741a080bd152630b40e783a5022a20940d085f910de272c86c8d0891fb0cdc17d93fb07c2065c47e437d8e8e2b0c3a2822b001e2afc5608827159205b44ea8d33184e47941a181f50f8623041be831a9ee347942814f25958a1d3c55382fb140228e440489e313ca279c4f48de91d32396c42b95f52c961e4c4e593690e0e3dc25e1c51d048a2afc3edc4f7105a2b242e38781140229a43ed893917aa3814473896513aa33dc2cc863d0fd61f9c24884b7054a454a3edc82d159213dc2e385250d621e043ed822d139e27644738e5b0b3218f4b3b83e7096e244e2088f2509cd08b65608ac909ee171c2928407248a28045348a390fd61f9c15281750dde126c02c868b123a197432d84110f2e027c0038ff521e208b23edc82d159213dc2e38525248a14743c08a0114d23f3c205891319ea3a548e28d091132249c03988eb12ca27847fa932d0fb645ec565407389ee166c2cc8bc3028601cc23449139576173427b878113aa273c4ec8e0511ce396c9228525081a39042cd8599014605a460a863d028612dc2738913113d39062ff85fb1596390455e4c2f985e082c06a4b239fde2c8a801c5e12003)))) (q (q (ReplayFast.packedGroup 6 0xbec02f817115d20d0c5468a2514ba1f7c3f0854d132a142c88380d5154a2bd40eb81cf066a3f944e5864321b2138c82d890726d2393c4dd505b8c92232464e8de9003e49e421580e31a5e1e744f74fe592ce25bc64e8857003e01bc93c86232bb9153602f8171105a2c3455c8adb048a34fc2a68e1a9d870d0c2be8e23105a017c02e893f23ca14246bc8db11736462c07f825888ab12a422a4ea5aafa27526accdb116a135164168b1315b62f545fa824515ea491c5a6924499eb02f42574b7d839e0cd408c411f823e1faa51bc1b311211e3e3308d5900fe0c723c5c519050e2d2467943598dce1bac26b848085ef0de41dc83b70021017617b89d71d322c1c586867700ba2ae41ac8aff0de23644586435986b214743c78be486b31e5c55286ab05ee276472d89d515b60914646857d15d20d646558fb9236901761a6805d0f162734122478b80ba1ab41ac805d1066387202ec34d1dea24f457a8b0d00ba2bfa1acc3590f1d0176574938d16ca02ac56d8b1300ba2a92026c34300990bde51b8adb0f1e2f945838b0d146e1e3c58986f315b62a34512867715fe05b467a8af50b8217742ed850b127a2ae42c18541080e3df44b88c45131226945be8b8105ee51043c5845f10d6016427188d3125e119c0038b8b06a6567a3c7cadb0f1e33462c3899518a11e3e56d8aa516ca2ae46a2878f19a22c3455c8b070cee0cd40e78c8d0d562bfc378878d2362269c1c18d331d8623023c7c50316ca012455c8af50bf613fc2c1805f02e219dc5528b0d160e194473c8427066a073c64686ab15fe1bc43c691b10f1e26941ad94bc9a8b0bec5864d2f81ca038c5954a37960e3a9451b8d2f06b314745b2835915fe2c1c33b8d4486b32d9455c851d1a7e2c349c28797154a0d647c74d2f961a34bc5894a37960e2c346978a369d4b14741228b070d562bfc58686f10a3a19dc5418b130d6e3a927c7c05f02e13a9628e8aff1a8b017c0b88343157234fc2a78af50c962c343788a8d144a29746c889a7134634cc7e9866f0bf23ee40fa80d30aa12fc64628330946f003c2818b1292a743dc6a289468f0b01fc18c4677a0b643e433b9045146e595a33bc677146e317c3c248d58692401233bd05b0e8e28dc33b8c5f153919de82d90f9001e3e3c0818677039e1d1446a4785a0b61d1c54e90f9001e3e3c33b963d15da28dc752843129de276c322863f10ae1e1c2fd89bb15c2254c77a8ab08cef416c87c800f0e8e2bb44b28bf502da2ddc4b78857153a3e3c51b963d0fce1e145f88ea529de19dc4dd83330fb62ac25f8d05b146e43e40078f8f0e8e1d4c4b38c9d12ca2fd4576816d16ee1f9c385870911d6381453e8a150ea20d4c7f28ae117e2074c27b8e95248a14948358d090c022264493859907ce01ca7f2c00f15da49e41a183bb1fc93e3e3a38f8e91ab23549d2505b860e2c340078aef146e2c04b2b8b0b0b8e242c0e7905b15c617ec27f863f12ca2fd447585990b361af40998a2f0fda4544562505b946e4e125f8cbf10af214247488d590af20df42a28681063935362e6968f2515323e9798ba91bfd257e6228bd512be19c251bc3070fb328dc6478827194a323c4138c6b0fb21aac5bbd65f15ed1f6664787451b7a209c6a68d1f16ee19941a18c510b061f642a8821524be04045cd4131869e04c2647d05b060e2c34822800f15de171c35b8ab30d562c044858af929221f9c0e7833513aa276c6998d3d10ae0d0c70481f506360c5c05e838313760f6c11c83a5191e044282dc6ab292241147f783070e8e2c1c57b800f15da05b44ea89db1a66215c33781f506860c6c05e88c107061adc55882fb13762a746578ad30fde2b84359c6b31d9941165858747160928de87c8b0c8dc728dc3714c899e46224c1d28c8912b91b8e28587c50c5e25740ac8d570b7a472400894ff0dc532d607b901100c63e2c143853314764f4426a86ec969b02f408f444b8af2091479d411f870612ba04ec00f0cca147420387810f8e0e0c56590450b822d342f58835013a1f2499e9199259a0abc4df80bd06fe2f546ca85a727562ba4225834b0246047c51d8cb4a08b003c3c087c70706549281cc74914dd403630a886f244a45ca606c31b0426303418c4f019e02022a7f4c4690b311d563aa8613188d3dc60fa8bb89e47142c96f889308ee1c742f285bd24e6056277dcefb04133b4c1cf82089df730bc77d8bff01ba0e842a3868906393bee7918efb2c820df632e837c9e4730bc2a38efb8846522a104ced30426082418e473788361a42104ced3042617c45ff853f0411032639b80c91da6179c3f9821319420c74104c69104120df2064cc2f14d62ffc39a80dd221a03243e24eab8bf63fa493c4e8d903a207c1de8d1e9bef2c2ca528b04996f35e46fb80cc965b05f473648b18ea622c2525c0b91ad91e3e46c9161134e101c77d878e8c23098c1bf45a38ede3c8c41040718fc6292c03693bb00e225e47b844318b063232038c7e300da4eec52580711d1a160c84340718fc601b49dd80710afa421c52540718fc601c4596806d277614741228b2109ee17347f7900d0c1e073c31f896506863742038c7e300da4eec525882b0d623212036d07300d901be27f861101ca1552036d06f00da10c43f1905f137e416c596800f164232dc7b890170b463a32036d04500da) (ReplayFast.packedGroup 6 0x2cf22a7c57f0096117222ac0d50aee42dc88b8545147e012403f806b0866115204ec9190821013e5888b0d013a013c2a78aff0d1e10846558ce519bd1a3e57f8b1316221f244df89c517ea3a6478b8af500961f9c2e08cab242a37741be868f1ede084460a8b068a9f2c3404e804f16262c443e489bf17ea3c5c57a854f1d5e1f244e38c3f137a326c4e28e99137e2fd45898cab0a16176c2ee85d70b82101c5468a25295a2a9488b85470672073c57480bd212a046c433885f123201142078ebf0c6a44122a7cb331621013e04e8b13161a53a4589870315fe196438587090dde2c44027854f0f9226fc5ea804b0d16101c5b693788a9f32ac56d8b13151a289457a854f0f92340461989bf07120e445ea88eb1a12219c9228899123248841f38410809f2c4c3818aff0e161c243778b11151a289452e8421135631dc3488ab9009607d43e4833705f62bd45b889c5138e2fe474c8c051cb60e4411d804f04363a6c27190ff0c02026a15ccc2f041236ea04ec09d159620d45888b0d144a297415c874b15fe10e4583880315b634fc2a787c90ca243e461989c5137a377c5e28e9906160c341f2911f1fb130568108ab8900730bc21082090a8e0df406e8bff182e200a3a5c2b9106a2c443a58adb034e332c33294cf160e2c445868af50f9212c44df89c511d6262c5b08e99160e192c58686f1151a289452e90f91f1252241ce9043170225343c683e710a23aec7a4474b9622027456582b915ea2a345128a5d0f92170c27b89bf138a26f44e38c3317aa23ac5b08e5b0816149c1cd874b0f7a0c3496e8009107a21ec4928a271eea17ec2fe88b305a22ca2513c601182922ce21784bf098a16623a5cb110572289c57a439b8c9e0c261858dde85730274565883516222c345468a2514ba16347269227260a2bfc5838adb0de2192c3e48d61137e2714622898b16c2533c15c8309241a12c41cd81d916890e6e27d840b144a2974004892f073512c6271874b1a550e6e583864b161a1bc42c692091f110c2620587c9138a3a644df898b17aa1bc43258d6106160c34abd80090bb224bc8e68295129a1b343a592088573102c4e48857138a3a64378864b1ac207d45468a2514ba02f4290920d06160c3418e831b107a0e0c199833f20260ae46e196108573272442b8c3505e6496c1d3874d04da22a204ec835013a2c1c459839b0a9e2b6c70d8b1105722c3457f87c9137e2f542938dfb096226f418480a51fa937ee0b283991ea512c6199833907320c6455280d70f410c26459839b0a9e2bfc56d8dfb0f9626fc4e48bd510ae3f3c4d880bd06120e0c3fe87a1030233cc1c183530fc62a3451288f92492306414e8ce9074a0f7ca1695008613153c56d89b1017a1f2c4e48857137e31146198a8d144a29741cc92490ffa1e840fa86ef030219bc60c864f074a49c48e642b9813a2c1c41a8438813b20d4588809d03062bfa04ec6bb161a19941cc8d270ffa1ffc258806b05720c2415792d31d424b6c1bf8333260a0e943e592ab2756272404e834b10ae404a04ec3530706027456d85e70ffd386e2e0941c94df192c435886711a621041f38a6f0d9a1d341384dfbabfe1fea6a6c84b10ce227c42083e72441052e66c818d0312052c23f80ba819f033c2a24359803619841ac41d18dfe412a08fc83318aa09142d6883304be01747dc8ca51ba60b846fd8d4d1c36073c35d80bd2142047c0e84d4d85c20174122819b15de2c2c2e68fbd02e23a943a283071a9a35f41cb83430aa24794a5887c316913536170824515de13dc57c864916160174342834323ca353473f94a09d4b2c2c02e8fbd02e22be40cd88091c6242ec4f18383160237a42578d7d2506085c8ca4981abea1d941d6898099d71c34675904084b336c412c918a9c4725f457941d194422adc57e8b0b15e656fc0e884f70c92278c4f089e51a6638146f488d917b223ac74c90e9132244b4295859b0b32410c0fd83ed097e02948d74e1b9f72386c6114d59a31635646044e1b8b5a1cbc4f08bf513c638142938ad9159e05b45684dfb848a3ee4a4882e10d0a16b46fd8afd16163e645794cf195aa3cdc5694ce38bfe2bba633cee72041265663392fa84bf1aac12f965291773d7c566454d82de02248f044419b46101c31e943321ed097e355805f04be41c4281425f80ba017c3cb86ab082a0c1c12f865b0cba32341a180630afa0384a62872f1f72338c18c8e370706278c4f48c9d10ae155436e900f1555097e355825f11760e8446086ab0f2e082c2208c8d06860484031857d25c11106355825f041622ec1d08e1a882b1964b34872128be1a2c8f0841f082a02240b7835880bb1534355844100ba19644ca868b0d1a107c20a8cf10426082c8d688bb1c3703442574cf18a9a110402e85a9048a1534220805d0b522b6c32c86ab132a1a2c20a841f0d1a084c035820b01a22c4c65584070a9e149470289d5023d26562a68441023a01722d4c6590d562f943908c768883153435584410b0610844e685a9258e1cec22e8cf109de27c2220c54d105a32ac122879706862a947b981cf1f72351422047df9d4a05b22a6caff0c920d0c761854d16263cb47118adb151e091469f85891ba23ee46e28aa48a9b3b0c57f8ab9105a017c586805d02e247942a685830b122b6c1228d3f1c35153655c882d161a)) (q (ReplayFast.packedGroup 6 0x290431787c50cbe2a0452285ff101a0e9407e8c0895030914644815900fe17945d6934894f320b452c86490096290401b80390d4625fc5b089e51d0a202c4048171074a17e42ff8a450a220914ae58f23149929d65368a5d0ab6292401b897d0e9e31a452c8b6100be27947428a3894db156c52480370072003c413882b148a29645288b7b02d926765a48287295d156e0258a4109531aac9c243518d5a0d441a682111a8a0ff608794ea811708440058692809712a452284ff006e00d401c83fd14aa012c52c85fb0ab6251c4a588eb16c231bc34f86a11492191c3288745149a0474045416b811e171c78b87eb0b32166c152849102d61c42045c6e50b8e4f52025c3fd14aa12a452284ff006e00d401c808b0096293432891b8811720b452884a9148a13fc2a580350072209c52e8fb916b6022a025c4a9148a13fc0258037006a00e44ce8a490c9246e21fec3fd095300d401c800f14ba12a452a86051ad512a6122800f14ba012c01b80390c0a12a44a58c9d16c2259c4f18c37149a23545188f8d039e05c431f85c10dc512a60078a5d0c0a00d401c85588097012c52a84a90d622942254c039006e12a45248c6f16c227943248f6509fe29140078c9714b912a602586ab14a9012e3e3804b07fb291427f8b3922b1033e3e1865d0cb6033a127c34316a2018a0a7c5c31599052666c814f017501f61df837b06f23c240a9814916621ff4413827f03622004598806b0cbe3b4c25484ad0f8a35e41fe8a6d06620cac2c5807d049e114a23ac28704fe054c0a4847500d529c604382f694db0cc41958345246d2996577882d15e1044665c8ae681a724bc23440958bbe3f32010c08f0042449c0224091811e00840198b46811f023c542809114ea0914069938d14c902460888a89177e29c40478a8501a6299404880950b1a29e42e3864112ce25947028bf5271a29b43f58b4d0d8904465df8a71011e2a140888a79189220b45408e151fb90446618808f150a034c5328111151a209ca6e4111811e2a144168111150130c6536808f150a017c1228a75105a034c53280910b86398cb4a8a8c977f023c54280d314ca0d1c0478a8501a63bd45324b558f8635e40f3868c94fb08242a38423235a0c72534c37d0a8d29861088316935b05340354093887a15d2047c08f135a29840498091012a271c4e48e5b10ae190cb3583df07060e948288bcf14da29c46d28a6894f317ec534c605189129864d687cc811f29840698a65067e26b404780910f9e271c61f811b017a0c644d68ddc936f0cfc35787da935b29a4546800f136e2a0419c8a6114f229c45e789f307822efc9f98b67203e16b44d64a7994d2312404880950bf629e2534c091012a29a46188a7094d3034c532833914c227cc19989b51af2089410b8bcf074a20140488095197a2d844318a7d0f9226f44e38bc91cb62fac321960d14ea17e42e0895d16aa16e24dbc7c9067229840488095138e396c321960d0bf229a462485c30bf626da534ca69138938564b48a699d3229a26dec6af266d314e2b4820301a930c63028a7998a6190a534c093012a3d3a4dbd0d314d926b6629960c81a726b40698a85066e2ec24d6c0d3150a0cdc83481f501a62a1419b808f01221f2c61889c7070630fc18e8317017a0d0470d45a98fc6196403c90cb05fe1b9425091ac82231d3c88189a317924aea069c0d3151204445468827001e31244168a810126024404a85a90e8a19dc59d8dbd0bf226b453685c3136e1bbc3fe8e1500d22dbc3748371261926b60698a8902222a342d4882d0cee209c0d345a981a62a240888a8d104e31244168a81220626b472d85a91dda29b22d4c091012a170c322411181a62a244168a81045620143a7910313462f240888a7904be160c88885a91f6229d2088c0d3151220b4540874f2206268c5e489a71bd231a410b8e732315034e08880d314e22a043f18a6914ea3124007824512fa2f9453c4a698126024404a85c70bf626dc32086ef0de61c0c4b28a7d14f219643559009027629b2069c34302222a040698a8d12fa3dcc53c40d3900a31240888a811d4a25944b48bf51d3205b453c80d3119204447b986ab06663a845344ea5900a31242e3960c81a704445408093012202544838967134e1e4c3a2874f151a31242e386410bf220941d2936901a62982534ca81012602543ca87930dde41dc33b411182220ccc19a8ea4822308ac088966b2bce0e0c1c483a514d23abe460918b03ce08a404482df05ed04460888906815f0d0c0578c8c8223232469e8093011e0244834824103ea085c1a18b9b0636038405e81111d4b25245304ea183ea41a2726c4130a813916413825e9c37046c5304dfbacd210547b494429bbb0e0c618c7cb186259aa6e1caf31e8a2b9a4c8cb1321ba264210cd12d043231bc263842e97a7494431f4b6596ca174c2e8886a96cb1fac3f383910e1a21aa02ecdc316ca2f4c02e4dc38d6e01726a2c6ad0fb52d962c1805d0d6e15f42c48b65154a32ac1228fb92ca637046a2896484f309e40084dbb95aa1c0c5684d3f8c922b7a595ca55143a2caa1f5c6592a050fa61f483ea9a57174c5fc4ccba44214aa50fc9f3143e4042658c20d063631de52b807e982b17047224b7186722a924d5d1ad062e0c7419980bd19621f323a5c4e30bfa18f2347c9cb01c6) (q (ReplayFast.packedGroup 6 0x21ac3a78f870aca00044ea89d71bd230d474c88630f961e340ef8233043d00063f487e702f20a5c247858f0d42000423342c38ca21d3c16189e522ae4b241658c3128810b0e3a78e9916c21e341618862810719dc0414ceb8cb619740664cbf997e004211fc211067e08fc969472d8e5a1a4a670ca250eb22852663c1b302fe0dcc758414b998e052c28586d108fe197c86d934904fe545c15d91e6998f052c00d8157010a32fe1dc937c830f01c43f3414b82ae052c93783b9234905865888bb515fd052e0b0850b037606e4a95814b21b505862858087030e06eca958157070205840f68f590a16055ca068547037206ec189832e8107020c5814cbd961e34ec57d414b82ae0dec8d28477087e052c0354cb987c601fa1bbc32d0656085c1bb4c978ea63dda644c287197d31e6103820d068257440314c498e021bfc3194c4195ca55c42fd800f15e130c633c89a4983716842ce8a510b921ed25fbc1cd038e514c31944419cb611025f3d2a11609034e02c80d297c321044344b6590de18ca595c8670c65023e0478b6494df023c5954711811e1c42347c08f0d1d00ce047803314dd2efe019808f1a992ec6047901696f7023c7f24b6d8066023c69741d1811e074204dc033011e026a5aec033011e4032458c033011e22c25adc033011e3d225a9c08f00663b9247ec08f006623f25a6c08f00663f9a5a3c08f18350056019808f0029015e04780568063023c0184b438066393a4fbc08f13ed16c6019808f0b61130e019808f09850106047803300812cf6019808f23992ce60479186965300cc0479074884b00cc2124495806612520e5c08f039500be047802e8bc700cc2f14a8d811e2cf2545c0331fb12a260479024940f00cc5034a858066023c7414a8180664b7253dc08f0066373253cc03323bd29d60198d8c915f00cc04788ae94e7023c01995f894db00cc0478fe28c9b00cc3264a5d8066023c9124135811e00cc09a4a59811e2fda160c08f00660b0247cc08f11f12956019808f1fa529460199028949b023c01991d4949300cc958479d8066023c3ce49f5811e00cc4fa492d806624b21ebc08f00660f5a44ac08f11292916047913e9483023c53d4a3d811e461251cc03320f128d6019902e9463023c81b4a13811e00cc83149eb8066023c84049b5806643fa43cc033011e42aa424c033109100260198008908b00cc422483d806620f2420c033108121be0198b4290d700cc0478b2890d300cc0478e7c90cf023c019886e90ab00cc0478878909700cc047886880ef00cc0478076907f023c425482f811e21aa02cc08f00b11ed604788668d43023c41f4633811e34222d4c08f14e5156e019808f19c1114e0478033193e183c2e6880d1b0e421430a8879125e114c5a990f712a6251c20584c288a7023c01986490c1e17342158ceb08d234542cc870f11ba2764457444b94261f9a187c033061d10166998bb884631ed49eb830482570cb4095832884430cb47208328835f207c1c081b51bc104ae1e18100822f0e648d387a080db1ad4229404b8dda13546cf403980da38b201bc0cd01e204aa019c0330462012c62a8a40806b372468f4033806628c452a8039006e2974007804b148200d41998337146a03dc5e784050776088468f8a3916ce407c52c85ad198d00d652a804b148200dc52e82310f9627145b095e10ca2045a019ca55067200cc01a81cf1dfa1f3201cc03714ba29443e4804b148208c401c89c516c2385c08bcb3f149900de0258a41022e06bc6bc8241006e28d2120c345136906be08b804b148215fc01b8a35068a06ba01bc337006d045e5188117146a0cec01bc231006e00cc01c87cf138a30145b0824114ea30dc63786a105da29445268a490e8a1c64830411794621f244e38c3f067200dc019803500723b2408b8eeb149108fe3968f5c846308c452c844b14aa012c5208037006608fc524855b0c6628d42d4882914a22ec46e745a9889629543198a35009629041188a59047e29242ad8037006600e452e85a914720e643e589c517ce2d840fa8c3705fe29322d4c44b106a297411f8a49009629041188a5900720d4c1d58be1149a2ff46fd8d790f36082c2d446338096290411f8a49046229643198a312c7202f4225855b14aa00cc01a8c408c6758e419f89b51af23b1c066455b94aa0ccc19c8337146228d44f989b511fe58e408780cd106a196c545423f8896295401b80390c6508c62258a55006e00e431987e3089629540258a41149208c419983391462095441842318ab628f42258a550096290401b80390462003c52287cb0b9a27145fc8b61071257843508a390c8e19443a293a516ba1f1452686271e2908c60478a49009629042ad8a3d089629543f18037006627ac01c8a5d105e29b43e589bf138a2f545fa8c0516c23a54af08c370c8e1eec526871916da30a45228a350b9a491c97d823f04620e0c38881f5063a126c6f2455b88961f8c0258a4114f2112c52a855b138a2d84025802910aa578253cca55067228c45e794c3203d29d601b80392b3529b62258a55006e00e43a790c88ab7428c225ca6d14ba156c5248037007229d45288a790eb22934637882d14b229740258a4112fe2d845fa89e5150228e47c68d7b180e17e4522844b18f23232540c04b14822a046bc8511163217fc5224a818096) (ReplayFast.packedGroup 6 0x396c42b8d911d7e13943c7804d15311e3e19a8dc10f1e465c89a838f0d420b4c496404d93a62bbc0578aeb0e06114454189d51a66309c0fa88c113a62bbc0578aeb0e06114454189d51a6604ec556834f0fc616b461381f513ae3a646c887451c0a013418d80bd01ae240465b878b8cc22672228c13b015e01343f1878b0262036c1a78587200a11448e0831b13be1524a5881eb17211e2e09d8aad015e2bac4e98aef05f6109402687030f8e283454c8a0b0e8a299475f84e513061e3c1c1838902e235f43c5897b16ae215c4eb91350fce0e942e08825171e30223c7cf350fd11e2e52b851d07060e3c1c887b512323b840fa8317063a1e3c06e807f0f1628dc7844a6585f61c0c4d289af17ea215ca4987e9226a05c41c183a51f5a0de452b851900fe09fc1428f6494170bec9e48d911dd205c44d7838310ae295c89a83a506f60de478480b104fe282a026c9d315de02bc575870302762ab457686771b2201344d249d38d62274a2d1c82b06a633142d149d3a93e10924b8c17f1aad15e638182fb1f55113e18c831729620dfc53893ab02fa224400c80cc884b1f1c2128a65089e280c567442580ba02bc5758e23089e2b3c2bc805f084915e609d8aad066a334454c442580ba3b040b8813b155a0bec0578aeb141a1d3c4c08e8513ca27a474c88571b221e4c3838424889f1474227857915e625c454c805d0b5a04ec5568335039e431c0b8834302762ab454c8335015e2bac28e855123362bb46be8383072a261c92f8ea692e301740578aeb0692231c4be86b115dd15e6227805d00be24fc02f81710f8e299454c813b155a0eac9b4914b120511067028c9d0881113e7dc8add0a3a017409d80af15d628342278af312fa29645778d9b12b2318c3588aed0e8a0e947608fad191a1624127444f8f8e29943a7882d015e2bac02f83431c6e5a641bb413b8af25a542bc87c714ca01743a7813b12e22f247428f8e82771f1c2bc8a6500ba1d3c2278acf027617640578aeb0c9228341a6805f1dea05c4760872f1f723a1458a913b13c22794185830d1d32257c02b8b3c8fdf203484283af10cd15e622785ad0275113e1a3844e827704ec9c68ace889f1f1c4c18ef284bb14242bc92bf147e17d209dc13b01562a6209dc34d089e097409d8af30a965a547dc425d82762bcc02f817104ba278c63588271f1a017212ec7c702762bcc53280af15d60d3412e844f9dea2b7212ecde9193a38146998649141a13d46d18d95209e3f3c5d5840b017a030406280e506362a340fa8eb8827714740578aeb185615f456e872f027659fc577864904ba3704b3c896702e20eec64e8e491811097638181cf141a181c12e8967134e27543228c97245647141c889b484bb1c0c6998e05172636540fa80bd24c104ee615857d1f721474397834d015e2bac3248dd11b8902be76d87c7015e017441586ab0f2e0974024813b130610844e9413b868602bc02e8acf1db6209c3558af31be22b74227813b015e01743cb8a991db6209c12e8aad10562bbc5798905201e4da41c18389074a3abc0b8444f8d5637c439780af00ba2b3c76d88270b5a0974556882b15de2bcc323865915da374437989a52041097635580af00ba3b6c4138af3105630ac1a68211271a15f45308acf15ba09741c1844f0d260c6c37780bd0fdd098629a801084bf1d148ff40af8f2e02bc76d825f100a20cc3528260986f2bb42138c3684c31f1c4c18c8c815f3b6c12f880510661a947b48acf015e082c1a181211be2018c9708add1f72038405b8bfd064a2bb2057c6a51ed202ba12ec2110d5a0d3412e826105b247644604f6981562a64356825f15e620141a6938d1be229842d68fb90706073c710425f9db6097c356834d04225994530425f80be3b0412f8add18c627a442b87c714ca2ab49b487971531097e4028e81105a097c284820921cd358e05b8bfc8b4705c4a3085a3103933161dd881f09ba33149ce81b9036a2d02410d21d1946358c40e8eeb10413d9678e8a0a9ebf0224042862c9ebb39fc3174f4f83163d6a16ac1e103c60b526d3cda710d13d2686f90f113952df60e7833516fa4f1408d4f2384da09a45a94f15974a21a277ec05912393bae758877304ad3b9e1c082df26f93b9607e80629db301fc09092e0899b108422c845d099a30ec8d992f89daf095c40b881909bd37766ee84689d87249c3194eb1a6da0f123bcca551345048e21089cd21ce1aac8d985490ef2048a752c06f0d1d3a869b380d49d07189cb394e7d8a124452706c0890ede38325c1c069170539ce10192609bb30eec6ec8c649cc701fc2a14e4f83ce0c6a5d1cadf15562e8c5704e419ed62b8a70dca8523611e463c886429c2b036c1a58585008e50049a3812c9bcb17bc398841d2b69377647a886a9b9f036c1a5821106351cb6211872c8247048c0244dcd83ae01fa606c50901b60d042bd8c0c8fb71aa419f87da84af0f0412b4d9f81ba0df476c806a9b1b1f0c7d380d49ad71964a2f86909a9b1a9c84b4d459b822a6a697c331067e3c7c72c4d15950a0f7c5a183e09a13071c54240e790ce039c4374c318b0a1522297c339066e2a6c6298aae85870cac198833f04510a5e96d8abe80030004119c6510e9e537c40489e313c237a44c58699097e3e1a000cb371b3a3b5c161852f034a21a45db8855125e))))) (q (q (q (ReplayFast.packedGroup 6 0x279474c8d33020a1d5e5858b13144256fc02b8f008c9b10342e58da2820f278447589e31c0a173c29381690b35041657380f9084a2c4c4f18c9d251603844f4885713ca044424a946316162b640918afd1442041449e8aa2820b18cc7028c8f01c62a14435864d0eae0eb446c82d5167a14a4083810507bd24f607c812315fa0d2458995bf06ed210e30a908510d520861118c888fab4b5c6b644958b06421c24a47b794ba18ca3d6c94109511d0e42a89368953219ca98449581f2512a0d7cbc92431048e254879715ce1aac07c8b130e4a3c942c1824515b2210c091896712c638145e496531b46366c2038be6824717042d68583024503e60d7938501f21e5c0d784950b064e3402484cc892b03e43cb8ae7001e3ce43928ad91086259c7028c9d06861b148278eb7017a0384218d63900c503e60d78743086220ac5f68ca30ed2207c7af81bb01f213b4b3f87b6886306bc9c281af086206bc62f8aa315ce003c02684ff0e86348c79c8725161612543a88afd14422b64421896712de381464e8857190a0d0c3628fcf209e433c35980bd018a2a140838b951d65125657e8b0b0c9206bc007804d092a1c1c38287ad0faa317c551843115ce3ce451085ad15b239e4216842b1b82259c7028c9d1bd21b1486780c501822a323eac1af27091eb60d7800f009a13fc9c28ae6892b2bf45858649100a1f542be8583151e2b9c0078f39009a160c2c48e790b5a2b64551842d1b82259c4b48e05193a3a6436290cf018a12523a1cafd0c9206bc007804d100a28843a18aa30faa15f42c18f3915ce16b456c8a8f0e4a37044b38e05193a236464283430d8a3f3c82790cf0c1a4cbc41587ad018a041c1c186772922386a3eac1af19191d0e0d78c5e8a27231419541af8d562bf432486b116161adc55b800f009a0bec0d787d50a262b9c27f8743160a19dca489021134e26944d189af1a6637a44c58857168a159410b918b19fa377c33783a502e20d6c8a247438a2606bc3ea86b70d561ac469186b3801e479435988c106360ab40c483bb19fa30241148e6d087d1ace8f287c32962146c8c588170dda1b9c25287428a37079c11442ad8f86003c460831b03123ebca5783a3259a1dcc1568d0f0dd5144e28981af0faa1ac43558afd0c922c2c35b8ab7160a524481089a7135e34cc42b866f03ea230418d8383201e1acc5514513835e1f5435b86ab23ca35e428985090a36205440b8773162e0caa28dc6b70d5647943e186b10dbe146ca5882070dda4dac37346df87763eb20d7cc550d621adc4108ac90776487440f8de3035e137436a86df050e23146f74821994a2b9c551800f009a13fc39286b7156e1aac57e8a211dda210c3ecc96307362dea31cc65b0a261f121fac65b07ea1a2a0a5c7d30fd5047649e87d902963ee44158e41023a1f8c5b5857910421f4c17d946513764f722bcc14b1f72047441087d91056390417d85f91fb61c0c2bc87e713ae276c74c88571b223afc3a28825074a18e43e983dc92f3233c435493d829617ec0264579823a20840a587d91f7220ac7208fdb0fc617e42e08f3b16d624f43a28825074a25e42bc8333066a3f0c06d90050262161c636497982961f4c7dc493d8296047441087d91f7220ac72082fb0fa638ca3f0ce99204104760a5804d0bf604721f7c17f1cd904760a583ef1fb61ab43f08659023a46723f0c14b009a1f8c5b587d91f7220ac57183ef1fb62d6c3798f1713aa275c702898f1f0e1654108834d271a2b345af831a87df052c02687d91f7220ac1f781f50bf61f7c571469d8d3a12ba3e9c383071212bc0b8869d877631945968c0887df052c02685fb0c921994115814b009a1f647dc882b0fc617e45718b6b0c0217f44c187030fbe27544eb89cf1a6637a474c88f311ce325c43488b7174a2304930838303121f4c0fe800703ba3aec0ed87e10e8a1a741f788b28fc34e944128171074a0d9a3e9c7e305223a4c7c183a2829724f40a58b5b05b7091428596908297003c02e814b02e20eac1c48245205627845fa8d3b1ec251620a5c2450a161f143ec87e3001e20cc0a5893d0fc21f4c3ea87a305b615147c589792c252e3e97094c48fc30d0c12288d5127a142c3e287e1171e07bc1104b8f8a1617e45c78cdd0b7e49bc251853b17592e3e01580628fb31f64642482190422aaa5adcae1104318142fd805d001e01323ecc7d90d6201743028fb90fc6091434287e317c91f663588b5b001e01342fd85f91c8205c440286ab0d6e2b7c555870310421f649e44b5b8bf24872073c7c9138e396c4e28b33073a59dc20780e712292d5e3a78ce2962b10dc7784a83801257a2532c5ef1da6179c9bb935528d9033e21080cf1d1d0d662f78ed30bce09f41ac4a378f86150a505c3452ba20cb24e9c0470696389c7a0499d905e238a4c1cae715be2b8c342816d183925ee78a842e8f1f1d1c7c3856520861e345ad885088a317fc2fc8fbb21a22b3a09dc38f25de2742057c04d0f922bc2026c0af15d604ec556842513a62bbc0268af3104e0bec2288aed0cee1bc43c689af1a4e215c3c787a1070626ec6528a988f1f01345798425104e3bb2228c425009a2bcc41381a7027610940268af3104e02bc65291e5167e39fc127404d93a62bbc09d8aad05f602bc57587030fc6283422885ad1506275c4ec89db1d32) (ReplayFast.packedGroup 6 0x271c5fa8e5b238a339c381870d0fd60e441e98059126e2f4a5cac04d15e22ea457787c9137e2fd45ca83331b9e46fc77b8aea9753013457883330fb62bac3e489bf17ea192419c8a9901b646fc2b48c53070607d467c840725292e5619c8a9897233d1c5c7c64918fa2d324e9c58513a63852341c6af04221a0c99b4b738a6a2a6258bc04d15e219246b081f507122afc1c7839112fa2bd4324804d15e21f8c1c18a0d0f9226fc4e289c7188a2f545fa8e9916c20e7461f8e5b14662dcc56785ad1f4a103458b840b0a4e1a8454c80c110ba21ac19c879d22852dce5068317063a0ccc05e80db1532073c08d8b7303224aa46324b73936a0244ae48644918f0fbc1bc481b941a446c4634231905237245b38d1f0462207c6f08829009a2bc429a916b1cca2a62118c04d15e220a45b382571036133c7e2916b0b82375454c83410ff21ebc35a823096cf49ec5b3825696bf073c54c4b5b941a0a8c319804d15e219ac3e689bf17aa28d46d44b2d809a1f2c5784b17870607d477f4a8b95d6003c57f4a4d8a5205dc06349838f9a26f460f8ffd1655257637586e726da135c62b494181aa398a49ecc2f14fa14f41be8690876b01dc1da411191da0c34088490b8dde470c4e880dd2375232e3248c6f05a2369a463c9b50c8520ae386864903291e3e7c3850d08ca1e3a3f8c7bb0c8e2fd44758e7a819f161406742b988460ae23eec257077b51a45b34371877e0ef4008876f0e362d9c26a86e906e21ff23ebc89b09291d8e7838e110022347c8f44117a2d6003c0c183991ae21e843fc81171b1e0d2ca584757a2aa2b5a3a6c7e70fd63a54152849b0e21065e1ec819707c11ab616283e08d3b2f3c566468399d60c6a32acd032605172e3ba8d1e8b1301dc4714573912625722adc4610b961662261cfb3048235e2224c9c71cb626f45e48fd6888f33ec920887086a315dca13430f839a388216acba91e89070e0e183af1ac90b0630a917b10cd09ae2348249908224aa0c9c60f0c922e5c64d88e7149a57d4af58dff0b3210ac6ee412d85f23c2a095c60f1792239c60f88430b36226c0a1411f804e008c29540d990fe21a2019c11f001e013427b85d700660474135812b1056036409689d513ae273c4ec8e05193a239c72d85270b3618fc529813d0e96028c0c98dbf209e00bc54d8703073904b606c812b023e20ac007804d0bae511492383830d39036606c812b0fae09ac019811f001e013428e8eb7025a491c1c183190eee018c0908b8e825b1994095811f105600cc08e800f009a13dc2eb89d5139e276470288e71cb6232c29385250b32166c09e812d014612341f382490caa2a2a095c343023e0b041e0803304d6147463587dd0d56154428d812b049d0b06135851d18d61f743558d5884d7162406c424989ee175c9238e2113aa273c4ec8e0511ce396c46585270a4a16642cd874b2cee028c1f3819308222a2c48a8899124e219c24a84690e9a09ac68340d981b2047c0b3c00f0fa504b61c1811d0bae37049ee8cf51b29036679285d70066047406c811f0fc6003c026924713b2396c09e89d5193a38140968fef1a7e0d0c6468c511a46413c6ca86b301c202f493082491a6104f66e0890a825b047c007804d0066047427b9247139e04b46ef413794da0c3a096c4f70bae491c4e788e70b3602b42cc89d91cb6275470289d71c42232c29385250e9659dc0b3819307ce1104542887b1132249c433886f092a11a43a683a705a9036663a811e8067047c2be8c75023e15f40198351001e175c28e87e318560d0c628855103ea1f4c3f891e50d6658046bc4033823e382c415819b0692231c2c080f706a202ac0198cb51d9a04b422380d9102a15ca019c11f1056003c02684f70bae19dc7f7818700e227544eb89cf1fd634cc74c898f11ce1394653878d2a6e19bc676829b1b222ac42b282c103b618042cd855b027a04dc01943518f2e047c28e835106863adc28a83cb9d8e3b9208fc11f00ba11240268343098617fc2eb8425101a202484286150e8a1a0c4b2863f20b20f2c434924710fe1102341c5ff09ee175c5fa88eb1ba21f9c0c385990c8e39aa261c34309ee175c3528d2d0bae17fc7de8171101a421430a83a509860e0c92389d90882396c43d905910cd130e3bb8eae888313dc4ea89cf13b238144738e5b0a4e166c6e090190146031a091c7631085047e3f1851d023e147426182450e5e01741a1811d08821ab409193368883130c08e85d70fc61a140558dd3227a1f8c342851d048a1cbc026811d00ba175ca538959074a3024070907b088256ca261c7e30d0512560518169028510962eb89e313c2279c7028e5b173e18fc0e78bb08247175c323865925ce4d6a088c9891bbe1b1c364830b020b1194230826916c903e624a8ad901f2091421284f7020a1ac40918afd162616b45b984c315ce110408880991922318a261c57d210e041624a80f9023e3a0424a8245020904464f38e5b13c6125456c81110c7e16246df8aa28883251c64e8bd513c6368c293840b098504464f1844113cd0416573810501f2109458995bf2431041657380f91626278c64e8dc3085a048c57e849515b22b9c07c842513c6381432694631626044408389e51d3234cc51081050eae1a82082c12315fa125456c8ae701f210944f18e050c9a518c5898111020e)) (q (ReplayFast.packedGroup 6 0x1f943da88710cda24640fa831d1972103a5b1c7cb1392215c0e7813b138e396c71d8a7f24961a5e322805909761a5a58bc1f309b62bcc32a804d15e2283460e89bf138e2fd472d8b171c761f9c3f591c50e1a0e0c1c88059126e2c9454c8b5f839e2f4a592c0db28592c5e0f984db15e601345788c1d1392215c4e38c3f045619542e085dd0bb62c5c2038547017a036c54c81cf023604ec0104b17983a26fc62292570e061c3c50685dd0bb61a844708c1d1392215c4df8c450c9208ac32a92570ce21f940fa8cd30ad22d7a025c66503e6136c0258b2115da2bcc32a804d15e22bd460e8e2d137e271c2e08c4517ea30fc7be91f5080e2afc2a38a2d01c21f141dd8d9683e707cc06a44db8c92013457884db066e0ce45568a99164a2d8c05744db809a2bc43328af527ea2bbc3e589bf138a271c4e48c451d3230fc72d88570f8a136c55f8b17067e2c9454c81cf17160c5c9308383145a324c1ed4b8b809a2bc433281f503d6083433880811da6101c5c3ca571b952c9665780db03ea08343388ed31aa12c5e0268af1141a2ab453d8a99195e036c1a0959694f70bec0e78c2d201e0e0c5a187951aaa1912532cc2d06aa403a26dd3f50732464c63284db29624924954807d0791136e26d8a76945b02f406d8d5b1531255eb3b840e8e6f196c39b490ba34a4df476a8f5f2c4d138e1248466825319443e58747025226fc4e284e509c6262c5b08f870d92385c5a283ed08ce077c12443718ed220a41b8881e8dab2bb43288af50c122bb43ac880b208e1b3c5319489059e0fb423388f511291b2e2ed86ff1c590e2e380838b13a11ab60d288668a6f17042a085ac898335e41438db2891f464c9d282851a3d07ce0258aed03ae01345788a0d09e600a40f98af30caa1f344df89bd138e2fd44c58c9b187e13042ee85db091e15542a986ad0fd20e0c1c78633119a1b548fa8aeb1b2614dc05e80db04e22a64365893b10cd1b2e25f8dad0d951b566228a0d0c9623b4054886f07ca3df229bc04d15e207cc57986550f9a26fc5fa86ad0fd20e0c4e28e990f86364c105853701ba1a4439d8c9715dd1ab60258aed03e62bcc3e186ef16421bcc7478aee891f1f344df8bf50c06181c36a848e8983013457881f315e619543e689bf17ea012c3e181870fce1fac37783831b26082c29b8690891f1f344e48857137e262c2ee85db0c6e04ec31988cd10ce1ab43f284c107be23f45c5848e89830b4c26046ad8d5a4ad236ad1410712301c8fa92b50bb61c041d386a110f107ce0268af10052012c57681f315ea39bc4de86d483e702bc4df8c45009a2bc43e1804b15da14749fa8aef185e2bac04086f1096234a40fa89c516c226fc4c587472912085c5c3895703e522f62f88a6480970134578862f00961b5648587cc8097272442b88bd02ba013457886d500960e9495b93f515de28b454c8c2d23022ab41c1820318722002516c04d15e2314c55693fb07064142485c04d15e20cdc19c8aad18a62a6245ec04d15e22bcc32a87cd1392215c4de8c9b15e619540268af100960e9431784f3005222f455f838921860f6c95a8a99037e15542c2834101c228b245ec6d50776012a36ac04d15e22cdc02583a515ea01345788c63005218ba025c04d15e2242c57586d515e619543e589bf17ea311402588bd104a1da4577870324ae2c5c3f448bd809a2bc44858aeb0daa2bcc32a87cb137a2f244df8bf5141a2bd49118de70c5e00a48838c63163229ec55f46d58daa22f4883862e917b02bc4de8bc9117a1b5457a8661164a2bbc38d8dfd0dcd2c966118af4917b1b5414381e904fa2afc7698af50a3a013457892b7106a1c6c4008383117a0ccc19c831b01b62a6245ec04d15e21f2c4de89c91792215c7c68d7708a11b565f38b2504fa3b4c4858aeb009a2bc43308e910f92272442b89bd193627145b08add0096069c4148aef0c92075c31793b7104a13cc45e87450daa2eac0c8928310020e0c29a96591532403c6d34be7809a2bc419983370aba2ab2592cb25157e242c57586611d222b74025804d15e21f244de8c9b138a2d843248661141a18bc41284f30e8a3c0c5d58ff1264e4a0c0c8830d042e16a45f381f2964b0a1c96d490b8cc2082c592890a96e7456c3464b258e422c92485c04d15e22bcc32a890b1fed2c961ac820b2916108c8654a45964a2d32025c04b1e1210fc0da828382fe2242025c04b0e8a17e40eb8abf05062bbc7bd88151e06172c56e8a45034e2bca522c04d15e2283432a87cd137e27144de8bf516c2326c52293270bc621bc2aa80e316e50a0e3b4862b0a1218ba025c6610036012c0f48fad050613543728c5f103e31d461ccb310fea30e263ac6ef157e01345788af30caa4a1a62fce910c550a0e330801b009607b4141801103720cc262bc40d24ad136e1cc804d15e20cfc98184db03ea1c9c0404c5581aa39344a04c2b868230649d59248935b495c575465785ee0fbe1f7838089830b2c2474475850a09fc23a801108e24bac4d6448f8d921b2c32b848f09823b0c2334c278956333a60ec6551659300638686a097db10d426f4be784062ab258dc4f316361cba5f2c0d51802250232ac04d15e2195419b8aac9753287c3974b959a060c5a32acba915d608440268af1172a1f8c2d68654975301345788b950fc616b450687c9137e) (q (ReplayFast.packedGroup 6 0x3764040c6392aed01f61cc831d01ae33ac5ff8ca10d21012e03e804b009a2bc40408a991aba271c72d89bf17ea0ce43328af515e616b46038e3b1b82061c55f8aef0bf251f203ec04b159e01345788081153235744e48857138e396c61f89c516c2073c19c8af5141a01f41c18399235a0f841ed8abf09120b141d283a90c92025c577900f05f22ab419f832b0652038410b81150d3e206c0628a3c812f08c42fc927a80fb1f8c025804d15e2020454c8d5d1392215c4e38e5b137e2f540e7833915ea283404b86ef0d8a4bbc6b8880115de17043788dd50c8a2bb42fc84e10f120f841ef8b43074a2afc47c829706f601f41428f0902ea3c0c008847517da240204bc04b159e01345788081153235744e48857138e30fc4e28e99137e31140e7833915ea283404b8aef01ea07d468e831d017a04540cb866d081a102c28784f50a3e375468281a30c36258464b88548a1f23b44d881dd015217643ce8b38832f1eec3348cc881eb01344388af0812f013457888291ae245ac3d0871b1b1e2bb40fa8d6e81030134578804b159e2bd407a85210f92143c4df89c513922bcc74c8857012e2afc1cc85b101020d2c556819715de20a408b4197809a2bc450682fb1b223afc9fd83e1032e0b4c1d281cd052e26d413181fb114d02060268af10cca2b3c3e489bf17aa0c6418b80bd01ae07d43d08d6110521eec0408f910a4d2c6e1a083bb1c063194736832a8b63013457883331ace0c5a04bc0f500962b3c0268af10a42143c57987c91392215c4de8c9b138a2d8474c89bf17aa311457a8a0d0ce22bbc324925710e228cc64b840d081607d46a980bd16360cdc55684c30b622b74480839b11da176459c830d05f220f43ca886b0c76025c1ee4b1b941a0134578804b159e03d429087c9137e31144de89c910ae143c5798af510e207d46a980bd24ae102c20689c51d3219c45778c9716c228cc324834117aa2c6c3df830b061a55ec26d883d0bb218cc43582f9032d2c6e57a86490682012c567804d15e21f244e28b61137e36144768add09e616c407b8ff48a432bd436286490a411b1637784890e1a1c145798aef235a35c2290caf500962b3c07a804d15e21f244df89c910ae1484362872f09f61efc4748a0d162e0f6c67d8bf706d22afc1dd8bce962f0e945e74a4d9d2a073480c85d915e60f6c1f086450bf20e943c4927b15dd1b16290804b009a2bc456787c91392215c4de8c9b138a2d844df8bd501ea1b1457a49ab8f6a2cf443f8a4c8d8b01345788fcf141a0d043628add13e62f3c10b83a504ae2ed41ed83d919f612d40e381cd058e2caa362c04d15e23f3c5068bab0cf61b141d2832b0652038410b904f04be2ed2362c3d919f647ec319886724b60b1c5da467b838e025c1ed467196ce17e41184521809601345788acf0f92272442b89c71cb626f464d89c516c226fc5ea80f502062bd450683330caa0cdc5798aad0c9214842d88fcf0a4a149c476840b265e02941cc84c3157e2b741cd84db2cc62eac41e887b126221ac06383a7039a19141ee878917a516c6279872f13e603dc10b822527e62c7a290caf5009a2bc4324865515e60ccc0258acf0f9226fc4748c45137a1bbc50685c10bb229ac6b98abf15de27dc44c84db0a3e28d4a33867089b7257c1cd852081eb0134578804b159e0e0c0018af301ea0cdc5569303285a07d410180bd0f9221c406689bf0dde2c6c5ea867b100103d6025800315e60e0c0268af10cca2bd43e689bf188a03d42e088010ffe1bbc41485b10542136c9c380808b6301345788af30706170440086ef00962b3c2ea85d90f9a26fc62289bd141a23e431985b10736193c7d045b1809a2bc43e689bd137e311450686490cda14862058a8081eb012c567804d15e21f340018af315ea03d42908489081a2b3c0268af10f9a26fc6228f71135503d64e38e5b137e2f541c18acf070e05d480c8abf0a4e24042fc84f3263e15fc07a856d086a0042290c04b159e013457887cd137a26fc00183830206283401b840b0b6223e43da8633174a1b14290839b0c922a02362cacf009a2bc43e689c516c226fc5ea8a0d0a4e365451a81d716360334a168219155916c60258acf009a2bc43e689bf17aa31141c182a1054a136c05e85270f76362a26dd42d13722ab201bcbd5188a149429687bb09f6031c440883f05420a943394003820601345788acf141a195479d87cd071e0e444df8bd517ea1f9c38687b510fe000c29294b50a59000e0818655009a2bc471d87cd137e2fd43f384db155a0d2c1c78a0d07221c3402c89370f6a21fc31989c71cb62f5457787e3080e102c5e980470d6a06fc2d881d70006031c362857f006e10cc22c45b197ea1f9c3868a3523de16c44d844db871e28341c8870d00b224dc3da885f009a2bc432a87cd138e396c4e28c05008607dc5ad404397a6010c1ea824280970134578866503e6136c579865500962c5c3e589bf188a2c8406d8b8707060c740fa821517722e0c6a84b879642013457881f309b62bcc32a8bf916c71704a004b21809a2bc40f984db15e6195458b8aad0f96272442b804b0cca2bd454c8b631a02274480789bb0b821bbc5908aef05da1da462a8fa9170d2d8e0f984db15e601345788655162e2ab43e589c910ae073c09d89bf188a012c28e8a0d07060e443248b630bb6) (ReplayFast.packedGroup 6 0x2bc40018a9906722ecc0018a99039e01345788339009628345e48fdf002a0eb404b8af30f9a26fc4e389c9186a2fd472d8857189604ec03ec86700fa02be67b90d90c65025e5e48015074a000c04b8abf183209040f9802b074a025c55f8c19052e0e640018d2f015d07ce00a83a5012e2afc60c82970732012c00180af067e07cc92481e9296235e45fe8d8715d907ce1cc93ab25523d640f94241979200541d28097157e306414b83990096000c40285f91f7202bc19f824103e64922120cfb904c626245cb8bc903d252c46bc8bfd0da907ce9d592a903e6208a057c31906564eac0d892a8802b012c7ef80031532025c406880b17a202bc00a8af2815f073c0268af10672012c50687cd256a3c444e389c9071e396c42b83df058e01f653992ed1e6500560e7804d15e20ce43f187cd138e272472d885707be0f6c47e829d11ee24c41c9805502f219143c384e68007025c55f804d15e20d040578aad066e000ca0b807d15e600540f9905101b6108c1c1884f0a8d00560268af100fa2bcc1a08097157e000ca0b84890cca02bc55683370096283456785ad1cd220e43e6844915ba26fc4de89c713922f3c5fa8bc91cb6215c1d28e9520b23444406801514e63f84388407d8682025c55f8003282e013457880af155a0cdc1cc8735057201f418c8a6b159e082c05e85c1175226c2001c0af0682025c55f8003073241442274003815e2ab40268af115d6395c4de8bc9137e2fd462283410206025c55f804b15e6000c28e80db08a249dc4ef8b1915d902be0268af10482084457580af15e619543e689bf17ea274c001c00315e502be1a08097157e012c402804d0732380c18c9051017a1e8441a939f0b8202bc4df8bd509862402120c341012e2afc12089d5186a30749348af2848315a41208316800716b400187ea8483025c55f838307322bcc2d687ea812f012c402804d15e2025c19b8339155a2a6405789c5137a2d845e48f8d0bf23ee407b89f3048235e42ba821707aa2ff461b43d595d620144e289bd16c22f247c685f91f7203dc4f98d79047715d410b92d4846346b470189fc812f08c40268af1012e2bcc02583ab06a62014506823b159e1f344df89bd138e27242248bd511d22f2472d88571d0a3e343a28fb90932145454c834113e614840e685b100ce01a4244856107aa0f641c18385063218cc6758a5d26562bb21eac3ab14920f5444d86a1052643122d8c341235a380c63d452187b60f7c3228383070a0e1c47e83190c6602f4249852c8a2b1d141d58a0d039e35dc1ef8645070a0e1c17682c709c226d4577872b0d4e1eca24cc04d15e2012c11d87cd137a2f247c68e851392215c4e38e5b046211244df8acf075628345758499039e35dc1ef8385070e23f4319840d25da19f224ccaeb009620140268af10f9a26f45e48f8d1f7217e41d58e85012e2bcc54c8499068220147dc89f301ee1d148158b57143e3e2c57681ed1dc512664f9821701ee013457882411af2322c764423b8462025c579804d15e2012c1d588050a3a1f344de844917923e346318fb904762bac22889bd17923e3474289c910ae0eac50681cf1aee0f7c1c2838711fa492c319423b809a2bc4104835084630134578804b075630840268af104620e1c1c285c1075620145068fb90c0a182c30486370f9a26fc4de89c9188a2f2442b8e8507be0b1c47e886b0c6628c424e8499159e26b4026835115e108c61d58bdf25663e3204bc04b07560134578865507124ad4610404b80962bac04b8af3183a26fc5fa8231180e16b40f9823b0a1f0df43e2423b812e2bcc0258aeb183a26fc5fa8231180e16b40f990ae8463012c575809715e62bd460e89bf17ea01345788abf077608c454c823b0b5a1fac6ea83830bf2464c63293a5038a4eac69b8d931da908ee55f823115322bd41dd804b15d6025c5798c1d137e2fd40268af103e61f140d1837d0a8e34dc2e087eb1baa0e0c2fc931f1e3908c657a83bb00962bac04b8af3183a271c61f89bf17ea195458d834107064b4419587eb01c217042d68a2d03e6448a0d1c37d0d02335207ac5772159025e0258aeb01ea2afc11891ad034610c457a823b009a2bc420c8a99039e0ce404b87cc88631f0c104842314d1106632e8ceb2ba204a61a08430812f01345788acf1392215c4e38e5b138a2d844df8bf515ea012c57580f5157e08c411d81a30cba027c32c8aed235a12241c18a0d07c20f6c16283a5012e2bbc17c81291c2e25d45268a3c8347012c57580f5157e08c48d6873507062bd40268af108322a6419c81cf165a272442b83db0f8a0e94617809715de068c5568211233a0cfc4ad8a4688332bd40258aeb01ea2afc118823b235a0ae41a087c50a2a39fc05b80cd086108ee8d6873507060134578865b08321a440fa821106222ab419b87cb138a272460288570ce22bbc17d93fb231208ea118caf504622a642878add009a2bc44b58aad066e41441a08e03159e0c645ff80bd100217046db450f95ea08c454c825f979e095c07b8627147508c673a8aef0346595455641a3809a2bc419c87d11392215c4e38e5b138a3a640e7804d15e22834616900f032f0e945a1864304be3a6a07ac04b15d62bd40268af10732060c064882915de0eec6328b1b27562a643e496391b2649244e28aad03ea301470782170662)))) (q (q (ReplayFast.packedGroup 6 0x91400180ef006603e4413805d0bfe24fc2be935b042e278c5cd918b193a03841d2907b174503be1228003023a0d3c055910f194a048433b819b005605c4077801d1552209c02e85ff1c6904f60078002823b04f4355814b068632144e68245023a20b4722414b827a1aac1a6938d18d6298410882452cca047209ec1211fde00ac0b881670006052c28e80330b8613dc07c882d0cee0d0c09e829716a2075c6d8918b04420e940db86711be20f1402e82bf0bfe38dc89d89e313c20c3461e8d3311d6329c8b78599027e0fb425f8be0827b0d0c01980f9105a000c2e1802b18d63bd44138fb900ba38dc4f189e71cb6186c09e41678242003c12285031405052e0908fef005605c42c683430296093c2c18c51191a1ac412c882701f252442e381670fda27544e789db1a66239c42b8cdb19de19bc33681f5080e0c6c46080dd1f5e0e8c521825d052213cc06a85790b3616640eb83e7091a29b212cc1210cee0d0c2c68fef005601742ff8e3713c637a434d8699042e109c5cd918b1a9e06dc318938f020212ba127c34302422b4c54a8ad115520474416867715aa1bc46c88ebd0ca9052e1a1858d02424e346358ef515a604744138acd105a017479e803b26fe2b52090c34300560ab412280030242047441682590e5e0d7c1278c6b104e01747dc8e3713c6279c7028de91cb6052c0708bdd1812085c1128d4f1d620f140d984150f8a545405e84cd14a6149c56a8f0115a1133600185c310ca31a456a44158f8649f4106856112ba1c9c68786ec8297278c64e928b029e052a127c2451eba093a1afc02b0d56105212cc121055a09141a1811d00563bd47b98671052e479407f825916a10476015817101f216b40198389180e276c42b811d1dea37c4358950a823b00cc0158171180e276472d8a95039e047431f42ad824200ac9c6858300920d7c266834318a2323415684af0d621f0c11081e703da089c18d88c101ba2d247758c0902024db441386b286bf1424156c2ad271a4792156c5830d5655920dec1bd1e0504861a78121055a3d444138130855b04840078003069e00ac4a4910f0156066c652882701f200cc56887df03ea0ab48f242db839a3422090c797015601741a7802b0d3e0b6c7dc86a519a21a248f28f5d16621f0c91b812106be462a352c02b02e203e409885ad1f791a7e015893e8d13035c7ad4681983617142ce45878d923c8c36344af93be3b64031413191aa161c015813101b632bc257933318d919c61a188272059195617d802b02e21f1c9b489bb074a0eac1c183892316114446080f90a360b9c59d45a383d227fa2c0c97904e113362c186ab099909361f3848d122103ce24091e10946151a015c0f30056142c1268a570dc618bc2f2934902b209fc968837e849b0d0c015850301e6003c796405fa6fa39b4032817f049900ae015938d01e500ae2c0802b00be0eec2d1818d231630247368f0e8b470eec8c98c65030239b472c83308b03017c1dd918b06923022015c05f077600ac2c086df050e3c0ca0d8c088b0303cc01580d52d2100ae02f83bb01e6160462785a3005603f41fc92be8057035432a957700560fe49f0465592160e022d1c05f077630222c0c05f0b460eec2c0833101f63c7c5a0817f079222422c0c05f0776462c1a4c1ed07de3c7a02fc34900be03e22bec0f9105a0174a28944d1e023b122afc50914ae550a1a4c7e3140603ca1a3c3730175052e4f189e7193a396c93c8a5281e703cc122857d0abe3d741a3834302420a5c9708d6316a103ce1a4814b00be03e4122857d0abe3d740198acd068e000c03180e101e6574432f87c508020fdc2c0876b291e4a8437282150e3a4b322c0c0f90066017449a8ad48abf15f41a383430caa160414b855f2d21195602f8e250297017c07c8033048a0d1c1dd85ad0b46052c4ed88570caa152c34e87d32a151956122857d07760d1c7ae8d2329c915f61a3805f01f200cc554857d0caa168c56a4655848a00cc56980030de6319c795457d80be091432a805d01f200cc2d68edd00ba00cc5698f3715aa15f48434669839e18fc4b18bc91e191956122834700be03e4019805d11762b4c2d68cf106863cf485d8e3115a20e0c35292cf095e048403194c512924b8216ac2d524fd13f632f8ee4868f017c07c80330caa09142d684fd15a2281400183470b46017476e86711a721fac8e283910d42048c4f38e5b0cd218fa338c9d5139e276464e8bc91cb6203431f83a5039e0cac54a80e125161a7232ac0f9006613f45688ad50e0609142d687e713aa32746f482e101f200cc27e8ad10c920d1c1dd832b01c233f410b9449048a000c34d8745274a347c93c8acc89fb03e4019824500060d1c3e386550b5a1fac4ea8c9d0ce211441dd8e81065613f4566467181f200cc1228edd100a387407c80330caa09141a385ad10663884334c1cf12922a5232ac3830eed18de75d878e8c3701742e185ff068e02ac35b8df10c7e294c6df8f99153514860e383af07b5145620384b289af05c4563449986fa0902228c05d1621113e232846116c9048e091880887ab1bac37384d705ed0af618182bc872718f44c295c90c650a76a589192852f0cb46d880628483151c53e84230d12522a0f9c6a11245025e38c86591d1d01363308d348097218c00ac21f03be001c68c4003809a) (ReplayFast.packedGroup 6 0x1bbc1268769274a1b7c691834519ae1e9c3d1871d1eaa024c57e8b33080e066c22b804700890d263e493ad137d0d161dd8a1709b20cc4195801104520ccc1a28f59240a0112126c02b1eaa024c3b48afb0692192412643498056003c00184ff05b22b92126cf550ed20b6412643439a3e206479442d9a74a123c4b88d1e849b00ac1458b0f01261bbc0078fb52036000c78b89cf11ce31042cd80ad0202276472d89d51a662bec1a98f5502ca1aec0158ae518820934336428b8e3620a41b887691f8a1ff495b91ad103e128c986428381de4ffa140c1f30c790976475859b17ea1fc45dd835d11d906ee1688766812706ec04987690e321964372800f23c213549d240938cb21da438c86e50126003c353868d0a9a3a7a0f8cc071f9106ee3538e9e83631d34a0341018056003c0018ae509fe31045878fb50b31024e38c83ea80bf00ac6f48c350f961d0201cc05f0776003c049808500720cc407d82df06f20e04525817f003100e6049808900be0eec007865705be0b8c1408cfd274a0ccc2fc810101fa03dc6bc87c50ac60fe40d88537007254b20d8c02b00be024c00780890776195c08082e3274a03dc2fc8003161e4eec5508fb5275a3712080c093001e02241dd865705c60d0a049c3bb04ba0dec1c18093001e06ec08081f10f8a098c1a4805f03620a2c3a293a51a3e54820d8c00f0776024c0dd834919fa09741bd8383066604040f887c50362098c070805f00060d0495293a50506004407f8e7f00520b6455b8d0b1cad0a0e3a2876f0505097600783bb012606ec08081e91cda019c0be910c836309740d88c6484bb0eec2ae8345254a48749d287450666003c1a4810103e2098c0f4805f0706097407f828b05b20114141d49105050b6603889d0851700ac5878b0326ba2bea141c7cb13a226fc58296750cf10976015825c836300ac1dd855d068a4a9490e93a5001e0d2408081f103d206c412ec38d295506ee9be81bb118d024e12e80928497092c57e409380560eec19583330662085c02f800f04523fbc0f68f1f05060e041c181b5274a1d140498b031dbe32f2049cfef181d017e1dd805f0662024c78f919305be08a402f825c81270eec02f8331012607b416f837526f9024e1dd805f06560cfc049805f07760e04198800f07920a0cabf802b0b65024e1dd838102fe017c198873b04ba0a2c16c82291a3e079c8ad869316aa024a16cc05f02fe1cec1dd832b066203ec17382d91af20c4435387b30d263ea421d857085170eec198828b04520b9c1a1cf5f27490a2e1dd83810662003c32e81e7050606d45b9425d87760cfc1954093812615ba02fc3bb001e017c1f7837880bf017c1dd800f03760b8c9d28f5f01fa159c76342598cb60fdc34841bba6fa0a2c0328e6c80bf0eec00781010502017a080d41b050502e663293ab1b25017e01580b9274a487402f80ff071a004202fc05f01724e9400783bb069233f419981d701c204043e689bf137a2fd464d825915c22dac0dd425981c2003c93c80028377038400787eb1c7e0e0c36e8c650ede06c400841018056003c0018a1d16062b947da8c4109fe3f044a38c9d11d64eb42cd85990e021b044768cf7015a113a05cc00f07760d2467e81b91a3e02e202fc3bb001e097412c93a500be0a0c14081ed1a3e0cc467e80b98682040202fc3bb00be0cc477383bb00be0cc412c93a504ba2c14007813303760b7c1bc817f003202e405883bb0662085c2fc8f5f0686109cabc80f512fe23ac156434380560eec1958333161e1f444df88eb055a2fbc3e28aa31baa068c42342ad801e000c56c85ad22dd06ee1dd805f04b2335c9d2825d0022133c156837902fe06dc39d81ba855b09649d2825d0022133c1dd805f19ae3d340dd405f8776003c02f800f0776022432b82df19fa09649d28341254a1f1432d80fd1ebd09661dd82ad04b20d0c916937c8687003c736806502fe3b548c942ad84ba0eec00782ad05070de41418380855b00ac12e82e300221dbc26e95d8852f00ac41b425d8776003c043808504ba06e40d88657274a4cd465f85a303e250143cc879b0d1909761dd833104b24e949f881b51c79096601583bb06560ccc1988217161e2c143a28c10849f006c1df86390f8a14d41fb8691042248dc67e83111bb1092e0158745161e0cac19883331929091637384750dc906ee015832b066208a4523824b0f6620da065c0cb017506de015955e83374b446329193091e05f4142831904520d046ec41718ece21544d041678cbe50f4a10415399b206ec0db85bf24a602ea0a5ccd9207a300c447865f02b104de14283b728f502863928f9e808b00ac587822b0f022a8c19c8ae7001e000c27f87251e721f346ea89bd138e17242e285c3193630fc72d8ecf0c86139c499893710fa218402280a08263149429380c516790486007800311d616642cd8c45023a3fbc4768c5b0242375454e4121815a11942308136823b00ac50e8ac71606050409c844e81f301940348aa5162603e4732948a81f31bbc5898ab9160e43ac62189c50fc22c32077d0b7095a2c942b488ff25a24cca064c5090f8a032405d815902a618c42bb856e819307bc299833081570e64064404f8056013a02ec2090ffd00ce5368680805704741a78949023a00ac668813080570474055834f221e3294090819b0056)) (q (ReplayFast.packedGroup 6 0x99431987b52cf22264493887f09ae013404f82ad12722f545cb8c9b12ca2eac14042ad80562b5c62088a3280e031c2058dc121e201ca0d8c00f000620143e489bf138a26f44e38c4517aa23ac6028b611936396c62d81b115fa2b9c79c8ad9055a2adc513801f0c1a193480c9091066e10ac4fa41b18f9226fc6228c5b17ea2f542d686bb069a06c4568434d8b5a34041c7839107061f244df8c4518b62fd460387e711d62a3c38686490c663fc444c819f08be1b9437486610cbe52c418e80cd0699067e2cc859f033e472a053ca57014d050e015865f0dca11ec22f801b001e2c3c08081851f6a23741228d2513b2481a053c093051603cc0a387690f02029c4e9800f00061da41458093028e03cc3c080a702860d342e38044869b0d3479c952c869b0d345048adf152e1f240e78dd51a02271c92585fd07220e3c72d81f30c890d3627f85fb1baa27e454d8649050b1f241a1825d937e06549d6414380562c3c6208fb513a62a841a681cf009a388403f833f13b9029e015800f000614740538b0f15f62b946208ab51f6a00ac27f8649143a050c04f819b009a251c12e8ac6828713fc1a18265069e18cc44c82850856007c4a38c9d17ea23ac4b38c070b36598c0a142858f6a24643ce840f050a2ee4978860c869f0e4418743438e1a4eb468b896521650a163ce87b503e6246431e840f080a259a132d1c511ca42fa0cdcfc109fe02a484887c111ba166a053c00f00061aec3e489bf188a316c0538b6b0b8e066a0ddc42b03764c9a0cdc7c9137a326c30684ff1392215c4e28b61180a26fc6228afd156e17242e2801f24f2192419b842b1fe202a44fa83d7034233ec54440a78f9226fc6228c5b138e396c4de8c9b138a2d8460288eb001e000c0cd8afd15ce3ce455b863f0c9213fc00f8bab24f2598c31e8337039a16642cd842b014e122c4fa419b801e000c680838320a2066c026807f053a0c720cdc7c9137e2fd40f88370826f2e3432240f3826e066c079828b01261e04007800304ca16b40fc8285158255b45684285867e330c2d68bf5180e19247c28aba83f328845648afd15b2192427b8c330f923fc4205840d138e0c3418584c31cb621bc392893117a504de0798769274a04dc68f419b8056003c145809315f603cc0018781033607e2132c5090c5e003c19f8a5701fa2f0c05d832b063206cc9fc41f980562c3c7da81f90a1215dc3178c5517064cc419f8c77063107e60158ac7180e276472d89d51c0a273c3248a1d15ae13dc2618aa1144e02542929245039e370420580c501822f4c32285fd126207cc433886f04ca0c2c0fc821d1149066e3b4939100561da40a38763001e0a2c5878fb5274a003c0018d1f06860a1491a83830dd204cc3f5845f14461672079c02b028e0a2c0498769001e000c0cd8089010a3684a11834f104a17e41af828506f21b9c37483830cbe117c240923500d204cc058821501e60c6c2d683330b3a255446e8c3513b21f2c3f58b0e86bf00ac1a78769051620942fc835f179e0dc45878ac722ea2a821b8cdd5109a2a8c7548a9286bf0a2c00785ad0b82066c04481470ed20214a118a570aee25021a7c3c103371da468f8825033610d412b419b8ed2347c9d2819b1a3e1da4412828b001e000c12b835f0aea0c8c1a785ad1d22198427e435f828e1da43e18d791b661b9413e84cb1c190d3e1d280e101ee0c8c126834f06be3404564434f909a1f2c4df8bf50852271c61f83830632073c7ca419b8ed2347c412881d028e0a2c3d5819b0cc20134373816f03da095cb39834f01ee0c8c2a8424d80562ad4550833504990d7e42687c91d522724392890c869f003c41282572ce616b41d2800314760cb472a83330db609344d887c9017a272418e88570706340439283da8337347c4128d792b7a2d3c00884df08f603f20c2c02b001e2c3c5638fb50202288c603414783363d540b286ef0516024c0078003028e06141a6834f15922bf45738f391546011427f86490f922ccc6ea8ab710e23fc44de85c5061a326c882879c869f0d241a6c02b161e2b1c7da8aa1188245d20c2c02b001e000c049828b0dde066c0a38f550206061450e8b0f15f62b1c7da8ae518823c5c1c4864909fe4eb471089d5139e23641cd8947038e0c347a18fc1068b03a421582ef908a222a0c2c34902ca2b2457e8ae71e721f2459984ff0c9226f44e388711fe2326c72d81f5061a49e4882967701c21e741a080d7156e3c840c2831e828f051c177819b0e3e1c747aa876901ee2cfc0078bcf0682035c4f988190ac21bb497b85751c9e35e2177c02b028e3d540b2828b0126003c0018781068a0bbc5108b0f15fa1c9455183391aba271c4e48e5b10ae111c74885ad1baa191492585fd03e50bbe015800f0006024c377819b068a051c7aa81650f023c5c2e389d513b2276c7028c351cb6215c3e48a1d15f62b1c5508389039e0f747488ad70c7e191427b8a27012a17f45e981f312620bbc43343458ed20e9441286290c4e36840a387c485b315dc2a14147828e2cfa126c02b161e2b1c5f98aa0828f1da47aa87c30cc2197c0a386d70f4e09343138bec828f49540a380d10175093600887a90db2197c33087c30e3e3d540498769078203f4a3d82eb24be034418e817f0175066e0cd876905b23d520cdc24d0dde003c00183490516) (q (ReplayFast.packedGroup 6 0x2a7c27f86fd0df6073c4e586431d9e07ca32acae10de22b7a00ec01d15a919366e38da28c73059c3798152807f0ce401f44378b8a10da1b2c98b11d61efc3de86cd06ca167a318c40b144e2f821c9c7530ea222c4433891712ae495c3838783072518ae3e589c71cb627145b093970b8630cc2058a27085e18a4492891f018621544fb839c8c5310bc4908925107a596c42a4293839e00ba0e0c1cd17a500d6414803516cd06661d4813f06d60da41ec83db052609bc3df830d0382066422785a08c4f194492d9410822326fc08889bc8c4b0e3c35046219a361f2221bc5c915090d0e68f80ff01fa15b421b801085cb27cc1728bce849f18141a140538cb2093a028c05300a1187e19f8cb0889b1234226419f8f7e067a1a7c5dd069d17d6034968c848330bc12040018de6000220cc65b083116362c685f48c3b163431845f38b1a17ca00bc58d002d186e2c6889082c716340b140198b1a00622f6c58d1cfd12162c684848903163424044878b1a121a0afc58d02bd16f62c6862a800716f400145b98b72000a0acc159000511e623c80028bcb179400145e98bd2000a2f5c5ed0005169e2d3800282a30544001415782ae000a2d5c5ab0005179e2f3800288e711cc00145bf8bd6000a2ddc621000511f623e80028b6f1874001446f88de000a23fc47f000511de23b80028b67336400145118a22000a285c50b000516b60118bbe80e7173403943438e9e281a02bc5db0685014602880568433001c10c45a598fe05222c5c7e32849160e3d284d68afb1f8c77c45798b8e42e2083c4f7020d0ef641483bc819735e40654285850a09122b9c6a90b4909061048240801f003c58d44938926244a2adc4f70ab508fe353823e8ad30d0450f456790a62db22b0c0271679153e0128b388a9b01a45d645438f92052229bd0eb08a108c61a0823086a3152c1a845178cbe2c52281c33f1b7913f62848eac89bb0cfc31244d9867e4cda076c6b501d903d628480f4899f0d2c34144cd8bde45fa0aec15d01a912be65d8244891b4e240b3447597820912229c5b7000511062dd8002887716fc0014425860e054c0b380a71b0e2f2c5c044158cb6197407e4405961638ac0a440f181fa0cc2065c0f1019500ae015909c87ef00ac3ab4161805605821f7c02b18810fae0158a6e87a700ac87043c58056344a1dfc02b0e810e360158928838b00ac0e2437580564b121afc02b27750d360159608859b00ac75142ad805652e2145c02b2931094e0158ab4848b00ac50e4237805620d20d8c02b0b15059e0158b0282a700ac584414b805620c20a4c02b161d051e0158ae4828700ac56b40cd80562a82053c02b15f5024e01586b8806f00ac0498b0f15ae175c0268451106200dc2fc85ff0006144405387450ed6344c0ab85bf0b7211dc3708ffb10b5029e015804d10622c3c56b8093006e11442ff80030a22182c30485f90bae287405389d5139e381447980cd158e344c1d58389028e04cc2df85b9028611dc7fd81d700d605940a4876510d5052644d8a39028a028c293414780562b1c288836906d61efc186830b059a14945fe8a6f08162bea0a1c5110b7e145c2dc84771ff601ac06880fd02910336288857311263fec0a185bf08ee4b7c96880cc828705440b38158819b300c7e5851702a60042053c02b009a11442ff80030bf2024c5878ad70bae287460387eb09ae0e3c2b9889311ae3fec57d8d3914e60afc0a580110f3e055c3688152806f00ac56b85d7009a11447de84d7006e203458c83a51af2379c3f780cd0912029c1c192cb179e2ff40018ed109ee0d0a053c02b0bae029a066c02b101a0e941a78a1d0c660e3c053ce21039e2f3c550403780562b5c2eb804d08a23ef426b834f143a1aec3c089e313c2279c21288c917ea396c00187e70fd6370431f863d0dde0e3c55081bf07a6138424b88930d421c4401b885d126619ac2038043046e3efc2bf854f156a1ee406682531ec5024e0158b0f15ae175c0268451143a1aec3c08ae5188213d41a78fbd09ae024c00180f3071e029c2448633193e1fbc4f189e114b238145fa874d24e903ce27a85d70fd638844ea89cf039e071c7028c9d1792307c2938555213e034e842802e814f00ac2eb8a1d071e4b7c1d2880d165e278c4f38e051cb649d4b3b863d097207ca049c02b0bae01342288fbd09ae109440683a524321d1458c84f5143a048c229887d15f6110432c87190fd6091491f404d80561aec3c08805001e000c3b480930516051c07980a70b5a2a3c02681b1143a2c3c57d8ae518822b5c069834f0686101c0a18da283632014547800f0b5a000c3c0828503622b9c56c80450f921ad4023861e850b009c5028e87141106c60d88fc7159a3cbc1428ad0836306c47ed85fd0f92340461989bf138e0e441c7840d168e396c140c1f31ce106c66ea8bb112ca26fc31f863d0f9a0f4c3f589d5139e110470288e710f6501c2cc89272cee0f9c81840d380562014547800f0b5a000c3c08a1d161e2bec5728c4115ae0d0c1a786b50286501c20581b112ce259464e8bf511d618348e280d3020106c60158a1d0c7a37042708aa11762011c4a38457084e007a0a1c93917aa381464d896513aa183431e91c503e501360158805151e003c2d680030d7606c450e8b0f15f62b94620814315ae2ad41a18649069e) (ReplayFast.packedGroup 6 0x12d48d684871bc908be47588e90bfe1d7c3b086bf0d7a08bc2e486a110d604fc2d087bf06dd096e2cd811d2275092e3df859706dd08f6367859904de1414019422f8ebe1d8435e859d027e04e4595418d93c235ea0a7c66506be19c40a78035028d053e332867102ce053c1af411d89ae0c2c08e414f827a13fc41486fd0df61bc4325854b07de091437793f522d61ff40a185c10732135c08b894712ca18f480c860d03e5045e47581f908ca1662036c0711fde1bbc09e880500da28245708ae715be1bec37e93f516ce35c45478acd029e17e41cc87c91866092c55e406d80e21bbc09e84ff00da2bf49fa8b67105235cc6b885fb1b922b442e0818d1baa471c1178a9a80db01c47f7813d00da045c5828039047a2b642e1813d00e217ec01c8ac9160a1bf437d8a2109fe1f24743824b937e102c0fc423da0a232bc06d82b703ea4cc4a1d85851e4d045e09e84ff0dde4fd45b388291ae617e408b85c1047a28145698abb0dfa1f247f889bf06160c34475859921be113a11ec6ef1ae635c45b3818d238e20a42e085f91b9204f427f822f83421f22113c42b0816254a0fcc8eb11da45bc1858a6c83430d044df89bd17aa326c6ca8555017a03846a9832d024e091c28d406d80e21f244df8c4518b61bbc3e489bd193607e4199813d24f2007c0d080e1084e2a8c19593f5105235c442682570362002c8d684e900d907e63e489c71cb626f464d87810dde04f40d08aa3153a18349fa8d730df61bf42fd8a950b824cb49cb41a18f92271c72d89bd193627145b089bf0f021bbc09e85fb24f2007c07181a10df61bf42fd89cb0c6613fc216842b136629d43ae886f03c24a0a0d0cb051cca35ca08ccfef003a04f433881190caa13fc2fd8227045e27144de89c703f22d8464d8c3f1cb60ccc19f9279003e426c11e86f10e0e1c141258471153a0684767842b0d1d08f600f92790bf63fbc5bb8af715364c9c37b86f5085a3a92117c6710fa235743188a9a844f19c41a087c903f33fbc09e89bf138a26f45b08c9b24f2038411e832d0656085c12b83bb096a07e45bb869a83f3326c00f927911d617ec27f86f10e0e1c144768ac3015210ac1cd90df145200ca08cc671003a04f45808a1915c6390457c84ff0df61bf43e48119137e27144de834111d62d8464d801f24f210ac070832d0656085c1dd9489158a1af41cd803282332a7c33883391aba26f44e38c9b187e396c32b401d83f21bbc09e801d057e0f0417293b504b6137c7f78671044e1d1417382e327520cc496d833301c208bc5808a19153e2be45628ab3039e1f3c5da86fd137e271c4e4898b187e215c08c823507be0f841d48357070e2d4c36743f981821582117c671045e284454d8ac1155e1f4461689c513923a6442b8e9b1686403a117c4710de2092c3e58a1515622b0c4e289c905f63a6442b83e116861e4a113c6ef04b6137c17283c1276a01240498825103e089c19885630ad608ba113c5f905ca089c6bc87c50cc6100c1fc8671109a1bbc3e889c71392396c42b862b100217046a284710c7d18ae3778383235a1fdc67784b308e23d2a26fc3c1276a0214044813d0eea508c6d087c50cbe03f4772833105be4b6c374848100ce128c0af8801062602ea00ec1f9003a096e12d9490807f2a7c56a8389007d096e14b8b3e803b347c2a586ef027a05bc12d87450ef612d426f9673003a19c47f787c9137e271c4e48c451cb6215c62d868d08e218c4977862b16022a7c37d85c30c8a4e5c34fc0c503e518ae27b862b17891a3633887c9137e311462d89c71cb627145b08bd5003a13dc7f78af915ee2a6c37b86f51c2e26cc2e18a272af630cc06280a507ca2a3212dcd1f104a095c12d84df81ee28ea12dcd1f104a095c377816f04b61a248d683a12ce6347c412825709be586473944df9a3e35e43e2866307fe100c27484de8d130cfc400930306323d3c101820d1af23b4c3ea4631891a0ce43788a9e88e358f43788371839e2a7a13ec5c10fee4cba12dc82504ae0e943388fef0dde04f40498049109a59cc21a801d0f92096c27b89c71392137c7f88e5b10ae13842748cfb291617045d78137186626c40b280651b1e029410a81d70ac1092e3788a9d185a2ac20b7cd1f027a2cfc0b7850914ae18bc5e180fd01760b0c2ba81b304ae0eec40b84d302be01945ed416f967e04f40b787731e06205c94c853501fe0cac19f851b045230ac00d866103da1bac240806703aa005c0de416f9a3e20949d2825704961f0c6d98d790dca05bc13e847100d6363ca45424b904a095c31787c50cbe03f450d41f9809a00d4038835f03f20dc468f967304950dc60268071006a0d7c5828afd0df61bf451080390f0204f415f83c105ca1dc49da8aa30e4a20940d587c90bf2271c1b88c3f1cb617243448217176a1d6c53a41f9806a013401c813d15b207e412b824b179e170c3b893b523fe0dc20fcc13d006a2b6427b8afd009a00e45648a21160a3fbc3c084b50a86170c4e289bd138e3fc40fc8c3316c20e6c72d830d156e504c318424b9a3e095c008882501fe092a344c9f315460ce409e82bf07824ed41988ab701c2045405e868914fe19145e984bb0c021d0a344c54b0b82170c56c86838aee320a048c601012119de5718ae10de62b9a338c16702a61bc40534657a1362c045718af91c82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8dc01587810b560c6c1d283ab2682135c07b87c516d20cc432d822905be05641c0431b85320e0c288902b13c227a4474898b10ae1b3c67d845f0666000c099836b09ae0dcc80841e980660c9c0a4835f08a2034c05381670c620cf458b81e90f7e14942038527017a1bbc81589e910ae33ec199827b063608442b446318f7e1ef40b384890922126c292893917922624015902b1d0a1b3c1d284d704c64ddc1bc433d8292114408187bd014e1bbc58b833d0f0208dc0c1c183090e135a19ec7bf048a1c5c2d589931332243c0e6852911e2278c4f389e91c0a396c42b8527203205d4305860907b60f7443582f106790c9e1af80d30bae11440b38341179e0c9c6f644b98072135a1afc0d30066029c094c34104a9034e3df8033014e1bbc0a383ef06be05240698451027a170c25c8e05193a149c2928555017a101c070827b025112e609e85c302061efc0b38245120e25544b3859b0b32289c05686bd0d86119423184b909ae04741858361053e33ec1f5883d115223bc10d833c89730e6400740d386be00cc1f781670d0220140a483ef028e040c3df80a70dde32742aa80a90c6229ac25c85c101a627ea318c1470c6220140a487bd014e1bbc26b84190b621a343c086f7046e121a346c0a71d3a054a25ccc9d0aa612e47028a6b0306170411b85250f024414249468193c600ac40440d3828e1efc4b38963193a2f2460f861901a518c624b849d093655244fd461b8dee1bd431945bb9792307c3f745ab80b2266438b435f87de051c0b38245069e31241af84d70bae1f8c0b380390682114419389590ebe1fba1afc7bd2cf1034e3df814707de034c2aa43278f7e1ef4973414f8e6e01fa05ac45f08a502c63df85ff1c3e2022042c1590b563b1a019c6ef02ce1bec37e866506be053c01980b50b7602c43df84d708a21be453585c10c62021492480bd03d2149a042c3330b82135c1cc851d0cca059c2288245010a195c0c0861b067e0d0410a80cd0c5601a40e783230be6169c2d581590f8a0ffc2ba902b1aca051c4f188f902ea0c9a30dc1810c36081c338c5bf00d518c605a84d70cca0d7c3778a6b02ce053c01985bb016218c4228465786fe3f2c2d146318732170499781e9a8e624e2042c0850b4629c2058c4d70cca0e943188a6b07320d0496d8c1903020c5c18c94b10b4607a41188085016200642df4631874a147426b86650c570e6496d8c1927560c6418e833f296116ee332835f016a135c019851d0dde16ec27a81470c560e945e7839925b61a24a58855198561542315c0330b7613e427d81670c96053c22880b5005639dc37e82452056278c4f08de9131618ac129912d250631c442088d1125646845ba84bf1a3118ae01985bb09ea051c26180330b7613d40a3866506be02d426b86ef07321a222ddc14f08a202d401981670dfa192c46c89e3205611440b3802b174e1824305864b11da25fc46c898d1cee0eb443588cf0b3a09c40ef88628b3b21ac47a864b16ea34641f68a628b271edc40445299fbe297440540b58cca00cc0b3814f06be1bf437d86ef016a1144304860b0bfe0b9c0b3864b048a0eac015902b13c6278446c905311d2262c27d852904da15ae13783ea8a530d9c68c83871d8513562dd85b700210dde27b85c313da370205ac66506be059c37e814f08a200cc37786fb05ce00ac2288245174e361c27d84f913c627844f38c9d11d2396c1bb83ab019a370489785c10c66200405a886e85cf1144015830b061a1efc0b3864b048a3a1426a89e313ce27a47028c9d1bd2396c42b82e70bf20fbc30586090a221f1482e80cd0a52158e2ec89968a53199412286330ac22ca443785292bea0f8c05e82531ce6198a173c451075600ac33282450a8214443e28377019a370489785c10c661584400886f0a520e0c1f180bd1aee198c73982e686ef11441a0822f06ed15061228147165e40642158b64845f038407b822e89ab1efc2ff84d4890f1efc12287fd235a1fec2e085bf0bfe121c6bd44d59f1a170c243c11713c108be83d8146831b06d40af40338cca0d7c0a1814f0ce21bbc019850b0bce20040c684870a8e08bc2298003036a05fca89448788a2135c1d58167205627a442b802b0706142c23883c10a82121c2dc85f909aa15ac2bd8563019a35dc19983768ad717e422883ab02ce40ac4f488571ebe1dfc2c280cd039e35dc1ee8a5f066a0bb427082530d6a1eca243c18929963e040d98313065511c6229953500050f0681f89c1221616e2173c33504a5092e06683331aed08be250948a831b179c53540338cca0d7c0a1814f08a21bbc2ff8033031a092c1d6881113ce396c11784d702863704066825b87324142117c22f09ad092e0c6866506be050c01984d7029e11440b3864b0dde092c11784d702ce118c2ff880913c223ac4c585990b3a1b3c27f813304c6051c266937706fd092e0a1803309ae053c22885ff0cca0d7c0b386fd048a1bbc6c389e71cb608bc04d423d839a071c595422f8b8229aa0c6c14f00561142019c14f08a206340a7845107560d4c2ff866506be059c37e86fb0c96091437788e911d608bc01986c30496096c2e0859310020e0c1b54033829e11441d585ff048a059c37d86fd045e262c475866506be19c432586ef0d9e08f4136826f0b821724019868110021a841f1813f10d6) (ReplayFast.packedGroup 6 0x595405342778d523d9c3d882e905c60de2107c5110ca2201418782370d52034c14c85f909aa361c18089e113160bf41b385eb0b7e1fdc035820f04ee0af21b3c80100064ddc22f849f0d9e1ecc13182e907010bf62d381591002196c2da937685331aa4069829902a2056432d83f50d1615cc256845285331aa42dc843b0bd616fc1fa84832c8a01ac265830302b504d626b8033014e017c05582cb06aa08ac0b38651005620140a182451d0a0eac4f189e113d2414c46c88e910ae13ec1b587e306e60d9c1b482fd04da0a6413786f5107a210409a88bf0c12087c6fc43738706595217ec4fb06ce0da4136829904de28d442088df1326227417e871707ba0154919436b8292175c1e2435582ce39dc0a142cb8156050c0b3805f0066029c16584d705ba39dc28887c516d2196c20a8ee502b20d542dc85b709aa0d349f443558a222da43e2865b02b2105405d8313010b14443e28b69010a3f2c65f84d5086a56da187d3730ffa16fc9bb42dd828e0fbc80342cb82ce017c0558143005600cc0538e850596279c0d18497093a396c1a08e7101990b2e12980a7048a068c1a080cd1d0a0eac4f4885706a9068e32882cb13c63c346c383ef0a22068a165c2cd11b213cc0d1cb690795034e32e8e46819f0b2c2c040ab8066034c05580cd0292029c1048149014e201437787fb019e08da055c0d3029200cc053880500be059c37780ab2702135c11b80a703060eac0e78d6520560e1c4f381a31cb64bb20d1c781048a068c15285aa83470eac05382450f02060c2d58d7705324352069c033014e1bbc31c80d30b82171c285842114d23a3a069c6390066029c37780d3019e0332069c1670c7200cc05386ef01a5061635481a283070cd43ed825281a7034c1be8e8e81a7073c0698a2b0c7d034e07a83ee80bf00cc0b380d3019a017c228818504a6060c18781cf0f7e029c122836b07560eb41d784d701560b740a486f30e020dcc1fe896517ea1fac53983910b250ff60e783730f5a19121b9c9e113ce2fd472d8a730c7d0dae19a81cf0f7e029c122836b09ae02ac16e81490de61c044c383910c660164294893713ce396c5e9436b839e091481589e713d2396c42b92ed06a90c3e06980cd030a094c02f84510066059c122849d061e135c1d5835528e6240a1aac335039e4bbc9b490c307b60e1c2d5430f8066029c06985c1093a060c066818504a60cd402f87bf02ce091405581490e021f942ee863308a2073c6b281c3075a219c64f9119028d0b763778489092e127424886ff02924ddc40085e70bfe190487885988307050c02f84510f7a00cc05381670dde0b7431c8153046e052437b86f503050bc66e3852485bb1e040698143019a0614129833500be11440e787bf0066059c12282dd1aca40ac15289e313c2279c4f48e0517ea396c42b92ed07be0bc418785630b550c3e2eb8a731b810b7602f8451005600cc05383550426082c0698143030a03340e787bf02ce091437783a50756135c1b5814902960c3c20386a705ba1a2c27084ef0cb6321c96881590cad0dae5358c190b8204cc0c080b10ce10d5601980a701a6061402f87bf02ce1a9c1aa435f88a20eac26b83a5185604721aac143019a094c19a8451039e09143778693080e0c3c0a483551aca40ac1c189e3206620021aac451074a0eac2a884d6861f1c0437f85d706a9061602f84510f7e00cc0538167048a1bbc0c286390e021bfc354830f0286175c1088693080e0d56292893917aa38145e4896513aa4164193c8af20550c3e01980a7061e06120d1c2111852068c34941858066029c3778149030a08446178209260624f49d991ac853f17ac338424d82b202ea0c2c0d3028600cc0a4805f08a203340e787bf0f7a029c0b382450dde0844015926909ae0eac74296392606278c4f480bd070646b4702885707ba1224293829f0bb2121c2d58781046d0476055839906320c5c9d5865680bf04f40698033014e047430085fd064e017c0c28efb0291061609e87bf02ce1f8c2e3824c80bf0c9c09e811d0bfa18040c280d3019a1efc0b381430b86017c3f1824d8072093426b830d0616301c1d3836107d6273c23288e70b3d017e09e85c304a60cd42a581cf0f7e059c1228149006a054c37b86f500be086c433884b0c36222c06285271286225c08a80a901d5017e1298153066a1efc12283bf00be25fc4838bd526d2403c293835502ea23e2193c18501a600cc0538327067b029c108833f07f90c9e77d8149061f1f6c31c411d830a04742848033014e0c3c2879638861f04f437781b18a1215dc210911704f628fc104845500d2163208ec13d01a603340e787bf0066029c0a183770b86370405e896512de23ac42b963922de16641298133066a4bbc08e8039077630620c2c13d01a603343df8033014e09140a383ef030a050c0d883770b86370405e80a512ce381464e8de92c72368c037855304a601242039105084e10b42d483bf0d4e11620c2c0cd07de3bec09e81cf0292171c71083890971034e01980a702ce09140698143064e04f460683ef0636052401c87010b8e135c0c2830d06160e24187844e864f034c0a18033014e1bbc0678639046e200c0a4431b857216c20f4cd792039034e3de8033014e059c12286ef01a60d7c2288327029207a42e0849d0b86176428888010ff6)) (q (ReplayFast.packedGroup 6 0x9067c689e313ca279c64e82a71cb64364321863303e6178c767422185ee0dfc96d8151074a12142de8b5905a907ae28482d882fb295c5e1831c824f14249fe410b8e560824617948b04821264400806700d20c547d1403b866600ec08585ef024e213426c817d27ea07ac287822100fe295c24681b907864b8419682170672534454f41b986564b84a0281b9104907ae266810a83530ce454d417d821605f426681a882fb00ec093884d021617bc033839914ee05f43ff41a9866600ec093884d021617bc26c850f03d60e94195806701c23e040d4847108de23142dc41eb86722a9487e8a9683530ce45498a97154a0eac5434127821617bc1998caf01b641440f584d90406151c20b95d1017606a40938247141507ae08585ef00764ffc12d81eb27ea0ae418dc33715563c1455342b9866e2ae215bc41d186107ae08582b9195e036c19989df03d61f1408582b9066632bc034925f296200ec0fa80670a1600a4196832901c20e94543804f04ae0adc5988db2856f3fbc08c8d610a5d042e01d8333235a414418c831701ba01ac106884c80770c6c199803b01c2042c6579051056e12cc92f832c8967042c8288caf056e3b4c70a410b8666033419a82532c62042c8d6806b01ba0c62085c333019a0cd412984d92c623b4c2878333019a0cd412984d92c623b4c01d80e10216120c40084a580ce129462184ab05c61f143ff832b07fe3b5a085c0cd066a094cb188ed30076038419984b3021614f46608be489670e6426b80670666033419a825309b20c6c01d96311da61bbc4b984a5166211c41dfc16702a61d1c0538649019a0384122832d042e13340a383ef01ca13fc1df8f4912fe262c2c3410b819a0cd412996311da60ccc26c839900760384085855106560cb4111807f14ae100c0b3847109661384643845109d2095a2a8c333019a0cd4129852989b21f1218dc31b019a0cd41299639042259541be80dd190246b201dc03b04a60cd40668caf01b641442c282b7235a3b4c4b6403b8666044c22896311da6385426c850f01ba01ac2668147044201fc01d84731bca11c411b941c822758c476984d90a1e037403584cd2c623b4c26c850f017a4fd40a9813d1c2a0334115814704420fbc93c81cf1296253c64e8e99112e259c4e590d900fe044c52b802102ce1d1c4a6450f863254442a344d98a120354629822184460882265c7ff100203740becc43046d00ee01d8a87074a0eac26b839906f60c6418b817d094e4a140154433834a3a5a1abc5ff188d0806300886a81ff13342bb85090ade15b421994c501fe08048d6930281ff15dc284856f0ada10cca628829099a3a0c26580a702a6059c01982530e8e364417d89a5135e262c42b80db235a03fc5c080cd2b3a4da44dd835709ad132e2bb85090ade15b421994c5084e3fbc26691ad149e0ccc19188250e8a2f1a25cd12d07d5127e3df83610b35041635d8033048a1b1c08286c8841f0eac409820f13c209a4a8d42bb8bce142c40285f9046e1fec3ff82bb08a616e45b795aa892f11f422941258d520492164c03302ce11440158d870ca252245318c7d0d8e159430582c907da25ea243c2fd0291119e36686c90ebe119a241d35900fd1166330865f0f090ff623b86ea87ef05441e28f9d02b10fd60d98440878b11fc32f86e4870311dc81143798dca11dc03543698cda19d432782a10a9d0a3627f85c3209e149c070828c86cf15fc7b1435588ee114a19ec86f13ed0c9e3a293a0861313542294301873a1e3a17ec4f70b86384a174c15100050b8e11b87fe8597171c71642bd89e613dc2294299915e202a13bc1590b71083e27b83ab10262784475855b022d07a61a09416826b14443e240fb93aa278c193405f86122a02019c033014e04d431c81491df6017a055c57f01ee07a451d80fb0ef6095c412405f81561144019805f027a059c328813502a61bdc37a82770a96050c1fb897f0ca213dc46c898d0f8223746ef89390b861d1c12291670a4e083c30085fd05320014003846507ca167c36786a302d20b244f542998822245448f842f1c2d083e27b859922de119410742778286170c27b8245028e0fbc16691670ca625546ef916f1272149c107c41102d23bf209ac1670ca202ac228813d00be00cc05386ef013a4fd40a485c7026a051c1f784ff1bbe1f044e788dd180e1fac2cd84d7070604cc32b8d4c826b02ac2288033013a1bbc09a41b18b3243c431f40cba16e106c284857b216e4b94256858d1b1e060410580ca826b04f405387db036102763c081670ca202ac228813d00be00cc04e8149006a050c2e184f7028e0fbc16691670ca6259c4a28da5085a124a04ec0ab08a204f40a185c309ee059c328805f0066091437f8135028e0fbc8b38653069e02740e5413580661e0405386a702ce1bfc38087e30156114409e81430b8613dc01980a7048a00e426b8c0713aa27647028e5b026a083c06681cf1b82149c32285fd0d3d083e1a092cf0ad104d605384d908320cf2069c4d50b7102ae0558143100a017c01980a702ce0914377802b05960d5409a82dd041e05240a586390e021bfc2eb86a901a60afc18087b904ee13841c18e310fd618244ec823d1cb9034e0a1802b02ce0b740538355041e052406985d705320e0c1f983a526824df49d5963881a7029c35480d28533) (q (ReplayFast.packedGroup 6 0x16643a2845f0dd20aac0be40218032044c01d8801250a4334377871b01ba008418e831903ea0cfca5887d1232626fc4e289c71392311474c8e5b10ae336c4388a9b15f22abc53d8ac0804307ac00cd05100323bec9fa802106320cfc18e81f50232044c01d87d1138a3a647f78d61010d008600c8efb00423b4c2f7853f0a76022206fc66f0cda07f445c891b10a216642838505109102269fa95af00920ada010c0191df64fd43ff880101fe006440086ef1df64fd4089803b1fde1f444df89c5188a3a6406f80490126021c3368021080e14c48d9408795f22abc5bb8d9080431bbc08980191df6096c7f793f500761f444df8c450cda101c6b087c5138a3a64049804919b6272442b89c71cb626f464d813d0112008439e84ab08ae376c213807f003e075c55581fb010d00863e889c51d32024c4e48857138e396c61f89bd193626fc05e8291004237340434089953a2c045588a7b1585021e7f78c450cda336c74c898b11d604f428e8087011203e457193611b2103e609e84ff0bf60482044ce9906022aca043c5c50b92016448e8851081e58d41f2801e804301a41488049027a006c6ed84e109e23e4c0438089039e4b8416186450c86046c1d285c50b9239049b4802081bf20043ff93f5067e58c424185290e7a59741ff81b909563b5a02ec5c90a9e0a6c68e863b039e1e5454f4019a0a2006402e85e71da63a8406f85770a8a104c18e820701fa2e742b780bb086a06d430e40df80ba3b4c2f385c10032044c01d95af05b21f344df89bd11d62f2406f818c80bb0064089805d0a961a0a02ec01901f20b8c02e811300761ffc40092ad0dde1e9c18e831903ea0cfc12384071fde1f2c0858d61137a09047f68bfa848f01242a384570052441c2138c4d1e8503e600c805d022600ec2858801055e151c3778407063a07d407c81511fde1f2c0858d61137a585c57b40f9800640fc2dc40198076044c06e82eb099a01acad784cb0f96271c61f89bd1792179c2bb8509017a1f8c3e28019031a2a9412380f885d7044c01d84cb0b82179c76995af05b20bac3e689bd17920ad2175c113099617042f38ed32b5e0b6401d87d1137e26f44e388eb1792396c16a82ba85b32a9455c824114fd0b5627f8beb0c1e484215dc24114a50ade04990ec855f0abc17142b5aa5e55ac5f542af98862002153c2410c7909e632f876b1f364cac23d8278848f2fa46ad40df8a9a34dc09983a517d62ba412080de803314ec75085f10bce22f4253807f062e0ffc744857127e20c8c00c837a848317ec2ff8ae883d7200438d8237034d06c64de8bc9031b17fca97412b92ee2af2085cb3315fd017602e810b046d044e01d8113034e04ac1c18399235a1fdc11084d7099a10740a3815d031a04f49fa8a5707de067406a81d7048e03340e7815309fe0914129900f16f6241c3218c9d09c2154c2138374833b2f0c2a3418da35a069c3fb815d019a13340a3839909ae0e0c22883ab2a72318a0aec0db056d04ae82880cd0226069c122803b039e04ac09e8efb014e06342e08ed302ba1fccad7817d04a652c48c984d702de051c1f784ff0fb218fa0b7c4df02dd06360538a5727ea054c09e9051019a073c1228801250a1bbc394872701ba0c7418c81eb03ea0cfc1f7825324be52c410a82d505f63764330862f09c2135c15a9369120e24246998e990cea364420387450dda120426983748257414406681cf0226069c35d824508a208dc38d810b10020d6405385c10bce3b4c2f8815d0bfe56bc12986490192051c27f8c8f0c7e259c4b18c9d1792064c0cd8d7b00aa04aa064c57714ae2f0caa280fd086a032405d818d0add044e122803b02ce00cc08985c10bce3b4c2f78ea104120a441cf95af20a2094c06681cf0482054c17d82a70f8a0abc0a383ef09fe18fc0d8896512d225bc4758e9910ae166c7bc9369033a2e845a942afa0a256bc02485771d0613c404990ed1bb614fc6908662854f00cc0898ed3073e09040a995af04a60bec2f3816708a217fc6094241822617042f38ed3073e414406693f508a217fc3348166844346b46178735084610c460b85468227044c06d9051056e46b2089c03302ce091401d80cd039e08840a982af07060e648d684d704821334228814707de04f477d84ff014e3d24089825310ee403c16a890912060b6415389b5027e039445041138076033411082af073209042288efb027a46b426b8033067e0efc08942af8442054c06681cf0066059c122803b05c604f477d87ff1002029c07f814707de13fc12d84d71e920abc1298877057602f416a82d926d2241c4848d3d054e045407289b485b30ea45a189b5201e0a9c48442d58c8626a475f42bb85f61ffc40080ff039e17d418e873d24be10742a382b526d21f8448442b5874a5484412874523622d0c3c842af84420b8c77d8801067e58c426c83190226120c39e80e10949096e6ec919307763c7c16f8f4c81ff13347418e910aee1cf412b8a3718aa0abc15a80ff03de20541758d1e848f0cfc26c424189ae0e0c0418d7712062f2440785ff05750886066803b27ea11441108383073246b426b84cd075635dc7ff81468443042c05393f508a21e0406681cf02ce0914400873318861cc40b280dd063a0c6419f8253042a52c400d81d703d6051c1f7824109ae4ae423587a70441) (ReplayFast.packedGroup 6 0xa4e7ef88ed0f5a02a41498642851f3984569428b8f5a190a11bc5ff046e144400c8781002e0a2c14782b70f9226f45e48e8510160a6c56042b78c12182c00b82370a220a2c00c8781051e3fbc62e83a507560eb40fd8bcf00ee21545618a931186234c49787c9067226fc4e28bb5188a262c5b080150b3a3f448d0428f8c1618242fc8ce1211e201c3ac87650f9221ac4e289c916c2215c11d848d051e111c518423b93e603dc11d428f8f92271c72d8855126e2a74b1e924b17a50a2e56994f9074a0eac0fd8aba846f182c304860515c22b7c82b87590f922f144df89c5137a31144c58b61179252248158d831d0a08ce44a80770b3a233c47a88c323423f4400a41dfa2d63f1414f4019846e006421c81df0466005c0a18153048a006435d804f014e0a2c14785c309ee202475a89e313c2279405880ad1a6638146f48bd911d63a646348c730a561664821805103c20b3c0b483ed14510a3e00c823700f50a2e00c8237009e17fc03d42518b7e0d52127c3af075a0ada119c1df02a61d3c02741df803208dc027801700f6077c7988e8a83bf4adc2e087c9137a271c5e48e5b20b21f244df88eb256e01ec2e08fdf1af617fc17e916f0fae210a041cc0b141101ee95b85eb0b7e46b47a94019809e00640a982f30032059c328804f010600cc00b8153014e08cc03d854b03be278c4f089e51a6637a44c58e991efa19bc70b856516f225340ed89c3124222d40fe41df802e013c00c807b010653d4742812b8556135a03dc0a702ce19440198153028e0fbc6cd8df9084a304c8b289e113ce077c17c8e5b0286051c1f784f51c5e406447680a90ac100663e489bd179227145b08019009e0c1c11b8e8500f63ec41078e3702562b0c2fc85111c2e109c128407b96022b14786820e80331f244de8bc9137e262c0278307002e3a14169801900f60a2c561407b809e00644de8bc9055653d200cc017009e0b4c4df8c4518b6271c72d89bd1792271474c8c35060e01ec127880b1abe006414783cd0f19093e5708af70c0a40641274019860e26f45e48e85138a2d8474c89bf131631147f78c47129a357ca2c828f0d363aec00c42d3860e26f45e48e8516022b146cd880b05362b8a145d1f70e92455c1458e85074a0ce45e78a9285173f7c7f0886b11ea1d246ce91571d0a17fca94828b241240e2095c04f2a7a0b4c6af812a85a739047c68ac4841f4dcc18785eb17fd01ee027801715a62b5403d8acc820b13dc0b38651075600cc122820f2276204c2e7830b061a27844c58104808310cc1da82d300810c063778c430cda05942b042f382ce00cc3a7808b04a636444d289a313162f242b2880b1d0a098c1d292db09ad0bae1f2862881171abcb1c82112caa0624b328bff01150b8e1cc9654859f184c25f859885870f7c94f83da84432cc4110806929150ade43588670d4227dc62b42b5893612746d142af83c2087a155c01705370e940fd428f8caa2b8a13bc86704b72a144fb878c848f13dc206914e84432cc41bc42098b9e40020fdcbcf0c5507ae109828e803336748ab87491a0a069400c41d58b6609da0dec8cd0c6506e6122803302ce1d1c2c341a7847a191432185c90d4208020cecc970acd063631f863d0e96139411e41138f9a26f464d85530856272442b89c71cb626fc62283930866071c44640cf839a17246594093938e396c0e7803b139607cc3214041859e058201dc5c5249500a623b800300430fdc0ab876a8033033c5c04017803246b42f7815d003246b4266801900820e840ea93f5027a46b42f782210732044c01d841d0fa226f464d8021034e295c0ce87c301aa00a407f8017003e49e421380e106ea06f46134021822600ec00c8041235a17bc11093f50fa2271474c80210232024c1e8837124ca58f2049c03b022600648d685ef0442010409e93f50fa200844e38c3f21360e944e488571cb626f464d848907060f8404980292ac61f1419f855d0372198a049c2c509fe10cc2fd8cb31d9e190c21b84a88043044c00c8383235a17bc110804127ea58dc20e84890076272442b93fb0042295c0ce87c3012603fe19f852881f307742a74093a3022a42020c0ff003246b426685ef044212241cc8383022600ec3e689bf137a271c07c88eb1792326c72d8093031a1aec0d38041046e2b2c5748781074e48bc27f8241039e3b3c2548642831b2f2426682b515fe2b2c5748b07009e192c27f8de50482377c22f83610b4103fe00c91ad099a10742f783990706044c01d850b0a8e02f4189847108ee11cc03f81d70f9a27144de89c701fe2d845e48c3f074a426c0908aa515962ba458383a7245e073c08a80e101c60cbc52082172af104861d592292a5d03fe4de89c91792215c1ed963d20565402020d2bb075601042638f45157903e64de89c91792215c6ba8093952e2a4c7288aa480830ebc1d683ab10d62af447a928b01c60102043cb0d07562b12010c9c7139230fc42b909b07b20f6c17c82f32c7a2e34258823c8033414400c81a700423b4c2f78ea104121fccad78049010e4fd40b787c5012605f415580ff01f20dd429c845a81f330ec26980f881ff13c472580f98ee61ba2044ca9f1c823752043c03b0226008400c8ea11da656bc3e589c71cb626f45e489bf11d6069c3f983590be2179c2e080c905760b6427f860f2576)))) (q (q (ReplayFast.packedGroup 6 0x19ea0f5c0190e560b8c53582b90b8217ac2df8db703d601aa090c12b0241083e2888b690f8a196c20a8159041e075426a83b727d1083e10787f7010904ae00c80ad0a221cac3e28419082a04ac0fe85f909aa54bc4f18c350f9a0ccc4268225065907f628887c5082a2da439585750ade1a9c045843d07961a4c1888213053e2002095c399010a29aa090c12b166e04820f1c3c108e10486090902a82570064056872b002e0b8c53585eb0b7e07a4035811d109a084c3e68c2b137a0e94a3940d7802e2b6c0568f3d1c0e17e43028acd0a221f1420c95b7152a109c5078d5c815b035c00b8143025611440538019013a1e042e184f70bfe059c122802b1e1a2e9c05889e313c2279c08380ad1c0a262c72d8fcf0a4a14342b28a270c7a102c0f981e304ce0faa095c0d7002e059c22881fd02861efc16e84f302560b9426a905c8257035c22881670032005c04e83d30056050c0fe87bf05ba04ac4f0898b0d8e117c2b289e71cb6278c6f48d3303be029c27d84f9019a073c11a90191b8243641eb851f0ce6076c14a8a78846b13ec27c802b014e17e4304860b057a1fdc3f9868904a657d425c41fd802e035c2288143003202740b383d3014e00ac070851103be04ac4f189e11c0a23644c586c708be07f4066834105ca09f418441fd81ae11440b38019002e02741e9802b0286029c070812b13c2262c363845f13c623642b281e304c638147e78d330a22158c0fe84530b6e08d426b830d04d20c04173423587320bda0fec5c10bd616fc292852700d60a441fc412b88a23a14095880a81c309140a383ef05ba0c946cd8c9f0152278c4f08e05193a262c7e790f70aca1b1c21581e309c5035e3e48017046e2b6c57f8b070c9600644df89c5138e27246228bd511d630145b08e5b10ae035c27b85c3048e23b429285270816029451385c309ee1e0407090191b82166415b863c81c3029457f8781048217f407082b90672130c55240e1817a28940eb89f501c22ae40df81cf154a0d2c1b341d7839a05d45e983e107b624c4162886681c3192c32281f30dfa347433740d781c208dc57f8b070c96035c098c9bd193627145b089bf002e2b6c57f801906660ae419c8aa5046207ec5478ae912be43dc20384270d6a011ca6c40d7802e08dc56d80e1138a2d8457f8b07144a006409880d71596075c0fe8aa503f714440fd41fd937e31146a389c71cb6406447481cf1b8207bc2e0851f0c66495ca1d8899146a1bbc6cc946683af14442a589c516c226f44df864b144a23b41cd830d03ae2a940fdc23b03cb0b9426a41d7937e31146a389c71cb640644e48857187e192c0e78dc103de1704319882f0602158444288b9100250ec0fe838307c20f6c11c83a916f9035e1a9854b137e311456d8aff1a8e271c72d9019138a2d844c5864b144a075c0e381cf154a035c55c8fd1282618cc43388cd123e1d6c10c8bc504e212fc5ba41d7937e311456d8aff1a8e271c72d90191392215c51282aa826326fc622801715b62bfc6a389c71cb640645ea89bd0c9628945478ae911da36bc054813115960be41cd81c701ca07bc4d54131802e2b6c656842b1b5e02a44de8c9b0a0226fc6228aff1a8e271c72d90191392215c4e28b61180a289400c87e306a604c455280d715723f4414d89f48263039416740e1846e2c1c169851115fe17e44e28b6101c20ce40fd40e1846e2c1c169851115fe17e44e28b6103f608dc58382d3002e006409880e115961efc2a589bf188a2b6c57f8d471392215c4e38e5b187e27145b08c350c9628940e781ef03ae2ae4a09830f0bb20e1c84480c50c8a0f841ed886d046a08e4496836303ca28e2187c9c516c218cc48f82191469075e00b8237160e2bfc0e781ef02060b4c00c813101c22b2c0ef8511137e311456d8d470bf2272442b89c71cb627145b08a250f0208ac3e281d70bb20e1c322862719a60f6c25d86ad11bd075e1158633105e28d447181d719a6198c1c184030d121fcc15e40e18a222bfc2fc89c516c2005c07081fb84762a9206bc399069650b49cf831701ae16fc80a40e18a2226fc6228adb15fe351c2fc89c910ae271c61f8a25039e07ec15583b9076e0314008811501c2286a0f7c9c910ae26fc622830e8263077c28889bf188a2b6c5838aff1a8e17e44e48857138a2d845ea89bd0c962894476823b0f8a2a940e7856305562b2c186830b062a0cfc55c8fd10c660c04098805f0b820f8c2dc88010cc60e840f78cc728d50c56185830d13162f54325827d12be114c2b0845f0dfa09a436642ab8fc60d4c0fd83a505550c3e37e8d1d17250b4e4df801715b62bfc3258a25151e2ba4476860705f20b3e565801715b626f464d8501137e2f5400c87e303be0b4c15c8339059e2a9217cc64b137a326c28089bf11da27145b0898b17aa3114186830b05e6486c16888cb005e21ac7e88a3102610bce2158a41108209b43ae892b1a310b4e4df8c4515fe351c4e48857137a326c4e28b6117aa2894020844723f623e4319862710cd0b3e1a5827d273d0ade23184e7018e220c49b428f91d6149c24a916e846f1f2411b89bd17920a3c6c38af68557111c47c83da851f0a3c4de8bc9046e54bc155880c851f26f45e48237002e00643c08fef051e362484289c71cb6326c4df8bd515c2593427a85011f9e0a4a14dc8f90cf5) (ReplayFast.packedGroup 6 0x222c07587b305da0ac427583de80f717e41f7851104a1015606b801715b600b457f87c9138e396c4e28b61003202b4565809d00f60e941d483a700aa406406c85c10366051431e84bd18e1036638d948b01b211dc07887450eda1dac0b084d5036a085c0ef40f18e36522c23b8069015a03c49d082df269501560568acb074e0ea457f87c9138e396c4e28b610d761e042fc80d90b82049463884c510ce0514498805503810496264817081b31c6c06c81b10e8a085c0b0409d81ae2bfc00c802d0c921f2415c833902622a942fc8105046101ee03d8adb15fe1f244e48857138e396c4e28b61137e2f5462280ad159602c4223809d024a17043fb8dc1154a0d040fd83192c3e2ba2092caff144a1c6c35d87810fc6522c2448477151205d492b409d95fe1f244e48857088e02b456580b1138a2d844df8bd5144a1c6c35d87810fc617e4092816118e2085c21384c5036217ac2df806b03c6051410d821d0139078e2fc81910c0e09e457485110c5e576a0d8c71b291606c406c847707ea1daa092c5f900f61f244e488570d761d141e280d90b8217ac2df87f700d6049416383df039e2a941a08c79062d049626487c9138a2d8451281a30ece181c4cd8ae90d4207ec9258aa481af006401680ad002e035ca9480ad07562aec38d86490f9226fc4e28b61024a0ccc19b8339154e2a4c11881fb0b7e11dca40895f02eb13bc28a4125875602b43e489c71cb626f45e489c516c20ebc1d683a5024a40640ba41dfaa42000a078d48b08ee01a403383c504424e8433080f11ebd06ce3e489c71cb640642e09603028906c638d948b01b211dc3b5935f088105d632480ad0e3631f46238745078a0514a4580d900ce01a423b822127424d2c3308f5f05be03c20a2c5c10bd616fcafe81a2824b0e944039229176a144410b862f0f8a05d419840d781ae00640168125066e0ce40a28333005a01ec00c871b0f9241b44de85f917923a143a283c501b217ac2df87f700d60c5c1068c7910990516056871b15822a9c54987c9046227144de806908ee04145b08bc90bf207ec4088f5f064d0496056871b0f9a26fc4e289bd13922f544748b611792215c0928f8d1d0a3d1c05883b117a2318c2fc874510d603641e2889b0b8217ac2df806b0522068c5088adf0a2218bc3e280fd013e191c2ba814513d6109c185913106dd068e433887b0f9a26fc5ea8c4508ea192450986331a86492ca5a4125824a2b020bac65f01f904964e48857088e28044e38c3f137a2f244e28b61101620345e88fdf18c6360c3a2922910ce21ac43483c50a2207ec51888890c5e2a4c04f81cf249603ac1ed811502ea18ca082c4770b7e1c6c06c84410ed606cc29a40d9a916019c12887c30441035e00c802d015a1c6c00b8ad1157628143e489c5137a27248368b611792215c2fc86090c0a182c6c18acd10d61444128948b03f6170454a83391aee492c01840ad8e36008405685bf08ee00a443985b2815b355c9bb8cf306f60dfc2d983b904fe0044035847d0bd60ba204ec09d1f9e02b2058c1cd070e0f6a056c54f151221c204ec649146a29e44c9887119f21034389402d805a006400b809d015a050c27b85c308a217fc0b3802b0ca23c340828ba70162278426b813313160e6430886c8815b00b400c8017013a02b406b845109ae0eac0b38143048a077c01586512056278c4f089e713d2262c72d88570d9209bc13480d9203204943df8a35034618cc1a085d502573704066412581b238141d5814311b20c341ad80130a8214440fe84d516d20b9412583ca8027175400940d98bf207f41f740d7805a059c00c8017013a050c22880ad0e56199453585c10bd616fc0f4806b019a04741098c2b06be00ac107834d0ca251540a383ef096a2e24326402d805a0064056872b002e035c0928adb160e1f242e184f715961e044df89c5138e2f544758b611cb6149c2928a27017a101c4d9830d061609ecb1c8ab9282604ac6ea859921be031c23180d88257289c2e18a25048217f42b4886910aa2a944208937039e10245e941258f92035c0d8802c824738a455d40d7815a035c09187cd05c60ae2091c0d7005a005c56d80ad09ee170c4df8bd50a4e02f44e38e5b144e272442b89c516c22c1c4d988eb144a0d4c1718399265e492455c8657068204cc552941322de167c2b18b530bfa0bd41da913481af0d4c0168019015a1cac06b84f70b863fe409089e31c0a30d42928e57080e049455841218b8617fc5f581230c2a226c0908965137e399c31f412189ee2f5414740d7805a005c79e8e8a805b02b400c802d160e035c090812b2a7904864f18c350f9a077c19b8ab081af02b4107802d160e0064056872b15c2181453585c10b7e37540f48a9c805b194409080ad005a00641078acb0a222da451280d70e5607f40ef87c50ad217e426a82b91572105455282bf0f9a073c6ea89c5138e27242e08b611cb6215c4008643070626ec1ed82f5074a0ea4518833110d6085c3ad915e805b048406b80ad0032005c5478ae903d62b2c0ef8a2500321cac15c8ab90f9a36144df89c5137a271c4e4830d06162f544c58b611936396c42b9413005a08d45208cac805b181c30182f30aae00bc2b18b29070a00b20efc1df0e5630a4b2a9639024a1f0c3fb81e283d7048406b8ae903d602b211ad663226e)) (q (ReplayFast.packedGroup 6 0x33bc1c289b480bf005c001802d00ba2b443e489c71cb604f42e184f71a462b7c2fd8cb30122351202ec08d000600b409e805d00be13dc3e489bf17aa149c05e8089167e05bc3fa87f30e522cc418c831d1c060cfc92f8ce92532058c0c7408980be000c09e84f700ba00b402687c9137e271c72d89bd138a2d8474c808d1a46022404e809f89ee0e6c3a58bd50a4a102c5cf8247144e192454088ed061a20f443588b105a2096c0678628813b13dc4df8bd50a4e271c72d89bd19362af42fd8cb31d5606fc0d08a928113271c72d8e4115c6022431f8091837e068202fc05d011a000c016804d0d7604f4402801715aa2aec3e489bf138a26f44e389c911d63a6461f8e5b10ae1d2c02f8b3f003a05bc4388c970fea2cc40fa81651c064c0c18e8a952a16213405e81cf1baa00ec1c280910235017e3a58c9b140a2a3c566839b0bf6007c64c863d0b32050427283ed04d50176001813d0b8600b42e092b70006201400b805d09e62a3c72a862f003a05bc32f88710fea2cc40688b7e80bb005c001802d009a1f244e48857138a3a644de89bf027a023455d85c50b922b542e092b70736017c00e816f1e5e21c43fa8b3111da07d418b8e0306662a54532805c80bf023400b8abb000600b402687c9137a04f41cd8c9b138a2d844df8ad5140a2b342fd801f24f23cbc5d5842b11da039c186833c80ab0e14319402d8006201400b808d005a2d9c41480351b9217e48b58a8f0b8201545688adf1baa017c54d4055811a005c001802d105245ac2e08055100a00d45478b670bf2372404e8ae11baa017c54e409d811a005c001802d105245ac2e08055000620a48b585c1002e201401a8a8f16ce17e409e809d0f92192c4df89bd13922f5447588ed0736215c1238b9f0a4a149c2cd8599093e0c3408b840b02d204fc1ae8463107a211437e811110d6220416380c706720f6204ec0170006201401a8a8f105245ac2e08b670bf2372455e8dd51526017e1a087c91e9e471c0d04055802e000c4028035151e2d9c2fc813d140a2b4c55d8acd0f92375432589bf137a271c47588ed19360e6c72d8599061a49e4b31846501ad00b609e8119005a284457c8ad115ee2b0427b87c9137e27144e38e991cb64efc2e1874b061a0d94185846500bd00b608c813d013a1f244df89c9188a215c02a82fd017a027c0fa802c813f354c930831d0706113202ac09d0f9204f427b89bf0c9623b45ea8b9f138e396c4e28e99131631144de811900aa0e6c18685c3144e0d942328463107a21ac136875d0d9101565628d7f09620bf402a81dd014a22b204ec119027a28145698ad51576192c3e489bf138a3114475898b1d322d8404e95f10e8e36445a285950b22253475d80de813b1f244df8c451a5226f43258a05027a48341cd830d013a0d942308465150502763e48a05027a17243a38110811b000c00b83990776003c315407b8ac60fe202fc84100ab3de45138868805b3fbc33740198b8601ea001c02d011a10e432c8003002e01540a184f708a2170c2ff801900be135c6fd8d7b14b6278422f9138811b01540538003002e01540a184f708a2170c2ff802d0d76017c26b8d7b170a278c4f089e7020e38144758e5b0a4e14947e7916f0b32370420580a3096e11a40638883125d017e001801700aa050c27b85c308a217fc1cc81ad1272258c2938dc1017a585406640558006006400b805515b6017c15c8339154a1f2402386b509861b4c574405f8006005c02a8adb0b8613dc00c802d0e361f344df8bd50a4a101c02f86590119017e001801700aa2b6c2e184f70f9a26fc5ea8525138e396c47589bd272e289401686bb00322bfc7e7840b013a2b2c1cd805f0b3245bc31e84b708d2028c124405f8b8613dc3e689bf17aa14942058fcf138e396c51389c910ae26f49cb8a250f0217f40eb86491fe2017c052887b12622d7c063409d802e01540018adb09ee1f344df8bd515fe3f3c4e48857272e02f42e18a2507320c641a0833f05b22a940e78563055501ee2ff84f7137e26f44e3844917aa23ac5e48e5b002614942cc908522f60f9c6ee4055800600b435d8019002e0154033c5ff1fe6170c2ff84f70242278c4f089e71c0a23ac72d80130a4e14942cc916f144e18f41f388db0929015638d87c9137a2f244df88eb0bfe2fac6bd83a5157629ac60c85c10266375464c869d1529000e0168019000602b43538dfa8013144482e400380aa006401680ad09ae029c228871b0f02005c324809d066601ec04f8067091216fc23b80090a22094400184d51f0244cc1954009875620344f38e5b13c6050c1228147059a13d45978c9f061a0c2c2158009126e139c1168643039e036203dc3ef00f614448d6948b0f8a18bc2f5865f00d656bc772409d80aa029c00c802d0c92114405684d707561c6c00b809d101a27a442b809f0b7e20041c18d770a42033408281e501b320344f18c9d028609140a382cd09ea2cbc2aa830d06160d1206bc2ef01d1027e02a8451003200b405684d7075620344f38e5b13c6327400b81430e3646b4a4585c10bd6370403580cd2b5e08bc1a08f8b062e31e423f945e813b02b426b83ab0e3617e41f786090c0a182c03d8511235a522c3e2862f0bd6197c07e806b013e15bc2ba8443084e56bc2b480cd039e111404e8deb101502763a287651096) (q (ReplayFast.packedGroup 6 0x37da0d5c003035507f6001933283f3000c82241eb8006374a0f2c0030b49078e001872483bf000c66f41d58006518a0e9c003195507360018684838f000cae641c58006554a0e0c0032ce906fe00181c48373000c2c141b3800623ea0d8c0032b7d06b600182e08343000c214419d800637ca0c7c00327150636001945a82eb000c86e41738006150a0b8c003055905be001947882d3000cac84165800655ca0b1c00329210586001958e82bf000ca93415780063eba04cc0030131052e0018a208293000c58241458006052a09bc003029104ce00182968263000c551412580062b62090c003161504760018b128237000c5734119800617da08bc003074504460018afc821f000c55b410780062b22082cd871bf227848d0867881e71c3c60040f180063c5c57e40eb8f96311c71689bf0b1e5352074d067171d039e38685db1c59037e2f2871d0051036626a80d788fa10ea025c00318fa21a45db8855125e2c1486e8f0d009503463e589bd179227145b08dab137e488c3248c4517ea031c4e4885701a247ac1d79083133a0b0a068c64918fa36ac5c780770722238c0b98bf8818f1c3c3f482a10cdd030e3e589bd17920b0431980b9872234aa059c633089e23341fd40ad8e12174471640ab8dce09d43d882d70609027630a8a5d2b0a2d72048c00308a205241f780f3028d02362e6828500f500860a88f55004101ee03d87c8811733e492b82a301f102263e689bd19362f2430c898280f72ec44df405f88a611fc0ea405585ca146c4f940358a22135424b85b902ae0042016c4f71ead005e2508480801700cc93281668007000c0058055002e1c840b74017805a005c001800b00aa028c129803502a604f40a185c309ee0914019816700be19443a3902109ae269c4d280911c0a262c2fe86010a4e1b2436381b904de09b423280c307d501560058003027a005c016814309ee091405385c3006a0074046815309ae01a459f816f16621fd40b28e0300aa0334129808912ce25946998e050cfa26e45c9852703ee01ea044c33505f6073c2e18a270c8a02246c891b1135e2d0ca4e408989ca1d4c45889b5006226e4a18900e80d304f427b864902a609140b3874710b201a40e68387011203341728d1f015501a62e184f700d225944b1898b14aa18042c340698b86289c3a580688113170c27b81390ac60314702886c80d3161c54295a680ab0cfc18c80552605003e2fe82008017005c001813d00d2022c005872108722ff469185ed0452003a005c02d002e050c1f78003027a170c045825309ee091402f803302ce135c048815310522d9c6e4872b1f8a002c04440918ca21d1c3bc902080d3000c09e8017005a050c2e183ef028e13dc12280a7011a135c113864900d2094c04886bb009a054c05c80cd0682035c5138da520321d2c272809d0e0e1e0c0c681f9043646a204ec649013a34cc64e819b07ad02764aa89a70b32364423488f51161024601680a700d2094c324808d09ae0fbc0018147027a005c0a184f70066059c05688591052372404e916b1f8a0c1406683410ff20242034c02d002e050c0538147000604f42e183ef0c92089c04684d709ee091419f80b302a602b435d8d2301720334118806909121c9c06b90190c7e1d2c06881bf13ee031c49389551fd1035e2e184f712ce25944b18e05193a23ac26d85270336437c8eb40d1800604f400b81430b8613dc122863f0e9606fc16d80c712aa269c2cc878d08be0c9a063ce05193a0a3205cc6490b86089c27b82f11b8210344b3896512d2258c64e81f91d320e6c93c85010e0e0672059c33f000604f400b882916ce1ad48b58f4f0be6310c27787af0ede095c28940ad82ce00cc053813d0b86192427b824502a61d1c42c8e7914aa10b44b189a3144e40647bc8276813b170c27b82f10816170c27b83771e923704060879d1a82259a02ac0bd03ea149c5eb8b92805b000c09e8017005a0154390865908722ff40b785ed1a46017491b800f801e37ec04e8687083e46b417f409d97fa19646b5950708020a2405b86e7102e0cc2007c399001e376202ed6390422096405940558f92000c0168055006a017c09e89bf17aa027427b85c30a4e149405e840700ba35e43e2865b082a02ec1e4815f0742060418e867f1001028e19f8211021e27cca75409d9392215c4e28b611d32000c02a8035005a017c00b8a0515a62aec56a81d3168a085c4f9808b152a542c5548c2d16863a6a02ac0550f91022613d830504520ef43ee8bf080ab005c001813d100a2a3c02a802d137e2f542e18527017a58e42928083138e396c4e28b6100be289c0408ae1157a26cc186808915c620a45b38dc90e563f142fc830514a602461de87dd04c102265708003027a385c3a582ea8103271c72d89bd193617ec93c80cf1d56427c98940558f92000c0168017027a2b342fd805f15763bbc5698a05100a2a3c4df89c5137a271c47588ed16c2326c72d90df061a0c2c00f808b08562aa44378337282629040e3922f21b2015202fc003002e0e641dd800f2326319405c811d1856168c98f82df1ebe0204198405d9b26386413d402d800604f400b802d009a023402e8a1115f22b4456084f70f92170c4df89c5138e27245ea8e991cb6215c2938a27017a017c59f801d02de325c3fa8b3106320594701833f026e) (ReplayFast.packedGroup 6 0x2ccc4388b23220a59dc054879c808b012c0ca804501631aa40584045810e06540f181310456012c0268149020e1e0409e8111008a1f344df89c5139207bc622898b16c2215c00e833f172614340fa831707060a5c313858919a5055e19f84d90aee0c5c88b8a3f02ae089a0cac087009604f43e5815b8d6a274c02381250da6130c08d40e9a2e20492058c211136e58e4b2a833f12b6055c0c4832b00d6095c181876f09da056a043c04b009a02c4043804b027a1f2c4e38c3f213603a43e589bf17ea2b0c55e8f170d9619440ca40878162021c117804a84871f6c051422f8f96271c61f89bf17ea013409e86a701ea426c0d180a31c861f2c4df8bf5089627145b08ac3154e059455d8e951baa1b2c38094130d42003a058c08700961f2c4df8bf5020604f420c83412806082c72180b084170d04657905101b6082c0fe806301aa151c20d95d0834701ec54a40b1940201ec55d408780960134025813d00e20b2a025c087023a057c12880b1010e019c0588087023a041c02587db2252043a058c087023a057c083804b023a02c458e817526a502c60878e57137a2f248158f8d02920a4c0c640878162013c0588087009619940d183ab179a286411741a394022b145e680ad025a0eb406140b1810e02c456580e98b8e3aa205ac2f50546090a058c087016203a4025808703462aec05a85cd1c7259520d1c0b1010e012c3ed81a301d31f2c1d589bf137a27240748bf51792215c8fa8c0722f640ac13683b119f6127483541a3810e280439f8ac318c22a9c4e2824716c21c0437f9413018502c63c080870096199435d8b1d016202d43e583ab071226fc4e480e917ea215c92391f5180e28140d140b5810e280455d8c610b9a13dc05a40b1812e012a043c0b1009e02c402586650536021c5e68ac514320932043d5230002021a14fcf310b5d0a6e025829301621f2c4de8bc91c6e39043a7956e852f0ea459340b1816242f402580b1028a0a5c3e689bf137a2fd45e4844b2ade1bbc3a287592a7a196458e80ab8d4e02aa14bc04b052602c433287cb137a2f24a9785f900121f2c4df8bf50896271c61f89bd179227145b0909b045e2b0c55d8d831d2a0742117c3ab049902c6025829715960e2451287db1572395c75489c5137a17745b080b115d248bc04b8b07282608bc435842d0c061d6c8a4429780960a5c3e689bd179255bc3ac80972a790a5e058804a80cf049408e8067052b1d641ab42938a222ff2148c21124b90a3e0418a04851b2b3479e928c81eb13f41be80f48513144420c87c482ff1d3c6eb40b188420d4407a817f182a367a025c04b0162041c08e87cb137a2f240c68f8c8163012c0588a2515d22b2c57f864907121f2c75489bf138a26f46228bf516c2326cae4949323ea34ec0638289151e2b6c1cd85e1175603cc319899b03762a02144c0b11596012c57f87cb137e31143248bf5018e47d475495c91392215c4de8c9b138a2d8447485c107122ba45128cff228248bc28580f30c660a24861940115490a2644c8649074e21e4435842d175631bc2ac87bf0bc642c484c40b181622b045089529049b2f343e58ea9137e26f44e480e917ea2f2442b91f52056068e67d849d0e2102c63e589bd179219244e28b61137e31145fa80c718b6093405840e98756420a058c7cb137a2f2432489c516c226fc6228bf5018e316c0258abd25e603a2025c04b0512052c083811d022204943e489bd13922f2442b83b11e8e379c435815f0162111c51881a28513012c3e589bf188a2fd462d94b7217a19244df8bf508961c3438789c71cb626f45e489c516c20a166d58c7d049a112c0b28a73013505fe2f2917e809705fc0a58107023a044432487cb137e27144de89c9188a2d845e4885718fa36ac7a3886b009609f40988d7700625724925404b823a041c3e589bd17923d1c4e28b61137e262c11580fd009505fe0bf87cb137e30d44e28b61137a2f244e38e5b04fa0a14057cc4518b62fd45658ac1152636ac91190951bce3f7c0e78a7310ce02ba13ec055195d05fe11587cb137e2fd413e91f500e203f619f850914ae1f143178bc308b203f430f80bb02fe045a142c3890aee14242a587cb17f226fc2e08bf51906445c8fa8413178601c213ec21314022b2c560878101a109e67f0826284ef04cc0df4275834a052c02c86a1147a26644358e170e2a3412138c5f9001109be2fc809884db0ecc94d426b977a01ca133c7452519098e3aa80ad165509862848bfc84b32ff401c4251979a0482111c18d043908161118204849b2fd48a08b9083171a9c2bb80f508420d440c5845d09de089a125c26f06da165c366406187720182124c9951011091e32889bf137a2fd44c58bc90fce1b1c2c78d86816b2fe471689bf137a0e3c1c88bd511d62f246c1917b0c2a030c435849b0922226c665409997ea262c3f386c70b8202d2048c0910285004e6f38bd5023606340ea809921ee20240098695052508de28487c516d2196c20a807f049908d62f4806a846306346c38148845f0e2c36586a0837f36047468d250b9606fa001c00306d508b600184868197000c065422780061632110c0030ced087600184048427000c82a4037800600da080c003020100e60018038836f000c0db40a180060282022c0030089083e001878a841b000c4c842018006))))) (q (q (q (ReplayFast.packedGroup 6 0x15f4004808d28de1f244e28b61137e2fd46228c5b010e012c74a80d7066e0e3c0764107801200c403685b281db4bfc27a95f50111035e0838aaa80970d0402540878f9226fc6228c5b137a2f244e28b6117ea2aa456880f51fbe26043be80e7010e2e3a025d0110ad2012c299408d81b6142c2c294010a8a17a42f2841300d6443410381590a99003e00780d6808f13dc0af400f808e274c11587810206130c046800e808f011c06bc9d3024a04743c084c3031a1f2483689bf137a271c1d68bc91936396c009406d804201b2058c203104100c600480211aae00c401f408794e60d3a036c28719e61984968871d07f9011e4e986b5008e08ac3c084c301da13742d9800f02061f244df8c4517aa2fd462d806d15d22bfc0e98a8f03be402c38791ef1b2a02543da80a5262101b63e489bf188a316c4e28b6117ea30d4018803f030e3fbc0ce946f0bbe05a406395eb01f500fe004802106f60e941dc906d002217e406b40318f9226fc5fa800907064b44680857d0e3a00a62e08028801f281456d8ad1159a1f2430280d1137e26f44e3906d24462f2472d83cf075e0eb41454009801e0ccc004813d00da21340918031042258e4b2a818f03120e0c08b82b3040a01745fe848d029e02c4789803e8063048c0438030824701b400783390261021e004804d00e2003c03681a9001e01b4004804d091a192c199809e80f7136474182570aba4ed41a1832a80db0024007808702460ccc036825526ae04f408980f5020612bc03d4123810e082c0364087899e01b60368087001e044c018c009027a33940184087801e01b404380f5001201340d581130c4204f2043c00f00da002402681ab022635a4828406d801204f403687c9137e27144de89c717ea3a645b08e5b0062021c090406d801204f4036815b02e501b6004825f009a01b4091415f9866009c03d4123869204f2057c0710691027e8f993011ac100260078123013e03d4057815f02260ae43a7800926ae1f2471584af137e27144de861717ea3a645e4812f02fe0a62004c00f02460024089415f866e2aca04fc00f0246027c0894123801e057c0b296552c72062408b82b3032e4eac199821124fa256c0c78b71015e140c35782910cb20cac39c8307074a353c112880b13823b2c4f0843b03ca2fd40dc92890245065e4db8165801e057c0578161867207aa0afc9d302be0844b1c8419031e02f43488407015e013c3e489bf137a2f545e4829f0a5a059481a816082bf02bc109804f0f920eac4e289bd20da2d845e485f902be529a0cacacd1a9625620afc0af009e003c1999011074a202c5f5851102af08ecad940f5866e2aa2057c00f015e03d4089c337021d03d600780af0572002407a41079cd22aa207ac31b001d027e007884d0416003c4269051195e07f404f850b28010026007884d066601541728bcf1d9600242e38b94815f02bc08e815f01ea063483640f5815e003c19c84c30261027e3e489bf138a26f44e38c3517ea2d845e48e5b013e4f3482840af81ea02bc3e489bf137a2fd45e495c72ade041c3ac94b7163a54f2083c7c9137e2fd42258bd5051e271c72d89bd179227145b086490e1e1c3414240af81ea003c2618339152655b454a409f801e0ce4057809f154903d600787db01ea274c19c8aa515263c1454b40f5801e03f40388283091a0ce4552948d1525038e55c833b1549027e7a38bf5228227e454d8de71489024e27a8088810316cc101927c809716dc004403f807e2b12022cf6d0f95003e007804b027a0114040814b020e048409887d1137e271c4e48bd51cb6215c0f18093024a13dc2e18a270ac61d2c3228a671a29024e04080450096003c083813103c61f444e48857138e396c4e28e990126048404f89b7021d027e0a5900f032e4da2049c0810096003c0838045026204843e8813d022200ec324851d138e396c4de8c9b138a3a644df8c450296024c08d84ff24f217ec00f80cf0c1a10ac037839b01c6044c437825a81270444099813d003a2cfc92b8b9303f2101c0fa815703650206007804b027a171c02287cd137e2fd4ac38133167e171c3e689bf17ea06840f88dd4808b012c0228093027a016c09281730b8608b44e381291cb6046c513808081270114007812100961f2c4df89c5137a271c74c8b611cb6021e64d8111020e04f404381250b86027a043c13d01b6274c1a0825f195e277c08d81e7289e49e2022c00f008a012c02d87cb137e2fd4475844b0dde20141a0841902522a3c09e85c71776561c0f883830b323c6418b405b8842036c2c290ad0a9203546c6805b1b25018e50c807b15a90116007804b027a1f2c4df8bf50063171ca22400f810e012c0268149020e04f4022810f00c604c40f18173137e27144de89c713922d8464d8e5b10ae504c04981e302621e04353800f01ea046c27f85fb00de3b3c3a180a0801f2f540a5812509ee170c2b18dd50c8a17f40078a6703e600c413482a88127043c0268149138a2d84a0989c71cb626fc4c58c4502961e0409e8111032a3f4401d801d0a1a069c01d89c910ae271c72d809303e6180431a8139070e075c43a406383de1a9c0f78045010e012c09e83410252082c967811b024a018c2fd916c83df0114043804b04be06563e589c71cb626f464d8111021e013409e811b00da13fc2fd9279019e) (ReplayFast.packedGroup 6 0x2541fc864f17560a02045c00f011605843e589bf188a316c4de8bc9138a2d845fa8bd503d600f40d68009067e018462c8011096a02c42e684f7248e1f9c88e9003054a473c24d86150c66035c7f0886681630cfc62c8061002202c46bc8041006a05440ac8517095a046202ac00f00aa2a52045c08b0f0200f4115800f067e1f244df8c4517aa2fd462d81a300aa49146da924680ab2b6c02a8ad0813f11a40cf408b80120084020c511067e01846ab80d9002100f6020800900720104004804d067e02c407f83bb0cbe0cac0db803d1e0501ae71687e902f2147406383690cde1ed42a78919000e103a020c06b0116010419f8fef0f92027c4de8aff15ee2f24a2c8d8680d7022c020800f01da058471691f30b820e0c2e3800900bf142c19f80b12b5e0c6422c805f01ba120c7ac806b082e3e5c31640ed8046010419f80ed260247ca076c7c9137e31145fa8b9301e1022e076808b00720022083caf915fe000457b40ed8082022c7f780ed01d60cfc04f40eb9fde003c57f8af71fda06a407540ed80123fbc2848041067e316426a87c9013e26fc5458af71fda0262020c0410e0603b456f87c9138a26f45b08bc9020e044e3c08009067e03fc67e83bb0c8e085c41d81b6820f1c0c3c083f0808301c4020813d009a286457c870d0c920074571825d0f91023e026827680ab0ce4068404180aa01c40078041011606a43868649067227e48268a96811702f4004404180aa1f2c4e28b61137a326c07689bf188a316c4758bf500e2002435d851d04560d4c0838ae915fe13fc387870d0c92023c3068ddf133e01040dd90830f6a022c48c840e820f08ac0688adf09fe183c0b540ed801201c405ec509067e02c43e2855f0cbe11641958bc3068d0156038822b001e008c57c91cf02c2286406840238a160024007827301be0084968806b06f603742f495a2801f008c0078009017a015408987cb138a3a640d980ed036101562678023001e002402a80ed023a048c0118009001e0154076811d0682048480883a5029e056a02ac023022202f40078121027a047408b811b00aa07540b989c5137a307c74c8b6117923f849798869176e041c0d881b2820f08ac05e8023001e06c4941887103b2087a05ec023001e00240ab80ed023a048c0118009001e055c076811d020e016c0928341024240441d280bd02b7044c5e640bdac7202f41164157820e0a24011813d023a003c1114107801e008c090814b0012044408380ed023a053c089810f0f961d5417d89bd13922f2442b8fe10c2a219c4fb91fd074a30945e7811a829f008c004800f01da047426181238236183c10e41078046003c0b18107024a0444090814b020604f408e81230226043c3e582fb138a26f46028bc91fc2053c08d81d51f6e4bcc434886710be27dc0bb866b204d053e1a08cb50011048e011813d023a003c0b18107024a0444090814b0456045c08d81d502e627144de8b6117923edc9798fe110d2219c5db89f702ee199c6ef81b1055e4a0a08bc13d0682008c0079011074a0792083c0090682008c00780db195e41441ca839700aa03b408e89d30226277c92f87cb041e27cc4de8745035e046a07dd083165503de56d800115a503b601c83bb0a6a3c0c0db40d795f21c3c5a640af8c2a09e2031c5e50bd227c4886402381da008c00781330206002407b804f015e133c06b87c9137a271c5e48e5b020e03ec03192bb0f0636e207dc009001e04cc01180f7015e133c02780ed01ae03ec083c00f0f9226fc4e28bf51d32041a07dc00f0046002409980f7015e07a420f8b3701f5041e6a48ad51e62364207dc023001e002409980f7009e529c1d280af099e07a407686ef04f603ec0ca8e69044103ee2d98419068248dc1c0832f08da574207bc3bb243a335c29a8de0815f003c02780ed004606b473481cc80ab0234004402381ee171c0578023001e00241a082552022015402783a5062e32d41c1830707e503de1448022815f133c011c00f0266002407d80f7004606fc05740238b8e003c081804f035a17fc17e87c920da0d3c0318d0108920d2401183ad078e1c2c13140f781f6003c004813d035a175c3e4858b1a0226fc1c18bf50fce1bbc1a089f301ee0b94083822903da3e2c1ea41078696003c09e87c9137a2f244e28b61009e144480882e5074a13540ab880a81f70a0c13e400f8012003c07ac04d007102ae28881450cb200848f880ab07aa1354370843a80cf01b42d98bfc80871c6432c80aa801f003c00484191d3a07a2007c04301ea0494088800f02261f2c4e38e5b137a326c5e489c516c226fc08e878100ce07ec6c1801281eb002404680db0086003c08987cb137a2f2408e85ff17d60e945e7834104622c644ef40e78c2a041a061c5cd0ba228145548ad101ea1df44c080c280cb3fbc57b838f008f31f407d4043801e1e040818009008e289457f8ab90a6e0ae44df89c5138e039c5fa88eb180a396c021808d00ca171c5748241238a0a9c27f80cf0b32012e25b81f28087039c51281d315b6077c8e28bf91d2a03cc319885d1266010c33581f7146a30ca023c00f008e012a083c391171d019606d8e7d216e170420e818725a2089c8868065030233cc10a404781da171c0818047010d03b6004905107064b44ae7815c8097003c004808d0f9226fc5fa8107030e)) (q (ReplayFast.packedGroup 6 0x27145b089bf17aa311419c8111029600246d5801310ce2154435854b124a010408782191472158c7e7863325de26e200ec01102220074012813d0c920484007813106721f2c4e38e5b137a326c4e28b61180a26fc622814b001200ec023808f0226046c08784ff003e033c93c806f0c1a10ac7f880a913e9011e0088111003a009409e8121001e04c419c87cb138a2d8474c89bf131623ac622851d029605240b181f902de25345a28f790c6d0096090800f02620ce43e589bd179227145b08e99137e262c622800906a604740d88fe1179a31cc6348809074a225410b8051119e4684100818d0abe0cc200ec01d0012009401c800f002204c419c8027823a05d41ab4025802200740e081490222003c098800906a604f408e817506721f2c6238bb5137e27144de8c4513162d845e48dab041a31f481581a50465007600e8011009a04743c08111001e04c432483390f9627144de89c716c22f2472d8dab18fa0b0449885ff0141008e04e8632803b00240118058802300940048039008e009409e8011001e1aec00e884d0f9626fc5fa8f17004e36ea00ec009004a00443e489bf17ea00743f48383053a0eec78480d502f90076008800f109a1f244df8c4518b6272442b89bd193627145b08c05008e009409e801d00aa2a6c5578af915be54dc70080ad00de18348cb90490f6a596c10d88b703fe383a02ac025003a1f244df8c4518b6011c09e870d0e06192412e8ae2808f009407a8008805b2ae45869021160d009601680710022003c0238025109a01cc7164025808e00b47f780710022003c00483530a3a213407587cf1c5a27446b089bf138a26f42e885d3071e0094622898b16c22f243da866d1232019455c8b0703ee504c0598005081d011e0168fef00e200440078061109a1f3c71691f3071e26fc4e289bd138e05e46228b61193630fc62d8055008e2b6c55c8aa502162c1c5478ae90bbe504c2918bab0d4224ec435404780aa0184008800f109a1f3c4df8c45005a01c4716819d28de011c6a3828c80ab0044016807100c2003c42687cf137a2f244df8c451c5a3fbc28880552b92074c023c011001e21343e789bf188a316c4de8bc9138a2d8461a807123e60e3c7168fef033a011c0434061801200b47f780710022003c1a9851d0a1621343e78e2d23e626fc4de8179188a2fd45e48c5b071e0154336866f2b921ed4417891900d607dc207800511560fa202acfef00e22bfc57b8fed04de361a016c00f005a00443e489bf137a271c4e48c35188a2fd45e48e5b10ae316c426800f03d6013c018c1cf1fbe04ec6258d8300f900b635d8011001e01540308031005a01fc3e48027137e26f45028a9515a22aa4566922300e6064a03fc00f00222b6c55c8aff144a2a940718ae90b9a2f8c6db87cf0c92103420580c5018226fc4e289bd0f3a31146028b61193619bc4f790cf0c1a03cc43540318022003c42687cb137e311462d89c71cb626f464d89c516c230145fa8bd5001201b42d9805500c200c456d8ab915fe2a9457481d326f236dc74a86490a02598c9258d85081602944fa406180aa1aec008800f109a1f2c4df89c5137a31145b08bc918b601840398e2d17f20a940138adb01ce2b42039c0c3199901862888011001e21343e589bf188a316c4e38e5b17ea01543c0803115b62ae457f8aa503a6099453f81cf24963a5434b40318062015600480550022018402c40658c2a2e3a030c011001e21343e589bf188a316c4e38e5b137a2f2447580090b8e38b45fc82bb07060b544158afe80b3142c06f802125a20dfca58817c80ab002401e8509008b18bc2af8a5700fe02ec0a680c8807b142406f802125a23f2c1bf803504fe08d2008c009002200e4008813d0d7600f4013c4f70b9a00241a987c91a0230cc4df8391071e009c5ea8bf511d649143f3849b00b220fc497889f24420f9c135403d807a0044026813d0456003c0048a05152a2b546dd8ad11e5e357419c80ad1c76362c4df89c5137a174c6228bf51d322d841ce87e9018e28cc1c186330a9e219c0ee81911bbe3c0c247802c802300f4115800f00e601c47f780110f0203dc0b081070f9601147168d8b07220e3c4df89bd0bbe153c6228bf503ba3e946ef401180e63fbc038803d0456003c00887c923e626fc4e289bd186a31145fa898b16c22f2462d818700aa05e42e685df071e0164497806100ca0204336840b1ac2123423381db0a9d0186547806115fd02060398071007a47cc11587c9137e311462d805517ea061c2ef89bd179227145b08c3501a20192030cd6101f23fc2008c07300e200f4115800f00120cfc0308c5900221f248f989bf070631145fa8c5b030e01542e085cd0a22135422985b908f24eac0ac8203063d01ce01e800f011601cc0e68161035a175c0d687c9137e2fd45ea900b09ea311462d89bd179227145b087e71a02473c15a82a525e6307c457809322ba035a039c03d01161f244df8c4518b61aec115878100aa020400787c9137e311462d89c516c223ac5fa8bd500120d4c01685cd248a491c0d18e95071e14943f380c1093616b43888059107e001c72991ef125e227c03984c5013d020619f822b007a003c04587c9137e311462d878100aa271c72d89bd193627145b08bf517aa02040188a8f15fe2a945748b7103a64de44d89003238a) (q (ReplayFast.packedGroup 6 0x9f41f78b631f790066000800f08a200cc0159162802b0004008800f0456135c22883ab0712029c3c089d3019a073c07e814707de318c8328fbd069e279c4f4849d0e1e1a8472d885711c224cc03a40138002003c2288167005642ea008c0010489003e0008136801b142c008400981ba0df439d8d0c800f04f412c85ed0025000600480010072001c000813d001a003c0048259003617b4009872325a259546ec8e592325004e12c83bb009a196402e9237036e0cc47818053016d001e0008009007200040268009001a196409980058776487466b85191e0606d421f40018002003c0988007024a0474006866500120d4c19c8d5d137e27144de898b1d322d845e48d83000a04840d8821d03ca004c0a481c7038a19444a684c5112a233c47a91a1208e1b3c13a83ed002a3462009c01b03190016000811d001a001c092800f026235744de8bc91b0627145b089bf00120d4c009814902ea19444318a63205631f41d7885510d2249400c84f7243226cc0f088ad000a10ba00cc001023a0034003800f026235744de8bc900260024012823080271e0408e800f026235744de8bc91b06271c72d8c9b137e006c09280130239001e000800f02620ce40038149003a0004003800f02620ce408e800d00121f444de8bc9046e08c2003c001000e06c408e800f0262003400d8d5d137a2f240c68808800f001c007800102620ce400c8026803b000414a811c80330004006865900f23a3a003c009001a000408e800f0262019c11b8d5d137a2f2411840018032001c006800f16e2003c42680090666084493e823f17fa12340008339153d00660038333001a003c004884d042258e4b2a92d306fa0e0c2118f3f23e5001e003804f000e006400787cb138e30fc84d89bd1792272442b8e5b137e2fd461a801d0e9e00c4007928d152d00760078031153d006600387cb138a3a644df8bf5001a006c00e801929d200b41b987e88033003400d87cb137a2f24a7a935b060e007c0008a190031007e1d687cb137e2fd474a800d003626f45e489c51d322c0450a812f1bae02bc51e81350c8e2f1200ec007009e001c006801b003a03dc56a401d801a006c004801f046d006e007800904c2005c5fe87231af24b4475b895106423c22003c023003a001c3e589bf17aa020c4e48857138a2d845fa800d00522c1c5748e95173200ec01a801a8077504c3138373157100d60078aa501ca181c6d740298f9626fc5ea8083005200663e589bd179200644df8bf51d2a27145b08651205631f41d7801a80531f2c4df8bf51d2a003c5ea80830a3a272442b89bd19362f244e28c05001a199454e8ae11b0645dc27a8ffd0c320224433838f027624548f98cfb074a00a455880b5021a0424664921b08561042014c00f04220cfc4ad832a8047008c35d801d000e1f2c4df8bd5010614743c08bf51d2a003c55287cb1392215c4df8bd5001a19940e99379039e38b424d813b0e21008e00e80070f9626fc5ea8083137a2f245fa8e950046173492392fb22f6185488e82a51b06219c24d86328047003438c80090cb247c403685b3007e0e0c96880291a01006e433886b189238b44e885df0c49001e00e87cb137e2fd4006801b0046003c5528e95160e28942a589c516c223ac5ea800906a600942e684f7248a38b44d980c11892072c456891f000e22cc72940238f02003400480250f9626f45e489bf17ea2f5400686650b9a13dc92392fb023e0a9474a911d0936008c38840258a2204d45b4865b082a056405d823f07960c4c0428fcb01a5008638c865923e22c7401080ab006a135421d84a325a1007600e802500760a3456d403b80820024006803b004a00743c0800f144a2a9455c8b0715d21f2c4e28b611732504c4e4885700120d4c0e786cb0276010c30383b501f5010e4e38e5b186a33dc53a4041804a00743e589bd1792010400789c7187e426c4e488571cb626fc5fa8c35006101060078a9d1b362a5a01dc2110d520614396873b01ba4432012c01d0f9627145b0800d004a2b6c5028f3d1dde2b4c62386990bf2109cadb8135017200ea012c00d00121f6c11b800f0092062c006401f8f9626f45e4800f004a007a01dc9bd179227145b08d8303a2091a012c5c71cbd007e7868a9c803b003400e801f163a2b6c566814504ce010a00fc09700190076006801b8e32002400bc65905261f146bc84c1003609ec00b88728023018c2a3400d801a00240088038802b13dc1044011801e0044098801d024a1f244e38e5b137a326c006813d0012023c11685c31d56046a006c011023a0074092800f026235744de8bc9001a052400c8111137e31146a381c1138a2d844c58339029600241a9820d02ea218c63e8d87205622540d288cf002a3f448968a3d234228e4062859d16ea163c4d840158022007400781311aba26f45e4800d038227145b0811d18fa052400c8d872056069403b88c3041a225447a886302ea26fc4c58339055e03a400a4019875a40ea006c011001e04c4088801d024a0ce46ae89bf188a271474c8b61137a2f244e38c3f0032048408e814b036219246348c7d03ca085c02883a5049e0724062800d022900663c080090d76004400e8125001e04c46ae811d00320084008811d003a049400781311aba271c72d89bd1792078c6258fdf0d7600644e488571936) (ReplayFast.packedGroup 5 0x161c498875d10cd004e0078011000200240268033027a059c2e387e713ae263c28689cf11ce029c328803909ae004c0a383ef020213fc64c8a5508ca0e6c09f81410eba0faa009c001001e0044004804d0072135c1c48033027a059c2e387e713ae263c28689db10ae273c47388f313aa34f469980a70a96004c129827d1c12033419a862313760664434823911122df2009c009001b0cfc2bb807a80130004007800d0286002422880370bfe00cc0158248801b003c000800908a20034019802b1695003604b801280130004228801d0032002400a8167006600ac328800108a202441c1801a8013006400986a7084200240064019801e000400e84d70712024400084d70026025c00c401d8026144400e80210049007600084d700320a4c009401b8002003c0a185d71a9232a44eb83a5131e460a009c01b00260004053800108a21e04000800f0022051c30784ff00ae171c64f834f003a0eb43b2908507e6279c1c781f325f9007600784ff193e171c3078057003a4eb44b289e12cc61eb44fd401d801e0044387809b0c6616ec4b1401380021144053801b002600540b38033005600040a3814309ea19240704015800200da009c00f000200541a980a708a20234066801304a601643be8981066a008a009c00f0002114400a801b011a033428580a707de073c1a7833f2bae007c00980df046a007200fc001001e00440a386490f0217042ed801d02ce00cc0158d9b14be27845fa898b212a012c363401d8a16037c968805e8037000400780a70036171c22885ff002600dc28480450029006e00780010036033400e8253066a029c22889810efa00541a9801f004700040078011014e19242288167006600ac01183af0386182c6548179020a176c0de40238002003c228802b0066059c05386490046061c00989d513ae1824699898f10d63dfc36388f52411008e00780110bba176c41786a111a621ac3048104803b00040078015014e114400e85c70bfe004c05e8036803f00f401b401d8002003c00a8511003603340e780a70c9211443c0833f18b2135400e8143006e175c0b380330056061c0098ca90132275c30583ad12ca27844c786450d8e122c3d6401d8002003c00a8511014e1924228803d02ce00cc015809912fe27848c6401b801e000400a80a708a200742e385ff002600dc06d8127216e006c25692d1044e2cd4886401d801e000405384c304fa050c01b85d704e2004a00dc0ef024d00560008011001e135c00c845107560e240538649006e0054129877d1302006c06691472946073c19a8907120a261c6998bf52b9229ca00dc00f0002135c22885790a16)))) (q (q (ReplayFast.packedGroup 4 0x13941c68cd7047a0e9426b838907b90036004800f000200540b8813d014e192438185c702da27544eb89d9193a37a474c8e5b192e00340a383ef003228cc93c96630336040c017400d801e005400480010266029c3818171001a2cfc0a1803900d2135a00ac0090002054a009c00f0002050c2eb8451028e0fbc6fa8090801300040078009009a00cc0b3813d0f02171c0098665002a051c1f784ff275a251c4b2801900b6050c78b8d171b4a14044ea84651c0a124c6d1401980020fbc09540158002003c004804d006604f40b380191e2e275c4c7850d13b6215c4ec8e5b139e239c479814309ee004c2e386510072090c09484d704a603341c483350c4626ec0e78a27130e0bd400a401980020024009813d01960334000800f0022073c0098183001204f42e3804d02ce194401980390fb6135c1298a2f0712275c4e789db131e23cc47388570a1a430c31189bb033221a417a80150f7e092c52840158022000400a801908ca2d4c09c817b06da02fc2b540198b3e0d8c366401580020c34185836107d611942cf40138002003c004804d0026050c0b386510072135c00a825f028e0fbcb3c40158002003c0088009009a00cc0538013028604f427b81670b8e1f9c4eb898f0a1a276472d89d51c0a19443c080cd039e158c04a8a2717a6) (ReplayFast.packedGroup 3 0x1bbc31c8d8d17f9000e00c8015001e0004228874f0286000c0068011169635244ea89d7139e27646f4898f1792396c4ac801305260b22008c009002a0004008800f025a050c3a7800d0cca1bbc31c8709002e051c1f78959069e278c3da8e051bd224640aa927480330054007800108a21d3c00689b700b6094c06682fb039e0cd400c8b4b1e3646c40a38389046e135a00cc00900020054007805b019a094c21086ef0c7209eca838455028e25644f389e91cb6215c00c87e5201d0036000800d04a6002400a80110002003c17d8171027a029c4be87030266171c0b6826513ae276c74c88571b22325c75f87450ea2)) (q (ReplayFast.packedGroup 2 0x4cc00880a3167e094c17d800a80230004007814707de1342003c0090002003c31c86ef000a050c001800d02662cfc0a383ef000e134426b4005802a0004001800d136e016c2108253019a0bec19a80110012003c000813d0266171c0e7801309ae00e432c80048027003c1c48887145d00460008009001e) (q (ReplayFast.packedGroup 1 0x140a185cd000e1f9c4eb8e990016135c01c83bb0cb2140c1298d910e8a06da005c00f0012000400a8003027a00140a185cd000e1f9c4eb8e99001a) (ReplayFast.packedGroup 0 0x78001002a00240068003027a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2463688 : (runProg 6 (evenMask 217) (s2463688,get4 s2463688 0) p2463688).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2075 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  intro h32 h44 h48 h51 h52 h58 h59 h61 h64 h90 h91 h100 h115 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1246 90) 91) 121)
  have good : Claims4 f s2463688 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3209 u122 122) u125 125),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z872,Z3911,Z872,Z872⟩,(R u65 Z1684 65),(R u48 Z2386 48)⟩,⟨⟨(R u71 Z309 71),Z3417,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1041,Z4007,Z1041,Z1041⟩,(R Z1900 u69 69),Z2577⟩,⟨⟨Z522,Z3613,Z522,Z522⟩,⟨Z1196,Z4158,Z1196,Z1196⟩,(R u57 Z2078 57),Z2762⟩,⟨⟨(R u70 Z668 70),Z3787,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1480 u89 89) u125 125),Z2259,Z2859⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3260 u123 123) u125 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z925,Z3935,Z925,Z925⟩,(R u100 Z1733 100),Z2421⟩,⟨⟨(R u1 Z370 1),Z3454,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1074 6),Z4029,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u70 Z1938 70),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨Z557,Z3644,Z557,Z557⟩,(R u91 Z1353 91),Z2126,Z2784⟩,⟨⟨(R u7 Z703 7),Z3825,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u90 Z1526 90),(R Z2302 u61 61),Z2893⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3321,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z976 u52 52),Z3959,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u100 Z1829 100),(R (R u48 Z2459 48) u64 64)⟩,⟨⟨Z425,Z3501,Z425,Z425⟩,⟨(R u7 Z1113 7),Z4083,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u7 Z1973 7),Z2706⟩,⟨⟨Z599,Z3713,Z599,Z599⟩,(R u91 (R u90 Z1404 90) 91),(R Z2164 u122 122),Z2804⟩,⟨⟨(R u32 Z742 32),Z3860,(R u32 Z742 32),(R u32 Z742 32)⟩,(R u91 Z1578 91),Z2329,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3359,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1003,Z3979,Z1003,Z1003⟩,Z1860,(R u121 Z2532 121)⟩,⟨⟨Z474,Z3546,Z474,Z474⟩,⟨(R u71 Z1150 71),Z4127,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z2011,Z2742⟩,⟨⟨(R Z631 u69 69),Z3757,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1440,Z2201,Z2821⟩,⟨⟨(R u1 Z806 1),Z3882,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R u32 Z1613 32) u64 64),Z2348,(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z878,Z3919,Z878,Z878⟩,Z1698,(R u48 Z2390 48)⟩,⟨⟨(R u71 Z313 71),Z3425,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1051 u69 69),Z4011,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1905,Z2586⟩,⟨⟨Z532,Z3617,Z532,Z532⟩,⟨(R Z1214 u96 96),Z4162,(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R u121 Z2093 121),Z2767⟩,⟨⟨(R u70 Z676 70),Z3801,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1485 32),(R u100 Z2269 100),Z2875⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3292,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z947 u115 115),Z3939,(R Z947 u115 115),(R Z947 u115 115)⟩,(R u51 Z1758 51),Z2427⟩,⟨⟨(R u1 Z382 1),Z3463,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1086 70),Z4037,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u70 Z1946 70),Z2686⟩,⟨⟨Z575,Z3663,Z575,Z575⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R (R Z2141 u44 44) u58 58),Z2788⟩,⟨⟨(R u71 Z714 71),Z3829,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1537 32),Z2307,Z2900⟩⟩,⟨⟨⟨Z188,Z3325,Z188,Z188⟩,⟨Z981,Z3965,Z981,Z981⟩,(R u100 Z1836 100),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R Z446 u26 26),Z3510,(R Z446 u26 26),(R Z446 u26 26)⟩,⟨(R u7 Z1122 7),Z4088,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u7 Z1978 7),(R Z2722 u61 61)⟩,⟨⟨Z609,Z3719,Z609,Z609⟩,(R u91 Z1411 91),(R Z2169 u122 122),Z2808⟩,⟨⟨(R u32 Z751 32),Z3864,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1589 32),(R u48 Z2333 48),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3376,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1013,Z3987,Z1013,Z1013⟩,(R Z1875 u5 5),Z2551⟩,⟨⟨(R Z495 u27 27),Z3557,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u71 Z1156 71),Z4131,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z2038 100),(R Z2750 u125 125)⟩,⟨⟨(R u6 Z638 6),Z3761,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1451 u61 61),Z2211,Z2834⟩,⟨⟨(R u65 Z824 65),Z3886,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u1 Z1649 1),Z2362,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3236 u59 59) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z886 90),Z3925,(R u90 Z886 90),(R u90 Z886 90)⟩,(R Z1716 u36 36),Z2395⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3434,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1057,Z4015,Z1057,Z1057⟩,(R u6 Z1915 6),(R Z2592 u122 122)⟩,⟨⟨Z548,Z3623,Z548,Z548⟩,⟨(R u90 Z1306 90),Z4166,(R u90 Z1306 90),(R u90 Z1306 90)⟩,(R u121 Z2102 121),Z2776⟩,⟨⟨Z686,Z3808,Z686,Z686⟩,(R u32 Z1497 32),Z2281,(R Z2883 u64 64)⟩⟩,⟨⟨⟨Z88,(R (R Z3313 u96 96) u112 112),Z88,Z88⟩,⟨Z954,Z3943,Z954,Z954⟩,(R u100 Z1773 100),(R Z2432 u112 112)⟩,⟨⟨(R u65 Z399 65),Z3486,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1095 70),Z4043,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u70 Z1951 70),(R u100 Z2690 100)⟩,⟨⟨Z579,Z3689,Z579,Z579⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),Z2147,Z2793⟩,⟨⟨(R u71 Z723 71),Z3833,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1549,Z2315,Z2907⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3333,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z989,Z3971,Z989,Z989⟩,(R u100 Z1841 100),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u90 Z453 90),Z3521,(R u90 Z453 90),(R u90 Z453 90)⟩,⟨(R u7 Z1129 7),Z4116,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u71 Z1994 71),Z2727⟩,⟨⟨Z616,Z3733,Z616,Z616⟩,Z1421,Z2188,(R u51 Z2812 51)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3874,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u32 Z1595 32),Z2337,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3384,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1025 u5 5),Z3995,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1881,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z504,Z3587,Z504,Z504⟩,⟨(R u32 Z1168 32),Z4137,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R Z2061 u112 112),Z2754⟩,⟨⟨(R u6 Z647 6),Z3775,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1456,(R Z2220 u123 123),Z2841⟩,⟨⟨(R u65 Z837 65),Z3898,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1661,Z2374,(R (R Z3184 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3247,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u51 Z902 51),Z3931,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1725,Z2401⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3441,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1067 6),Z4023,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u6 Z1923 6),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨(R Z552 u44 44),Z3635,(R Z552 u44 44),(R Z552 u44 44)⟩,(R (R u90 (R Z1318 u89 89) 90) u122 122),(R u121 Z2109 121),Z2780⟩,⟨⟨(R u7 Z695 7),Z3817,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u90 Z1514 90),(R Z2297 u61 61),Z2887⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3317,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z963,Z3951,Z963,Z963⟩,(R Z1798 u115 115),(R u48 Z2444 48)⟩,⟨⟨(R u65 Z412 65),Z3495,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1102 70),Z4047,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u7 Z1965 7),(R Z2695 u115 115)⟩,⟨⟨Z590,Z3707,Z590,Z590⟩,(R u32 Z1394 32),Z2154,Z2800⟩,⟨⟨(R u71 Z730 71),Z3840,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u91 Z1572 91),(R Z2325 u125 125),Z2911⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3341,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z999,Z3975,Z999,Z999⟩,(R u100 Z1849 100),(R u121 Z2519 121)⟩,⟨⟨Z460,Z3531,Z460,Z460⟩,⟨(R u71 Z1142 71),Z4121,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u71 Z2002 71),Z2733⟩,⟨⟨Z625,Z3746,Z625,Z625⟩,Z1431,(R (R Z2195 u44 44) u59 59),(R u51 Z2817 51)⟩,⟨⟨(R u1 Z795 1),Z3878,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R u32 Z1609 32) u64 64),(R u48 Z2342 48),Z3098⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3390,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1034,Z4001,Z1034,Z1034⟩,Z1889,Z2570⟩,⟨⟨(R u91 Z512 91),Z3602,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u32 Z1178 32),Z4149,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u57 Z2072 57),Z2758⟩,⟨⟨(R u6 Z653 6),Z3782,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1476 u89 89) u125 125),Z2252,(R Z2854 u115 115)⟩,⟨⟨Z852,Z3903,Z852,Z852⟩,(R u65 Z1676 65),Z2382,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3210 u122 122),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u90 Z873 90),Z3912,(R u90 Z873 90),(R u90 Z873 90)⟩,(R u65 Z1685 65),(R u48 Z2387 48)⟩,⟨⟨(R u71 Z310 71),Z3420,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1043,Z4008,Z1043,Z1043⟩,(R Z1901 u69 69),Z2579⟩,⟨⟨Z527,Z3614,Z527,Z527⟩,⟨Z1202,Z4159,Z1202,Z1202⟩,(R u57 Z2080 57),Z2764⟩,⟨⟨(R u70 Z670 70),Z3789,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1481,(R u100 Z2263 100),Z2862⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3261 u125 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u91 Z926 91),Z3936,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1736,Z2422⟩,⟨⟨(R u1 Z373 1),Z3456,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1076 6),Z4030,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u70 Z1940 70),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z567,Z3645,Z567,Z567⟩,(R u91 Z1354 91),Z2135,Z2785⟩,⟨⟨(R u7 Z704 7),Z3826,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1531 u96 96),Z2303,Z2896⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3322,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z977 u52 52),Z3960,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u100 Z1830 100),(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨Z428,Z3505,Z428,Z428⟩,⟨(R u7 Z1116 7),Z4085,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u7 Z1974 7),Z2710⟩,⟨⟨(R Z601 u5 5),Z3715,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u91 (R u90 Z1405 90) 91),(R Z2166 u122 122),Z2805⟩,⟨⟨(R u32 Z745 32),Z3861,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u91 Z1579 91),(R u48 Z2330 48),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3372,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1004,Z3980,Z1004,Z1004⟩,Z1866,(R Z2537 u115 115)⟩,⟨⟨Z478,Z3550,Z478,Z478⟩,⟨(R u71 Z1152 71),Z4128,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u48 Z2019 48),Z2745⟩,⟨⟨(R Z632 u69 69),Z3758,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1442,Z2203,(R u51 Z2823 51)⟩,⟨⟨(R u1 Z809 1),Z3883,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1640,Z2354,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z880 90),Z3920,(R u90 Z880 90),(R u90 Z880 90)⟩,Z1701,(R u48 Z2392 48)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3427,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1053 u69 69),Z4012,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u6 Z1909 6),(R Z2588 u122 122)⟩,⟨⟨Z533,Z3618,Z533,Z533⟩,⟨(R u57 Z1234 57),Z4163,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u121 Z2096 121),Z2768⟩,⟨⟨(R u70 Z677 70),Z3803,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1490,(R Z2272 u112 112),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3295,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z951,Z3940,Z951,Z951⟩,(R u51 Z1760 51),(R Z2429 u112 112)⟩,⟨⟨(R u1 Z383 1),Z3465,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1089 70),Z4038,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u70 Z1947 70),(R u100 Z2687 100)⟩,⟨⟨Z576,Z3665,Z576,Z576⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R Z2142 u58 58),Z2790⟩,⟨⟨(R u71 Z717 71),Z3830,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1538 32),Z2309,Z2902⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3327,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z982,Z3966,Z982,Z982⟩,(R u100 Z1837 100),(R u57 Z2493 57)⟩,⟨⟨Z448,Z3512,Z448,Z448⟩,⟨(R u7 Z1124 7),Z4089,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u71 Z1988 71),(R Z2724 u61 61)⟩,⟨⟨Z610,Z3721,Z610,Z610⟩,(R u90 Z1415 90),Z2170,Z2809⟩,⟨⟨(R u48 Z752 48),Z3866,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u32 Z1590 32),Z2334,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3378,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1015,Z3988,Z1015,Z1015⟩,(R Z1876 u5 5),Z2560⟩,⟨⟨(R Z500 u27 27),Z3559,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨Z1158,Z4133,Z1158,Z1158⟩,Z2040,(R Z2751 u125 125)⟩,⟨⟨(R u6 Z641 6),Z3762,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1452 u61 61),Z2214,Z2835⟩,⟨⟨(R u65 Z828 65),Z3895,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u1 Z1650 1),Z2363,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3237 u59 59) u61 61),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 Z889 90),Z3926,(R u90 Z889 90),(R u90 Z889 90)⟩,(R u100 Z1721 100),Z2396⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3436,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1060 6),Z4018,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u6 Z1918 6),(R Z2593 u122 122)⟩,⟨⟨(R Z549 u44 44),Z3629,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u90 Z1307 90),Z4167,(R u90 Z1307 90),(R u90 Z1307 90)⟩,(R u121 Z2104 121),Z2777⟩,⟨⟨(R u7 Z688 7),Z3810,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1506 u26 26),Z2285,(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3314 u96 96) u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z956,Z3944,Z956,Z956⟩,(R u100 Z1774 100),(R Z2433 u112 112)⟩,⟨⟨(R u65 Z403 65),Z3488,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1097 70),Z4044,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1952,Z2691⟩,⟨⟨Z580,Z3690,Z580,Z580⟩,Z1375,Z2148,Z2794⟩,⟨⟨(R u71 Z726 71),Z3835,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1550,Z2317,Z2908⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3335,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z994,Z3972,Z994,Z994⟩,(R u100 Z1846 100),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z454,Z3524,Z454,Z454⟩,⟨(R u7 Z1130 7),Z4118,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u71 Z1997 71),Z2729⟩,⟨⟨Z618,Z3735,Z618,Z618⟩,Z1428,(R (R Z2191 u44 44) u59 59),(R u51 Z2813 51)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3875,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u32 Z1599 32),Z2339,Z3095⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3385,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1027 u5 5),Z3996,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1883,(R Z2566 u58 58)⟩,⟨⟨(R u91 Z506 91),Z3589,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u32 Z1172 32),Z4138,(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z2064,Z2755⟩,⟨⟨(R u6 Z648 6),Z3776,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1457,(R Z2221 u123 123),Z2846⟩,⟨⟨(R Z840 u89 89),Z3900,(R Z840 u89 89),(R Z840 u89 89)⟩,(R u65 Z1670 65),(R Z2377 u112 112),Z3198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3257,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u51 Z905 51),Z3932,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1727,Z2408⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3443,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1069 6),Z4025,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u6 Z1924 6),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨(R Z553 u44 44),Z3639,(R Z553 u44 44),(R Z553 u44 44)⟩,(R (R u90 (R Z1319 u89 89) 90) u122 122),Z2112,Z2781⟩,⟨⟨(R u7 Z697 7),Z3820,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1516,(R Z2299 u61 61),Z2890⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3318,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z973 u52 52),Z3952,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u100 Z1826 100),(R u48 Z2450 48)⟩,⟨⟨(R Z417 u89 89),Z3496,(R Z417 u89 89),(R Z417 u89 89)⟩,⟨(R u70 Z1103 70),Z4079,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u7 Z1967 7),Z2700⟩,⟨⟨Z592,Z3708,Z592,Z592⟩,Z1395,Z2156,Z2801⟩,⟨⟨(R u71 Z732 71),Z3854,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u91 Z1573 91),(R Z2326 u125 125),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3351,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1000,Z3976,Z1000,Z1000⟩,(R u100 Z1850 100),(R u121 Z2522 121)⟩,⟨⟨(R u90 Z463 90),Z3539,(R u90 Z463 90),(R u90 Z463 90)⟩,⟨(R u71 Z1144 71),Z4122,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u71 Z2003 71),Z2736⟩,⟨⟨(R Z627 u69 69),Z3752,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1433,(R Z2196 u59 59),(R u51 Z2818 51)⟩,⟨⟨(R u1 Z798 1),Z3879,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R u32 Z1610 32) u64 64),(R u48 Z2343 48),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3412,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1035,Z4002,Z1035,Z1035⟩,Z1890,Z2571⟩,⟨⟨Z513,Z3603,Z513,Z513⟩,⟨(R u32 Z1181 32),Z4150,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u57 Z2074 57),Z2759⟩,⟨⟨Z656,Z3783,Z656,Z656⟩,(R (R Z1477 u89 89) u125 125),Z2253,(R Z2855 u115 115)⟩,⟨⟨Z858,Z3904,Z858,Z858⟩,(R u65 Z1679 65),(R u48 Z2383 48),(R (R Z3205 u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3211,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z875,Z3917,Z875,Z875⟩,Z1687,(R u48 Z2388 48)⟩,⟨⟨(R u71 Z311 71),Z3422,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1045,Z4009,Z1045,Z1045⟩,(R Z1903 u69 69),Z2580⟩,⟨⟨Z528,Z3615,Z528,Z528⟩,⟨(R Z1210 u96 96),Z4160,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u57 Z2081 57),Z2765⟩,⟨⟨(R u70 Z673 70),Z3791,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1483 32),(R u100 Z2264 100),Z2863⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3263 u123 123) u125 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u91 Z929 91),Z3937,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1744,Z2424⟩,⟨⟨(R u1 Z376 1),Z3458,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1077 6),Z4031,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u70 Z1941 70),Z2684⟩,⟨⟨Z569,Z3651,Z569,Z569⟩,(R u91 Z1356 91),(R (R Z2138 u44 44) u58 58),Z2786⟩,⟨⟨(R u7 Z706 7),Z3827,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1534,Z2304,Z2897⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3323,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z978,Z3961,Z978,Z978⟩,(R u100 Z1833 100),(R (R u48 (R Z2461 u44 44) 48) u64 64)⟩,⟨⟨Z434,Z3506,Z434,Z434⟩,⟨(R u7 Z1118 7),Z4086,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u7 Z1976 7),Z2712⟩,⟨⟨(R Z602 u5 5),Z3716,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u91 Z1409 91),(R Z2167 u122 122),Z2806⟩,⟨⟨(R u48 Z746 48),Z3862,(R u48 Z746 48),(R u48 Z746 48)⟩,(R Z1584 u96 96),(R u48 Z2331 48),(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3373,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1006,Z3981,Z1006,Z1006⟩,Z1869,Z2541⟩,⟨⟨Z481,Z3553,Z481,Z481⟩,⟨(R u71 Z1153 71),Z4129,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u48 Z2025 48),(R Z2747 u125 125)⟩,⟨⟨Z633,Z3759,Z633,Z633⟩,Z1445,Z2205,(R u51 Z2824 51)⟩,⟨⟨Z814,Z3884,Z814,Z814⟩,(R u1 Z1644 1),Z2360,Z3178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 Z882 90),Z3921,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1710,Z2393⟩,⟨⟨Z315,Z3432,Z315,Z315⟩,⟨(R Z1054 u69 69),Z4013,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u6 Z1912 6),(R Z2589 u122 122)⟩,⟨⟨Z538,Z3619,Z538,Z538⟩,⟨(R u57 Z1235 57),Z4164,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u121 Z2098 121),Z2770⟩,⟨⟨(R u70 Z679 70),Z3805,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1491,Z2276,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3301,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z952,Z3941,Z952,Z952⟩,(R u51 Z1763 51),(R Z2430 u112 112)⟩,⟨⟨(R u1 Z385 1),Z3467,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1091 70),Z4039,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u70 Z1949 70),Z2688⟩,⟨⟨Z577,Z3666,Z577,Z577⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R (R Z2143 u44 44) u58 58),Z2791⟩,⟨⟨(R u71 Z720 71),Z3831,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1543 32),Z2311,Z2903⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3328,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z985,Z3969,Z985,Z985⟩,(R u100 Z1839 100),(R u57 Z2496 57)⟩,⟨⟨(R u90 Z450 90),Z3517,(R u90 Z450 90),(R u90 Z450 90)⟩,⟨(R u7 Z1126 7),Z4113,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u71 Z1991 71),(R Z2725 u61 61)⟩,⟨⟨Z612,Z3722,Z612,Z612⟩,(R u90 Z1416 90),Z2181,Z2810⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3868,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u32 Z1592 32),Z2335,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3380,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1019,Z3993,Z1019,Z1019⟩,Z1879,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z501,Z3560,Z501,Z501⟩,⟨Z1163,Z4135,Z1163,Z1163⟩,(R u100 Z2043 100),(R Z2752 u125 125)⟩,⟨⟨(R u6 Z642 6),Z3763,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1453 u61 61),(R Z2217 u123 123),Z2836⟩,⟨⟨(R u65 Z830 65),Z3896,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u1 Z1653 1),Z2365,(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3245,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z894,Z3929,Z894,Z894⟩,(R u100 Z1722 100),Z2398⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3437,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1063 6),Z4021,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u6 Z1920 6),(R u51 Z2606 51)⟩,⟨⟨(R Z550 u44 44),Z3632,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u90 Z1312 90),(R u121 Z2106 121),Z2778⟩,⟨⟨(R u7 Z691 7),Z3811,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u90 Z1512 90),Z2287,(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3315 u96 96) u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z957,Z3945,Z957,Z957⟩,(R u100 Z1777 100),(R u48 Z2437 48)⟩,⟨⟨(R u65 Z405 65),Z3489,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1099 70),Z4045,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1958,(R u100 Z2692 100)⟩,⟨⟨Z583,Z3692,Z583,Z583⟩,(R u32 Z1392 32),Z2150,Z2796⟩,⟨⟨(R u71 Z727 71),Z3837,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1560 u27 27),Z2320,Z2909⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3337,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z995,Z3973,Z995,Z995⟩,(R u100 Z1847 100),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u90 Z457 90),Z3525,(R u90 Z457 90),(R u90 Z457 90)⟩,⟨Z1132,Z4119,Z1132,Z1132⟩,(R u71 Z1999 71),Z2730⟩,⟨⟨Z619,Z3737,Z619,Z619⟩,Z1429,(R (R Z2193 u44 44) u59 59),Z2814⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3876,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R u32 Z1601 32),(R u48 Z2340 48),Z3096⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3386,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1031,Z3997,Z1031,Z1031⟩,Z1884,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z507,Z3591,Z507,Z507⟩,⟨(R u32 Z1174 32),Z4139,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u57 Z2067 57),Z2756⟩,⟨⟨(R u6 Z650 6),Z3778,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1462,(R Z2222 u123 123),Z2847⟩,⟨⟨Z845,Z3901,Z845,Z845⟩,(R u65 Z1673 65),(R Z2379 u112 112),Z3199⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3258 u123 123) u125 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u51 Z911 51),Z3933,(R u51 Z911 51),(R u51 Z911 51)⟩,(R u100 Z1730 100),Z2419⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3445,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1071 6),Z4027,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u6 Z1925 6),(R (R u51 Z2617 51) u52 52)⟩,⟨⟨Z555,Z3641,Z555,Z555⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),Z2117,Z2782⟩,⟨⟨(R u7 Z700 7),Z3823,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1517,(R Z2300 u61 61),Z2891⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3319,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z974 u52 52),Z3957,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u100 Z1827 100),(R (R u48 (R Z2456 u44 44) 48) u64 64)⟩,⟨⟨Z421,Z3498,Z421,Z421⟩,⟨Z1105,Z4080,Z1105,Z1105⟩,(R u7 Z1968 7),Z2703⟩,⟨⟨Z593,Z3710,Z593,Z593⟩,(R (R Z1399 u26 26) u27 27),Z2158,Z2802⟩,⟨⟨Z735,Z3858,Z735,Z735⟩,Z1575,(R Z2327 u125 125),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3352,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1001,Z3977,Z1001,Z1001⟩,(R u100 Z1851 100),(R u121 Z2523 121)⟩,⟨⟨(R u90 Z466 90),Z3540,(R u90 Z466 90),(R u90 Z466 90)⟩,⟨(R u71 Z1146 71),Z4123,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u71 Z2004 71),Z2738⟩,⟨⟨(R Z628 u69 69),Z3754,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1434,Z2198,(R u51 Z2819 51)⟩,⟨⟨(R u1 Z800 1),Z3880,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R u32 Z1611 32) u64 64),(R u48 Z2345 48),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3413,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1037,Z4005,Z1037,Z1037⟩,Z1892,Z2573⟩,⟨⟨(R u91 Z516 91),Z3610,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨Z1186,Z4151,Z1186,Z1186⟩,Z2075,Z2760⟩,⟨⟨(R u70 Z664 70),Z3784,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1478 u125 125),(R u100 Z2257 100),(R Z2857 u115 115)⟩,⟨⟨(R Z866 u26 26),Z3905,(R Z866 u26 26),(R Z866 u26 26)⟩,(R u65 Z1681 65),(R u48 Z2384 48),(R (R Z3206 u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3231,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u90 Z876 90),Z3918,(R u90 Z876 90),(R u90 Z876 90)⟩,Z1693,(R u48 Z2389 48)⟩,⟨⟨(R u71 Z312 71),Z3424,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1048,Z4010,Z1048,Z1048⟩,(R Z1904 u69 69),Z2583⟩,⟨⟨Z530,Z3616,Z530,Z530⟩,⟨(R Z1213 u96 96),Z4161,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u57 Z2083 57),Z2766⟩,⟨⟨(R u70 Z674 70),Z3792,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1484 32),Z2265,Z2869⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3291,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u91 Z935 91),Z3938,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1746,Z2425⟩,⟨⟨(R u1 Z379 1),Z3460,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1079,Z4034,Z1079,Z1079⟩,(R u70 Z1944 70),(R u100 Z2685 100)⟩,⟨⟨Z574,Z3661,Z574,Z574⟩,(R u91 Z1365 91),(R (R Z2140 u44 44) u58 58),Z2787⟩,⟨⟨Z709,Z3828,Z709,Z709⟩,(R u32 Z1536 32),Z2306,Z2899⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3324,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z980,Z3962,Z980,Z980⟩,(R u100 Z1835 100),Z2488⟩,⟨⟨(R Z442 u26 26),Z3509,(R Z442 u26 26),(R Z442 u26 26)⟩,⟨(R u7 Z1120 7),Z4087,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u7 Z1977 7),(R Z2721 u61 61)⟩,⟨⟨Z607,Z3718,Z607,Z607⟩,(R u91 Z1410 91),(R Z2168 u122 122),(R u51 Z2807 51)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3863,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u32 Z1588 32),(R u48 Z2332 48),Z3052⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3375,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1008,Z3982,Z1008,Z1008⟩,(R Z1874 u5 5),Z2547⟩,⟨⟨Z487,Z3555,Z487,Z487⟩,⟨(R u71 Z1155 71),Z4130,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z2034 u36 36),(R Z2748 u125 125)⟩,⟨⟨(R u6 Z635 6),Z3760,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1450 u61 61),Z2209,Z2830⟩,⟨⟨(R u65 Z821 65),Z3885,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u1 Z1647 1),Z2361,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3235 u61 61) u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z884,Z3922,Z884,Z884⟩,(R Z1715 u36 36),Z2394⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3433,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1056 u69 69),Z4014,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u6 Z1914 6),(R Z2591 u122 122)⟩,⟨⟨Z539,Z3620,Z539,Z539⟩,⟨(R (R Z1237 u26 26) u27 27),Z4165,(R (R Z1237 u26 26) u27 27),(R (R Z1237 u26 26) u27 27)⟩,(R u121 Z2100 121),Z2771⟩,⟨⟨Z682,Z3806,Z682,Z682⟩,(R u32 Z1496 32),Z2278,(R Z2882 u52 52)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3312 u96 96),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z953,Z3942,Z953,Z953⟩,(R Z1768 u36 36),(R Z2431 u112 112)⟩,⟨⟨(R u65 Z396 65),Z3477,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1093 70),Z4041,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u70 Z1950 70),(R u100 Z2689 100)⟩,⟨⟨Z578,Z3670,Z578,Z578⟩,(R (R u91 Z1373 91) u123 123),Z2144,Z2792⟩,⟨⟨(R u71 Z721 71),Z3832,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1544 32),Z2313,Z2906⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3331,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z986,Z3970,Z986,Z986⟩,(R u100 Z1840 100),(R u57 Z2497 57)⟩,⟨⟨Z451,Z3519,Z451,Z451⟩,⟨(R u7 Z1127 7),Z4114,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u71 Z1993 71),(R Z2726 u61 61)⟩,⟨⟨Z613,Z3724,Z613,Z613⟩,(R u90 Z1417 90),Z2185,(R u51 Z2811 51)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3873,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u32 Z1593 32),Z2336,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3382,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1022,Z3994,Z1022,Z1022⟩,Z1880,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u91 Z503 91),Z3582,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u32 Z1165 32),Z4136,(R u32 Z1165 32),(R u32 Z1165 32)⟩,(R u100 Z2049 100),Z2753⟩,⟨⟨(R u6 Z644 6),Z3764,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1454 u61 61),(R Z2219 u123 123),Z2840⟩,⟨⟨(R u65 Z834 65),Z3897,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u1 Z1655 1),Z2372,(R (R Z3183 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3246,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z898,Z3930,Z898,Z898⟩,Z1724,Z2399⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3439,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1065 6),Z4022,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u6 Z1921 6),(R u51 Z2613 51)⟩,⟨⟨(R Z551 u44 44),Z3633,(R Z551 u44 44),(R Z551 u44 44)⟩,(R (R u90 (R Z1317 u89 89) 90) u122 122),(R u121 Z2107 121),Z2779⟩,⟨⟨(R u7 Z694 7),Z3816,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u90 Z1513 90),Z2294,Z2886⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3316 u96 96) u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z962,Z3946,Z962,Z962⟩,Z1783,(R u48 Z2439 48)⟩,⟨⟨(R u65 Z409 65),Z3491,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1100 70),Z4046,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u7 Z1962 7),(R u100 Z2693 100)⟩,⟨⟨Z584,Z3696,Z584,Z584⟩,(R u32 Z1393 32),Z2152,Z2797⟩,⟨⟨(R u71 Z729 71),Z3839,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u91 Z1571 91),(R Z2323 u125 125),Z2910⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3339,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z998,Z3974,Z998,Z998⟩,(R u100 Z1848 100),(R u57 Z2505 57)⟩,⟨⟨(R u90 Z459 90),Z3528,(R u90 Z459 90),(R u90 Z459 90)⟩,⟨(R u71 Z1139 71),Z4120,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u71 Z2000 71),Z2732⟩,⟨⟨Z622,Z3739,Z622,Z622⟩,Z1430,(R (R Z2194 u44 44) u59 59),Z2815⟩,⟨⟨Z792,Z3877,Z792,Z792⟩,(R u32 Z1608 32),(R u48 Z2341 48),Z3097⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3388,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1032,Z3998,Z1032,Z1032⟩,Z1886,Z2568⟩,⟨⟨(R u91 Z510 91),Z3598,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨Z1176,Z4148,Z1176,Z1176⟩,(R u57 Z2070 57),Z2757⟩,⟨⟨(R u6 Z651 6),Z3780,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1468,(R u100 Z2251 100),(R Z2853 u115 115)⟩,⟨⟨Z849,Z3902,Z849,Z849⟩,(R u65 Z1675 65),(R Z2381 u112 112),Z3200⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3259 u123 123) u125 125),Z35,Z35⟩,⟨(R Z919 u27 27),Z3934,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u100 Z1731 100),Z2420⟩,⟨⟨Z368,Z3446,Z368,Z368⟩,⟨(R u6 Z1073 6),Z4028,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u70 Z1935 70),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨Z556,Z3642,Z556,Z556⟩,(R (R u90 Z1321 90) u122 122),Z2122,Z2783⟩,⟨⟨(R u7 Z701 7),Z3824,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u90 Z1525 90),(R Z2301 u61 61),Z2892⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3320,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z975 u52 52),Z3958,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u100 Z1828 100),(R (R u48 (R Z2458 u44 44) 48) u64 64)⟩,⟨⟨Z422,Z3500,Z422,Z422⟩,⟨Z1110,Z4081,Z1110,Z1110⟩,(R u7 Z1971 7),Z2704⟩,⟨⟨Z596,Z3712,Z596,Z596⟩,(R u91 (R u90 Z1403 90) 91),Z2161,Z2803⟩,⟨⟨Z739,Z3859,Z739,Z739⟩,Z1576,(R Z2328 u125 125),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3353,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1002,Z3978,Z1002,Z1002⟩,Z1852,(R u121 Z2531 121)⟩,⟨⟨Z469,Z3545,Z469,Z469⟩,⟨(R u71 Z1148 71),Z4125,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z2005,Z2739⟩,⟨⟨(R Z630 u69 69),Z3756,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1439,Z2200,Z2820⟩,⟨⟨(R u1 Z804 1),Z3881,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R u32 Z1612 32) u64 64),Z2346,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3415,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1039,Z4006,Z1039,Z1039⟩,Z1895,Z2574⟩,⟨⟨(R u91 Z519 91),Z3611,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨Z1193,Z4152,Z1193,Z1193⟩,(R u57 Z2076 57),Z2761⟩,⟨⟨(R u70 Z667 70),Z3786,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1479 u89 89) u125 125),(R u100 Z2258 100),(R Z2858 u115 115)⟩,⟨⟨(R Z870 u26 26),Z3906,(R Z870 u26 26),(R Z870 u26 26)⟩,(R u65 Z1682 65),(R u48 Z2385 48),(R (R Z3207 u122 122) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2463688 ok2463688)
