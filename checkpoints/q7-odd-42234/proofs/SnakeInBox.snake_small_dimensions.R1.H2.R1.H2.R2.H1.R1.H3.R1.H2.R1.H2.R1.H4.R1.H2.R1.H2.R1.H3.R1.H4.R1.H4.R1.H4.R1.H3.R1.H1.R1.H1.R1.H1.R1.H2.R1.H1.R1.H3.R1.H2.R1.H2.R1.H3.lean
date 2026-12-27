import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 138553498501216) (lf 548899) (lf 548899)) (lf 16040452267) (lf 136354476007576) (lf 17249067233)) (node (lf 1187977) (lf 12416622745) (lf 1144037465621479582) (lf 3195211)) (node (lf 120407194820755) (lf 17248542905) (lf 62129453998121) (lf 16912523388)) (node (lf 25841275035683) (lf 630853) (lf 13577312605488242360368) (lf 102264782405656))) (node (node (node (lf 565253) (lf 139654889193596) (lf 565253) (lf 565253)) (lf 16174686377) (lf 990912328639266970) (lf 3326211)) (node (lf 46732801122323) (lf 102816351084699) (lf 123709890896033) (lf 3408231)) (node (lf 12684861589) (lf 14161584323) (lf 131407411765419) (lf 14227767303)) (node (lf 26940786663433) (lf 14966972615) (lf 206716307046456) (lf 138549740404776))) (node (node (lf 684626317392527492) (lf 103915996995749) (lf 139103053766869) (lf 3211535)) (node (lf 7822230220957885309060) (lf 139100906021037) (lf 15638225093) (lf 3449251)) (node (lf 1318945) (lf 56630151028807) (lf 69826572574823) (lf 17046683655)) (node (lf 8560118009301034107016) (lf 14295916691) (lf 876635) (lf 128655343566906))) (node (node (lf 9961593105864873607174) (lf 1515577) (lf 6510338139) (lf 3522857)) (node (lf 119307280507029) (lf 17114325179) (lf 131407277777063) (lf 12482723845)) (node (lf 15235113123) (lf 12175328513094859710530) (lf 131407411994831) (lf 15033171985)) (node (lf 401453) (lf 972894631594852500) (lf 141304358756543) (lf 126458065109076)))) (node (node (node (node (lf 1597573) (lf 136354877866086) (lf 1597573) (lf 1597573)) (lf 8781505959783715651750) (lf 122610379350219) (lf 17249050865)) (node (lf 1204243) (lf 12416524441) (lf 53332690051153) (lf 3359063)) (node (lf 981871590655615122) (lf 17248526513) (lf 15638257833) (lf 1105937)) (node (lf 96218610196643) (lf 14832771277) (lf 1085498367650955440) (lf 131951596797976))) (node (node (lf 1613957) (lf 12148170915) (lf 68725987057755) (lf 3482023)) (node (lf 83418980732527781374738436) (lf 846779546229620890) (lf 9445746397716005126304) (lf 3309933)) (node (lf 2214846487) (lf 14161633475) (lf 129207784521898) (lf 15033171975)) (node (lf 89464347826477860678582280) (lf 53331750412361) (lf 140754200363224) (lf 119858847760436))) (node (node (lf 630801) (lf 101716973625493) (lf 123709890928845) (lf 3227925)) (node (lf 10256524826167014998022) (lf 16980091061) (lf 15571108036) (lf 3219847)) (node (lf 10805829789) (lf 98531217785703672605851654) (lf 69826572574767) (lf 11274616849)) (node (lf 129204227498147) (lf 1744981) (lf 1024093) (lf 139650460008506))) (node (node (lf 1302663) (lf 66524279021593) (lf 6510338079) (lf 3277119)) (node (lf 119309428007061) (lf 17114325167) (lf 1044962122311188646) (lf 14228168788)) (node (lf 29140078370853) (lf 120410282221763) (lf 140203773452495) (lf 15704342545)) (node (lf 11879686309) (lf 188022797156374) (lf 140754602934462) (lf 139652204838996)))) (node (node (node (node (lf 1335443) (lf 136355146301546) (lf 1335443) (lf 1335443)) (lf 11215841098488869093392) (lf 121510733373595) (lf 17249018081)) (node (lf 10403094675) (lf 1531963) (lf 1585320401457250336) (lf 3391835)) (node (lf 6241394717) (lf 1153025970829459616) (lf 16712081641) (lf 11274616839)) (node (lf 127005338443943) (lf 6375989319) (lf 1859795) (lf 102265856147496))) (node (node (lf 581639) (lf 1466515) (lf 53332555767837) (lf 3211529)) (node (lf 117110136283283) (lf 33539064504349) (lf 1925347) (lf 3457393)) (node (lf 10805829787) (lf 11953832472922519257092) (lf 8389484621) (lf 15704342535)) (node (lf 92919941079177) (lf 62128917192777) (lf 1153058409375531192) (lf 136351522422836))) (node (node (lf 1679505) (lf 846776247694688404) (lf 139103322218653) (lf 3490073)) (node (lf 711652314142883974) (lf 139100905971869) (lf 15570862244) (lf 1105925)) (node (lf 2617548835) (lf 126457663250566) (lf 132507192090831) (lf 12482723857)) (node (lf 129205167055019) (lf 1531274456545656852) (lf 17181941948) (lf 15435874376))) (node (node (lf 1695903) (lf 16711622837) (lf 140202833862875) (lf 3342661)) (node (lf 7969822190145161576584) (lf 17114325179) (lf 66528037642343) (lf 15435874309)) (node (lf 11611185315) (lf 129206509461699) (lf 8855513644349823500462) (lf 16643981329)) (node (lf 1433647) (lf 136904298930389) (lf 141304359002353) (lf 131956025983066)))) (node (node (node (node (lf 1089541) (lf 138554572243056) (lf 1089541) (lf 1089541)) (lf 132503030849705) (lf 120410684874907) (lf 3187075)) (node (lf 14161207443) (lf 103916399583387) (lf 141302345490649) (lf 3440993)) (node (lf 12684861595) (lf 1597507) (lf 1117024664621465768) (lf 12482723847)) (node (lf 15503515811) (lf 16040730831) (lf 2039929) (lf 126455112319016))) (node (node (lf 1630343) (lf 1387141674337476644) (lf 123709890977997) (lf 3244301)) (node (lf 117110136348821) (lf 12685107373) (lf 15504007363) (lf 3252619)) (node (lf 14966579355) (lf 954875284410613892) (lf 1639378441197944876) (lf 16643981319)) (node (lf 6789194545579406164104) (lf 1080987069898670224) (lf 1024059) (lf 116560715481146))) (node (node (lf 918828892453732484) (lf 104465954128022) (lf 9298167940976811278492) (lf 3227943)) (node (lf 18143619751945) (lf 11732696719070832476190) (lf 1612345848116068390) (lf 1187973)) (node (lf 11476983971) (lf 99135754491495030974873608) (lf 132507192058031) (lf 14227767313)) (node (lf 1053944579064430763) (lf 121510599237781) (lf 140754468700348) (lf 16912449608))) (node (node (lf 139273) (lf 12416524441) (lf 140202699612367) (lf 3424585)) (node (lf 102814874558611) (lf 17114325151) (lf 66527500754985) (lf 16107217008)) (node (lf 12148088997) (lf 1053955576194228418) (lf 1974385) (lf 17046683665)) (node (lf 11879702695) (lf 136354476007636) (lf 141304358969569) (lf 126458870415456))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139653010145376) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819226791) (lf 1794139) (lf 141304224751857)) (node (lf 1319057) (lf 16711622837) (lf 1144037465621381278) (lf 3375445)) (node (lf 120409073901723) (lf 17248542881) (lf 66527500509225) (lf 17046683653)) (node (lf 56627600613411) (lf 13758980293) (lf 141303419363561) (lf 119856968712216))) (node (node (lf 1122437) (lf 8855234388183685070992) (lf 999919527894007962) (lf 3350935)) (node (lf 29139004497941) (lf 855787295844221098) (lf 9445746397716005191888) (lf 3457383)) (node (lf 14832345237) (lf 15235326147) (lf 130857656139978) (lf 14228185172)) (node (lf 89462576903014139050622984) (lf 16040714439) (lf 206716307046456) (lf 139649252048936))) (node (node (lf 756683911430455428) (lf 99517816152213) (lf 121510733455517) (lf 3244303)) (node (lf 1237015) (lf 139100906021021) (lf 15638225061) (lf 3473785)) (node (lf 53328528793625) (lf 6912811079) (lf 62129856897103) (lf 17046757502)) (node (lf 102816082665643) (lf 14698569923) (lf 876603) (lf 131953878499386))) (node (node (lf 1302673) (lf 31339638497305) (lf 69825498701915) (lf 3211569)) (node (lf 119307817394327) (lf 1564847) (lf 128108608413863) (lf 12483338298)) (node (lf 8338730055520019054755) (lf 113813212455107) (lf 131407411994799) (lf 15033573472)) (node (lf 11879686315) (lf 990909030104334484) (lf 140203773386943) (lf 128657088397396)))) (node (node (node (node (lf 1204359) (lf 138553901154406) (lf 1204359) (lf 1204359)) (lf 1450033) (lf 122610379350171) (lf 17249050849)) (node (lf 1543675923) (lf 16711622825) (lf 1585320401457348688) (lf 3424599)) (node (lf 981886983818403986) (lf 17248526497) (lf 136905372803303) (lf 1187975)) (node (lf 11342766243) (lf 14832738501) (lf 1153054011731607728) (lf 138548666662936))) (node (node (lf 73735) (lf 12148170899) (lf 68725718605909) (lf 3514795)) (node (lf 99516071190675) (lf 855786745484361882) (lf 9445746397715736690848) (lf 3285391)) (node (lf 6375612447) (lf 8338874188302428700867) (lf 1071985919098699946) (lf 15033491552)) (node (lf 89464347826477860678565896) (lf 53331750395977) (lf 140754200363192) (lf 123157382692916))) (node (node (lf 9887797121271134814212) (lf 846777897163571364) (lf 139103322218709) (lf 3326231)) (node (lf 10268893331) (lf 16980091053) (lf 15571108004) (lf 3416479)) (node (lf 10805829785) (lf 127007486173379) (lf 69826438324327) (lf 11275477032)) (node (lf 129205167038635) (lf 186923151433796) (lf 1024061) (lf 14227767368))) (node (node (lf 1433735) (lf 1515701) (lf 8523604059) (lf 3350935)) (node (lf 6789122479188201341064) (lf 17114325151) (lf 1071984270166769830) (lf 14630469637)) (node (lf 10773096719422698307588) (lf 129206375243971) (lf 140203773452463) (lf 15704662122)) (node (lf 12685025453) (lf 22952001558) (lf 1153061708313116862) (lf 123159932829786)))) (node (node (node (node (lf 1597587) (lf 138554169589866) (lf 1597587) (lf 1597587)) (lf 11879702701) (lf 122610245066955) (lf 17248952545)) (node (lf 12013707411) (lf 105016045559979) (lf 1585320401323032608) (lf 3318163)) (node (lf 4093878293) (lf 1153025970829394080) (lf 16175145129) (lf 11275395112)) (node (lf 15503532199) (lf 7449862223) (lf 1859763) (lf 11274879016))) (node (node (lf 1122439) (lf 12550824099) (lf 68725987057741) (lf 3227913)) (node (lf 99516339658901) (lf 68723570860085) (lf 1859779) (lf 3482023)) (node (lf 14966595743) (lf 13758931139) (lf 8389484589) (lf 15704580202)) (node (lf 128104447402149) (lf 132506252353743) (lf 1040509) (lf 138550545711156))) (node (node (lf 1417373) (lf 846777897163456660) (lf 139103053717709) (lf 3522841)) (node (lf 1253401) (lf 9298010295745849426076) (lf 1892455) (lf 1106053)) (node (lf 11208532131) (lf 44535120453701) (lf 132507192090799) (lf 12483436602)) (node (lf 129205167022243) (lf 119311307530437) (lf 140754468700348) (lf 15704342600))) (node (node (lf 1695919) (lf 1515689) (lf 123710025195679) (lf 3211591)) (node (lf 7969822190145161560200) (lf 140200551866543) (lf 62129454243913) (lf 15436128358)) (node (lf 12148056227) (lf 129207314800843) (lf 9372026984762365821102) (lf 16644186232)) (node (lf 3288719399) (lf 123709622493337) (lf 141304359002337) (lf 136354072559706)))) (node (node (node (node (lf 73733) (lf 139654083887216) (lf 73733) (lf 73733)) (lf 16174686383) (lf 999920078253867210) (lf 3195139)) (node (lf 12013756563) (lf 105015911276715) (lf 123710025179297) (lf 3490145)) (node (lf 14832345243) (lf 4765294659) (lf 1925227) (lf 12483354682)) (node (lf 15503581351) (lf 13893198023) (lf 25233924200) (lf 128654135607336))) (node (node (lf 1122313) (lf 1387141674337476628) (lf 139103322218715) (lf 3260685)) (node (lf 6641530511650192507012) (lf 12685107357) (lf 15504007331) (lf 3375481)) (node (lf 12819095703) (lf 1630279) (lf 1957999) (lf 16644104312)) (node (lf 8560118009301034123428) (lf 1080987069898653840) (lf 1040491) (lf 119859250413626))) (node (node (lf 253969) (lf 101167016493206) (lf 9298154428528259072156) (lf 3424553)) (node (lf 10330428896601853558792) (lf 1564859) (lf 13208364209916567142438) (lf 10201636888)) (node (lf 12013854883) (lf 12101532526851584983048) (lf 140203907735759) (lf 14228267092)) (node (lf 1053944578930204834) (lf 121510330671253) (lf 2089087) (lf 17046683720))) (node (node (lf 270353) (lf 16711622825) (lf 140202699612319) (lf 3457353)) (node (lf 120407060603027) (lf 12819341497) (lf 57731273269289) (lf 16643981317)) (node (lf 12148121765) (lf 1053962173398221003) (lf 7584211049) (lf 17046839422)) (node (lf 16040468655) (lf 123159866671256) (lf 17249067257) (lf 128657893703776))))) (node (node (node (node (node (lf 1204357) (lf 128658296356966) (lf 1204357) (lf 1204357)) (lf 16040452263) (lf 12765570287955624935450) (lf 141304224751841)) (node (lf 1450129) (lf 136901614280873) (lf 1144036915530023070) (lf 3391829)) (node (lf 120409073868947) (lf 12685090993) (lf 16175145191) (lf 17046741118)) (node (lf 56628003266595) (lf 14832738507) (lf 141303419314353) (lf 123155503644696))) (node (node (lf 1220741) (lf 1482931) (lf 1810525) (lf 3416479)) (node (lf 46732801155093) (lf 855787295844221082) (lf 8302034753247350751392) (lf 3506535)) (node (lf 14832607389) (lf 13624729795) (lf 130857656139946) (lf 14630469639)) (node (lf 89464347790445215167578120) (lf 16040845519) (lf 141303956185305) (lf 102266661453876))) (node (node (lf 237585) (lf 103916265447589) (lf 139103053766861) (lf 3260687)) (node (lf 1677910035) (lf 12685058221) (lf 15235326117) (lf 3506553)) (node (lf 53328528777241) (lf 6912794691) (lf 62129856897071) (lf 10200743953)) (node (lf 129204361732267) (lf 14698569875) (lf 745531) (lf 136351925076026))) (node (node (lf 1433745) (lf 66524279119913) (lf 6510338127) (lf 3391797)) (node (lf 119309428007063) (lf 1564831) (lf 1071984270166999238) (lf 1089608)) (node (lf 1351717) (lf 120410416455883) (lf 140203773485263) (lf 15435874321)) (node (lf 11611234469) (lf 990910679573102740) (lf 140754603065566) (lf 131955623329876)))) (node (node (node (node (lf 1335431) (lf 139653412798566) (lf 1335431) (lf 1335431)) (lf 62125695688745) (lf 121510733439179) (lf 141303956250849)) (node (lf 1812127763) (lf 16711622809) (lf 12986944728738600452128) (lf 3473751)) (node (lf 1286173) (lf 855787295642878112) (lf 132506789404841) (lf 10200743943)) (node (lf 127004935774371) (lf 990906280989769924) (lf 9445818464106941382832) (lf 139648178307096))) (node (node (lf 188423) (lf 1532083) (lf 53332555767885) (lf 3547567)) (node (lf 117108257235091) (lf 1548349) (lf 9445746396616225063072) (lf 3375473)) (node (lf 4228112407) (lf 1613893) (lf 8389533803) (lf 15435874311)) (node (lf 97318121824421) (lf 62127843418185) (lf 140754200232120) (lf 128654940913716))) (node (node (lf 1286289) (lf 846777897163571348) (lf 123709890928797) (lf 3375385)) (node (lf 10671562903) (lf 16980091037) (lf 127558517031076) (lf 3359103)) (node (lf 15100813465) (lf 113263053914246) (lf 132507192090855) (lf 12080021521)) (node (lf 102816082649251) (lf 186923151433748) (lf 141304224522429) (lf 14630469704))) (node (node (lf 1695879) (lf 12416622761) (lf 8523604047) (lf 3547567)) (node (lf 7969714099905612644488) (lf 12819325103) (lf 1071983720075411622) (lf 14630821978)) (node (lf 95119098552483) (lf 129207314784459) (lf 9372026984762366017742) (lf 16107044881)) (node (lf 12684992677) (lf 22951804950) (lf 140203706269886) (lf 126458467762266)))) (node (node (node (node (lf 1597603) (lf 139653681234026) (lf 1597603) (lf 1597603)) (lf 132503030849709) (lf 122610245066907) (lf 9482770506747171700960)) (node (lf 14161191059) (lf 103916399648939) (lf 123710025212121) (lf 3375457)) (node (lf 10805813403) (lf 1153025970560958624) (lf 16712016041) (lf 12080021511)) (node (lf 11745419427) (lf 14027448523) (lf 1728691) (lf 119858042454056))) (node (node (lf 1237127) (lf 12550824083) (lf 68725987057693) (lf 3178765)) (node (lf 117108525703317) (lf 68723570810909) (lf 1859747) (lf 3506545)) (node (lf 10671579287) (lf 14295802051) (lf 8389533773) (lf 16107044871)) (node (lf 128105521160359) (lf 1008921229322190992) (lf 1024107) (lf 139650057355316))) (node (node (lf 1679517) (lf 12819259559) (lf 139103053717661) (lf 3277089)) (node (lf 18143619768341) (lf 1564735) (lf 1612349146718330950) (lf 1187845)) (node (lf 11476967587) (lf 12101532530700077023300) (lf 140203907735783) (lf 589841)) (node (lf 837765199746654370) (lf 121510330785941) (lf 140754468700348) (lf 16107044936))) (node (node (lf 927837191354318982) (lf 1515673) (lf 140202833862863) (lf 3342663)) (node (lf 102815008792731) (lf 140200551866527) (lf 62129454243881) (lf 15704342533)) (node (lf 99517413531813) (lf 129207314768067) (lf 9372026984762097385646) (lf 16912449553)) (node (lf 4228259887) (lf 136903762026649) (lf 17249067261) (lf 138553095848026)))) (node (node (node (node (lf 172037) (lf 138555109113976) (lf 172037) (lf 172037)) (lf 11879686313) (lf 999920078253867162) (lf 3219847)) (node (lf 7748434236364146507923) (lf 105015911276699) (lf 123709890961617) (lf 3514795)) (node (lf 10805813397) (lf 13356277955) (lf 131407411962059) (lf 589831)) (node (lf 8486285992611741450374) (lf 14966972619) (lf 206716307046456) (lf 131952670539816))) (node (node (lf 40134926082057) (lf 1387139475112755220) (lf 123709890977949) (lf 3293453)) (node (lf 7822122132367603810436) (lf 16980091067) (lf 15772442819) (lf 3408249)) (node (lf 14966579351) (lf 4899528771) (lf 62129856929895) (lf 16912449543)) (node (lf 8560081976655523119240) (lf 14698586323) (lf 1040475) (lf 123157785346106))) (node (node (lf 385041) (lf 104465954029718) (lf 9298167940976408625308) (lf 3457321)) (node (lf 10330428900450345582600) (lf 12819325103) (lf 1612349146650951718) (lf 11275378728)) (node (lf 15235080355) (lf 12101532530700077023240) (lf 140203907735727) (lf 14630469649)) (node (lf 1053944579064422562) (lf 990910679573217476) (lf 1720444884026638398) (lf 119860995244116))) (node (node (lf 401425) (lf 16711622809) (lf 1144037465621479630) (lf 3490121)) (node (lf 120409073885339) (lf 12819341489) (lf 66528037642313) (lf 16644087928)) (node (lf 6641602578041397330052) (lf 1679437) (lf 7584211025) (lf 92369177608216)) (node (lf 11745452199) (lf 1117015867454554264) (lf 141304358904033) (lf 131956428636256))))) (node (node (node (node (node (lf 1335429) (lf 131956831289446) (lf 1335429) (lf 1335429)) (lf 16040583343) (lf 122610379350227) (lf 17249050873)) (node (lf 1712273) (lf 136901614280857) (lf 1843297) (lf 3490133)) (node (lf 837756402579759250) (lf 17248526521) (lf 16712016103) (lf 1187847)) (node (lf 10847144907794593103878) (lf 14027432133) (lf 1153054011731804336) (lf 128653061865496))) (node (node (lf 1351813) (lf 12550840499) (lf 53332555817045) (lf 3449251)) (node (lf 46732801187861) (lf 855787295844155546) (lf 9445746397716005191840) (lf 3539303)) (node (lf 1302559) (lf 14161600707) (lf 130857655943338) (lf 14630838362)) (node (lf 89464347826474012186542088) (lf 8781650092566125297862) (lf 136904835801273) (lf 12080185396))) (node (node (lf 368657) (lf 103916265447573) (lf 139103053766813) (lf 3326223)) (node (lf 2080579607) (lf 12685058205) (lf 15637979301) (lf 3187075)) (node (lf 10625473221738958618640) (lf 6912860231) (lf 69826572574799) (lf 10201735192)) (node (lf 102815948431523) (lf 981901281160872082) (lf 2072701) (lf 138550948364346))) (node (node (lf 1695889) (lf 66524279119897) (lf 8523620447) (lf 3506485)) (node (lf 119307817394325) (lf 2089151) (lf 1071984270166999206) (lf 14227767301)) (node (lf 29139809902627) (lf 129206509478091) (lf 140203773485231) (lf 15436226662)) (node (lf 12684992683) (lf 22952001606) (lf 140754603065534) (lf 138552693194836)))) (node (node (node (node (lf 1597575) (lf 131957099724906) (lf 1597575) (lf 1597575)) (lf 62125695672361) (lf 121510733439131) (lf 17249018097)) (node (lf 10134659219) (lf 136901614182553) (lf 1585320401457348640) (lf 3490135)) (node (lf 2214830101) (lf 1153025970829459632) (lf 136904835915945) (lf 10201653272)) (node (lf 11745435815) (lf 5436465223) (lf 1153054011328954544) (lf 98967321215016))) (node (node (lf 319495) (lf 1466531) (lf 68725987057749) (lf 3383707)) (node (lf 117108525670547) (lf 33539064504365) (lf 1892579) (lf 3441009)) (node (lf 6375858207) (lf 46734412161093) (lf 7584178253) (lf 15436144742)) (node (lf 101716168335525) (lf 62128917192781) (lf 136904768684216) (lf 131953475846196))) (node (node (lf 1417361) (lf 828761849185206420) (lf 139103322218701) (lf 3408153)) (node (lf 10671546515) (lf 139100905971885) (lf 15168209060) (lf 3383707)) (node (lf 8264866511433774596240) (lf 126457193447558) (lf 140203907735787) (lf 12080783412)) (node (lf 129204361715875) (lf 186922681532436) (lf 17181941980) (lf 15033172040))) (node (node (lf 1433759) (lf 12416622745) (lf 123710025195727) (lf 3227973)) (node (lf 7969822190145161576596) (lf 12819325087) (lf 1908841) (lf 15033475168)) (node (lf 11342749859) (lf 120410416439491) (lf 9372026984762366017710) (lf 16107315312)) (node (lf 846773498580123812) (lf 188022797156374) (lf 141304359002361) (lf 128657491050586)))) (node (node (node (node (lf 873787397950718084) (lf 136355548954736) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879702697) (lf 122610245001371) (lf 3162371)) (node (lf 10403111059) (lf 103916399648923) (lf 141302345490653) (lf 3408225)) (node (lf 10537361557) (lf 1153024871049330848) (lf 136905372803241) (lf 12080701492)) (node (lf 127005338427555) (lf 14966989007) (lf 15168323762) (lf 123156577386536))) (node (node (lf 1368199) (lf 1482805) (lf 123709890978005) (lf 3195149)) (node (lf 117110136316053) (lf 12685107381) (lf 15772475619) (lf 3539313)) (node (lf 12819095707) (lf 14295867589) (lf 8389533741) (lf 16107233392)) (node (lf 128105521160357) (lf 1080978823360118928) (lf 1024091) (lf 12482838586))) (node (node (lf 1679533) (lf 104465954128038) (lf 8265136760400524181660) (lf 3227941)) (node (lf 18143619768329) (lf 1432179320012783646) (lf 1612349146718330918) (lf 1089553)) (node (lf 12013838499) (lf 12101424440460528091144) (lf 132507192058063) (lf 1187912)) (node (lf 1053937981860438178) (lf 121510599237829) (lf 16980345020) (lf 16643981384))) (node (node (lf 1187857) (lf 2039993) (lf 140202833862815) (lf 3375433)) (node (lf 120407194837147) (lf 17114325167) (lf 66527500755017) (lf 15704563818)) (node (lf 11611218085) (lf 981897982156300482) (lf 9372022478413690945710) (lf 16912621692)) (node (lf 4228243495) (lf 136904298930329) (lf 141304358969585) (lf 139652607492186)))) (node (node (node (node (lf 303109) (lf 139654620758136) (lf 303109) (lf 303109)) (lf 16174686381) (lf 999920078253801626) (lf 3227907)) (node (lf 1220629) (lf 105015911211163) (lf 141302345474265) (lf 3359079)) (node (lf 14832378013) (lf 13624713411) (lf 131407411962027) (lf 1105992)) (node (lf 1384489) (lf 16040714443) (lf 25233924152) (lf 136350717116456))) (node (node (lf 79790579942186610048679940) (lf 11363464596172608667668) (lf 121510733455565) (lf 3162383)) (node (lf 7822230220957683957892) (lf 103916399665309) (lf 15772442787) (lf 3424633)) (node (lf 14966841503) (lf 5302198343) (lf 69826572574827) (lf 16912539772)) (node (lf 8560118009301034123400) (lf 14295916739) (lf 1040443) (lf 126456320278586))) (node (node (lf 647185) (lf 104465551376534) (lf 1826911) (lf 3506473)) (node (lf 84122774184073) (lf 12819325087) (lf 131407277777095) (lf 12080685108)) (node (lf 12013887651) (lf 12101532530700077006856) (lf 140203773485287) (lf 14630920282)) (node (lf 1417261) (lf 990910679573217428) (lf 141304358887647) (lf 123159530176596))) (node (node (lf 663569) (lf 12416622761) (lf 1008928926708908190) (lf 3539273)) (node (lf 102815008776339) (lf 17248542909) (lf 66528037642281) (lf 16912449541)) (node (lf 1368103) (lf 5436448843) (lf 7583965233) (lf 98966247473176)) (node (lf 12819226795) (lf 136354006204568) (lf 17249067249) (lf 136354475212896))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24c62e785d108a222b2497c87b06ed24b61c58338925715543b349298de6133625784cc924f173c2e882cb10a12496131803d01b92146223885092470b9c2f449218592093248fc22504b5247625a84ca92371644265491991ba166a33dc6b30cf518a633d8629122f1b0c2cd4915895e1322489c3350991244645386bc8c57167431586c4921f07b402c490d84fa16b2485c6250cca21fa345c6c10d152426367868885af018416b86698c8a1aac334490789e224161a184d4920712bc2cb49018962165a47fc4410bad23f625884ca8c8f085c186462380c2188c32348fb8762124247cc179038123de34f86cf0ced23d608282aa91e70b242e9466189de163a316c62d0cc1196e360865a91e3016419b84ce91df0b9c45f489391261a92476c5150b55236616d88d891d7064c2734869845a21a2474c5690bc9239e101807491cb189c34c48e38a1616a2470c2830b59237e36586648ca31a7432848dd8c4e1afa46dc22d04b20c1c15248d9845a096246bc2ad0ba12356361886b09ad234e19b80588cbb18a432e48d186e6108a467c2bd10c1233615e85d09197143c464c28b0b55231e22985ce918b18442d448c3804200741e748c1850616aa45fc22504d6096244fc89f0cb922f60bc824a917705e426548b3877a22ca45cc8b1047122de1ba8422916b181c2e848b3886e1072457c8af0d0922c633288af8c4a1af42cf48ad85960162455c62b0d0d22a6343869d0ccd229e3658684914b1b3c36648a389aa21f435d48a18cf6227e35986c28da31aec2cf40198da2006444ec231045e005a32cc6b90cb1226e303889984ee16aa44bc2770b59225628385a891270d6c33ec62b0cf90e4e1a383e707261352448c283111f183c2d5488b84d6222a446c67b0c521b0c2d0486d90da1992445c2c9062d2226112827104b5221e28588858c1a16a2441c5f511030b242e8487f856608e243ec6cf0d3d21ee1c285ce90ef0e8c43b487983a614aa43bc20700e921160e682aa9087210c3fd85b5100216ec401884510eb17d42e748738a7a1fe2438c595052e107242fc1c3054d211611688430ff616d440085c10fd611143b186ef088e0164160872b108a0a8c15281c7081e0414432801690930f2c19d832d0655211642288430ff616d440085c10fd611143b186ef088e016416085bb10061cac179885f10920aa420781050e561bbc432801710df12d42cb486d8d961af2435c6b30d45219625985969093071c14f88470845211642187fb0b6a20042e087eb088a1d8c377844700b20b042dd8803082221a2421c84910061d8c395884503a221ac03a82f510ca200442185210bea179a435c8651002212440188451086074c0e587630e561bbc1b3837100b2005c16180f9046a21a617882a4909321944008843108a07440e981cb0ec61cac37785bd10921fac1ba837306da211c00b807500b2041411a844710cd2196421884503a2074c0e587630e561bbc2d985b710061fac1ba837306da211c00b807500b22194082823505ea04941524867854a04fc20e4865908621140e881d30ec61cac37785b30b6e200c3f5837510be005c42cc1050839213e1f583cd10b21a22421c6ef0e5621140e98843108e1fac2db88010b7a200c427884d8bea1742421c84510860a84426851f0b2d213625885229087210c42684230fd616f4401886385e217b2421c72b0ec6213c42684230fd616f4401884305ea218611682a4909b213c42281d103a6072c42687eb0b7a16dc401880110c2148c2ef85d090c3164c2e885e1054921363b1872b0dde108442f88030b662004426844700b1213e42281d103a61d8c39586ef0532213c40182bd100216dc3f588470846217e23d847900e9217625b859690b702841e648598c5e1a0a42bc4cf099214540be48558c5e1a241f348538b220c84267484f908a0a640e981cb0ec61cac37785b30b7a20043f582c300b221362228421108f0f141e18016908b1d8c3778847109a16442c982a9109e211440185b30b7a20043f582c305821084428c44500b121164278847109a164c15587630e560bd4422484f908e21342c982a905561d8c39586ef1092200c17a82f300ea0d9c1b9884e909b1cac3b1884d10062144421852490a3213440188470e561bbc17a82a7055608cc11a80170a521d8c377837506d6213e3f585b710020b0c1608058909b211c39586ef0b7a1fac294837510920aa4425c233046a005a424c5b310020b0c42448478ec61cac377884d0232212c0818105107a149442188031092211a425c84b109b213408282350fd60a8c2de82f11005213639586ef107a213c41f801704662132427c84f0212046c3f585b70bae2002427c7eb0b7a200c17a822d054521361518525026e1d8c395820700ea0e7c423484b8fd616dc15e880090931d8c37785b30b7a20043f582c106da0162423c7630e561bbc2948527097a12fc00b810501fe1fac2de88431005211629388438ace159403a46418c8218de025861d8c3a18da420c53d09ad185e30b8002907f12f41ba8528907b12f425f80169077000c02586170d8e18d241cc2c10bad20de1b98479083520d611382b7054920ce1b7832a90631904030482f86460c7c291482d89e21672415c19309d120a60b284ce904f0cd4267482582e608ac1218017066a0f82411c4f10b35) (ReplayFast.packedGroup 6 0x26b628484c88c87190c030492b8ebe26b4225892a8b1b13bc2c648a39146162a4c2c34307d9228e29d85550ece13dc344c3431146166a17dc75f05f626a224fc4af0a0a132217dc9ad093e25ec4d6849f012a020c04084250b3e1af435d86cb0d9e1a1434483eb018626bc225875b079a027c4c280eb0bd20bec2e849858eb626143a349af8ebe24ae2db87768b1b163427b892a935b1d7c0268051134211624c4c5a70629212e42589889357141c2d54661810e0214330464580c219143558655028d26864d089a98b7a1dea4d3c2250b2d268604a899c92e309a44b8874a933b17d4491469b8d3a1a6a4cac4b11329266e009810512d526662a785ec932f0ddc29149578b2a0dd421182a1107d1afe19a84c909be0caa143c08301020a1c1fa8996812b266c04a86658c4a1dca317c507095e132a312c5fb010a020c1738277062902564ce87771336018c3858625012a23bc068809705ce20d42dc87528c4f0214040859f0b3609a427784f101e7269c3a540958c4a26843b7809508be10940418081016e0a04079849513311896312899d0eee025421b85b70ebd18964cd8425133a1d3c4d486bd0c4a255c35f86270d32199435d862f0d12117c03380630ec611fc247840b0eee1d3c2dc8753135609d43a38869055a0fac06a823a93570b9c0428083009e013418a89ab0619255e3a789a90d7618bc344899d1336117c042808300ce018c027804d04c2255c24b85e108fe0c3420589ab85a6236c06183ea935326843b780850102167c132874b0b3613bc27889a792761d9a4d0c99b0bfe26744d0899a934b0bc42f349a392121a524d0c777133f0b9c2f3854f0b6a1daa4cec09500ce018c220844b08fd266e04a806700c6120c21b848493331d8c4c18756932f02dc07949958a5a1daa4c9c4c30495264629e84d48cb7196c34c498f8162094228fc51f055521862ee85bf05aa21843a9498d8c06262e288858e927324e43a54989845e07524c3c22d1201260e27e8857115f23942cd488b814a08f242bc3b10915115e0528456909322bc1e6426d84ea03c2072c0850106222a04ac06700c602541368482812b0144026809508ba11c422d409580c6019c136847f08121d6c04a845f01ca215c11787730b26117c212870b0db208c400b88490b3e250e130896090931aec35e862f0c4a1a24342884907cd215e3b18277045e17bc2d584ef0b26019c385804f0db2141c288876706a21d5c3b7834307620f9c344862f0cee0d54196832b002e08ac42b43fd809e1b640ab817c81cb02542cb806300ce09b423f840b13060214041870b0db217d425984b5002e261c1fe894301d2039404e498784ee25862fa895691f30b9c2f3426d892a09b2427c22512050a26078874684db25843ad884f0ee609b421282890e8e261404280810b36167c277826104ce09a43a788f90e95261604280830d7a189434283cd014a1d3c1358315062e0b6c16487530b721dda4c1c9610eb6213c3b9826d084a019c031848305121d1c4bd859f0d7a1894342897f879a0294477874e92f70214041826112850a26041808101e203b41448261013e1d2c1e686850c4a1af44bf85a092c3019c0318051009a125c24185f508b9239647286be909f019c0318051009a225c24b84830bde117222bc27d0e8d09b63ad845f084a019c0318051009a115c241845d04da1dcc2f7889684db030c0418081109e0fac04f868904da18bc3a786bb014a1d1c079828904c2260a22bc0c30eb6117c21280830102125c22b874f12f61dcc1f5884f0d12027c052862f0e8e1aec4b080f292f71d6c212845f092e115c3a780c312f61d1c052884e92f7020c040804d0db2032c13e80bf01e5115e22b826d11c21dca136c0c307d61a2431786bb12f608ac065874704da1d5c12781790e9609a4123426d84c209b44c1c5a10e9625fe281875692f7020c04080630e1625ec06844578186027c427409580ce018c028804d080e116c24284570be602542e8497992121aea123c5030b4102562038051009a115c24a845b00c6019c24285f312f216542c8875b08be109417380950e8e091c4bf825893030cb4267497f8bce0ab4032870b12fe1d3c122825f04da067427084ca92ff02941e688a904c208ea123c0630e16026406840958b221d6c04180810e16013c36c8247012a03b40798099002e09e4190817d099d18ae315868e848f020c040824712f709bc07942478106020404f83cd048e1a0c078862f018625ea04ac04d0db2025405f497d8c5e25ee34483ea92f300540088407078d25064a0852292ef0ec44bac461091525ce11f82ad0bad25c6042808104c224e24b7c19909d925b60cc84e892d70de421149698be217424b3c5f10b9d25962a584d492c713bc2cd496184c2167a4afc2290456005a4aec5ef0b9d256e22085ce8c371b2430d46418c82018247bc8f706a9256634f862f0d76166a4abc0850106250a4aac0a5079d254e2f8858a92a31d9c2aa858a8c6b18d4025494f810e02142c7494d8a5a1dba4a5c2e10625252605283cc8c33099c2cf46178c32185a4a3c34307cd25162cd80a511571b1445583cc92870b9c18a49418b2e0ca4497840d0b9d24fe1de841c927b1824463c5d1118e22b249dc2731273064c0df48ad859a22b249bc387099124d61398256926324c4499c44f0b9d)) (q (ReplayFast.packedGroup 6 0xca021c023008501060118040803701e4015801a80eb1b4c03a400f801e01d2006c00d00e9002e0058074802f1cdc00b471b8e46005a38bc73f002d1c4e39580168e1f1cec00b470b8e86005a384c733002d1b2e38f80168d931c5c00b46b98e1e005a355c72f002d1a7638980168d231c6c00b468f8e4e005a340c70b002d19ae384801680d701ac00b406980d2005a01cc039002d00de01b8016806700cc00b406d80da005a01ac035002d000e33580028c9719ac32546218d56188230fc6b90c3d195e35c86568c931ae432446338d7218ca336c6c90d01194e36586908c7719b432946398d3a1a3a025c6390095188631d804a80071884001461f8c3e000a43cc4bf10f10b662a082d88d7f12e435f4907878a266a46dc609124d232625889f8911314f4483466185e2236a1a4c51511910cc6117898a82d709d444441478be21982054c07b028d007600e80a8803f007c0b540c9805a03220c3c02f030d00fe018834880430084198401b803600fa506c607119924b6014892c8773021c1dc434d80720d321a7c039069d0d4601c8350808700cc02143bb810e0eea1dac08707690ede04383b68177009405d40bd804a02f205fc025017d088e0428222808300cc020414f8106053a43bc03910ed034601a80d0867300a419c40c1804a03020cec037033905f6013817c93cf020c4f349eb804a27aa342c3830d0926d611689b4941718244664a0986e6106a503c3730a51281625484a3029a0ffa501c3730a450e662c383990b1d28061b984b70ac2148a4ffc373074d27964f287e493fb05dc26549fb822a0c424fcc523070613224fbc139054918fe0e582a280c318fc03049f582aa0a8a349c39b0a4518f602586930c7927ce23583e693e3043c249466388521f7230ec4c9065a0d5230dc61b00050846108804b0c3a198a337c6b90cdd27be09a842293db074415149eb8122045c05f415b82b60564151466992fa166a16cc5430a8a018433482d893d3074c15149e7826204540a745178a2e16aa4f2c52d0fc5278e28a85ae93c30dc4291497d92fa1aea45ec273045a0adc45e49d9856e0c324e6c1fd0a4926d60c982569317066412f496d89ee0d0c2cd897907dd250625d896c88a311542298058889f113c228805892570c1c17f825691cf093c12581210179222617280cd04b1218601b88e6907b0bc442346cf8aba0bcc2f346cd8a221342363c2f90bd11a7e39d80748c7f1b1c31f4685863e0de222bc0c307d908fe3128425012a08fc34282fb08761d8c34f84570ede0194033877b0aea119c36785cd0d9a08fc3b3869f0ede150417d868508761d8c23386d90e1621842df84110ea6148c082883c8d9f1dec36788258b7e1d4a367c23f0d0a025434f845700ce01942ba822d0962250222bc06500ce1dac2b884570d4717bc2f2469f92561a16342876f0a22021c04286958c1e163a342c2fb0d0a08fc3b386950a7614f43b583bd00ca013c36c870b13b11a5611f86850d2a1ddc17d84370ec60ef43b386d90e161a8c34f86cf0cee14b44da876b0962209426446a3847e1d9c3ab83430d461352412c5150b2e133c41283fc8d471d9c27987568d2b08fc3b386850eae13cc1a182fb086e1d8c1d883f50e8e025421286950d4613542a085fb0ef51ace112824c8d4713cc1a188888d2b1a7c35186cf0d661a5433b868d06ba0fb406b84928d0b08fc3b38095010e020c0268051084a1d6c22e861109560fdc3a387570686212c3b784f30d0a222644484d492bf18943bd48898a7615042f2877a8d0b019438586a10d461b2c35986850d1a0f341f6809f014a030c3a78889044a09c42d5824f0a2a05cc0ce484b810e02144c54847845a097a343c1d30a51199e36c870b12bd08fe11f850713c2211c3b184b705f6019402786d90e1610944e6877708821d6c26484cb065a0f2c34286cb0d2e199c2af86870ead199e25b84e70cce212a4e6c23f0a0e211c25b82fb012a013402885c708ba0ef42cb85b30ef6157c4e684e493c3021c042854d0b11211e04a823f05f6211c3bd89df887627262d98776929b0dd429148478bf22722343c76f0ef6119c42b466782a6211a11fc4af0a0e199c307823f0eee25343b54667847e1dac4a7876f0a5a1dda11fc76b047e17bc22bc5bb0ef508fe28385ab04e2141c2d5874f0ba2098417d84410eb6109415684c909960cb40b283cb0d0e1a743338457047d27364e6889d064a108a360c5fb0b5919e6360867881e713dc28180f293bb160c29149db810e0214282858e93b312c442549d789621322425c5970a4614941ba884a93ab0b9c2f649d3896205e426749d180c601344e549cf8b2e227636c870b11392736031804d045a272e11881069393157c2f249c7845a165a437c22f10dd27161f384d5138321ac34649a181da1d1a22cc50709cd0bee04a808705f6020c02680511342116425589c10c021dea4e1c6110ee527062de875e937f0cb44d749bd896a21bc4ddc157099d26e630388968d631acc35849b789e624124dac32d0eae13cc4d9c34307620d524d0c9a10ebd26c627e89af8b3626a648883ca8d9b1b34367869510ae1d5a4d1c461131b0d0c42b89a307cd24ae0438085131919962cd84f70ead0bee3af89a905f619921e3c011002a0f1a17dc75f012a013402882fb08d61dec495899d08b5) (q (ReplayFast.packedGroup 6 0x1a3c0e8847900e92bee37788731339120657c826104ca1202266c009000e00142dd8b08804700a40048007000a009c26686ab0046005c57d859b0d8621ac37288891605008e139851300451336014802709992c2e00b8009000e00142968b0994fe12c436c4b0788560f32582c3b10b012b3e0e882aa9557074417982aa90771814555416982d220ea236c46d159d143e28785ae8de71bcc25784ce925300a401384ef09f224a24bcc97907d92c0e53486d8960318242e84aff877a0f8a266c50909992bf6296801695f713bc014802709e224a2454c0a511511b7e15e82a28903120436f4af98b2629fa57bc1fb04452bd614a81d495e711c42f445d38c16174a578c18f05c609720e0c1d10a4901d623d80748047008c01381c095df242422f83ea838308840e048e18c2223824c8c34313212bb61cf842295d70b842fd85e895d31574573c2f70bcd2b9630385ce95c70e742104ae1816e09324e0c3ed1382136256fc2cf05a20162487c5d10b9e132c092890e95bb0a940f382aa95b70bc4151484390861ef256cc763001a002c3764a61896e298256bc27104ad22a6159842b047622a41e64ad58ad217b2569c4b909761b6253ec60f14f9234e1ef83e1024a234a568c00d001e00d2567c33f07cd2b362a684e695970fc444b4ac98c1a2922563c35b0e392b1603f807906be1d52250c3130942163a561c08f01752b0610f858a957f029430c886d90da08ea55ec4fd0b352aee1f589790b3d2ae60f58222956f14b44084ab58a061f52559c3bd086e0f7a558c611112d24960528924955f01fc03e8580955b1c042588a7e94e329c40418087012a12b2555c43b0b9d29fe0138029099d29c6041808709551b5e018802d07d90eae36b875c82870ec442b83ab092210d40a141838306135a354c4671305061e0c385bf0f69061e53f85bf14e22084303818686fb0d0c1aa42b1891604ac24941878b7e2aac3d1881f14721af445387e90562061c3bc870306fa10942e183cb07021aa21bec7a30562061c410877b0ef21c0c38285c30bae22b41be86a8955716fc4108a710c122aaa19ec33d07cd2aae2df881f104216fc3d1881b145a099427f859d0d7a237c3bd87050882175c22083bd055a22b411d8337013e0f8a554c4af0a312a9e1de844107bd2a9619c84ce95470ef45104aa1896e132254fc3ef121219da54ec27d0b5d050e0a186409537181c5384a998a0e16ba547ca8f08352a5e267870b0a512a561e28a938462165a354c63d0a731aa429c4a27891e122c09480a9075e289a088c3b110ae04442484a91845e12fc2cb4a8f82721082546c19b09d92a2e08b809101752a26544859e946700c40158a330e392a26362869b14612a1e0b3823c8343068426d42b184ca167c43682b0830f09940c34a71852224c45384a858e9e002c007800d0d91198e21786629507123c06a83ea950300c41f74a7f852224c2324c00d0d3910ce00686dc803b192400e43ab88660eaa53ec511113129ee10f858e9077059c41d408d811a0faa458c33507b9061e458818694f3119c1f54a778ffa14fc3fd4a7194e229d62df882094e705640ea4a7194e228b24dfc425137d29c62df877b0e0a249a537c22f04621b6a0d5c07900fa06aa36bc6d700ee249a536c4bf03921492158c2b1014e08ea535c00f001600da534c4b1099d299e01e835e94cb12bc28284ca94c70e743424a618a9a139252fc507099120a6196882894bb10c42168636830f09940c346a781b618ec35348d791ae08e252dc7650e5a19021d5c3ab09152966361861d8cf6187252bc32d09910abe49b83b4830f0abc0b4823882a306ac0d48151030d24be49784510b9d295640783b10fa524be25885d103da079c26785250a520cd41cf892e94a7215435d4a518b5609f41fd4a4f814a109c1e64a4d82ca132a525c511099516c614685b0949314442d44a4787460d32522c5071131290e257850709c929061068640947f0efc19a832a947b0ed42c74a3b8b26096251cc2650b3d28de28585aa946b030c12c490d87ea2432324c649009528ce1d8835c946301fc03d8490945f22b42e8475f8ebe003c005800d0d1d000e01080030ce128b62df85c50fed28ae117819c945302a4513c6210ca9289623087a8944716fc2de87ba94432884233846b0fd5288640184610fed02e605c82c70499287e134803d0355287640184290fed286e099814e943308041028162942f065c2764a1583a61492509c39d0a4528462dc85b50f810ee61cb83b8941f16dc2da87ee93f304e4083499b876200f41ae4997874a15d44c5c06f090512060138025049d11f6240807108f925360368069090524c62dc88cf8b661f22439c13d01a11d0e25c84e48e7f21cc3fd40438102010a39dc4b112991cde1f0812307b91cce2db872f8b721eea395c68f08521bb2393c035006e0972391c039006e13b2385c1550e151c7e27f859c8e3710242914717845e08c4365471389620ef419a870f86ea0caa385c1e502f91c2641784b1066e265a380c60b1261005e37c80168dd31ba438d46ef8e021c5a376c6ef0e251b7637e870e8db71c1438546d98dee1c22365c6e50d951b2636f86c88d731b6c35c46ab8de61aaa34ec6dd0d391a4637186908d1f1bb434746d385b6233a03ac6d900e91a0636c86808cd71b5c33540338046) (ReplayFast.packedGroup 6 0x2742236c60b08d9187e1ba841a8aef142441544a58642165a236c46d0b9d0ca61948377078a1a02236c43b05f50f96213875e841f0b242eb415188820bea0a3c959111103c6257820f0eee12c41f2846d0ede03c40a887730ece1dac2cd86c310d6051a236c087010a019403385890b1e17c42bb43e582a21dcc257876709621dac1078777010e0214277859b0d8621ac1f2876f0eae0d0c26a89650a76254c3bd43e582a21dcc257876709de166c361886b09621dac0a3c9910ead03c625787670962083c3bb81510ee6021c042806500ce13c43b7814701e10eb608282a8851324442cd420f841e09b62d9877a8477164c1398258841f26543b785ff133d06f6032806300ce10bc215876308e21d7a0a8c1510ede12c43b5823f030314b4572877682a312c42578511010e021403280670b12163c2fb857681e315dc2c440a3820a1082044c0850106252a030c6650ece1d5c37980c301e213bc284874b0512168c362863900c206f419e406181e213bc37980c30cca1d9c284874b0512168c35d86c30cf61974282876f0eae1c1c041808100ee019403186d500ce022404f808b01da1d1c063803d079e08ec32c84a50c3e2a140c080a3014a01840a8875b041e25c41f28635065a0eb4533423b8cca1d9c07884ef0de6030c284874b0512168c35d81bd04d9022607884ef0de6030c33287670a121d2c14485a30d761af445385050ede1d5c23680f109de1bcc06186650ece14243a582890b461af446f8707010602040328063009a1b54033826d094a2a14543861f0112031411d87470b7a16cc15680ed0ebe1ddc47f80be894b030c45f82db104906061068181035109b637980c30cca1d9c07885090e9609b4144c08301020a22136c7570cca1d9c07885050ede0f3c45285090e9613bc379870700ee168c361865d04da031c01e86430a9208342ee81f7035109b60618083010209b43a3446d894a10944b883cd0eb50f3e484846c81e319943b384af139219943b386f3018603c42cf86c30cba1af446f88a700ca018c03384c909960cb40b28939150a0f3c3ad89a1013e0f6c4b949a180ca018c0338aa713bd0f3e0418081079e027c05289a09273132c0b284c9065a030c07887570106020402888bb02e61d2c28189390eb60ce41e7831d013e03b43a3803d034e05fc2744939866a1a041e080b107be2a9c17d40f18106020407846f38eae19943b3808501021bcc49c8b2d0eb61bcc33287670d7a1aec453890907d6129421283cb165f12bc52b4b2d8de62cbc17d84370ec6119c5964b2f8de61294596c97d0eae19943b38085010224e62cd859f0a06098449c4b2b8b761daa4efc5bd0ebd1bce277806500c6019c2cd86bb12120fac3798a79094a1d7c4ef876292e3109417d84370d521d8a144c26104d20a22252c0870106117c23384a50ec503c613080f112e21d1a332c1bd0cca1aec3ab8b299212251a0dec4670ec6018c032806708d61d7c041845f010e277c252418d831a06f24ecc08501062762593c3330a460e8c1954b2585b62c9408b8834964b09ac126400784b6001c12c4b2390fa1352590c2c10ba12c7e2fa8b1d8ad62b9a58dc5fb11952c5e30482210b1d2b8e1de8ae3127d2c5604c88728d731d1c006800f00161ae21d7c3af085a2bea586c59504ae096c09d80d095bf0c6c1f34005800a2b7a568c00515a1231e00288c6921f001448748d3800a234a535c00514d523c600288f0925f0014497406b800a01aa4a6c005129901a60028068806b001401a4727800a1c9a036c00500d900de00280368073001401c4723800a1c8a228c00508a1113e002844e91cf0014473493d800a24f2493c005124d22b600288ac91b7001446d4851800a214202cc00500b128be092811b054d112e51786dd162a005c5868b1708961bb42cd86c50d361104347842508c2215c3654a2f962e1a0422980050c0e28ba58bc5cf162e175a58cc38306ed2bd60f38af4961b00142c98037007213bc2788b0c962f001417f83070e4d2c56002868112792c4e08c8106962307740f74b0f83ca0752586c4e90d55247e0028037006a09ac48f411d823a0c4a585c11f029d2c261648b00960712dc2764701800a1c0257dc46709152be613982db13692b2e1738a7f84e609724e6c611159524a625b8563038123e62af85e691db04d406847058a1a23aa37ec3430df311841f346f7833a08144e6458586220c342c286148de711ac1f546e58b9226ba371c46107d51b362fd85aa890310bc1e540e38c0e16aa014c41b004f0e9429140258aca11e42f640238bda160c2f4400984be09d406840058052009c26880230dfa001428a8009004a283417381870dc5001e101819c800b002401186fd15f2001c00282770c0e095c12c88ed0b5a16ac283819d00de07e418a80e301a10026003800500121bbc58580230dfa00a401386cc804b2be4012802704e2093a011c029004e008c379407584ea053418640238012001c00280230d3a1204494859d0d8621ac03a84d506861b9203ac0750df200a401384cf0a7612c437b854b0e0a13362ff88f880eb0024003800500461a74240871f0d8621ac4948af9099a1c14173807509ae05fc12b825f04ea29fc25886f70b6a2bea03ac4cd0e0a0b9c0048007000a14ec29e85ed0bce1b642fa84b10dde16e42db86910a4a)))) (q (q (ReplayFast.packedGroup 6 0x5f4145830c8113013419081a88103005403b8063009a03c4032804f00ce212c040882f0aea141c2d584cb0506232c0be408180ee2cac3bd40778c4a018e026832d018a1d8c033877300c61d3c03b80810eee039419a866701121dbc1d884fd0a5a1dac07986c30cf60d541a187670abe21740a8c3bd0e110226031874f01021ddc03b8087010a17fc2c580890a9e2842072c0c50ec61dcc040877700ee0134196875b085e03943b785ff0b1a26ba072c0810eee03143b1875b085e1dcc026832d1361020603b80810ee501de3bd80630e9e01dc3b781510c1203920a8c9c90ef501de3b980c50ec6018c3a783b1157a1b1434d8077041e272203bc0c50ec6109457d40638ee608dc0318777010205443b78077157905463bb8087010a18242c78513030e23343a940778eee02043bd804d01e201940278051165601dc29d85410a4a20bc3b3833902a2175c15e875303aa06340c34077818a1d8c27e804d065a1b0c33d83b106be1b1434d86bb114a1ac43bb80810ef61c1c03b858108ce0f3c4be85dd0922044406b81f5025a1912040c04d065a250c43a842502a2167c4d4875a80c71dcc043808504da018c3b785ff1145018e27e804d065a1b9442c875a80c303c4033801502a60d34274404d809a03c4264404d81e213bc0308773047e144428a85070ede1d2c3b38343009a133c0b9808100c60f9a04ac2430b2d018e11f8081068603143b183b100ca018c02780670d1a1a2c484867b10d61a641ae8991012a215c01e876b03aa1d1c1138901050e0cf41f24081818a1d8c032806300ce117c230875f067a190a026c0610ee603c426784ef0a221dbc28a85070ece0d0c078870b009a21f44c8876b0a4a14ec26a404d818a1d8c2838767068613bc288876f0a2a1d2c033806500c60ff4027817d00221c2c1d880f101060204026867706ba00f43a380950d4a18e41f383ed08c2030c3af8597077a02fc07585a701d90256062876306860ec433b835d0d5a03c44c8876b0a4a14ec0d0858080c303142778599012a1424282876f036e17c43b583290ef601841fc840112e2189c1fe837a8c4f05cc05b83e307820efc340432981e20194027806700a2157c29285230e1605540ea8227065224022f8c1650e96019403180670be22a141328a390d7a237c2dd877b0a5a1ddc2fa88d68be303143b1806500c6019c0b9852d0eee166c362869b0b761dec2f88461129e1d7a2f8c0c50ec6215c2128626836f03c4267409581e2133c0628763012a166428c876709de05e40d981b70b361aec2f886d10ef6119c59446d1810a020c027804d12860b9c236889c8be313bc3b3809500ce019403185990a3205e4542859b0d7a237c0db81b302ca252c3bd846d0ea621fc4b0877688db08b41788256812b144c3b384ef01e20194031806708da252c3bd86d1150a168435e88df099e05941fe870b11721ddc2f88967012a248a45cc87f0ea62b6c15688b88da31d9c06287630a2611b4078806500c6019c2678173129e1d7c2308b290da1253e078833d134d252e062876308ce168c49ccb290d7511b63a580f100ca0984132874f044a11b4267875302e6067412b82e70b7e1dea479c013020d2276169830c831b1424042808102de063242cc06500c6019c2da85b70b721dac3af8753077a261a36ac5fb12191afe0c582568d43004405f4089856e0222313c5f511e50f961f2875a8c370b9c49a4485857a175a236c26b0d410dee078806500c6019c2de8597077a1d7a19fc22515ad0cf61e283c30d010bee13d89e2837b0ef44e341a981e2165a0b3c1d5018f15d429240c5818a180449c40c585f611b43bb8087010612a4062847104d903160de875b14e20fc43b9875707e61d1c043808305f612a422f870700ee019403186d500ce121442c876f0c4e13f436186bb0cba24241f5894707ce0cf406180c7018a1d9c19f837b02fe064c3a58269007a069c0d4820d11de20c454281670c350dee0de875b14e2021c04182fb0952019c031848507e61d1c22f83f10ee621643b786270d7624241f3833b0eae251c3b383eb018603c402884ed0bc6157c12f837b0b2a1afc44e4859837a1d6c538806300ce021c04182fb095212141f887730eae117c2c6859b0d76242442c42fb837a1d6c21b82fa8b1b021c042858c927324e43bd41bd88da1ddc0de826c8d430b6c4ec40f3810a02042cd84ef01e506f630081bc8ccb0964515825c837b199423687770106020453883f70ee61d5c0de86a10ede13f429689b10b361dac19686bd0d76229c48483cd013e252c3b3834307da030c07580f10992133c0db8518929711b43bb806500c6019c2af85e508e216dc3af46a1810e02144a88087010a1a842c541bd88da1ddc0438083084a06f425446a18cca29c43ab8343129e13bc1fb8773010e020c040853b138a135422f86a10d4a21ac25488a70c721b0c21283ed0b420f340618261013e03aa332c9390ef619944a589530ee625ec2cf49539272257a4a5c66512721dec4a5845f1245252e35d89090d7a229c49c877b0cca1d1c043808307d6030c4a584a9084a25fa4a5c8a712721dec3a3846d0eee06f44bf493988da272242cc94713b61d9a415c159055520961e185968ccb270c2cc83c90c0219943bd46f3878a2162332c3ff00c1196652b83ca8c8703c420e8597044e) (q (ReplayFast.packedGroup 6 0x2cfe08b810683b32cfc0ec496589de14544b24b3f877a21ba4b2c1870f6e1f243df87c10f7a0d0c3a58964809f0ec402741d9802a07641b28338848714b440e41d9898e12d416d8071002a00441738b5d03b22a9402a8107083e11bc1d2852315ca1444498824283b30b6c03984c7096a2cfc5b183a50a4607625b4c8ad0bad2d9e4cf8b6584d6092a0ecc22f002a0ce41ea81d896c701c400a801116c3107c5afc10700aa0ce25aec22f098e12d403980151402066419c81d982c6015c0ec4b3f80e20b6c17384b5002a004419684ef11460ce402a8057020e107c23783a5167e2d645a84b5b88f2107a5acc5b316af16ec4094b5585022b825a9c5fd09452d4640f88210fd22d2440142438fb2206441088131002202c3a58242969f201c1a187d4969b16cc2da881492df12d44b74ab7956e205a5a5c80309021fa25a4c42f135d0f9610783e5074d2d1e25d85968da31ecc36887ae89c7138c0b14b45858601625a1c38706712d06296858c967f01641b68522967b04ec09a82aa8c3f015402b82d284ff0f0c30f425382f209fc1294a2b801a28aa59dc21716730b8c18a4b37844214340df4b3590a20b2c223843b0da60b6c081830f062609d40a74b33877a2b8c3428420938b27141284b31839214a2596c38b133d2cae2af85ec9653164c1274b2782f214242654b17821e0cf2587c4af0a12139a581c23115fb08bc2254af5952a01a21d4c139045a0aac1d481e703ad2bc63cb84ff0ff92b6e3e0852d0f852b5601b825e95a708bc0344ad183fa097a55fc52d10152ab602081b8954f0bdc17c800e950f063c12e40e187c603841ee4a7385f2033c12f4a7185f229ae066825c94b709e402180ec947f289c51f4a578ada13a22bbc4af0aed291e16d82a4947f04fc1d282071457002c00786da944f0e9409f82070019287e2b185610cb1285e296879a942715542ff85ea93ef0dd43ad49db95fa1b624ecc5650bd9274602c833707b9273e0cd82f704ad27260bd84ce8e8f11cc3a349c5845608a436d49c383f2088a0b0c5270a4605840ea49b184ea23624d0c50d162d25e64bc859a933f0b1c1628058932b109c424497f92fe10724c3c3bd127e25fe20d80fd06da016231fc2c10c7d25ee13d85ae92e7170c2e087ba92e30bdc37849678c0e231a4b0c4e7148e13a24afc173049d073e0e7800c92b317d446349538bae0bfc2e7495182b207640398a19069a13b246bc56b0bcd0f560cc818b0a310b461ea82cf05a2235a1eac59504a20f542eb494f85da00324a5c2bb057201624a1c2c30582016246bc59111ad24f6267815304bd24be2e882c108a1249e2c885690bda0e84276490f88ea2b5247bc2db04ad23c60848059026e0b04026c1c7054500160268004918f013446348ed809a2ab246dc04d121d234e02688d291af013447848cd809a24ba006c04d0019002e026800a801f01340074451809a1142227c04d089d232e026893c917301344934701809a1c02456c04d1159228e02688da90a301344284041809a010243bc04d10ed01660268058913b17d44664889809a021c005800f001a00e42754861809a110c21f805890b312cc25a86dc8867013400784328d3f013423c847b0d3d212e2f3856d04bd129e25384ab07120eda324c04d001e19222b7c04d04b613a42b784e68ef714b4402477785e60a8c10085ec875304fc4fb434186820ea41ae4449809a112422680588ee71dac1e283c30edf1bbc2d986da8ed71dac41085b70fed1dae2d985bd0fe91d9e40c85b310351d8e3f985bd103d1d6e2948523040207523abc04d001a002c00786908ea7148c29384bf03fe07523a7c04d0c0e249a3a5c6a50c72119c4a34371802a0dc40eb4747809a0db402c843d01ee1072384c16f14311c1e00980d08de315ac2f646d18a5a1eb2356c55b0bc90c5e10f83168d2b066c273468784ee095a340c38506f1199e211841b0236041a331c05308b91966026800b15a1191633187df08561faa321c18f04ad189e0ff85248c4b04f42b645a385ee168a2f8c5650bc9168e2b385e68b1b0134006800f00161bba2b7c13b10ed15b61028087809a021a1fec037006a097a1b1c19f06c50fb61338abe868b12f41a243e58ada01cc2b7437b9462289a1b1c5db030d0d161b18b26828f13dc0a3433d80f61912194c6f114b50a1e1d28a1284db140c50f424389e6264211fc4bb142d083e25f868683eb157c58141b784e62bc20d4c22d15b506862598a3e831b07f4539418182be2bd20aac155161d054625b8ad281e72014296880681e30134006800b001e1aaa072c09711d90316026800b001e00343914089809a2182043c00d14d5021621789a90b45020e0be84ce81030af42ea404d809a1d5a03bc165065a1342033c34509a90196217865880c700440b988e680c30d0c1aa8b230ced01461198596809f13f4444834311ed01360318087010a01342888694809b018c11f876f009a06043b5404d810201dc0788065009e019c0308575009a14940af8681046a0752026c04d00ee0204028833900ce0194030857501e2019c0a8859680c3013402880810672018c0788507099601841e089ce80c3141c0308680810301dc031804d01e202140418065009e019c00a831f0102022430786070ede1ddc296876b105e14a42ba81d515ea141c113829b0996) (ReplayFast.packedGroup 6 0x267c112826b0706095c27085228c3f187c19c8717877a1c5c2cb45338982076428c87270c3e0ce41de8597045e14ca4fdc2730016063c0db821701962ab24a8c6c908e62f9c20e4727933e0b1411283830a521d6c0ac89348e2f29bc1178bbe8d930dcc237841a8d3b15b412e4689883a108423c8684803322e400c42038bda2f6c20f41e183c2160200cc1d9003211ec0ca82030d1216541de84c103b22e6c5f785288d13006426082b395a6165a101c47b00de01c426384c10d0a106c2ca83bd078a17b4034857109c20ce40b1805712a1065623d801d83b2008a00cc1d9032a0ef400c84710836007415982028cd7002c07d8be100b1080e2388bdc803b11c42fe8bf70a9e17aa00cc01d032a0ef400c883709820764277859704060acc2ef8b8317ae2f7c28c8533846214c6139872685670ef441b85ed165615b42b385190cb229fa101c8f90bd2179c29d856700161a7c00680f10d121b2a00ec0190a9e07645ff4019832a0ef459980190039043608c89fa803b13042cb809b0039022e2ef8312803b08bc5c84019832a0ef45998b3f07be0f2426081d90406117c20080d30a26141427785971396026c08689a7045e006438b86c90dde1aac348866b0dba1a7436c896d0566099443685330a62022c00e4203877a2f720cac4c7098207640ca847117f216541e285ed17fa2d7c20f839f0ada196412f419583b20cb42778bf9078a06540128b490ace2f5c1014b498866003456c858d16921ba20cac3c5065a13bc5b0845f08f2300455b8bb10b36003435d890907d6030c2ca819504bd300619684ef08f22ec4006855d17ff17fc2f34b61878a17b45ed8b6097fb165450c8202823b048408e4bf989822fe441b8bfa946328c43b04bfb97362eb45f5800c97f3076419684ef13fe2f7423c86850842026c1178bb188f22ec43774bf78d0a2f6c23c85ea97eb031411f872290db21b42ce4bf3811e00d25f8c42f0ff12fbe5ea841e97db041c0e783a5083d2fae29182010a51059e006816697d3063c10449558fce1ecc4aa878a97cf01bc2ba8bd097cb01bc2ba4be38b721f0a5f0c567038a1492569c23115a52f7e59584b7140223e423d85df03ea14940fe80c497bb17b420d8bdb873e1a125ecc26104b92f5e25f81cf0a492cc625f8b3097a303dc0808bd100b12f5609a810104be05640344bd388362f342104bd194da01a25e7c25904ae00d40ca8658979b04e459f4bcb8436162a5e4c00b020d2f1e5e385410a7e20125e3c8070a96203a5e2c323138d2f0e0e5852897830c8c5d24b21845a27fe2608596853f11e42b289fe83b30b6c0ec42878c4e072c292852906e615d212acb2110a107660ec84c1053e189c1438254977f08c4149c5bf0d210a1e1498287027e003a12ac1d904aa0ef44964a0996ba26bc5cc4a0787ae24b212ac2e7053e130426381d9125a0f6c22088610c4e269c5de8a09140e09cc10e85970462095401981b8977b061c49887c6976f16e43e242938786004c1ba829292a71f2c3ef88570fc90a7e14f85c2887b10f402c429f976e0a7c4a94adb8b722b6a5ddcb6717652ec60358bb092a707645db80130786254a5dcc9af0fcd2ede0ec8bb708822dca5dbc92d03b12ece5cc8187175f26bc3dc4b67844a2d9a5aec7b90b7e1fa245cc5f511712a9e29686d8940f072400684bf140d2826548813b026e01a4118809c92a70c7c149429f88f22a9a14dc7e7135e2072149c423023604dc08341d983b2254c50484c10c4e0a4c14f833516ba0a6c5d78ba70edd0a6e1de8baf0bc6149414d8596975f0ef449f829d12010a4e2eb82c105860a4c02c83830a510a7e5d7813f1412254c260862717662e6c14f83a5147e2ed62d9858c975f254c5048b9b175d2ece1788a08853f148c2938591053e10825d7c41b083e164414f852894132ebc19b8b69175e0cd40ec8b5d12a613043138a09050e002c5d987569413189c49f8a09020e1a4408c85d7176716e43774baf92a6130431381d9175e04fc143800f17592ec60058433001e1ba42388b4915b12ebe4a984c103b209fc5d64a09878a28240054bad97360ce402b875a9757276c2c6495385b6254a5d4c6f3170a106a5d3c00b073a028a5d2c22d1049028e1e280a292a7254c5b94ba3902a1f6c40d814710192e864cf898f8456263a5cfcb8910412e762b980c497370e0c18f833897331f145cbc5bf103d2e564cf825095272a4c0354b9394ea1f1a5c8c9db0ddd2e3e1e183c5171b1bbc37486ed16921b725c5c1870f912e2640a8b878a5a206a5c2c685063e01b25c1c31d06992e061c383b496ff00d40034b7d844a24825bdc47908362de61e183c500d92dde58985d68b87170c5bac5bf0b761f022e1c7c90b86205259fc091167d2dce5088b6b8f8e170c4094ab7956e2072101c3c3078a01aa0ecc1d904062d7400681ff011212d42638b6a96e31f64409880b028e20625aec13f026e24fa101c1d9002a2d7425a84c704060034081813f083e1a141b68338840708cc1018b6f839a058a5b6c2f305ea00325accb4d16b12d7626081d9098e2d74342862705ca00325b1c9310b7e1f1a313c2070c4d2d765ae8b63027e003404481ff16d708bc0b14b63883e03dc006808903fe058c2ca841a96b32d644104b5d96ba04fc09b841e96bb00440068089020e07fc210859502c5))) (q (ReplayFast.packedGroup 6 0x43608689f883b71444045c075063e0f0c20d8075063e0f0c0098481011610845478b768117120403a8323063e07641ff858b0d9e0f0c18f8a8f08f2003c00a8013084227e402981db022a2c4c0458323063a128c28c408b89c6085c04546cf8b1611c423c8b8100ea0f0c18f8a8f070f0e1c007461f84322fa22c5c075063e0c8c1ff8b5889c7085c18681b50411128e2b58a8c852f0a5c2cb449983f207ba187c7e5061e26ba240cbc100e910561cb83a50b150ffe1e18a8f00520e9e5f5800e853317dc3674295846627a2063c299082e0f9401480c70556072c0e8805902421dbc1d38ba6818f08d414a806b018d0ff63608417054a08d43b7429988420a6429443e584662b021d3c13d013906260c48208870f15742ff8bca86fb00d401b8bd88447040c1554203846a165a0cac4bb00a101d600c80751641056e119814880eb0ef41e28595003207645cd8075041e0ff203ac0750032283403a850703b2056c5ac8511098e16542c885fb0bd2179c23c8a190ae1056e1e2859507f90526035806d00d22e7203ac3c50b2a07641fe81490a12141400c83bd032a2e6c1fc89c50672015c1ff8b43098e0f140ec820f02b62544039846f0446080c03a4149878a16540ec83fd0032131c0ca83bd16862e6c1fc89c50b2a16440a484990c2628120a4c3bd173600641a781d90a32286c237814907c906561e2859503b20ff40ca8ae5077a2e6c263801903b2083c0ad8b58861f0df43f24203840616542c8841f074e0a6427142038b2a164427083a502c60a6420f415b8b2a1644101830f02b6249c4c5430f8b2a164442282ab02c6105427085ec832b131c1e2859503b206541fe8019077a2e6c4e28339070e16542c8830f0c2628142378a06861f0ef45cd8019138a0ce41c3834f0a32286c23784a30c020f920cacae5078a0ef419684ef171a0ef45728b9b00320cb4277820f061e2d6457283bd173616540ca430f956e166c35e86c3114e19ec30f89b3061e1f843f281470f950c3e2cd86bd114e26bc240837d061e051c3e74a939526005a50dc5950b22286a572c4850031013602c82b900992b060e982aa893311bc24c8a069527051c36c4a1b801a06244c54a11885e1f8a101c10308f6080a503c00d131628640fc858a93df105415549c5820611cc20f4845853207341018b5b1089254626384c1170625424c5cb6f001925465fa8bfd1739211623d800c832b0ce41c38951032a130400c80a303b20cb42cb84ef171e008c23c8415108a2d224a8c47116a51c9e35e88a70a5a187a38bc20f00da1b062918beb0ae91aa6039898a8b4b066c12b405597e6001a00cc0190982015435483bd0882256c2cb85a507be024c57e46a980aa00644968ae48c2b0ef45e98b330d0a14ce0388b3e80ab015426087170032141c28884c100aa24b42998b7280ab0064283805481db09dc3604055803201541de81d90982165c2fd88970bf6281c2d3861501da043421046158b4a169c2f485e717ee11ec23c85670b09015600c81d90982131c2888aa5125a2e6c02a80ed0b2e17ec2f485e708f611e45fe8bfb0ae10df640c842f0ff90c3e5f8880a81db16542108a8f139501862fc8af28033006403084411259018600c838b098e0184284892d07b603b430a80ed00c2141400c892d086e0f6c284838b084a131c187818717161edc3de86a90f850c3e5d0899f172a271411486ed0d961aa400b40ed80c2141400c84c103b20c3c55b81d90032281c03084c1125a0c3c2778505077a10dc1ed8509084a166c36186c50cf61a6c56d8043065a1e8440c88010fb2215c1d8845f14ce124c2f686f10f1605042b48bdb0b1a27bc076430f9656157c38d406186fa00641c584c700c2144c18746158f8a061c5d08b9504521b72187cb67177901861be8019065a13bc1878809103e205c2a0892d0fae10dc3ff83b100c21f5a187c37d003213040ec832d09de24b428c8861086e18542cd86c3043a19ec43589b3142209cc187437d93f6076400c872712a2218422184c109de0df42cd86c310d62a4c29d8a1b14222ab640589050fb1286e10f85ff0626286c1874a938bfe2b042f583971701286e13a8a1b12450df6393832d09de166c361867b10d626cc5f18a6f0afa16e43db837d0f7d28460f38a6f0a76149450849b39016206440089b30fb129be2dc87b7120a1efa4a8c32d09de25444fdcbb7103925462128baf0b722ee2393c1d908e2052630085e8803300642e1872702911ad65818596829300640a485d709821ad42898533066e22b235ac8a30a3105260a48b728c3f204c3fd84810fc51616043865904b90e0e2df87c28567025c01a41cf8cfa1ad20e2c7c70f7a10bc3dc415f9746207a0a4c4c102be0ef401483370032052428984c7038a2d9c0c381cf0eae2f5c54941cf8aa61d5c2dc858c838b13040af83bd0565057e0a484c103b22e6c5d685230a5205642a881cf02be2f5430f825e80530dcc0144167838a084c0f741498706006426384c103b21c9c28c853304e60ef419b89510c2a16141878217043a0164086814915c6059a4a8c5190d9225444fd8531045e0f540e781628e4f006426081d90e2e28045cd8bad17f614a4117833117aa187e09e841e804f0dcc013453397360ce45d685230a522fac02a801117da01c42ba4383803213040ec85330c3e) (q (ReplayFast.packedGroup 6 0x210a24cc4bd0e1d0dee0e5805881e703cc40540c786f6126400e87670962031c26787270e2e2e2a393c76f0e4d0dee24c801d018e1d9c25884cf06f61c5c3e28773030d0dee00e84990ece12c426780c706f61c5e0b781770eb621441b68b6886f7007424c87670962133c38b80c709de1c043b9870b0a520db45b4842510a211040ef859b07062d7435e86bb0d8a061c45389090d361b843d287bd079a25142338a79014e0dea3b9c2c90e4d1dbe0f684b102e600141b6875a8ecf031c2e1472782f621442eb47179146126624c8821018e1b3e2dc87c88d5b032c01a4055844a133c12784b3096a0152263c4b1134d12660638b6288270994134877e87fb252c1d6c22d148d0c3e430893e85830c3c5bd425588f21ab20ecc3430fb1058e12a85ce818f058c063848510a20b0416d859303b2131a143c2ef129d058e0638019099e058c0bb828682c7058c28c428790a212120b1c8a3018d04ee11a83ac818f006424c8b5909620ff4143816308261b6c1e2813b004e031c313813f1455104e1e18726850f0a1c01380c70c4e04fc21943fd896208cc10781d30d9e0db41b9852502e201642ba80fd0c4e0f92143c28707860f1436e42878e4e04ec36e416396b212c424c8163004e031c313813f1769031e01386c106ea105c209840906da0f9406383fc82c72d642588499003213bc4b186c310d61d9c2d9880b0a82135c0bf816307860f143b9871703a60dcc20c876e82c712c4393813b0e2e1bbc1b683730466074c14381628edf0f9429286270ae90a1e0b8852512fe01642ba8627145d04ee11a81050cc61bcc21182870c4e0db41b980590276002a393c3750656148c1d186c08d9f083c0e9816306e6149410285748d530f0c20e841b01fa0da402c4663820a1bcc56e82a50846218421e8125070a1172263c4b50966164c253c07515a9126600c851316b2126425883b7038228ac25384b1076e0704515810305de0f94045c4cf0e16022c0be449996b212c40e083b70a26006424c8433098e129e11384cf02e6198a09dc13b094d131e25883b7038210cc26781030e1620fc263817d05de0f92263c1ed02e20aa411a86dc8867002c219449996b212c400c8499099e05cc11384c70cc724042c5c3c3078a01a2263c4b103820edc5da44a78246027224ccb590a26006427784b10b36133c38585250a761b0c43585b31559125e517845c8383154c0e044958c4e27b221ec43908790ede1b985510a450cfe49c859a86670f741f180b708010c8e56e8860861f0dbc036429b86de003a0ecc105054904c602b8662811707b41534075896612d401a4019803a141c098808b03b217a42fa81d9003a022c0988b2b0bda2f6c2b485e900461bc403a8425065a13bc14d8019066a1804187429b8716241c0f3892d077a108c4ff810304662eaa0f3c3c3001e040c2114131811601d40ec84c102620ef443083350032079c208833f03960c8a0f3c0750262007419a8019077a130443085050116108c5e1810502b627fa098c4c100ea0e2c212832d09de0ce45d28a08803b04c43a7801c826301d41c5808b06660edc00c83c3063e0074288801303b2108c08d810700b2117403881310c22129c2d3831103d60c5200ec01d11720edc00c801300ea0074223831f0786022c211810700de01c44288015098e13041c588a3115a1464360821d162100761db8019063e0f0c0098333011601d41c581d90846046c083805908ba01c403781310536007424a883f03ce078c3008312892b15c42f6401d8116007414dc3b700ea0ccc212832d09de24c414d443b8c02248a1dbc4c709820ccc03a838b174a2a921c3c54f105d0cfe211810d15ba08d45c24333877a0cca191c8610a5210441db41dd83ce14a208ac94b054d022e045874f0229076e3db87bd131a1efa08ac07507160764045832300c2045422e8125023e014c0ee851503b50cce19a8b2100310c8e0ee808b00ea1024203838b03b213042838323132e1aa4291833306722f1419f433380ea102c0ec833510c200640868add046a2532191c08b00ea125424b889683bb1444045c58b00ea0e1c21d8851022a0ccc0458323063a117c21281d9065a13bc26381dd08f211ec00786cf0ad6235c27685cd03fa1262367c6cf0ffe202440b898d0fad1b3e4d787e50fc61f2c3ef804f0fc10776199858b00ea0e1c21d86a9065a07641c5808b002a045436781dd098e2144203842509de22b40f7821d0a32213c5d946cf90a2102c1db458b91460e1a256c2c110bd0e1e08a833300ea109419684ef095a0e1c187cab717720c3c393859a870f12b4199808b16b211e423d8b81070d12b6199847116b112062058861076f08b456e433381160c8c00a807508120e2c212832d09de20fc0138beb09c6003c23d811506661d6c0aa805303ce11741db86c1065a13bc2848bba876f27742e8433388f610940e5885116a216cc14d4115866a022a086c233038e0aaa045c075003208b420389fe80eb01d41e1831f083601d418f832307fe022c0ec8481021a04520edc5fb06262bdc2f3410d87861a2400985fb04ee043208ac48103b601d418f832307fe022c0ec858b00e601bc241858b063e0f0c009833300e60edc210861113f2043408a85a70959162e271833f802a1454283819d067e2592271c46f08e6003a251ca110ff5) (ReplayFast.packedGroup 6 0x21440e582a6936b09ec4da4b8189d215b42724b7d895e0d345be84ca87370e7c1cd84e493f71bcc20d83c313f6246a5bfc4e7074613a25bec9fb09d12de62118105053a2de42cb464384f6190a4edc00b13b52dee25984b500d52de625984b500d923d611a88f4838312c40e041cd8de607340e186a900d52dde2588bc296df2f0c21e44a780a208b44e384b3094d2d9e0f381030cc60f9403441e780de01c40f341638c0a058a5b1c2e10bd12d8610d85868a2f1bd439887690c810a2e145860f0a2d014625a805083ff07fc1544b5f969200e2340c4230d021072321c22d05da190a1c6c5d7071a250a5adc17709a12d4e1b4894296a327f44284b49863a132224ac1ed09290a9e1538bc29623183c44c4b0586e62de4210481794fa16640e28b11160a17ec40b82e10bce17a423c856d04ee11b2588c74f16b22c162cc81c509620b6c1168277104a2a5446c87cf006927a64f487fc955705ec26546db81461b6a543c4cf0032132a153c411054d29e62798b0494df2de44e349e993d2200241ec0870cb220f251fcadd03ad27fe116825693370d0c4cd49e98a5a1fec2588997140e27a444b49f78a22275a4f4c2f513d1265e4cb8235020a2aaa4f4c10307ca01bc23d89f703cf0dd40f349978ace07444cb84bd06ea14aa412c4bd104926ce28888c080cb229c03249658bfe259412a869f13fe2d224b2c5ff13d1034611880d084e312c41388a7914dd07160e28964907709e454341c596220714238883b0f921d3c51f483b838a20ec58881c508e22d420edca7d0f8507165888a7d08be26cc3a787c3038a076a4d9c9b30e9e2d462dc8a74936711ec23c8a7d13661f0c3ab85fb05d2179c2b3874f0f8214b43e349b388f611e43a785fb0b7216344d985e70ace2dca2c2c2e70b092d262ae85e6968b002c007800d0d952c962dc881c93d327a42f44b11962225964b287c48863029c21883cc92cb16e440e88b9172d13062838964821700440854055898201520adc23502b50ea609f83a8898715e42614a73846229ca15fc2bf164923364ad88cc91e3157c2fc85e5096e11d42f3813f0c4e0312085c8f102150156257805482b7164c0ad43a980de0ea21b1c23706c528161728a048c2b0f6c30a4a5b94b603ba4bac42712e9265e2b38996943711dc50d44c389a6130a59dc27316751c2625a8708964b0894592493f8bfe24fa56cc4b515b12d0e1358b7c92bf08a44af437180e60dc251fc5db16c5178e2f18a3e96330c7c58c4545870200820c2c545030a135a588cb430c0e2c425a1c24311312cd62c7839907692c4e30888c09623090c44c85fb1726090c44c85fb12612c3634284c894df08944d388bb078a0f0c53784ca8d6f18b435b48e797d6055429445b18b2e055c26541178c220fdc2d840bd844a0f141e18b0d13f6239a048c091022e02f21c4c3890b1d2b5600983c515aa108a121cb110e9e090a588c24314122bf2581c6af0b012bf64988b92839f073c1ae4af380e22f92261cbc70a7a205202ac4c300a92b5e112806f05ca067456b4ae5877a10dc1f883dc94f314541388a789327264c4e44a79844a007425889a700aa0f141e18a6f82e62dfa031c22900c528262fd892293f7054c01b4951877a10dc1f8801907b9205e52389508487008c504881713f62044537824293f70074504802313f6146425884cf142205bc42888430dba1d6c1e2836d14f127ee50489fa881b21442068b3093ff0ba44ff4ad982e2133a56ac39f06f126463df87c30f6e26443e04ac1879a1ee2556c2f70bd9041e038801306de041c2114a798bae10740f6811900b128265048a6f9172031a523c07100de15c2517c7bf0f861edc0a387c0943718043634747887a1d1c20d4a1583ca20fa504c4ef0b361b0c4358a090a762ab4277859b0d8621ac29d84ef14dd28460bb8a689413275406349938b26264a335cbd70cd601aa503c565140528161398ad304ad26ce17489b293db0874186473786da2f42011c9ed018e008c34f855d0bfe27a42f3402393da031c39b8022927f157417485ea804724fc01189ff85f210ca49fc2f700451cde063893f04a902d639b8aff016a10024fbc2f500d2198e1e28662876f12c41db49ed818e27dc23d847909de166c361886b099a14ec2ae800b01e2003400789ec93ef031c01180c7127e13bc2cd86c310d60be417b89f693f30e1421149f784aa179400580f1001a003c29d89ed920a1b2a49fc5ff018d04de49f8aff026e2cfa191c235064527a617c82f704aa10ca4eec5ff1245271629d84cc908b1d9442287548647102c19144a38946204a4b5cbc9001e25aa4d9c2f90b19265e3eb806a93170ef420e8b3f07c5261e178899887ff12f41ba83fe92a30bac23d85ea929f153c266449987861262158c5450afa0ac4418494d8396253441f86da929b072c09d4939820a01b22bac39f0ae90eb615b83ac924f0bbc15548d784660aa20ffc1ff0549225e0078ad890bf01fc03d84928d7f08bc35f484580fe01e41a1835c8e2f252c38b4843802a12f44fb482f8b721ef20b6c16d039207ba404c36d041d1f86428821f16691f5e25f8a148f9f083c14a87cb86da252a331c2350cc51dfe43089868ee7067412e476f92960b6c11687168c93002c32447678e2e18fc5a24727800a175a38bc2a5054603f41bd470f8b7e))))) (q (q (q (ReplayFast.packedGroup 6 0x59455b859b0d7a1b0c36288df0d621a6c56d86ff0eea1cf440c88010fb2204c3d087b310ae0ec42978265047a08e423285810226290205dc019077a12bc2cb811d0116018420d841d013604dc4c58aff07ba17b407b84e1137601a41b4805906260fcc4e480ba862710040748a70858304dc2f6429d8be6256a08ec11d0a0a046a0abc5ff1639046e2578915066a046a08ec06108be11c408e84250882022c55b813b95b6206440089830fb1047623c847b02760474101800b002e1b640ab84af0539055e23c847b0bbe055a08ec4af0ad611e423d808b077a165c160834d023a2fd2160c3bd066a2bfc546832517a50476049809b0239022e04584b70abe265c14e8a0316560bd4062429d88f211ec062422789721c8c007408b86261414045419585e60c8c035408b86260ef418e8195095e01442848597046a0a7422088630ad22e441de8597044e014419a800f05ea040c045429d877a165c1138235032a2ea420d841d15fe0f741608871020603f414e80bb001e0de406280e901ce015c57b830c887308cc225431d877a11e423d813b095e165c11a831d0406112c5d5431d895e0ef42cb8227046a0184189850908e211ec23c813b05e601ac18e833515fe0f7420080e901ce020c1d0c2b904260c321b7c5d716a60e3218ec861087e102c0e1811486270ef448a84af066a0144189859682c712e40b14313846a125a14cc8110ff6260c3e9411b88f211ec08d42978bee28da12ac4af14bd08fe072825e840711e423d800e82b70ef423c856506e6280c21184bd1271055e4ad8b40823b0ef43448afe80c317ec03084791245018608e80610b26056c2fd800b05d2179c2b68686823b056c2fd83bd040611e4575811c80c3056c2fd83bd0b2e08fc008823300c2003423c811d8bca0e7c33340618bf6056c11f83bd0b2e055c11480110daa0ba403085e703f6047414b84ca823b047405d423f877a165c0ad85fb047e026c12a829908f22b8c2f2843f15a90a661de85fb02b608fc2cb809b04aa024c00986d500161a0417484710bce07ec14b85a909920f5c5994297877a00641f183e11616262212ac5a3001611e4468423f82b60ef4101847900da0dbc575866684071b54101420589ea266a101c15b0bf6282417382770bce21cc34e41f985ce09dc33241978bf622620adc5fb08f61b1a08dc34d170100de01c803700d6125c27584b70ae5041e211841b0236041a044c149011211ec57540898292205c044850b0bee0a6412a85551111022640b8507011104ee00a800d069a15ac11f40898292022423c881702b604ec00582f311ea12bc101415b897608cc0068b6d0ad6065a09dc149011211e440b84af092e2d245c0408982b6052440b81950276141c044413b902e05240ca8011078a0414379800b084615a41b983650d4604ea0cac2f30de1022640b808909760524006856916fe0e6c2f6815312362de2044c149102e12bc24b816301121bc400741638ad20d2c272415b8292205c47885f908e20184474816305e62db42c6800f13b5052640b84af0292205c0ad850b0c1e06542398a5111c5065640b815b0a16183c0a483a109060e842c3800d09c5056e0a48195020604fc0ad83e50b16271a0adc149032a04fc081806f102e07e42b1859502b507e60388015069a27e20adc8170a0e05240ca881700de04fc081856302b608d40388205064a0c745474195902e05240ca81f90a0e0e8424141f9902e141c237808917022e34237852b09c5065640b85070292205c1d08b9d0112080c0ca859513dd065640b8195102e05241d08089173a080c47a81f9170200e424183250c220a5c189849b0b510a5e4a58439052e10821d0c3a1074a13922b1ca3f055514ae2b181d10a5623d41ba803889c711cc271800b092d07e60fd81f909cd080e0fe820109cd052640b84af102e141c101881712fe0522143ca770fc9080e5378149902e05242858203002a0d344a04203902e052428589f5138d052640b814904060054283828693f308cc00a801100de0b7c2b98b84850f0d341024203902e141c0a4881713ea08144838b5e83cf1f5429f87d28293205c0a481e702c60a1c5b38b8c83cf205c283814902c6205c4fc881713ea079c101806893f3022452b4907820a241c379497f83322dfa09dc13108ba075c092813a829325fc0a4881713f22d1c283881716fe054c48d4b4793f208cc5a3881693f7071c15449f994de05264bf8148920f27e448341498292205c16f80890a0e205a4fac3c3078a125a044cb81011221dc27341498292205c419c50b1621161e10d85590b0d125e01b803909d1052640b8a0d0cc625fc0a4849713e91c8e1a58832892f01cc098850716fe1c8c26584c902a60e2c0eb84968e4715843eb8a4306961c8a4fac9fb102e28343318149063b141c26584c9040a0c741c5815b0072252c4fa49fb902e28342838a56829325fc0a488170a0e2dfc1cd89fa92ff12bc40b4149902e05241e186f30a0e2df20a4c6f3102e106c4bf8b8f02b62d1c0a44b8f864a141c102497f8de6205c13f897f05720a5401b80390a0e13a2040c6070101295e3318b671252003c006803914ad081627484e5040a15ca5c6c7d70ac6003252bca5717e929de29f87e2844729dc401419789ce065c0ac822311112e162768bf502b2088a153c4451286) (q (ReplayFast.packedGroup 6 0x11a431188310ce215144d7848903c2297206bc02312e1035628384af1701008e23d8479004622e405ac58d013720f4074408b80160034553403b8f86208c3df4023804612c401189970ace11ec23c8bd717c2210c54a806a8047007401188170bf62c72011c01d0116026c0e2802300762ada04dc08b0076026a051c0a30e621fec40284a310461af435d86c5114e242434d83cd07d60f9c24780d5068e04a458b40a3814613c455f40a38b361b0c35d886b12120fac030852d16d50186061852d00c2202a011c5f505d20af401185d48137022c00e845f1172028c04d87d5100e13dc19f409b8a5a2dc2045cb1f02ae2adc2b5845f0136166c277808a8147203c2518298813715ac35d890907ce0cec2578a8c811712bc34a4061908205fc423404f97061322011c851081612b200ec0610046038404580a3048600741de804f00de12c404d886102261324265833502ee1b740ce8a72813709fc20d841d06da03dc080805902261b72027c01d0962281c00e84b100c2008c045843306a21c4c05a808b01460384121801d00c2008c2198567119212c41de866b0839008e04d801d0146008c21b827f1166022c1de804f0486035c3a38101022601a206bc08b0146013c121801d09620ef40118437106e0a744598b3f15660fcc06b85670b1a1d5c54286b909961864133816512161af206bc023077a028c21b841b009e22cc14e801d106e0db413f80d701ce03a62dc875681cf12c433540d7896219ac2c6404f8146008c00e8437077a20dc4598997009d008e051801d0116018406b854f0046039c074810709620edc4eb8aab1192132c2928387061e19ac0aa4107877a01c40838861087e29b41da858903c607ac0f4883f131e01a2074c0d701ce022c0308023003a153c074410784fe041a074c4b1076e0abc26585250b12055410c870a81cf0074051898681af022c00e80a301ae038407480e7021a0d441de84b110de1c4c57a410d84860ef40788b450016003444b800f0126199c00b83430b3614741d88a58820f106c39b841c81d3028c00e808b077a20dc1b98107087e0d3c1dd829e81cf028c4ea40e181ae028c00e877f01c20b8415c8b67052a056c41e40e1888220e206bc0a3003a03162b38aac816b2f84430403b804600ea051c0610146007434f89970f8a256459240a3803a253c05a80930b361aec484847b08f2117c05189471689028e00e81f108e202d405180c508be035c07085b90f6d038622f833f0169035e2cd86c50d361b0c435867b0e7a20043ec8819120a0d0c4b681110762150c1ae84910252035c19e40b5811611ec23c801d01e2265c06287bf0b72202a051c47b08f2265c41e409b803a0ef4263404d84de096200ec01d08760132049c4f109ee1f52026c061009a031455b806112c90136026809301160074121843f10c2026c2ff821f1669026e02684410116024c51785b916e1024e030808b003a0134430843f0126110417086630572275411681a907fa1ddc2b881c708220e8c0d0806c81270b8401185ff043e17ac2ad8a3c809f040c41e404d809a00744ee404d877a007420d8093011600741de841b083a013c062804d1316291c160404d85c21bcc07e810305362e44119800d06ca0132049cbdb13a9013e00e83bd083601cc342806f13160ef400e841b00e61a140308333018a0ba449f841d0116241c0e68b7b15fe0f742648a8b0a3203a4073821707420c34354887117221c240c4401d803a022c030802308e211e4027843f076a21842ff8a7a809f0074238847b08f2022c03083bd0046026c219804f16660cd419b8092813700740458061004611ec23c803b01e22d141a184f70b361aec4e28b2281270ed42ae8589042a016407d8b7b0b6201aa027c3bd15fe0f7420080ad10b2132201dc55d0bfe2d8200ec06108e2117c00e842508822adc09d801d0816218423c803b16da043201dc08b08f20d4400e84090342110423d8b91032a002a00ec06108e20ef402780930c2a0f7c2008b33066e0cd4045801d065a22e423d84790146026c07d80970016165c02c84c505d2084c56881ef10960ba455b85df04120c2c183817f01d600ec05a88070faa2d3c27b889309b102d605a88050fa61fec52a84f1104622841af40b5957e13c4411853d11a9028e5c884b50b61024e1de89bd15fe018423883bd07ba100405680e11172022c55b8b91016a12cc264851905ee20ea027c08b009e024c00e8a63066a0cdc59980a301fa01645c8811382e22472049caff00c211c41de83dd080202b40458051012602d434f4093877a01440308471011611e41a882f3012502d623d8479040602d4078409395fe0ef41ee8401015a01ac5bd8092809f11c41dc808b00c20ef44ad85e100a2044c1968a63066a028c36c80170dda1b74365804f0d55044e1de8aff07ba1004056836f071a10e403584170ac503162fa895a816b2a4c5a24093877a0cac20b8369022a070c05a80588117022c062808b077a21742af84b708f211ec38d811b0e760d345fa801901262bfa062c55f165612dc501897101770bac062408b895e0ef42cb80bb023a022c089841b0846110c4e584c9066a2b4a089c4af07362c3205dc11d011601841de84ef095e14142848597003202ec212844310c210fc220843703be25c44ea853b0ad225ac0938225099e) (ReplayFast.packedGroup 6 0x86c078831700160ecc2548475073a0e943d182fd06220af40b085bb0f350c5e165831685fb176417e841481e30534172893301e1086e10d8b38863b0a7c491431385ce267450d85e708ea07ec00542af889e0c4a115c4cb09a212cc49685d6835f289423380030f6906560d784ca80eb0abc0ca400f819601d40078068845308a41158068816702cc137824c86270b242e9429f88ea0a7a187c5e90bce0c2e52382f7874a028a174c607069103be077824a858312c45254195896217442e7812500b207b40ca8aa4855f173c153c87b071602d214fc477001508d611a8068853b09e4535429b87e2221214cc2670516207a027cb7f009e13a2149c5510aa6002a11ec8b5057a2a6c3e442198a0e294444a42178b2214941cf8528842b0bb456741f187ea2a7201dc8170076109c3fb40af87e207c41ef88b1015e01a2109c27f0de601a2104c0cb04b1080e1e188b683eb074c46b41f1889227420efc4cb099205ec19b805883bb1e3429f878682a3287c291892906ce002a036c2df001501ae1e283c300d301a4036806b001503de07b842081ab064c28680d4829315642ab800a81e3182c456831081ab12dc566409b8a2a1b32045c00b08ea17c2043c4b10073173c26480338716236a00ec2f90015005e2ee85bd0a821fc2007c4a509910036220814880170034007800b002e1bbc00e8a2b010e03c425780d5123e17d42e785d1115a0b2c1c58082802f021c078800f003a28ac005800d00720024045801680130074515800d001e002c01c808701e21554004401d976a16ec00e800b010e03c40a880d50c9200dc219800f001a247c54285db006619640c38691057a2c042eb85d1002e109427f85bd0d1e0a9c220844706020c0c37480bf01d6251435c4087801e002c006809b010e1a4204dc09b0b7e28aa043c659010e0b6c42340b589622a5a04dc00d001e002c04d86ef006e10cc06a864909f202d4374859b0d7a229c001875f0cb2003c00680870016247c38081c5150a225c13a8a4f0d7102d605a800f0016003422586590bea0b9c42541cd89ee18ac4c240d581aa28ac007800d001614c416d829281ab19640438aca8117021c0fa808a806f077444b8ab1001a003c0058039006e28ac06a81de806f00dc2d38584806f196404381cd14fa003c006800b145600dc0efc1dd112e0fc440b89de83bb2d14006800b001e29f400b81dd01e213cc0ef8a2b03d315043a5890483bf0034005800f14fa005c0ee80f10762121c001875f08c21bf4345869909161094395895d0ddd0776007800d001600e406a41cd84ee0716173825c8387142c53041bf8c1a0fc452441a18fd210bc4104191824a12f40c84195824a12f4267819187160c7c0ee8058831f0ffc36d418980061fc44a787ee83071d74001877882b70434102415787e22aca0aaca1d1041051e2c883c313ea06644b0413b873a02f209bc50b112104c60c7861a823b16ec2de87ee823708cc4fd41138dfa1fda086c67701e7242437e40ef82f60162063c6450fea200421387e6817b04f405140bb895e23ac2bb82e510ed02e62c985950655028e23f80030905024e00180c680cf019c1e640778322085c0df40678c8a109c3fa40618506089405c403b890e28844c6402580061eea011ca151085000e001847108750076007800b001a1b62001c00300462822004c4af0a0a1392001c01d0012024c00181c5140200240498023003a000c0e280610175000e04980090146000c012803b0b22281a01dc3730aca007441b81310ea5000e00e80a301260024030802301760b9c4cc85ed0a76044c121811b000620bc21785b90eae00ec35e88a71582027c033878112921e94263826b0179019e13a80cd02960fe407740039002163440c84f110461af436188a711be21ac033810d0005019e0c184d709aa1e840bf833b01e62812001c7b30962000c212827f15a605ac3c5895504ce01dc44540038f6613c443580670e7a1bfc4d7885b0702000c1d883430c39046e25887f91016201c03286bd157a1f42089c7e70b721ee2086c4c704d6013405e40bb9656157c25b80ba81e709fc4df849881270024030802301260bc40128b671079024e004806100460bc411680250c7e1d9c41e885106da040c20f4009801222e44b28ab6801322e45b9810d0046248c2ff82e70bda291c45c8663001203cc08980930b35044e01185ed02fe14ec361886b023616d4089880e82372064089c4f109ad002611682e7001211b2086c8b900c2008c49189d50ad22dcc086883c8117003c045410d85ce08b4081810d0ac60664495410d82060bd415240e9868e03a2026c2250099041e0c98b0e809b03340264101895e2c9a074c46507cd039e018802d12f1038627e84ff0f25035e197864080c30184011801d12e2205a051c02313390186011801d1172035c03081c5132e24fc55b40618046031445c8b7300c2008c49f40619172265c06b806101e613c440c85b5101d018645c80d7132e0bcc07381f101e627a4030880f132e00742cd86bd114e1da435d89090dae230c361886b0d62008c17981f107262ab429d8067120a0384051406181e601842da881880c3166c35d89090d8621ac1c9853d028e019c2cd86bb12121b5c35e88a711861b0c43586b1155e038403083ea81cf22e40118997003a1f9c49f89e481c3))) (q (ReplayFast.packedGroup 6 0x3439f83b301161f8a1d9c4c3001a1cfc29e879b07421b540ad878687431f4429e87d287372f1c40d853b05ce17ec2f343999016206429e881287270fc44a885ae871b153429241ff871a07fc20e8421073a002a1c6c10310cd0e1e2de881a867f0cfc0bd88d307c2093419a8228867f0e3412741a782fe29340d342d18966209a04ac095059f11441678386812b0b441cc8393067e0254267433f896a0cfa1ccc2d107c60e4e19b8726870f11440bd838704a20e362c9882704510e1e228817b07b6133c56c833e81071184541405780ae020a1bec2090fe10bce2f385e505e60a7a162c5e515ce0a7a006c2e7058a00321bcc5c10f590dbe3c180a50fb90da6309805281031434040436584421622172c60f146d0b8e17182e500150d4e14f85ea86a317fc2aa89a48213042409a801082130acc09a8108865f14240494025865e00940cbc507032d051e0a380238586008c265434f8d2e12bc032434780ca1a5c57d42198c1e0862199c3f1110d0b0e25b82c284ff0fc446241db84fe08a42cb40ed8a0e2cba045c427134500960ed802501161ef4199832f07f603b2045c7bf0f6e0d0c01288170f76022c4f989470f92117c21d408b8c221efc3db84f30af2009440b87bb0d1a21ac4c8808b0b7a1f22012c7bf068e1e444e68a7d0f7a1f0c1998781004a1eda1a5c0b10b2d022e04582c4804b0cbc0ad8024868f145417d809b068e164c48980b0868f1f242dd87c1096213241e98596867f12cc034409b84f6026a199c28d0666144444743338f7e1f0c19987b9102e1eec21389a30f6d0cce36a832f8f92233c3e385bd0e9e1eea18fc14d04ea0c520a5c31f02950c963e38afd00061cca191c44116d10b461688173017d0c7e00185c280130b8c172839900110c761a983ca862f17bc2f3428f851e2082033c3c900cd063e001818e860b000c4a6409780d6025a057c0bf015d08c60358ba8841b08c410640b3844a02ca17ec957042d0856116821485f30efc4584231881a01aa05fc3bf046102c611780be80d302c403440f981f201a207fc0ff00d102b60568068815702ac0344105820a01a2118c3c100d102fe1188068813302640344013802602fa084c013021100460088108818b01cc03780a301890bae30085a306390b4e2d987f6806f17ec2d185e50bd2159417580368117168c17c808a815f113405742c58bf217a42f38567053d06860d0880285872a545488068857710bc4a4428f8a8220043ec874b136d0a263738289118503ee07d8068846b294c2cf422787ca289c43c421b9352167a10bc2330469084e2c9825b02ba001a065c00f000d025e06680cb012d01d64408074841b0efc22984511662072410b83768403184413e89aa811f205c1de85af00320f840018951040213041de82db11b2023c2534201902e0ef42d7801907ba21841628992823b0fd4147850e812f089c0344081832613aa006c09700062d642e1800d0101025e08e8159012e17bc28384af0071056650781591025025e08e814b028217bc04b41a9925e173a04bc22d05e22d8c2f383a5148e15c4425820103520aac16180970211047608e88150b821fda104c52d0fdd035e10680d714cd05862a481e082b317043fa40cf8aca159c005409d813a01a201ac0cf0069052e4b987c10b8a1fba0a0c6030a2205042d583050ba100ce01985ce82831444301858f0b52173c24e8389166903c62fd89a4803b00742f4405395d20c72021c0f10f2a010c2e28790808703c43ca822d05b6010c36f85b70f41010e021879705b609843c782670efa08b4078879500a608240a085a502d626c412b800b0292030c0cc86e306fa18e41a586c512c61d0a0a0c0f10f2a05640a081d30295050616d80f1008609840a0415983a2052e2e0879a82831e643cb879508c2067412e80c312da1e4a078c78f04ce1df41308003030e1e4411682db0412000c0c3879105b603c40a081590f36000c2dd87a28283000c3d181870f220af40a040f180061e8c0c3879100a603c40a0c5b30f4103c630487e080a7010c3cb878f04ce1df4130879d00a6052c00187a3030e1e4423380f10f420af40f1814102a21e4a0acc29507fe0df20a8cabd11ca23ea078c04304c21e3c133877d01e2052e3ca879d0f2e11840a8822d0f22061c0a587a10852260c3c9414b80a617d44ce85e7074a028c0a5816082a31e5c3ca805302a21a642db87a103fa061c3c882bd02b107f62fa899d02d607ae17b85e682b31e54230879d03c6050447d879282a31a2c51a86e280871e3c13082670086182c3d086130f3a18043d185bf0f22014c3be822d029a078c15c894b057605ac4d88257019605440848a17045a095c0ac822d104a2f3a0acc43d0b3211bc36482130b22054c1ea84ca82a30aac0ac81fd033a158c25b815083c708b418681eb03c60a8a0f5c22d1386095a021c77d029a010c0298161862a0c4402981eb15ee270c0b085e70f45058602985bf13fe1e42029c2e705b61e8c2df879080871df40a6821b0086014c1f98449043e0c54172800b0766105425540538efa053402181610f420b4c02b805308b603c600180f085a705843d0843d0b6e1e520b0c317089d03c62d987a28087053410d80f102c2002c17280cd06220c540f5804301d604844d882d282c305341d984a908de11d43b540f1829a) (q (ReplayFast.packedGroup 6 0x10f45bb81cb08220dcc05b82aa80ef208440a8b870c26087c16d82b9094101c60018013104201c42838505103602a421e852d0d9e20541168b77039628044948411124e002a009c00310a2055456c806b002601c4257884f0a12271c5c5401382aa214456c800301f6004c0bd817703ca07b42c984b31716041415440718006024c090806080270554264400f8196003c09180030f6a04041308071002615dc1d181930aee142417186bf14fe2b0c06f8b8300ee025a009c0710196003c091811f04c2030435089eb0026178c57682e280e3003c091800301961ed40808261020e0304350801305c6032c00187b50202041c0608261001e048c3508013023e043c03840c18006032c3da81010242003c43083db16b5004e06080130d5a02c412c411f877a1a84035410f8006032c3da8101024211bc1cb83650006032c3da81010242047c08741218a2a024a08fc003088a10fc40b80a8821f003c091800301961ed4080805902ee03ec22e80a907b20bea07dc15509a101c6007807105b62cfc00180cb0f6a040408381230846090c1c28373072a016410e85890033079c0af400f8006032c3da8101001e2a1c0bb885110c22084075881f065e006426440eb80060224367400f8006032c3da810104c212bc258800f103e278c40b81e707ea0a643c6400f896a12cc25785930b22000c06587b504c2166413380930f1a003c04e825904b603ec07584d102aa0062075c00301961ed4080826102ee06b40d88851087a016407580a906060e22080c0610f46099440f40cb84c2000c080895f024a05ec0bc8851087a01843d180a9103e09a4087811f02ba1e34120838b099212bc06541018006048440f806104460f6408088168243048c001859902e205cc0bd817910a2016421e87a3071602a4134810f0f1a0484264417184c205c41258593150d05c62cc8a87095e024c59684d082bb267c08f412596522a1a08fc2610d6500661c580190b320984001826704ca1e343d1811f0fd2218419a83db07ae10dc0bb821d016202a40dd84cb02ba2cd435682590606296a08fc019065a16642128003023e10f40bb821d03761f6c4d7819309ee203208fc3c90716000c41080a908ba0884092811f061a0b6c3674155865a109400184410fd20554257880d102e207c4d784f11146206a0aac01910a2000c22087e9065a10945a88aab00c21e8c3da881f04ca086a095c06b0462298c210410f8a0a024a06cc2dd17d60db438b40d7914e10c2054c81b10422e2406b832d103e1f6c27e84b10ed62a1c05486e50fd102a64108b891006206c40f87db157a1af43b580d700321b0c33d83b109fa0cb41af86c50d36197446f88a7096214dc29a87790e060cd419b810f01b218c431b84350151043e0b2803d0f4622ec0bb816f0f6a0164133887f01f60ff43e440d98f1a006c0cf80d90ede2e2a06cc4b1050208a40ef82c715c1035e25888210a6e14d406b842502aa06841ff83bd09920b0c04940d79006207c3ed8abd0d8a1a6c361867b0cba1af445383b10153260c249845f09622084498876b05fa02a43f4877f150e07b40b88304815304ac27e87790e061d041e6809f021e188432a80a9014a03643da835d056e094c12883910f46059406b826c824312cc05540f780d6049409080f706ea02720a3c7950f520d8c3dd4113802a12fc14340b7842a01b2032c2170b2d01860df87a300ca02dc3da82830f1a1f6c4018113095e141c54c806107f5044e4068a7d1036079c0ad82710fed018603081de816f01943c681bf016e1fa43ed8803047a208415d86831212044c10c803a816f02dc53e81e6816f12c43d180650f1a098c11b87db007a06fc40180b70cee19fc484862d14fa206c2808147101a1bf45c581bd0fed051e28381a7009d02de032878d037e200c3ed87a3016e206c28083b1040a051c53340b789621e8c3ed80650f1a00f405b82c113ee1c2c196835b09f60e34406414781da203205bc33b0686070c406403b8fd21f6c01d880280cb1f6c0df8803016e1fa453e803b903600ec3f487db1006206c0f384b7047a20840d0850700ca1a5c42b8a210112051a089c80d102e044a01dc03b101902de0f88507121a183c40d83f5137206fc40187db101a02dc1de8aa302aa263205bc90d0c1e079c25883f504fa271c5c580b7067d06fe03a881b037e01d440d8ac90fd201d440d860d0fb61e8c1fb878d069e203440b87f7062e26cc3da4317903605044108343062d0d3e03a8833103501d630889cd0af2079c03a88990a0e205c3b54317885609dc13188a91292009434188d91212115a03ac605119a01d2143c5250a520e7c1bb428585de0bb40054223850a278a0f3cb89047a20820a1c277062e050c07186cd173d077614186cc8287050c2d983991031050e18b814303ba07c414341dd978e077454c827d028507761e481430a7e0e644098bc70bb60c5c1fb81e70446128c1d8834f15f5050e29f81430ff6184418b88988287050c34c8679178e14ec2be857b04aa290c196833b06aa079a0a1c5db03ba14fc1cc88130ed21bd439885470a92079c233853702850e6644d8317862e141c5e3431787420e6429d82e7062d0e8640d850707410e66283839887370fc44704399978e0e6c1d0800307310e86261880c87330e6c1cc877b0a2a0e8429e84c30fde) (ReplayFast.packedGroup 6 0x1d2411084f70eca268425789371669014e22f899d0ef2118c1d54049809216cc3bc40498bb616dc0c14047885202a42cd404580121d14133874d008a011c3b680710eda01f403f858112321aba023c0390e92184c02980eb0ef216cc3ba404580721d2406f876d04421d54020804509de13dc49d8764808b00e43a480df0eda14ec3aa822501ba1de403c805f00ba016c024804500fe011c2cd86c30cf62b141ae832d06760204194854b13a61da2075c0b702ea0aba06fc0390e92089429d80dd0ef201c431480d881bb1804173813106a5002601c8749029a00243b680710b361b0c358867b155e14ec06c87790c020b9c59d835281b314ec01c874900f201fc29f85410ed21d940c984b709da0cec1ae875480e313f43aa4009807200243a4404f915e124201cc04f0ee2016c02e804700be01140248039065213e4038859a818308b447b40b7844a0b245b240a98d8a1a6c42f404f81521dd40a0876d00b60174023805f008a012401c8329009e1de42a080c0809f02a43ba8607016e1d6401c88170eba016c02e804700be0114024832902821db427a807b00fe00343b084271246013c22f869909190306054877500b60174023805f008a012401c832902821db427a807d00fe013c58140b7816e27343b040b781521dd405b874f0eb902de3aa805b00ba011c02f8045009200e419480a90eea05043b684f5021a2112054ca7d0eda016c02e804700be01140248039065213d403e807f0eaa02a434c86af0b0215043bc8183001a1d8421489768153016c02e804700be01140248039065229f43b684f50cf22112027c679108a00e601c8771021e013c3b680390ee202dc532816501bd013e01c8771016e013c2c984ff0e3e0364361816501d500e60278593008e017c024805d008a016c054851710661db4060852d0eea141c01c40c18c0e14b43ba40b7809e02dc3b8804700be012402e804500b602a428b80dd0c0e183c060877481bb013c05b877104c226aa05bc265044a1d32055c59b084e22aa027c0ab02ca02a403e807900fe12bc3aa80fb0ee2141c027876d0286140405b81a502fe13a419d81cf155d013e07d8771028204dc3ba874d0242037407d8771024202ac0b28101023e013a090c26105c9013e28384af00fa01e40d1817f009d047e32f869b023d04060a08775095e01f403c807b00fe176c0068555052e060c3b0845904c210a40bf8101092503ee3aa85030156059406f81210ef202ac023805f00920174022805b0152145c130826504d21d343a2817311de273c173816b0d5a002c0b180fb121e07f43ba4121808e017c024805d008a016c05485bb0a2d040632d81a2816f1adc55740ab816e1d34317877104ca02ac27784af0b3a1b0c075c67b13022b12055c0ab04ca12bc08040dd8a1601e403d811706661d143ac80a501ba193c45385b9160e1d44044875c816f02dc3178770816f03ac05b877481f7141406040eb81d60984164824a81d712bc2cf86c30cf6133c265832d09de2b1205bc0a9016d0306296876c816f011c02f804900ba011402d85170a5a02ae532876c815303043ba80a901d603ec0908771096e048c05b87790b361b0c35d86b1121202ac19d822513e61d742cb806b024a0664273412580fa01fc29d854d0b021db2055c4b714c21394055876c82471d842cd86c50d3628c442f845f084a10a4217875d0eb20ef40ed412183ba2c4c08f86990cf209541968ac4823f1d843bc8467146103ee08780fb0ee1043e28187548203293406c40fb81d604dc3b685010ea903ae07580a9096e132a075c19f0e1603ac0548aa081d703043ba84b701f6000c030883f0a5203ac1de8b9a81d7019407540fb896e14942948561163103ae2df875081b313fc06c871e818302a425b88fd010e0594264832d0c0e18243b8876d09fe03043a6826501bf167406cc89f0355030616485d7084a0b3c4d78758815714ec55740a98eaa141c3b884ef01521d3413280aa8153141c3aa84ef0156141c3b8826901521d12055c771096e01e403f85a10d86197433d81ab10520d7a054c0a904c208940b580c109c206640cd80ab0016093c126817b056e267c0ea83670a4d030625b84ed143e096a055c4b709c206640cd80ab13c2002a054c4df0eaa141c27784b701821d3411280a881830cec3b884b704ca0302065c07900fe22341ae40c18ee201e403f82470d86197433d81ab10520d62054c597064e1a4c1a640978b7a1c92030c6cf00c208cc25f87cf041e036416f8373145501862e3803b00c2030403580a9087a085c08280970f9607fa060c2b9060902a625e837516de0ffa030c0a9001e0edc0e083ff012e28ac10b836d05be1c5a01dc03b0c220d2403040af8992132c19b816f02ee02bc02c4097841e063a01dc097007625ec03040978a2a018201dc061051600ec04b81e6807729f401d40b78c02157c162409780c2145425884c9066a0f4c1a540778bce07e42b280bc80e3228442240098a2608843098009063d004e30588c6801f000c009882100e2003c03082fb14fa079c25884c907ae03aa007c0130006207c410800f084a01dc054859f0d7a229c4988b4d045a12c40e083b714560bbc0818b6707ca117c2038409090202f43f48b4b109208d4196809f06760cac04e40778006004c57e8003087a01c40098077045a)))) (q (q (ReplayFast.packedGroup 6 0x2be2148982814f07ac49140a3875220ac12f403d8b8e1dac50785fd0a9e00f2050c14d04de0adc16d83110c26078a04dc81707ea09f40474099800e16f401d402381e217ec13b8b63018223641d28624801b00343b5800d104202641de809b0142028c40584af16ae271c01140a38132026c0068a7d051e2062050c00d0a22141c40c828f1015026e4a8827e813300340448a750049024e0a9819c801b024c588800c81271444006c00d0125022e55c8310801b17ec146800d1356202a006c003000e1b543f387d9001a200404588188127003440087d90f16026c3d088190006001c0cb815b101500c605080a70061004e04982c90bae114400981e5016d004e049822501260b242eb845108aa2564031801311962d5404c8b4300d212f4292852915e60e7c0a7800b02ce07ec124830c81330b242eb806312b2231c4658301124201a425e85250a52189c2ba409392b2259c04982bd11fe1d8c06e80130e1e232c4b389590146037404982bd11fe166c06f84510172072c36186b10b7a1f343f683b10a82160410580af013205dc28c409381ba024c511405b83c2016a06ec9591196206c04980dc81c7014c038409392ce024c04c40df890a02b64638967119612c404c85d70a320b3417f8307115a0cdc53488e702de06cc1b580bf07c602b4561825c81bb25644b38013103e200c3ed87f701b7203455e80f30d7503665168a230f9102e61c387f0814713bc04cc4b111fa132419b8335115a0c8c14385d703ca114203bc45308a211044a1810b0235018e2298451088207240894055800e166c3f9403d85e61daa003c0070c0e17ec02a4037896a12bc06c40078692001c01e803700c6168c00682e700ed018e01e80070fde29f405c8062806f001c01b87ef14fa2674031c7f10a5a1fd2003c00714fa1fc2003c03d0fda0d243ca85990f9a001c486878300c60e6c3f58a210686081442a867680c700ec1a485990146015616987f4807b166406d4007800e036c3f640078f9a1fcc1a480dd007a2304141806309a6089456b8055000e1c1c04c834a81bb0d243ca84fb00760a342d685ab07ee14443f581e90fe100f63d487cd0fe60d243ca84fb00761e0c1b78263007a0d0c53e82770fe2150406e80c111b205fc06186a709b503760a3803a81b729143f940b9801a0504173830e8147051c50687f280e702e410b406f80e601bc051405b80b614e206cc4b30d5a084a065cb15066102ee178823f10d102be2eb81ef08a102a62678aa909a1025e25888e7099d0206082812a80ff01cc13982e30c8d01f60e5811480f7040c1528add06da0f9407b805880bb01ac0828420806301740184009801228a2015c02b00120b5a03cc009005605a203ac009042101c601580090561017e015833c80bb00ac30b405b801218f2025c0090095014e00486368063002431a402f8056002416c402d80a60c92015c02d0e2200bc396850900b600bc39684af00561ce4018870d005a1c4430c805c806300c402dc05b0d7500c6015873900621cd455e871c806300b4388802f00621cb202ec8bb0e2900c6257850d03261c1405d829d029100b6016802b0e72140c38e402d8056039c39c402b8e3a017c3a0807100ba00bc396802d006200ac386811d0e22140403a872908ce2a7c5194075805e1cb401582010e1900ae02f874100ba00ac016803100ea11ac23387250e522b940ab832d013e01e41ad867f0c76036c130839280f30174038802f0e5a13bc2808711095e02ba03ac05d00ea27343944075806200b41f7868d0cf601c4017872d00560ec403a405f80e200bc396802d0062000c00687250e52017c1f4868d0cf628cc2808b1b0e2101c6017872d0e6a050439e80710e820d442dc871880e31cd40a085b30e79017602e870d005e1cb4283828d05ca045c39a8729076201c203ac0ed06ad01c6017872d0a0e12bc39080e30d9a1cf43a0842f068d0176017872d01a601741308a99135618441fd405d81a61c84017872d0a0e017438a828316260fec54c405d805600b405280db0c9a016e48486d6805f016c3a0805d0bf6017401783490e2213ec38e405b80b6025a02fc46b08c200ec0068728805f00bc01680311381016e02d805d8e721c74017803109ee166c361886b09b1016e001874100b6134c017802b0062205c02e8ae5065a017c39a854100e2136c352867d158d01c6279871c80bf0a6c40b405d80061d0402d805d0d1a21ac02f8b110e69017e01780310a82137202ec0030e821ca4233802d1501016e02d873909de00bc01885110e6a01743948a330cee21f426c405d80b61ce428887350a2a13bc0178031001a01d42a084db0d4a18e436b405b89de039a029c7330b8a1fd2027c5b709aa1fb2024c1d3039603fc07a836b00b100e612f825904f21bda004c00900921dd2004c0390e9200241748770808b03e402c400980121d8402780451511002600480390e9209cc02287550082014c3b281930aee2cdc19d876d00e2032a029c04509ee0d0c065404f88c2119c0c1404580b61db40228775009e17d43bc807100a6245a023c179016d011602d876d008a1d8403880470b36060c36180538d6219ec02e404f808a1d8402d876d00a601c403d807f009d017606c8aae80b701143b080490eea1824029807b00fe124434c88dd0b361d5427786090072) (q (ReplayFast.packedGroup 6 0xdd410b871680471f9c0018afd00460b6c006800315fa085c40e8835054a1ecc15683ed0d5a1e2a011c4bd06ea080c013813d074d00860018afd004a005c0118020802f218400b843f00f9008e212802e8043000c57e822d001a0094035800315fa207404e84bd06ea080c22f8027050a0a9441a819100460cac31c833b0d8a08d4010859a804f080c25e8026805f000c015c00d0fce207404f83cd114e1af457e88490b360eb4010c00d15fa20743d98a3900862be4010880b09e22062012c06b00062bf4210836d06ea085c4a581fe804701ac22f840907ce0cec24c80730139008657e876b00460a4c01083b70015008e00680d5101608b440e82ef16ce117c09e807b03b208d41f382610d1a097451d886b02fe148c29d84dc80430744176861e803f022c18a400d801a00942cc85c50b7e00040018006803b000c000401b842e147c0324017877a0a145828373087e2184211894b03960374154859314050036116800d002e0ef44808277001a005c11683bd0b2e006c25a84af0966084c0478bf3003a0f5c040401d802e08b400683bd0b2e12d4259810507c610fc1fe401b85b6190c13d8017045a26d435f82590ac6026c072401780460262006ca0d001a02242db8000800f00ec40f400584de089400280b301dd000600387f5141e00043f68017000e1fd42dc87bb0ed60b845954017807a000400b87ec800f00f400087ed000e005e065847c800f00043f680070fe601543d480110fee005c132879515f2288a00bc0070fe6015400087ed0b3e00443fb80170b761fbc25b8a23057a0b6c1168af90da60a8c14a863f02fa0114291897d0186097c27088fc802f00043f6803d08be2884008c5f5163e23a400e400180021fd400d8a0b007a001c3f987f110461aec452801b00021fd4008889d0fee288400b4011807a1fac00387f310461b0c43584f10d762424076801b052200bc074801109ad006e00087f501b217d443a89730fde1744456887b0716025a000c0010e5d00460fb802a8003037c00087f10bfe00f40c484cd16c6146c05140018a6a00f402a87a900221f7429b85c7018e00043ca85cb0dd6001c3f9803d0fd613c429b8067105a1af406b8053114e216c362869b0d8621ac46f84d3010a08e405080790636013a000c0070fe601543d48067007a20b435e87eb00221f7429687ef0962171c3b582e1018e229c1e583cd0576067c06b86c50d361b0c435867b0d62237c27884d30dd6012c319865700360004018801f06320c6c11c8217009e0ab415282a30a760a540494001809619bc0298001030a008403a834100e229e2050c54300e1004602a87a9000e1fcc2788067105a1b1434d80110142150c00387f300ce00f441686c50d361fac37585350a6e172407140a1800e00f403387f30fd610d415a857d01810046008819f000e1fcc02a87a900ce00f441686c50d361b0c43586b109e21fac05085350a6e02b421a82b50afe03064f8886c815b001c3f984f10dd601d40f984d6814300f43f58a790f99004610480a102fe134c008822d05b600f42d987f7015a097c07a8922814308b400387f300ce20b4361886b09e221043f780a1120102b611680c5033a11b449582750175028600880be81270114291405580aa1dac02a87f505ce02843974055812609ac441803d1442015435d890907d6030c46c80d88127030458487f080ef030c198406388aa01da008c06305b60042031c0630f750046008809301e21eea049c01101ce12fc00a82330fae074c14a83e50ace033c08c8b3d01d60cdc267816f0126097a008c0e7097e00543fb80630f761f5c14a83e5023200440758af3066e275c2c181a90b661fd2031c5b90fea02b403181730e4e0cdc53440ad8b721fd40738063052202b2078c5b912b21fd2073c0cb0ed6039c16a80070fe600f43fb84bf01e2167c35d88a51212005435a8aa307ce177419d853b12dd03c600387f3007a0054130822f03321ad412d856f1546030c277866881cf12fc00a822f06620664061825704c2039c3fa85b90f761f5c0e980f081cf001c3f9803d0d6a2a8c55d40cb807a03ec07387bb045a040406380cb0f0609d4236819901f1032e01e80fb0202031c07387bb045a0bc407980d31206032c05f4101800e1fcc07387bb06a21fc401e80f301f61fd4033859f0d8a1a6c22f87eb10ae1f32073c0e701f703cc17385f511f21fbc01e85f505ce029c09c86d312e503e605f890281ef064c17385f5038a03d609e80a681e726743fa82e71656284c1be40f1967a287a076c12d025e0faa075c37b050d037610380b9827e0e9400540498566097a01ec0490fe21c0401e87f4809302e42e380dd0ed501160e881cb0092002c1b383710089039e2dc87f481bf171c3b540dd85d60822060c0070fe613f43e640a1917e0afc084883480cf171c016806701ba22f400387f30f2a09a4050878280cf037403382b70e65019e06e80070fe6037c3ca822504d21e0c3f582610b8e09345aa809f0fba019c48880c081bf037445e873281bb1ea400387f304ca1e5406e87ed15f21cba06ec5c702b2001c3f982670f0609943ca82610b8e146c399876b05b608b4098818911b205ac41180c300161aec57789d88183001c3f987950b36140c3e640a385e208b42ad82f7017a04e4051403d807a1cca05cc7010fe9) (ReplayFast.packedGroup 6 0x62004c01b0031001600087db0002206c3808803011a036a000c00100120b2400285bd012d008e2eb85bd00f900262de8009004e002c1c14009805e008c2de8001005a061c00680710f72166c362869b0012052a016c0230e0216f4015814b057a0b6c369822d0072121403e806300aa05dc0e38080805712c4005804300f200b403e80650b9a284410e816d173624b4022802a805b01e4021800b0962175c45682cb059a0bfc025805f0eb61b0457982f7010a00b2017c7010e1d002600580d300121eda011c5bd0036023c5ba401b80a601342eb88ad066e012c05a400180460b2405b817b00ea00043c48023008e1e7413480b702e62d0c04f87010ffa26543f282cf00d2006c17c4023800216f4011802f001a0e0a017c001004616f402080278b76203a011c05900031c040178023008e2d0c05b826b012205cc0bd85bd008a01f4427800100d60e7405e806f05c61dca011c5bd005e008c013814b001b0af4369822d00721c2c242822b001a01545904023804e1c04011814a804f1c0401785bd00160104013818716ba167c3de87810d7a1b0c36288a70d6219443c884ff0f4a029437084b10a36171c03987b70a7624941d88099028a016a020c00b04e6010c03c84b1008201742eb807d00ca013c508817717360ce4429802b8a461b0457983a511e600aa02ec8ad05960c2404d804b031a239c0dc40518f0a1eac4a287de8087041c2b0808a805f02542de802f00a60144369402f8b7a1c0401780530036010a017c4b1009a0254009870b0b7a026c0298b68802729a41688337016222b4009885d005e175a02cc3830b7a023a026c04d002500e616d86de80170af416d86d3045a0a5431f86df03a200e4005402384e60af416d86d3045a279c36f807f13da1afc0eb400b80ba018403380450016016425e8523074a008a013c413004d00fe21383cb079a118437c86e312ea020c56f831d007d025e02785d680eb01f42eb4023809e008a039c5250a461c2c5cd8a68806714142578033093d010e02183df008601d403983dc810b16540c58934809b025c042833708a22da2016c04d0059026e0258528813310b41c083d0812f12bc4d640938716025c010405f8a46012c02c4023809600b2004c3af08ce2af427e83b10222054436186bb00461ac448483cf07d604a4004816100bd023e0298484811308dc13280268043008404480070b82007201ac5ff0b2612cc25a803d15d2067401a825e811b12bc284808b03262dfa045c509095e13245c185768103022c2c980810549022e2cb84cf05422e6c01540898b760082042c4af0a1227f203ec06500f901460218a8b07c60cd402880668103019c02a886480fb013c02c407b8c1201e62e885cf009e22b203ac02d179a0002039ca630d0a14cc035407181c22ad43ce403f871e00fc33986750cda192c064808d080a17041bf8360802f007403880170f5e253c1bc407185d60da438086d0802f1e9c00b87ab003a01c43d981af015d01c600b870110ea1eac212899d08be260c3d3406d88060f1a000c421000101ae20e800080cf04140004065888e0002031c40b0001018607e800080bb040c0004055881e0002029c4410001013e2228000809b0dcc000404b86da0002022c06b0001010e1de8000807b0b9c053403b8be60c4a01cc1d3008900c61198062805f083405f40238512008a012caf10049009e0218026805b106c000402b88460002006c00d015100a60068b98804f00343cf4025801a1ffa011c00d0df500860068810803700342004017801a1ec200ac00d0a31003e14f843a8007003c0ac800316b1003e007876b005a005c06785670abe0bd40108015045a006c12f825904e6067200dc00d001e00042db876b005a005c067855f05ea006c01080230f66207400a822d004a1e2c133880b018607343ec4025819a00e2011c22d002a0bd44d3804d0642133c0bc86f708da091405d4021801e1dac00b855f005a033c17a801b0ace00841f28023042e097c12c819d036a0652011c00f005a1dac00b80cf05ea00841f280348043003c01682170ed6005c067813501fe003c3b580170aca00b406782f50036083c58c893c8037164425f84bd01fe006a00bc00f005a1dac2588525002e148c0228863134a0bac09d8660802f003c3eb802c801f000c57e800f002e04140e984bf0a4a003c0018afd002e041410b810301fa00841078419097e202401480590016125450c4017804a003e00b80230b660f0c1ba800f0841005e0018afd042e00ac00b81f500d607fc013800315fa085c00b81f500d600c40ff4017802e16cc01740318b66003a017c00300c1005e015800315fa252c1b68879002d00ae0018afd042e00ac1b9851d0a420aac313806c8057000c57e802b0846083c035402b80062bf410b802f074a089c035805d084a10f443080bd013a00ac2d98060805f072c56e82070a52164405c84228043000c57e8411005e041425e852300062bf40178105097a104408183a700062bf40178105097a104407e83a3004100be2088003041e2bf2013c02300062bf40138105082221e2013c00315fa1f5c00b402380062bf40118015002d00960018afd0047040c07e83c306ea12f45bb8beb00b20d14005402189320e2c5e18058802f000c57e8021004a005c011402580d62c14210828506da))) (q (ReplayFast.packedGroup 4 0x2dc0bd82c9004500260048875109a22b41c5899d0bea0b9c2f383a5000a003405e84af0662015a004c0010042002400085bd000d0026000800b0051001600285130442182458088ad0712173a002c001000a001c43a884d115a0af41c28092800b000401085db000a16f4476802a800b00040268020800300044418001000a0024006c7010bea0b9c01e85e7148e00540434005800221d4212870112b2005c2fa801d163e00441738005007a049c099801f04ea003404484d30b3e1af435d86c5114e194c484869b007e117c4a9400d804a0142004c0010bea0b9c002800f0076286c09881b7063e0342002c99d0bea0b9c2f38005061617d413982e7133a179c1d285a3019e173c05e813304b208ec18881810a520e14456400584e603dc4ce40018e02000440d8803000a0b2400487e9001a1e8c27f8b43016e027c0bd80ab00e90036023800480130254002c001000a2e2c004808f0019002600280010e022e2c11680390e16206c3da80890f461c7c35e88a709fe200c00487e9084e293c4d7878d065a09d401b84ce801300140008701171608b401c870b10361ed404487a30e3e1aec48486c310d61b4c16d82bd09fe200c009881500122034420817f0bae0b440188048801312bc4e380bf00ee1b8a002c0010e02023400280090056) (q (ReplayFast.packedGroup 1 0x43048033001201ec002800705ce21d44b48035115a0e2c02b806d10dd002630480050ba2173c15388ac800f16f42e08814800300040048883000e) (ReplayFast.packedGroup 0 0x1870100022c24000800900f600144ac8006800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h43 h44 h54 h58 h59 h61 h64 h91 h96 h100 h107 h114 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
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
  have u50 := (R u114 Z2541 114)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z4145,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u71 Z1152 71),(R (R Z2274 u100 100) u107 107),(R u96 Z3300 96)⟩,⟨(R u71 (R u70 Z342 70) 71),(R u96 Z1413 96),(R Z2431 u107 107),Z3663⟩,⟨Z619,(R u96 Z1620 96),Z2666,Z3936⟩,⟨Z899,(R u54 (R u6 Z1924 6) 54),(R Z2884 u64 64),Z4018⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4167,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u96 Z1207 96),(R Z2327 u125 125),Z3327⟩,⟨Z431,Z1471,Z2476,Z3786⟩,⟨(R u70 Z676 70),(R u65 Z1675 65),Z2742,Z3957⟩,⟨Z957,(R u71 Z2002 71),(R (R (R Z3076 u44 44) u58 58) u59 59),Z4046⟩⟩,⟨⟨(R Z189 u100 100),Z1300,Z2361,Z3384⟩,⟨Z473,Z1516,(R u114 Z2570 114),Z3861⟩,⟨Z739,Z1752,Z2811,Z3977⟩,⟨Z1003,(R u121 Z2100 121),(R u61 (R u57 Z3122 57) 61),Z4085⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1375,(R u43 Z2383 43),Z3515⟩,⟨Z557,(R u96 Z1564 96),Z2627,Z3911⟩,⟨(R u65 Z837 65),(R Z1875 u5 5),Z2844,Z3999⟩,⟨(R u54 (R u6 Z1073 6) 54),(R Z2167 u122 122),Z3247,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4155,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1158,Z2304,(R u96 Z3305 96)⟩,⟨Z368,(R u96 Z1418 96),Z2437,Z3716⟩,⟨(R Z628 u69 69),(R u96 Z1628 96),(R u114 Z2677 114),Z3941⟩,⟨Z925,(R u70 Z1946 70),(R Z2908 u118 118),Z4028⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u121 Z1251 121),Z2332,Z3335⟩,⟨Z443,(R Z1479 u125 125),Z2485,Z3816⟩,⟨(R u7 Z691 7),(R u65 Z1684 65),(R (R Z2751 u118 118) u125 125),Z3963⟩,⟨Z976,Z2016,(R (R Z3099 u122 122) u123 123),Z4054⟩⟩,⟨⟨(R u6 Z257 6),Z1309,Z2366,Z3415⟩,⟨(R Z495 u27 27),(R u96 Z1520 96),(R (R (R u114 Z2588 114) u118 118) u122 122),Z3868⟩,⟨(R u96 Z768 96),Z1769,Z2815,Z3981⟩,⟨Z1037,Z2117,(R u61 (R u54 Z3166 54) 61),Z4089⟩⟩,⟨⟨(R u71 Z308 71),Z1395,(R u43 Z2389 43),Z3610⟩,⟨Z569,(R u96 Z1569 96),(R Z2644 u123 123),Z3918⟩,⟨Z856,Z1883,Z2849,Z4005⟩,⟨(R u70 Z1095 70),(R (R u43 (R Z2192 u41 41) 43) u44 44),(R (R Z3260 u123 123) u125 125),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4159,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1184 u32 32),Z2311,(R u96 Z3309 96)⟩,⟨(R u65 Z399 65),Z1428,(R (R Z2460 u44 44) u64 64),Z3735⟩,⟨(R u6 Z648 6),(R u96 Z1636 96),(R u114 Z2684 114),Z3945⟩,⟨Z931,(R u7 Z1976 7),(R u121 Z2942 121),Z4034⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 (R u91 Z1258 91) 121),Z2342,Z3352⟩,⟨Z457,Z1487,(R u121 (R u114 Z2519 114) 121),Z3829⟩,⟨(R u71 Z714 71),(R Z1716 u50 50),(R u54 Z2761 54),Z3969⟩,⟨Z980,Z2028,(R Z3104 u122 122),Z4060⟩⟩,⟨⟨(R u70 Z273 70),(R Z1320 u122 122),Z2371,Z3437⟩,⟨(R Z522 u107 107),Z1526,(R (R (R u114 Z2593 114) u118 118) u122 122),Z3896⟩,⟨(R u1 Z795 1),(R (R Z1797 u100 100) u107 107),Z2835,Z3987⟩,⟨Z1045,(R (R Z2143 u44 44) u58 58),(R (R (R Z3206 u118 118) u122 122) u125 125),(R Z4107 u100 100)⟩⟩,⟨⟨(R u71 Z312 71),(R u91 Z1405 91),Z2411,Z3641⟩,⟨Z578,(R u91 Z1573 91),Z2652,Z3927⟩,⟨(R u114 Z878 114),Z1890,Z2855,Z4009⟩,⟨Z1110,Z2261,Z3292,Z4136⟩⟩⟩,⟨⟨⟨⟨Z35,Z4163,Z35,Z35⟩,Z1196,Z2320,Z3318⟩,⟨(R u65 Z409 65),Z1462,Z2467,Z3760⟩,⟨(R u70 Z667 70),Z1640,(R Z2698 u100 100),Z3951⟩,⟨(R u91 Z939 91),(R u71 Z1994 71),Z3052,Z4042⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1291 u25 25) u58 58),Z2357,Z3375⟩,⟨Z466,(R u96 Z1509 96),(R u121 Z2528 121),Z3854⟩,⟨(R u71 Z727 71),(R Z1741 u100 100),(R u54 (R Z2778 u50 50) 54),Z3973⟩,⟨Z998,(R Z2062 u100 100),(R u61 (R u57 Z3112 57) 61),Z4079⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R (R u91 Z1371 91) u123 123),Z2379,Z3501⟩,⟨Z538,(R Z1558 u32 32),(R (R Z2618 u49 49) u59 59),Z3902⟩,⟨(R u65 Z830 65),Z1822,Z2839,Z3993⟩,⟨(R Z1054 u69 69),Z2156,(R (R Z3210 u118 118) u122 122),(R Z4111 u100 100)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u91 Z1409 91),Z2422,Z3654⟩,⟨Z612,(R u91 Z1579 91),Z2656,Z3932⟩,⟨(R u114 Z886 114),(R Z1901 u69 69),Z2859,Z4013⟩,⟨(R u71 Z1142 71),(R (R Z2270 u100 100) u107 107),Z3296,Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4146,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1153 71),Z2276,Z3301⟩,⟨(R u71 (R u70 Z343 70) 71),(R u96 Z1414 96),(R Z2433 u107 107),Z3707⟩,⟨Z622,(R u96 Z1623 96),Z2667,Z3937⟩,⟨Z902,(R u70 Z1938 70),Z2890,Z4023⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),Z1212,(R Z2328 u125 125),Z3328⟩,⟨Z433,(R Z1476 u125 125),Z2482,Z3789⟩,⟨(R u70 Z677 70),(R u65 Z1676 65),(R (R Z2747 u118 118) u125 125),Z3958⟩,⟨Z972,(R u71 Z2003 71),(R (R (R Z3077 u44 44) u59 59) u64 64),Z4047⟩⟩,⟨⟨(R Z190 u100 100),Z1303,Z2362,Z3385⟩,⟨Z474,Z1517,(R u114 Z2571 114),Z3862⟩,⟨Z746,(R u43 Z1754 43),Z2812,Z3978⟩,⟨Z1032,(R u121 Z2107 121),(R u61 (R u57 Z3123 57) 61),Z4086⟩⟩,⟨⟨(R u71 Z301 71),Z1389,Z2385,Z3546⟩,⟨Z560,(R u96 (R u91 Z1565 91) 96),Z2630,Z3912⟩,⟨Z840,Z1879,Z2845,Z4000⟩,⟨(R u70 Z1086 70),(R Z2168 u122 122),Z3257,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4156,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1163,Z2306,(R u96 Z3306 96)⟩,⟨(R u1 Z370 1),(R u96 Z1419 96),(R (R Z2456 u44 44) u64 64),Z3719⟩,⟨(R Z631 u69 69),(R u96 Z1629 96),Z2678,Z3942⟩,⟨(R u91 Z926 91),(R u70 Z1949 70),(R Z2909 u118 118),Z4030⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z1252 121),Z2335,Z3337⟩,⟨Z450,(R Z1480 u125 125),Z2486,Z3823⟩,⟨(R u7 Z695 7),Z1687,(R Z2752 u125 125),Z3964⟩,⟨Z977,Z2022,(R (R Z3100 u122 122) u123 123),Z4055⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R Z1317 u122 122),Z2367,Z3430⟩,⟨(R u91 Z503 91),(R u96 Z1522 96),(R (R (R u114 Z2589 114) u118 118) u122 122),Z3875⟩,⟨(R u96 Z771 96),Z1784,Z2817,Z3982⟩,⟨Z1039,(R (R (R Z2138 u41 41) u44 44) u58 58),(R u61 (R u54 Z3167 54) 61),(R Z4102 u100 100)⟩⟩,⟨⟨(R u71 Z309 71),(R u96 (R u91 Z1402 91) 96),(R u43 Z2394 43),Z3613⟩,⟨Z574,(R u96 Z1570 96),(R Z2645 u123 123),Z3921⟩,⟨(R Z868 u50 50),Z1884,Z2850,Z4006⟩,⟨(R u70 Z1097 70),(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),(R Z3262 u123 123),Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4160,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u96 Z1191 96),Z2313,(R u96 Z3310 96)⟩,⟨(R u65 Z402 65),Z1456,(R (R Z2461 u44 44) u64 64),Z3756⟩,⟨(R u6 Z650 6),(R u96 Z1637 96),(R u114 Z2686 114),Z3946⟩,⟨(R u91 Z933 91),(R u7 Z1978 7),(R u121 Z2943 121),(R Z4036 u100 100)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u121 Z1260 121),Z2343,Z3353⟩,⟨Z459,Z1488,(R u121 (R u114 Z2522 114) 121),Z3830⟩,⟨(R u71 Z721 71),(R u114 Z1725 114),(R u54 Z2762 54),Z3970⟩,⟨Z981,Z2045,(R u61 (R u57 Z3106 57) 61),Z4061⟩⟩,⟨⟨(R u70 Z277 70),(R Z1321 u122 122),Z2372,Z3439⟩,⟨Z527,Z1532,Z2594,Z3898⟩,⟨(R u65 Z821 65),Z1800,Z2836,Z3988⟩,⟨Z1048,Z2145,(R (R Z3207 u122 122) u125 125),(R Z4108 u100 100)⟩⟩,⟨⟨(R u71 Z313 71),(R u96 (R u91 Z1406 91) 96),Z2412,Z3644⟩,⟨Z579,Z1575,Z2653,Z3928⟩,⟨(R u114 Z880 114),Z1892,Z2856,Z4010⟩,⟨(R u7 Z1116 7),Z2262,Z3293,Z4137⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4164,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u96 Z1198 96),(R Z2323 u125 125),Z3319⟩,⟨(R u65 Z411 65),Z1465,Z2468,Z3762⟩,⟨(R u70 Z668 70),(R u1 Z1644 1),Z2700,Z3952⟩,⟨(R u91 Z942 91),(R u71 Z1997 71),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4043⟩⟩,⟨⟨Z141,(R (R Z1292 u25 25) u58 58),Z2358,Z3376⟩,⟨Z468,(R u96 Z1510 96),(R u121 Z2529 121),Z3858⟩,⟨(R u71 Z729 71),Z1746,Z2806,Z3974⟩,⟨Z999,(R Z2063 u100 100),(R u61 (R u57 Z3116 57) 61),Z4081⟩⟩,⟨⟨(R u7 Z285 7),(R (R u91 Z1372 91) u123 123),Z2380,Z3510⟩,⟨(R Z551 u44 44),(R u96 (R u91 Z1561 91) 96),(R Z2619 u59 59),Z3904⟩,⟨(R u65 Z832 65),(R Z1823 u44 44),Z2840,Z3994⟩,⟨(R Z1055 u69 69),Z2161,Z3211,(R Z4112 u100 100)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u91 Z1410 91),Z2424,Z3656⟩,⟨Z613,(R u96 Z1614 96),Z2657,Z3933⟩,⟨(R u114 Z889 114),(R Z1902 u69 69),(R u54 Z2860 54),Z4014⟩,⟨(R u71 Z1146 71),(R (R Z2271 u100 100) u107 107),(R u96 Z3297 96),Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4153,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1155 71),(R Z2298 u41 41),Z3302⟩,⟨(R u71 (R u70 Z344 70) 71),Z1416,(R Z2434 u107 107),Z3708⟩,⟨Z625,(R u96 Z1624 96),(R u114 Z2674 114),Z3938⟩,⟨Z911,(R u70 Z1940 70),Z2903,Z4024⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u121 (R u91 Z1246 91) 121),Z2329,Z3331⟩,⟨Z437,(R Z1477 u125 125),Z2483,Z3791⟩,⟨(R u70 Z679 70),(R u65 Z1679 65),(R (R Z2748 u118 118) u125 125),Z3961⟩,⟨Z974,(R u71 Z2004 71),Z3095,Z4049⟩⟩,⟨⟨(R u6 Z255 6),Z1306,Z2363,Z3386⟩,⟨(R u43 Z478 43),(R u96 Z1518 96),(R u114 Z2577 114),Z3863⟩,⟨Z752,(R u43 Z1760 43),Z2813,Z3979⟩,⟨Z1034,(R u121 Z2109 121),(R u61 (R u57 Z3124 57) 61),Z4087⟩⟩,⟨⟨(R u71 Z302 71),Z1390,(R u43 Z2387 43),Z3564⟩,⟨Z563,(R u96 (R u91 Z1566 91) 96),(R Z2641 u123 123),(R Z3916 u100 100)⟩,⟨Z845,Z1880,Z2846,Z4003⟩,⟨(R u70 Z1089 70),(R Z2169 u122 122),(R (R Z3258 u123 123) u125 125),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4157,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1170,Z2307,Z3307⟩,⟨(R u1 Z379 1),(R u96 Z1420 96),(R Z2457 u44 44),Z3721⟩,⟨Z633,(R u96 Z1634 96),Z2680,Z3943⟩,⟨Z928,(R Z1952 u118 118),Z2910,Z4031⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u121 (R u91 Z1255 91) 121),Z2340,Z3339⟩,⟨Z451,Z1481,Z2487,Z3826⟩,⟨(R u7 Z703 7),Z1693,(R u54 Z2755 54),Z3967⟩,⟨Z978,Z2023,(R (R Z3101 u122 122) u123 123),Z4058⟩⟩,⟨⟨(R u70 Z271 70),(R Z1318 u122 122),Z2368,Z3432⟩,⟨(R u91 Z506 91),(R u96 Z1523 96),(R (R u114 Z2591 114) u122 122),Z3880⟩,⟨(R u96 Z784 96),(R (R Z1794 u100 100) u107 107),Z2833,Z3983⟩,⟨Z1041,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3200,(R Z4104 u100 100)⟩⟩,⟨⟨(R u71 Z310 71),(R u91 Z1403 91),(R u43 Z2399 43),Z3620⟩,⟨Z575,(R u91 Z1571 91),(R Z2646 u123 123),Z3922⟩,⟨Z872,Z1886,Z2853,Z4007⟩,⟨(R u70 Z1100 70),(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),(R (R Z3263 u123 123) u125 125),Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4161,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1193,Z2315,Z3311⟩,⟨(R u65 Z403 65),Z1459,Z2462,Z3758⟩,⟨(R u70 Z661 70),(R u96 Z1638 96),(R u114 Z2688 114),Z3947⟩,⟨(R u91 Z935 91),(R u71 Z1988 71),(R u121 Z2944 121),Z4039⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 Z1261 121),Z2345,Z3372⟩,⟨Z460,Z1500,(R u121 (R u114 Z2523 114) 121),Z3831⟩,⟨(R u71 Z723 71),(R u114 Z1727 114),(R u54 Z2767 54),Z3971⟩,⟨Z986,(R Z2059 u100 100),(R u61 (R u57 Z3110 57) 61),Z4062⟩⟩,⟨⟨(R u70 Z278 70),(R u91 Z1359 91),Z2374,Z3472⟩,⟨Z528,Z1534,(R (R Z2615 u49 49) u59 59),Z3900⟩,⟨(R u65 Z824 65),(R Z1820 u44 44),Z2837,(R Z3991 u100 100)⟩,⟨(R Z1051 u69 69),Z2150,(R (R Z3208 u118 118) u125 125),(R Z4109 u100 100)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u96 (R u91 Z1407 91) 96),Z2416,Z3651⟩,⟨Z609,Z1576,Z2654,Z3929⟩,⟨Z882,Z1895,Z2857,Z4011⟩,⟨(R u7 Z1118 7),Z2265,(R u96 Z3294 96),Z4138⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4165,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u96 Z1200 96),(R Z2325 u125 125),Z3320⟩,⟨Z417,Z1466,Z2472,Z3763⟩,⟨(R u70 Z670 70),(R u65 Z1670 65),Z2738,(R Z3955 u100 100)⟩,⟨Z947,(R u71 Z1999 71),(R (R (R Z3074 u58 58) u59 59) u64 64),Z4044⟩⟩,⟨⟨Z161,(R (R Z1293 u25 25) u58 58),Z2359,Z3378⟩,⟨Z469,(R u96 Z1511 96),(R u121 Z2531 121),Z3859⟩,⟨(R u71 Z730 71),(R u43 Z1748 43),Z2807,Z3975⟩,⟨Z1000,(R u121 Z2096 121),(R u61 (R u57 Z3117 57) 61),Z4082⟩⟩,⟨⟨(R u7 Z286 7),(R (R u91 Z1373 91) u123 123),Z2381,Z3512⟩,⟨(R Z553 u44 44),(R u96 Z1562 96),(R (R Z2620 u49 49) u59 59),Z3906⟩,⟨(R u65 Z834 65),(R Z1824 u44 44),Z2841,Z3997⟩,⟨(R Z1056 u69 69),(R Z2164 u122 122),(R (R Z3236 u59 59) u64 64),Z4114⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u91 Z1411 91),(R Z2429 u107 107),Z3658⟩,⟨Z616,(R u96 Z1615 96),Z2664,Z3934⟩,⟨Z892,Z1905,(R u54 Z2862 54),Z4015⟩,⟨(R u71 Z1148 71),(R Z2272 u107 107),Z3298,Z4143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4154,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1156 71),Z2303,(R u96 Z3303 96)⟩,⟨(R u71 (R u70 Z345 70) 71),Z1417,Z2435,Z3713⟩,⟨(R Z627 u69 69),(R u96 Z1626 96),(R u114 Z2675 114),Z3940⟩,⟨(R Z924 u27 27),(R u70 Z1944 70),(R Z2907 u118 118),Z4027⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u121 Z1249 121),Z2330,Z3333⟩,⟨Z440,(R Z1478 u125 125),Z2484,Z3792⟩,⟨Z686,(R u65 Z1681 65),(R (R Z2750 u118 118) u125 125),Z3962⟩,⟨Z975,Z2005,Z3098,(R Z4051 u100 100)⟩⟩,⟨⟨(R u6 Z256 6),Z1307,Z2365,Z3390⟩,⟨(R u43 Z481 43),(R u96 Z1519 96),(R u114 Z2583 114),Z3866⟩,⟨(R Z760 u32 32),(R u43 Z1763 43),Z2814,Z3980⟩,⟨Z1035,(R Z2112 u107 107),Z3158,Z4088⟩⟩,⟨⟨(R u71 Z303 71),Z1391,(R u43 Z2388 43),Z3569⟩,⟨Z566,(R u96 (R u91 Z1567 91) 96),(R Z2642 u123 123),Z3917⟩,⟨Z847,Z1881,Z2847,Z4004⟩,⟨(R u70 Z1091 70),(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),(R (R Z3259 u123 123) u125 125),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4158,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1176,Z2309,(R u96 Z3308 96)⟩,⟨(R u65 Z396 65),Z1421,(R (R Z2458 u44 44) u64 64),Z3722⟩,⟨(R u6 Z644 6),(R u96 Z1635 96),Z2682,Z3944⟩,⟨(R u91 Z929 91),(R u7 Z1965 7),(R Z2911 u118 118),Z4032⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u121 (R u91 Z1257 91) 121),Z2341,Z3341⟩,⟨Z454,Z1486,(R u121 (R u114 Z2516 114) 121),Z3828⟩,⟨(R u7 Z706 7),Z1704,(R u54 Z2756 54),Z3968⟩,⟨Z979,Z2025,(R (R Z3102 u122 122) u123 123),Z4059⟩⟩,⟨⟨(R u70 Z272 70),(R Z1319 u122 122),Z2369,Z3433⟩,⟨(R u91 Z512 91),Z1525,(R (R (R u114 Z2592 114) u118 118) u122 122),Z3881⟩,⟨Z787,(R (R Z1796 u100 100) u107 107),Z2834,Z3984⟩,⟨Z1043,(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R (R Z3205 u118 118) u122 122) u125 125),(R Z4105 u100 100)⟩⟩,⟨⟨(R u71 Z311 71),(R u91 Z1404 91),Z2410,Z3635⟩,⟨Z576,(R u91 Z1572 91),Z2647,Z3924⟩,⟨(R u114 Z875 114),Z1889,Z2854,Z4008⟩,⟨(R Z1105 u118 118),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3291,Z4135⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4162,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u96 Z1194 96),Z2317,Z3317⟩,⟨(R u65 Z405 65),Z1460,Z2464,Z3759⟩,⟨(R u70 Z664 70),(R u96 Z1639 96),Z2691,Z3948⟩,⟨Z937,(R u71 Z1993 71),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4040⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1269,Z2356,Z3373⟩,⟨Z463,(R u96 Z1508 96),(R u121 Z2525 121),Z3832⟩,⟨(R u71 Z726 71),(R u114 Z1736 114),(R u54 Z2768 54),Z3972⟩,⟨Z992,(R Z2060 u100 100),(R u61 (R u57 Z3111 57) 61),(R Z4078 u100 100)⟩⟩,⟨⟨(R u70 Z279 70),(R (R u91 Z1370 91) u123 123),Z2377,Z3491⟩,⟨Z532,(R (R Z1555 u27 27) u32 32),(R (R Z2616 u49 49) u59 59),Z3901⟩,⟨(R u65 Z826 65),(R Z1821 u44 44),Z2838,(R Z3992 u100 100)⟩,⟨(R Z1053 u69 69),Z2154,(R (R (R Z3209 u118 118) u122 122) u125 125),(R Z4110 u100 100)⟩⟩,⟨⟨Z315,(R u96 (R u91 Z1408 91) 96),Z2418,Z3652⟩,⟨Z610,(R u91 Z1578 91),Z2655,Z3930⟩,⟨(R u114 Z884 114),(R Z1900 u69 69),Z2858,Z4012⟩,⟨(R u7 Z1127 7),Z2268,Z3295,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4166,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u96 Z1204 96),(R Z2326 u125 125),Z3321⟩,⟨Z421,Z1468,Z2473,Z3784⟩,⟨(R u70 Z674 70),(R u65 Z1673 65),Z2739,(R Z3956 u100 100)⟩,⟨Z951,(R u71 Z2000 71),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4045⟩⟩,⟨⟨Z162,(R Z1295 u58 58),Z2360,Z3382⟩,⟨Z472,Z1513,(R u121 Z2532 121),Z3860⟩,⟨(R u71 Z732 71),(R u43 Z1751 43),Z2808,Z3976⟩,⟨Z1002,(R u121 Z2098 121),(R u61 (R u57 Z3118 57) 61),Z4084⟩⟩,⟨⟨(R u7 Z287 7),(R (R u91 Z1374 91) u123 123),Z2382,Z3514⟩,⟨Z555,(R u96 Z1563 96),Z2626,Z3908⟩,⟨(R u65 Z835 65),(R Z1825 u44 44),Z2843,Z3998⟩,⟨Z1057,(R Z2166 u122 122),Z3245,Z4115⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u96 Z1412 96),(R Z2430 u107 107),Z3660⟩,⟨Z618,(R u96 Z1617 96),Z2665,Z3935⟩,⟨Z898,(R u6 Z1909 6),(R u54 Z2875 54),Z4016⟩,⟨(R u71 Z1150 71),(R (R Z2273 u100 100) u107 107),(R u96 Z3299 96),Z4144⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
