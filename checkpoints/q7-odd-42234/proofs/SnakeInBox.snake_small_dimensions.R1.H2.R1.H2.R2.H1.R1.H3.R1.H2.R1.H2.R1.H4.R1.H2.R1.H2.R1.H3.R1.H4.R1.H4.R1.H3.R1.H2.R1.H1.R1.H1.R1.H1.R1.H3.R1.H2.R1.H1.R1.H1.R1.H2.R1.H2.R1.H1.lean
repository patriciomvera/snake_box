import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2209013 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3473785) (lf 286739) (lf 286739)) (lf 7449485359) (lf 129206509478091) (lf 1062978719843958954)) (node (node (lf 47830433718291) (lf 128655075131446) (lf 47830433718291) (lf 47830433718291)) (lf 1396146124410372118) (lf 102157552558725185994768402) (lf 2039929)) (node (lf 237589) (lf 851282596235411612) (lf 1024077) (lf 3277077)) (node (lf 125906229502117) (lf 125907571876035) (lf 128108474425509) (lf 3408201))) (node (node (node (lf 13691617436) (lf 3506559) (lf 13691617436) (lf 13691617436)) (lf 16040583343) (lf 7315497029) (lf 130307900350637)) (node (node (lf 118209782145171) (lf 126457259802696) (lf 118209782145171) (lf 118209782145171)) (lf 136901614297269) (lf 47834326425623) (lf 210015244632158)) (node (lf 6375858207) (lf 69823216672799) (lf 122610245099727) (lf 3522851)) (node (lf 100067236438178) (lf 47834058006599) (lf 56631493189671) (lf 3490135))) (node (node (node (lf 10134659219) (lf 1474612) (lf 10134659219) (lf 10134659219)) (lf 3959840787) (lf 6375989319) (lf 7449927759)) (node (node (lf 101715094446217) (lf 128657222615126) (lf 101715094446217) (lf 101715094446217)) (lf 105016045559963) (lf 136903762043093) (lf 3195139)) (node (lf 10805821596) (lf 4228259873) (lf 193520355377184) (lf 3391797)) (node (lf 129204227498147) (lf 127007486173379) (lf 1071984270166999206) (lf 3424613))) (node (node (node (lf 99516071190675) (lf 116560312827956) (lf 99516071190675) (lf 99516071190675)) (lf 11363464594523139899412) (lf 663631) (lf 1144045712696787118)) (node (node (lf 120407060603027) (lf 139653412798566) (lf 120407060603027) (lf 120407060603027)) (lf 4094124061) (lf 6107586635) (lf 3326217)) (node (lf 11476983971) (lf 13356277955) (lf 15772475619) (lf 3350935)) (node (lf 7315234853) (lf 128106595147913) (lf 109411845445267746617638954) (lf 3375473)))) (node (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (lf 4228243495) (lf 120410416439491) (lf 8389501035)) (node (node (lf 47830836371475) (lf 109963645616186) (lf 47830836371475) (lf 47830836371475)) (lf 105015777091751) (lf 5704818709) (lf 3080313)) (node (lf 12684861595) (lf 1135011022027194524) (lf 6376087631) (lf 3277079)) (node (lf 125356406571173) (lf 117111747322053) (lf 130307766132933) (lf 3539273))) (node (node (node (lf 1433759) (lf 100065759117336) (lf 1433759) (lf 1433759)) (lf 401453) (lf 15906480331) (lf 139104127590573)) (node (node (lf 963870386017198226) (lf 139651399532616) (lf 963870386017198226) (lf 963870386017198226)) (lf 136351858475188) (lf 1540282755446358038) (lf 1720444884026638398)) (node (lf 14966595743) (lf 140200551866551) (lf 140202699612319) (lf 3326245)) (node (lf 1400875) (lf 56630151012419) (lf 1612345298024710182) (lf 3277149))) (node (node (node (lf 12013723795) (lf 1736788) (lf 12013723795) (lf 12013723795)) (lf 12148170899) (lf 14966989007) (lf 69826438291503)) (node (node (lf 7969822186296669536392) (lf 125358956118106) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105015911276715) (lf 136903762043033) (lf 3293443)) (node (lf 2617548835) (lf 1441185969645944864) (lf 6778806339) (lf 3359031)) (node (lf 129205167055019) (lf 1035941177416278210) (lf 136904835916005) (lf 3359079))) (node (node (node (lf 117110136283283) (lf 126455917625396) (lf 117110136283283) (lf 117110136283283)) (lf 103915996995733) (lf 14027440332) (lf 7315529777)) (node (node (lf 120409073901723) (lf 138555109113976) (lf 120409073901723) (lf 120409073901723)) (lf 68723570860077) (lf 14899962058) (lf 3260685)) (node (lf 15235113123) (lf 15235342531) (lf 15772442787) (lf 3522881)) (node (lf 15906218155) (lf 8560226109437932765320) (lf 131407546245347) (lf 3482023)))) (node (node (node (node (lf 17716936713) (lf 3441021) (lf 17716936713) (lf 17716936713)) (lf 11879702695) (lf 981897982156300482) (lf 59930565189709)) (node (node (lf 10256777044239291965458) (lf 126456320278586) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 100617327796375) (lf 118761551593620) (lf 16711884985)) (node (lf 846764701413228692) (lf 4228341791) (lf 8523604055) (lf 3490073)) (node (lf 56628540137507) (lf 954875284611965122) (lf 1062977070778040516) (lf 3342667))) (node (node (node (lf 1204243) (lf 117657945423896) (lf 1204243) (lf 1204243)) (lf 3691421747) (lf 1062963875027697860) (lf 1135037413930401964)) (node (node (lf 1261025489527685140) (lf 126458065109076) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 34638576115755) (lf 122610110881943) (lf 140203706269886)) (node (lf 12819095703) (lf 140200551833759) (lf 1004422578034032798) (lf 3162411)) (node (lf 58827831894059) (lf 12027736546106405347394) (lf 128108608643239) (lf 3408225))) (node (node (node (lf 29138736029715) (lf 1884262) (lf 29138736029715) (lf 29138736029715)) (lf 12550824099) (lf 16040714443) (lf 131407411994799)) (node (node (lf 50031738724379) (lf 126459138850916) (lf 50031738724379) (lf 50031738724379)) (lf 855787295844221098) (lf 136903761928345) (lf 3449251)) (node (lf 3422871587) (lf 4765294659) (lf 6913024035) (lf 3506487)) (node (lf 1053944579064430763) (lf 1646665) (lf 1117020816129425608) (lf 3506535))) (node (node (node (lf 117110136348821) (lf 139650057355316) (lf 117110136348821) (lf 117110136348821)) (lf 846777897163571348) (lf 6107603027) (lf 202317522141232)) (node (lf 981886983952629915) (lf 95509714816837451367415836) (lf 122060489179290) (lf 3211535)) (node (lf 55528357404707) (lf 55530236715075) (lf 59930162274341) (lf 3195205)) (node (lf 12684992677) (lf 1663051) (lf 130307900334251) (lf 3473779)))) (node (node (node (node (lf 147339658756124) (lf 3383707) (lf 147339658756124) (lf 147339658756124)) (lf 12819226795) (lf 5167996997) (lf 7315693613)) (node (node (lf 118208171548823) (lf 139650460008506) (lf 118208171548823) (lf 118208171548823)) (lf 828762948696850582) (lf 118761551593620) (lf 208915598770236)) (node (lf 4228128799) (lf 8523341879) (lf 69825364451415) (lf 3244315)) (node (lf 100617059360931) (lf 1026937276964864197) (lf 1062977070777794724) (lf 3359063))) (node (node (node (lf 5570207763) (lf 128653061865496) (lf 5570207763) (lf 5570207763)) (lf 3959873587) (lf 7449747535) (lf 8523735147)) (node (node (lf 101715094462613) (lf 139652204838996) (lf 101715094462613) (lf 101715094462613)) (lf 11584825526706189451290) (lf 118761685827734) (lf 2081016)) (node (lf 1318945) (lf 1144019321196232862) (lf 778321) (lf 3309867)) (node (lf 10994736881380318609451) (lf 118211393167559) (lf 131407143526599) (lf 3514795))) (node (node (node (lf 46732801187861) (lf 2080894) (lf 46732801187861) (lf 46732801187861)) (lf 33538661834789) (lf 8781650092566125297862) (lf 140203773452463)) (node (node (lf 10404368998033204142098) (lf 139653278580836) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855786745484361882) (lf 1117012018962432152) (lf 3383707)) (node (lf 11208532131) (lf 5033746499) (lf 15504023779) (lf 3440955)) (node (lf 3020251173) (lf 119310502125765) (lf 136355080077512) (lf 3441003))) (node (node (node (lf 954862087519248530) (lf 117659958689846) (lf 954862087519248530) (lf 954862087519248530)) (lf 1499191) (lf 5839151171) (lf 679987)) (node (lf 2214830107) (lf 139100906021037) (lf 745501) (lf 3326223)) (node (lf 1315106069726666786) (lf 55531042086981) (lf 13134568224772871192612) (lf 3211591)) (node (lf 1433647) (lf 12175256455500821782594) (lf 129207851638955) (lf 3375481))))) (node (node (node (node (node (lf 548883) (lf 3506553) (lf 548883) (lf 548883)) (lf 3154468903) (lf 120410282221763) (lf 1071985919098699946)) (node (node (lf 30238650343447) (lf 136351656640566) (lf 30238650343447) (lf 30238650343447)) (lf 1396149973036613654) (lf 1744981) (lf 3080313)) (node (lf 499741) (lf 1135011022429913260) (lf 12839492371139302883356) (lf 3326229)) (node (lf 98967590576290) (lf 117111747289283) (lf 130307497681093) (lf 3424585))) (node (node (node (lf 385055) (lf 3539327) (lf 385055) (lf 385055)) (lf 8781505959783715651750) (lf 893005) (lf 139104127639757)) (node (node (lf 118209782210711) (lf 128656283091016) (lf 118209782210711) (lf 118209782210711)) (lf 136901614297241) (lf 52232641372183) (lf 210015244632126)) (node (lf 10805829787) (lf 96114251522628260181950494) (lf 140202699612375) (lf 3178789)) (node (lf 126455515504802) (lf 56630151028807) (lf 61029808136231) (lf 3539287))) (node (node (node (lf 10403094675) (lf 1490998) (lf 10403094675) (lf 10403094675)) (lf 12282405043) (lf 7449731143) (lf 7449927727)) (node (node (lf 119309428007061) (lf 136353804124246) (lf 119309428007061) (lf 119309428007061)) (lf 103916399648939) (lf 119311441764505) (lf 3219847)) (node (lf 10805821592) (lf 4094042145) (lf 1859683) (lf 3424565)) (node (lf 129205167038635) (lf 127008023044291) (lf 1044962122311188646) (lf 3457381))) (node (node (node (lf 117108257235091) (lf 117659824472116) (lf 117108257235091) (lf 117108257235091)) (lf 1387141674136010772) (lf 5436448841) (lf 1144045712428351662)) (node (node (lf 120409073885339) (lf 136355146301546) (lf 120409073885339) (lf 120409073885339)) (lf 8389107771) (lf 6107586587) (lf 3178765)) (node (lf 12013854883) (lf 13624713411) (lf 15504007363) (lf 3375425)) (node (lf 7315365933) (lf 128107668906181) (lf 13355938164705535279146) (lf 3408241)))) (node (node (node (node (lf 1597603) (lf 3375485) (lf 1597603) (lf 1597603)) (lf 7449468967) (lf 129206509461699) (lf 7315742797)) (node (node (lf 47832446984211) (lf 116560715481146) (lf 47832446984211) (lf 47832446984211)) (lf 105015777091735) (lf 1531270608053633044) (lf 3080313)) (node (lf 10805813397) (lf 1564735) (lf 8523604059) (lf 3375385)) (node (lf 1368103) (lf 125907840344261) (lf 130307766132901) (lf 3162443))) (node (node (node (lf 1695903) (lf 102264782405656) (lf 1695903) (lf 1695903)) (lf 1450158) (lf 14027432133) (lf 1135037413930598604)) (node (node (lf 963870386419859607) (lf 117661971955796) (lf 963870386419859607) (lf 963870386419859607)) (lf 136351858475160) (lf 1540278906820018198) (lf 17114718431)) (node (lf 10671579287) (lf 140200551866543) (lf 140202699579599) (lf 3162407)) (node (lf 32438613270563) (lf 56630687883331) (lf 1612349146650951718) (lf 3342685))) (node (node (node (lf 12013756563) (lf 1753174) (lf 12013756563) (lf 12013756563)) (lf 12550856883) (lf 16040730831) (lf 110621361574202983892762670)) (node (node (lf 7969822190145161576584) (lf 126458467762266) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015911276699) (lf 136903762026697) (lf 3326211)) (node (lf 2885984291) (lf 175926021586976) (lf 6778806307) (lf 3408183)) (node (lf 129205167022243) (lf 1035945575462789314) (lf 128108608659657) (lf 3408231))) (node (node (node (lf 99516339658901) (lf 128654940913716) (lf 99516339658901) (lf 99516339658901)) (lf 103916265447573) (lf 14027440328) (lf 202317522370640)) (node (node (lf 120409073868947) (lf 139654620758136) (lf 120409073868947) (lf 120409073868947)) (lf 4094074925) (lf 14899962010) (lf 3293453)) (node (lf 8338730055520019054755) (lf 15235375299) (lf 8634112179769926238370) (lf 3547567)) (node (lf 11879686309) (lf 8560262138234951729288) (lf 131407546245323) (lf 3359091)))) (node (node (node (node (lf 17717329929) (lf 3473789) (lf 17717329929) (lf 17717329929)) (lf 12819243183) (lf 1053955576194228418) (lf 59930565189677)) (node (node (lf 100615582834835) (lf 128655343566906) (lf 100615582834835) (lf 100615582834835)) (lf 105015642742935) (lf 14497259668) (lf 136904835801273)) (node (lf 1302559) (lf 8523341883) (lf 6376054815) (lf 3522841)) (node (lf 56628540203047) (lf 1026932878649893058) (lf 1062977070778040484) (lf 3162451))) (node (node (node (lf 1543675923) (lf 119856968712216) (lf 1543675923) (lf 1543675923)) (lf 3959857203) (lf 1695823) (lf 1135037413527748780)) (node (node (lf 1261025489527685128) (lf 128657088397396) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 94902964506261946789871642) (lf 122609976533143) (lf 17114833145)) (node (lf 14966579351) (lf 860289795624386718) (lf 1144036915530088606) (lf 3195179)) (node (lf 58827831861283) (lf 113812943986883) (lf 131407277777095) (lf 3440993))) (node (node (node (lf 46732801122323) (lf 1917034) (lf 46732801122323) (lf 46732801122323)) (lf 12550824083) (lf 14966972615) (lf 140203773485263)) (node (node (lf 50031738740763) (lf 128658162139236) (lf 50031738740763) (lf 50031738740763)) (lf 855787295844221082) (lf 1117012018962530504) (lf 3482023)) (node (lf 3422904355) (lf 5033730115) (lf 7181459523) (lf 3522871)) (node (lf 1053944578930204834) (lf 1477224663142154308) (lf 136355080093924) (lf 3539303))) (node (node (node (lf 810733705035423890) (lf 102266795671606) (lf 810733705035423890) (lf 810733705035423890)) (lf 828761849185206420) (lf 5704933443) (lf 202317387923504)) (node (lf 981886983818403986) (lf 103916399665325) (lf 745557) (lf 3244303)) (node (lf 55528894275619) (lf 55531042021443) (lf 1603340847750594628) (lf 3227973)) (node (lf 15906218149) (lf 58829979623499) (lf 130307900137643) (lf 3506547)))) (node (node (node (node (lf 1417373) (lf 3408255) (lf 1417373) (lf 1417373)) (lf 16040452267) (lf 7315497035) (lf 8389500973)) (node (node (lf 118209782161559) (lf 116561655005256) (lf 118209782161559) (lf 118209782161559)) (lf 855785096552431766) (lf 1761367) (lf 16980484285)) (node (lf 2080595991) (lf 8523341871) (lf 52232909938719) (lf 3277083)) (node (lf 127005338427555) (lf 1630279) (lf 1892455) (lf 3408215))) (node (node (node (lf 1812127763) (lf 136349643374616) (lf 1812127763) (lf 1812127763)) (lf 3691405347) (lf 5302214727) (lf 7449960527)) (node (node (lf 119307280507029) (lf 119861129461846) (lf 119307280507029) (lf 119307280507029)) (lf 11584834533905444192282) (lf 999917878962077846) (lf 2064632)) (node (lf 270367) (lf 1144019320927797406) (lf 778273) (lf 3326251)) (node (lf 102816082665643) (lf 127007486189767) (lf 131407143526567) (lf 3309923))) (node (node (node (lf 10182836931263069331474) (lf 100067638165556) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 1387141674136125476) (lf 1712209) (lf 1144045712696983758)) (node (node (lf 102815008792731) (lf 128658296356966) (lf 102815008792731) (lf 102815008792731)) (lf 1548349) (lf 1117012018828214424) (lf 3178761)) (node (lf 11476967587) (lf 6644359235) (lf 15772459235) (lf 3522875)) (node (lf 3288703013) (lf 128106595147973) (lf 1925227) (lf 3457387))) (node (node (node (lf 954862087519273109) (lf 119858981978166) (lf 954862087519273109) (lf 954862087519273109)) (lf 30239992635415) (lf 5839151123) (lf 203416228479026)) (node (lf 1946378261) (lf 139100906021021) (lf 696397) (lf 3178773)) (node (lf 99517413499043) (lf 11953868503918762827842) (lf 1603340847750348836) (lf 3227975)) (node (lf 3288719403) (lf 12175328513094859710530) (lf 1071986469458690250) (lf 3408249))))) (node (node (node (node (node (lf 141841429446674) (lf 3539321) (lf 141841429446674) (lf 141841429446674)) (lf 4228243499) (lf 129206375243971) (lf 1941613)) (node (node (lf 47830836387863) (lf 138550679928886) (lf 47830836387863) (lf 47830836387863)) (lf 11437260579116744491030) (lf 5704933445) (lf 3080313)) (node (lf 10805813403) (lf 1135011022429913244) (lf 1826911) (lf 3211543)) (node (lf 125355869642914) (lf 125907840311491) (lf 130307497681061) (lf 3457353))) (node (node (node (lf 647215) (lf 1245208) (lf 647215) (lf 647215)) (lf 1450033) (lf 14027432139) (lf 139104127639725)) (node (node (lf 819742003801809042) (lf 136352864600136) (lf 819742003801809042) (lf 819742003801809042)) (lf 136901614280857) (lf 1540282755446358086) (lf 210015244501054)) (node (lf 10805829783) (lf 105015911309487) (lf 122610245099679) (lf 3227941)) (node (lf 126456052375714) (lf 56630687899719) (lf 1612349146651181126) (lf 3391835))) (node (node (node (lf 12013707411) (lf 1523770) (lf 12013707411) (lf 12013707411)) (lf 12550840499) (lf 7449862223) (lf 69826438324327)) (node (node (lf 6789122479188201341064) (lf 138552827412566) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103916399648923) (lf 136903762043081) (lf 3227907)) (node (lf 10805805208) (lf 175926021685296) (lf 6913040483) (lf 3473717)) (node (lf 102816082649251) (lf 127008023109831) (lf 1071984270166769830) (lf 3506533))) (node (node (node (lf 99516339626131) (lf 119858847760436) (lf 99516339626131) (lf 99516339626131)) (lf 101716973740197) (lf 663629) (lf 7449976881)) (node (node (lf 102815008776339) (lf 138554169589866) (lf 102815008776339) (lf 102815008776339)) (lf 33539064504349) (lf 12765570287405265141786) (lf 3195149)) (node (lf 15235080355) (lf 15235326147) (lf 15504007331) (lf 3408193)) (node (lf 11611234469) (lf 128106595131529) (lf 13355929156955920744490) (lf 3441009)))) (node (node (node (node (lf 13020446866) (lf 3391869) (lf 13020446866) (lf 13020446866)) (lf 7449600047) (lf 129207314800843) (lf 7315742765)) (node (node (lf 47832447049751) (lf 117660227125306) (lf 47832447049751) (lf 47832447049751)) (lf 101717107859607) (lf 119311307415701) (lf 16712016089)) (node (lf 12684894365) (lf 4228341815) (lf 6376087583) (lf 3408153)) (node (lf 30239724199971) (lf 125908377215173) (lf 128108474179749) (lf 3195211))) (node (node (node (lf 1695919) (lf 109961363914776) (lf 1695919) (lf 1695919)) (lf 1450156) (lf 15906513101) (lf 1135037413930598572)) (node (node (lf 963870386419851410) (lf 119860995244116) (lf 963870386419851410) (lf 963870386419851410)) (lf 136351858458776) (lf 1540282755446259734) (lf 17114718399)) (node (lf 12819095707) (lf 140200551866527) (lf 140202699579551) (lf 3211559)) (node (lf 58826892337187) (lf 56630687948871) (lf 131407277777123) (lf 3318163))) (node (node (node (lf 801725406134829203) (lf 1785946) (lf 801725406134829203) (lf 801725406134829203)) (lf 12282388643) (lf 13893198023) (lf 140203773485287)) (node (node (lf 7969822190145161560200) (lf 138553095848026) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015911211163) (lf 119311307448473) (lf 3350935)) (node (lf 6644080675) (lf 175925887369248) (lf 7181492323) (lf 3424567)) (node (lf 837765199746654370) (lf 1035945575865450695) (lf 136904835915977) (lf 3424615))) (node (node (node (lf 117108525703317) (lf 136351522422836) (lf 117108525703317) (lf 117108525703317)) (lf 103915996881045) (lf 14027423944) (lf 202317522370608)) (node (node (lf 837756402579759250) (lf 139654889193596) (lf 837756402579759250) (lf 837756402579759250)) (lf 4094074909) (lf 122060489179290) (lf 3326221)) (node (lf 1351717) (lf 1017924579749298371) (lf 1876069) (lf 3490115)) (node (lf 12685025453) (lf 8560262142083443769480) (lf 131407546245291) (lf 3391859)))) (node (node (node (node (lf 1245321) (lf 3539325) (lf 1245321) (lf 1245321)) (lf 16040468655) (lf 1053962173398221003) (lf 8389501029)) (node (node (lf 118207768879251) (lf 136351925076026) (lf 118207768879251) (lf 118207768879251)) (lf 855785096552530086) (lf 118761551593620) (lf 136904768684216)) (node (lf 2214846491) (lf 4228309039) (lf 8523604047) (lf 3162395)) (node (lf 1324087980348203042) (lf 1026937276696404162) (lf 1044961022799544484) (lf 3391829))) (node (node (node (lf 1812111379) (lf 125354526933016) (lf 1812111379) (lf 1812111379)) (lf 3557187619) (lf 5436465227) (lf 1957999)) (node (node (lf 1261025489527668744) (lf 136353669906516) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 11584834534455804051498) (lf 122060287959238) (lf 17047716088)) (node (lf 14966841503) (lf 1144019321196298414) (lf 1144036915530023070) (lf 3244331)) (node (lf 10994520702001000833058) (lf 118210990497987) (lf 131407277777063) (lf 3473761))) (node (node (node (lf 29139004497941) (lf 2031736) (lf 29139004497941) (lf 29139004497941)) (lf 6863008549520194945170) (lf 16040714439) (lf 140203773485231)) (node (node (lf 50031738707987) (lf 136354743648356) (lf 50031738707987) (lf 50031738707987)) (lf 855787295844155546) (lf 977398781112287384) (lf 3514795)) (node (lf 6644129827) (lf 5570601027) (lf 7181459491) (lf 3359035)) (node (lf 1417261) (lf 1477224663142154248) (lf 128108541542600) (lf 3359083))) (node (node (node (lf 954848893111279762) (lf 109963377180726) (lf 954848893111279762) (lf 954848893111279762)) (lf 846776247694688404) (lf 5704933395) (lf 811091)) (node (lf 981886983952621714) (lf 103916399665309) (lf 745549) (lf 3260687)) (node (lf 55528894341157) (lf 55530505183301) (lf 1603340847750594596) (lf 3342661)) (node (lf 15906349229) (lf 58829979639883) (lf 131407411962059) (lf 3539315)))) (node (node (node (node (lf 1679517) (lf 3441023) (lf 1679517) (lf 1679517)) (lf 12819226791) (lf 663629) (lf 139104127639781)) (node (node (lf 100615985488019) (lf 117661166649416) (lf 100615985488019) (lf 100615985488019)) (lf 855784546461073558) (lf 52232641470535) (lf 16980476092)) (node (lf 6375596059) (lf 8523341855) (lf 69825364418639) (lf 3391779)) (node (lf 127005875298467) (lf 47833655337027) (lf 61029808365639) (lf 3424599))) (node (node (node (lf 3422740499) (lf 138548666662936) (lf 3422740499) (lf 3422740499)) (lf 3691405331) (lf 6375989323) (lf 7449960495)) (node (node (lf 101715094462601) (lf 125358687682646) (lf 101715094462601) (lf 101715094462601)) (lf 105016045559987) (lf 122060220711062) (lf 3162371)) (node (lf 270365) (lf 4228358193) (lf 6376005665) (lf 3440943)) (node (lf 129204361732267) (lf 127008023060679) (lf 131407143297191) (lf 3375461))) (node (node (node (lf 10182981046451145187346) (lf 102266661453876) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 1387141674136125460) (lf 5436465225) (lf 1144045712696983726)) (node (node (lf 120407194837147) (lf 136354877866086) (lf 120407194837147) (lf 120407194837147)) (lf 4094124085) (lf 1794139) (lf 3211529)) (node (lf 12013838499) (lf 6644392003) (lf 15369789635) (lf 3277117)) (node (lf 7315267629) (lf 110514274869385) (lf 13355938164705535475786) (lf 3285391))) (node (node (node (lf 1237015) (lf 125356540198966) (lf 1237015) (lf 1237015)) (lf 1396149973036711974) (lf 6107586627) (lf 1859763)) (node (lf 270365) (lf 139100905971885) (lf 1024085) (lf 3195157)) (node (lf 125905692565667) (lf 11953940561512800755778) (lf 130307766132963) (lf 3342663)) (node (lf 3288719399) (lf 12175328519692063703115) (lf 1071986469458690218) (lf 3424633))))) (node (node (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (lf 7449468971) (lf 129207314784459) (lf 7315742821)) (node (node (lf 47832447000599) (lf 139650191573046) (lf 47832447000599) (lf 47832447000599)) (lf 101717107957911) (lf 5704933397) (lf 3080313)) (node (lf 10537361557) (lf 1135011022429847708) (lf 6376087639) (lf 3227927)) (node (lf 125356406513826) (lf 125908377182403) (lf 125909316706469) (lf 3490121))) (node (node (node (lf 148439304618014) (lf 98966247473176) (lf 148439304618014) (lf 148439304618014)) (lf 401455) (lf 13758980293) (lf 139104127590605)) (node (node (lf 963857191877664914) (lf 138551887888456) (lf 963857191877664914) (lf 963857191877664914)) (lf 101717040857240) (lf 12617996332616565440534) (lf 1720444884026638398)) (node (lf 12819112095) (lf 105015911309471) (lf 140202699612367) (lf 3309861)) (node (lf 126456052433063) (lf 47834057990211) (lf 1612349146651181094) (lf 3178845))) (node (node (node (lf 10403111059) (lf 1638472) (lf 10403111059) (lf 10403111059)) (lf 12148170915) (lf 14027448523) (lf 69826438291535)) (node (node (lf 7969714099905612644488) (lf 139652339056726) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916399583387) (lf 119311441666201) (lf 3260675)) (node (lf 1335331) (lf 175926021685280) (lf 7181475939) (lf 3506485)) (node (lf 129204361715875) (lf 963883583378350274) (lf 1071983720075411622) (lf 3539301))) (node (node (node (lf 117108525670547) (lf 125356405981236) (lf 117108525670547) (lf 117108525670547)) (lf 101716973740181) (lf 663625) (lf 7449747505)) (node (node (lf 120407194820755) (lf 139653681234026) (lf 120407194820755) (lf 120407194820755)) (lf 68723570860085) (lf 122610245001371) (lf 3244301)) (node (lf 12013887651) (lf 13624729795) (lf 15772442819) (lf 3440961)) (node (lf 12684992683) (lf 7969930299079227113608) (lf 13355938164155175485482) (lf 3457393)))) (node (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (lf 91277957943850287122169894) (lf 129207314768067) (lf 68726792478821)) (node (node (lf 10256632915856673923090) (lf 125356808634426) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 105015642841239) (lf 14497259716) (lf 16712016057)) (node (lf 12684861589) (lf 4228341807) (lf 6376054863) (lf 3424537)) (node (lf 56628003266595) (lf 125908377247941) (lf 130307497435301) (lf 3244363))) (node (node (node (lf 13825851550) (lf 116558433779736) (lf 13825851550) (lf 13825851550)) (lf 1466419) (lf 15906480325) (lf 1067481769849749676)) (node (node (lf 1253401) (lf 125358553464916) (lf 1253401) (lf 1253401)) (lf 1531963) (lf 122610110881991) (lf 17114587327)) (node (lf 14966579355) (lf 140200551833775) (lf 1144036915530088654) (lf 3309863)) (node (lf 58827831877675) (lf 12027664488512367419458) (lf 128108608643271) (lf 3375457))) (node (node (node (lf 1220629) (lf 1867876) (lf 1220629) (lf 1220629)) (lf 12282388627) (lf 14966972619) (lf 131407411994831)) (node (node (lf 1269787) (lf 139652607492186) (lf 1269787) (lf 1269787)) (lf 102816351084699) (lf 136903762026649) (lf 3416479)) (node (lf 2886000675) (lf 1597507) (lf 6913024067) (lf 3473719)) (node (lf 1053937981860438178) (lf 1035945575865442498) (lf 136904835899593) (lf 3457383))) (node (node (node (lf 117110136316053) (lf 138550545711156) (lf 117110136316053) (lf 117110136316053)) (lf 846777897163571364) (lf 5839167571) (lf 1657385143260282928)) (node (lf 981871590655615122) (lf 8389107765) (lf 14698496154) (lf 3162383)) (node (lf 29140078338083) (lf 1613893) (lf 59930162520101) (lf 3178821)) (node (lf 15906250925) (lf 8560262142083443753096) (lf 130307900334283) (lf 3424627)))) (node (node (node (node (lf 1638537) (lf 3359103) (lf 1638537) (lf 1638537)) (lf 11745452199) (lf 1679437) (lf 7315693645)) (node (node (lf 100615985504407) (lf 138550948364346) (lf 100615985504407) (lf 100615985504407)) (lf 855785096552530070) (lf 14295793812) (lf 2072701)) (node (lf 2214846487) (lf 4228309023) (lf 52232909938767) (lf 3195163)) (node (lf 1324114368627269666) (lf 1026937276964839618) (lf 1062975421309026468) (lf 3424597))) (node (node (node (lf 3422724115) (lf 126454038577176) (lf 3422724115) (lf 3422724115)) (lf 3557187603) (lf 5436465223) (lf 7449960551)) (node (node (lf 84122774184073) (lf 138552693194836) (lf 84122774184073) (lf 84122774184073)) (lf 11584834534455804051482) (lf 122060287959190) (lf 2081020)) (node (lf 8191210140627843104918) (lf 1144019321196298398) (lf 1144036915261587614) (lf 3260715)) (node (lf 10994736874783114616866) (lf 127007083520195) (lf 128108608413863) (lf 3490145))) (node (node (node (lf 46732801155093) (lf 2064508) (lf 46732801155093) (lf 46732801155093)) (lf 1482805) (lf 16040845519) (lf 140203773452495)) (node (node (lf 10404224882845128286226) (lf 138553766936676) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 846779546229620890) (lf 1117012018962530456) (lf 3547567)) (node (lf 87650737709102135901454371) (lf 6644342851) (lf 106993846205060452603936802) (lf 3391803)) (node (lf 3288703019) (lf 1477224663142137864) (lf 136355080093896) (lf 3391851))) (node (node (node (lf 954862087250813074) (lf 116560447045686) (lf 954862087250813074) (lf 954862087250813074)) (lf 846777897163456660) (lf 6107619411) (lf 811059)) (node (lf 1286173) (lf 139100906021045) (lf 1024091) (lf 3293455)) (node (lf 1315079681447600162) (lf 55531042054213) (lf 1603336999258325028) (lf 3162439)) (node (lf 8707709976289488486564) (lf 58829979607107) (lf 131407411962027) (lf 3252619)))) (node (node (node (node (lf 1679533) (lf 3473791) (lf 1679533) (lf 1679533)) (lf 16040452263) (lf 630853) (lf 130307900350669)) (node (node (lf 118208171532435) (lf 125357748158536) (lf 118208171532435) (lf 118208171532435)) (lf 101717107974297) (lf 52232641470487) (lf 2089087)) (node (lf 4228112407) (lf 69823216705591) (lf 69825364418591) (lf 3457315)) (node (lf 127005875364007) (lf 56629748359235) (lf 61029808365607) (lf 3473751))) (node (node (node (lf 5570224147) (lf 139648178307096) (lf 5570224147) (lf 5570224147)) (lf 3959840803) (lf 7449731147) (lf 8523735143)) (node (node (lf 119309428007063) (lf 126458199326806) (lf 119309428007063) (lf 119309428007063)) (lf 105016045559979) (lf 119311441764553) (lf 3187075)) (node (lf 270361) (lf 4228358177) (lf 663585) (lf 3375413)) (node (lf 102815948431523) (lf 118211393151171) (lf 1071984270166999238) (lf 3391845))) (node (node (node (lf 10182981059645553156114) (lf 109963242962996) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1387137825643986964) (lf 5436465225) (lf 1076488969238724782)) (node (node (lf 102814874558611) (lf 138553901154406) (lf 102814874558611) (lf 102814874558611)) (lf 4094124077) (lf 6376087635) (lf 3227913)) (node (lf 15235063971) (lf 97322144410151951708749891) (lf 15369789603) (lf 3277119)) (node (lf 4094009381) (lf 128107668906183) (lf 13355938164705535475754) (lf 3342703))) (node (node (node (lf 30238247673875) (lf 126456051843126) (lf 30238247673875) (lf 30238247673875)) (lf 1396149973036711958) (lf 6107586579) (lf 1851570)) (node (lf 4093878293) (lf 139100905971869) (lf 696349) (lf 3227925)) (node (lf 125906229436579) (lf 117111478853827) (lf 128108474425541) (lf 3375433)) (node (lf 4228259887) (lf 120410416455883) (lf 1071986469458493610) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p2209013 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19fa3f6c7ed0cf524ce2a68932933f267c12e4ad1846608c44394acf8982124a566c13109792b2e0048a9f80162a7a564c5450a8e236a377c8070ddd2b1e1b1841293a716944e9857294ab19ec52a84a48e13009c04786f50fba1c22562c30b0d612b0e119825a95830ca414e4abf846224a255ec24b05391e5e3ff87969577092c33f47c18ffe1f02387c7ff0e1d2ac6558881e95730a9c34a4ab78bf213c23c1c7ff0f052ad625f890095671d3413f47538ed61d4a558c7cf0b492abe2fc82d8955b012c0764aab8c6e16924b4c96907a52aa62ac8aa7848619fa552c3a5154712942d28aa18f9e1e7a54fc2550cfd2a764d68a5f0d492a6e48884a48fcf1fa43f34a99874a2a5e23383d2952b175c2c84a93849219fa548c3130d452a3e31f83a513aa1a82546c08714a20c6452c827e951709fc49a827c8de71bcc01347b78f721eda544c36f0ae52a1e027825c950b091437c4a83848a19fa540c7990f5d29fe33b85a694fb19ac40bc81714f720643f047b192fe1ec253cc2a3019529de31b854d0b49252e2b4894a92eb01f44ba4a758462096a536c04f14d929ce034827494e3026c4f54a6f855201bc1554a6d86de1252535ca570cfd1f362fb82d88da31f34368881d0d4129a6302857294cf0ef42e684c507d92996262869494c70c644ec827d14c320743a6c7ff0e99297e40e8a5d8ffe1f3252dc2dd056d29663d087b90ea1295e00380090ad529563cd880f0fd9294e3cc87f894a3021c25447bf8c721a822bcc6070af11b3e2a386830ff61b3c3df86070ae91b8e00c83f90f161b8a527c19d0b8d293609f89c49497151c2ba4a498626291e09f8346948b24dc13147698d1215d236bc6d70ed1290e20984ee8db3205c36c87bd0ae9290632285a4947f18e451ec5110d4123de47b87c094770a84121826e9473119c3354a3788ce19ca51ac3a50b5128ce32285a694630dd42b94a2f88f21afa516c13f016128ae0438a29861a09fa513c60f0d31289627f8a2388e611d448c46118a8e18441bc85728e931d2440c870a9443151c3038572943f001439686c190121b0250ec13d0dcb1b940134a1b83be28660ed8344942f0e6c2554915803224543954a1583be076c1a64a13810e0a02508c9c307a5243e1d284670cd61f8440c890e941f08c413f441b8bce177c20d83f8941b04ec18b834a9417015412e498980ae2622504c13f0a81281e16e8346940b01f425e4a0384660b7412d4a018dc600624ffc00b0825246e1bb85728d7f1afc48d49fd874a12924fdc05704b91a9e18986a68f17201c3c5430586c6109c1cb4303860a006c18149f982b20a3413949f7809202924fac19b0b8527ce0cd85c093e315642ca49ef918e130445c49ed877616fa4f5c4c3097127a63fe86828f0b1fa43c249e78c0a16424f2c18b04f9278e3ca87fa93c30c6435149df89921a524eec6050cdd276e28889d986321a924ebc9a513ab258c252479d8ffe1e723ccc8190f31274e4ac87bc93a301bc24949cf8272032a3afc6f50fba1d7a4e6c54d13970e942d246f98ab619fa366c0270d9a1be24e4c6a90696199c2a049c785ce0ada4e2c4670a81270e3e488190efd27061b083c8937f191c35049bd8462097a4ddc2a10d2926e607582d8936f25cc3de49b5826a26ce10e833893630e342c849af91ee1d0a4d6c63f135715142d249a98a8a18fc2d349a784960ca416949a58a221a924d1c3bd0b7d26864b987ae933f1d04386499d843a00ba4cdc7650e83203c3a04999901e1efa388c7b90e21265e1c4848e932b1d2440c87628ffb1b443fe4715900e1c5238bc24505a51bc601380d90de2202438b4993881e13ba4c8c6d9102e1a924c7c2f705a526361368596931720043e785a6931311bc245498784860a8414b49858a42103427849838706123a4c0c629004125fe407880c92fb130434a497b8a0a12da4bcc525097925de49b825a92eb0e6c25c4795901e1e524b9c819102d25c64ac87f892df15dc344c9390d1125b629184bc92d70e8c2d249698f0a1fa440047558db21d524b3c3bd12b91e1e1cd895c8dab1b543c34965875a129422285a492c71e743ff881c8ef71fdc3bd451788ee145c4b0c3ad0949257e1cd85a492bb12fc25c49378d1224dc3a0495b84860a8414c47378e361f7439b495990321f224abc3770aed25562a2857492a7130425b495183f606d24a7c5950b2610bc1c8494d88aa25124a5c1cb0c0525262a386070bbd251e2a3860f0bb91f5640c87d4928b08840174943885207a40104941838a0b6249fc2c509d524f60dd82d49277157c33f49398f7e24de40787fa926b023404588fc926709f42d3874f0f9f1fa43e7493184b605b42cb492f865a14b4358492d85a624ae09a84ea8f8703ac27546d38da61f0a494c08704fd249e2b0867e924b060c2cb4917800a05d448b492385f62432490c5fd0c0607d448fc42900411b9637886c380321b0c372491d8c6e169a48dc6bd00092466002891780321af448ac8070dc5244e40c874892231e6436c87f90d05243e3e485a4921b1894311802092171034484c52709d1241e18f86a2920b1854481c2ef0d3124061de84b487670ecc47fc40906d923f60c8819311f7001401386c110121bc247cc6f1004d23de368881091eb0d941b185fa91e7026c25c48f180de1252477c1070041) (ReplayFast.packedGroup 6 0xe6c1e94c018a9615243604bff8a222f92048c03b01212ff62ad859297f705840e64bf98d8a046c38c80d892f71d2c40d827f0d4a01f44bd499b85ba266a5fbc46f118d2fd6186888697e7131c1de84b897e30f140174bef979e23e25f6c05309151cde06c8737036d2fae2a388c097d313141f7499b80ae291c4cd825c97cf15a40e085fc97bb0c4c5ee86a497cb11bc2544be385ba2f8609d834697bf021c4124bdd903a1d0c5ed881b0eae08cc18982dd056e097401a80d90e3613ec3654bdb84660b945ecc05904b91bc630b84650cd503e641186d710361d5c40e874304660c4c16e80f8840f081c3784bd780ba1bfc3794bd5889e2b1a5e9c55111f52f463ad8822979f13fc27d86c2979b12e425b83c3077e14d401481a288e711cc23a86be979711fc3624bc989862f1e04d84b6978b154c5e1c47d0ed92f0616e825c977f130c2474bbd82da280a5ddc5950b2207cc0c14bb981360a5a5dbc7770edd2ed623388a297671e2c5004bb188de2a3a5d7c9630d412eb64d28a470dae208a07cc25d056e291c1a380f9006a045406c805d0dfe1c6218fc31f04fd2eae2a686450eda2ea640d86a0974f1bec02e4ba588aa0f1a5d1c5590b9216fa5d0c60d14012e7e1c3836c973b18343614b9b8ab216425ccc67d052d2e5e02e86c70e012e5611c8b849727035448c4b918dfe1b9a5c7c0050ee92e362a28547116219344594b8b84661db25c4c5450a962e0a5c3cb4f170b1db440d4b8388760ec4002877c970313ec5004b7f8d8a1e3a5becb7d0a16144445d4b7d918e141c4674b7b847209f25bcc1bd0bfd2dde24a836109712dd62958b738a5a00ba224c44908a60fb25b8c00d06d212e236dc1cb0db52dbe23284610dc92db64498b6b861a0ada5b4c08709592d9e09780ee96cb066c2e34b63805a113c301879303992d8609980aa88d711242354b5f88a60f3a519c54d14652d4e5a98b5d86261a925abcb5711ce183c46c4b5b8c6e17725acc12f01d92d5e4738b5111b12d56564860f0ae52d4e4ec887296a3151c2b94b4f863e1a925a6c52f08ae14d401481330cc616cc25c4b4b88ae198c5a4c0290a6d2d1e2b48533848e19fa297c533005614ba5a2c5670cfd2d0e09980a696830e241f34b3f826602b259ec5630b7d2cee123867f02be09ba570c27104ee091c0c249af8c121854469481981da13ba407c55b070e103c24b85fb0f2613bc30f88ee9013002c0b384110c05201e05082968fe70d8c1c187f28fdf001c12487ee8fff17042e383df0bb11fde4d786988feb007407647f38bf61e4c319476182b61d823f8c8270546216a3f7c0690fdb09cc13881f103091fae20784070726123a3f4c4cb0fbb173434a47bb899a1a5404d8ae112ba03241ee84948f730934127800c8f5b156c1c387a5881e0db23d0c5cf0d291e4e2fd81e90c051d860f2818280331d8400c40058ec2001239dc7610e751ca63b087288dc31d8437047038ec21c0a013c7ad004d1b263d686c88dd31f7437446cb8fba1b2a363c7dd0d8d1b163fb86c48e4b1fdc39247078fee1c1a37fc7f70dfd1b7e3fb86de8f1b20243c6473390121cca37ec8090df9120640384808e63201c398472b900e1caa38fc7ff0e3d1db640787ec8deb203c37a476b901e1e923abc80f0ead1c7640c871c8ddb1dac376475b8ed61d6a389c76b0e250d7e3dc835e8e7b1ee43d041578fd2055a33dc7f50cf51c863f9867a8e3f1fbc33d471d8fd619ea37bc7f10cf5155e3dd855689031e4c240435f8eda0d7a107c73d041d055e38f81568deb1c740ab46ed8e42055a013c6f7004d1ba637a802680331bb400c46e78dce0062365c6e90031001636580048d931b2400246c78d8e0012362c6c50009274e2a289d294d7012c5354adb8a8a2b6a593c55b164d27e612689f8939b18dc4e64aef849a2bba4c7c245131d27d62b289f494cb173c532495183ae2542563c427158d285e141827f031619e450b85c4967315142a785510d7b00140bc86bd100e1c8a59bc01f06112cd620684e896670f142e34b3184fa2cbe53086a2965b10342b0864f0bf51f6e3f487da965717cc27747438ffe1d0a594c25305a51f5e40787d6964f187c2fd84270b212036343880d0ff52c9609782d29647070c16846ef8dde009a590c1e9039d2c7e106820b04f92c76080825c8dd700643d686ea9637146423b84a4963327a43f24b178c121a6258ac4f711591d7e3af80268d831b0400247738fee1dca589c1ff03fa09f2588c67914a11dc64048770961f181c4594b0d8086041c03c4b0b82c605841684b09810e20ba583c96314a12036407880d0d312c1631a86b0960706442a885a69603142c57fc6450d412bf60e582d095f70dbc2bb4af9876a12d257bc5230d6125c64b8868295e72bcc2d24a7b8cd61f2653d87c895eb11dc4564af38cea12aa490c38b0b211b6e16c82d102122482316c0270dde1b6a315c62b003e18b23bbc8070eed2bc611c831f056d2bbe0ce829c95db007400d862e866f04c409a8952866b0cdc014833495d70e943418a53095929f653e890695d3086c0e74ae78a1e150421b84a495cb007400f830095c30a8c04d8ae101962b8e1f084b895c3042c0a08129096d2b7e09a833895bb119c31b86090cd52b6e34289710b512b66139826f021e01d256bc23915ab0c3413e4ad3845e)) (q (ReplayFast.packedGroup 6 0x11dc28384a486471d7c1914d4d81460a726a2c4771a89352e32286a286e30dc42a485769a9308d435f4d4788b60fa26a2c5190951350e1138b6e9a8314643524d3f88ee141c2544d3d88de1db269dc4e908ae17ea69cc6530a4e1ac269bc097055934d610e81a29a6704fc02b80b09a63026c1564d2f841234ba0a8c1510292096a48ac915032934be0fe83449417156c5054d2d847a11d43b646698cd20d3250bc74d0f3a285a695c2f704e934a62a1867e9a4f119c3384d2586560b42691c3a7143f287c0cb4a1985d6286412d4b1d85da2c72690c2ed027a338268fc4c30929347635983089a37072416c4d1998be004268bc2a901893456110833a9a27072419582d89a23073c16b4d0f84620c5c046827e97b30bb45ec4a07861a281a686c6390d45342e2838a509823143c6084d0992261eba683c1a10b8d341610b81ce86430c84041827e9a070dd420e83d294a71a1c52984aa8ebb1b2c3ae4d01887e33fe1a983f899fb02342544cfb8d0a1c743fc498b93161a125f1c31117c533e608180fd81fa0d1a67bc4c7096d33d61138b1f0cd933ce1718698901b0b9c4064cf180a60972677c17505d6096a676c20b03c21b92675c1c90bf933a618c827c99cf04d409782d499cb01f409c80c499c704fc670c34713d21d9a66fc4730e4605da66ec5490a961afa66dc2ef04b91fde3fb825c99b317341e34cd7825613aa66ac141024604a42754a4b889e13ba094c129028118860ba8a4a8c3f188430f802099a701bc1384cd193860f52667c3ab075a23ea666c2fd05fe0082665c7530cf5332607184ee998f0d841e74cc585a6079c16c4cc3963219aa660c203029e06d265fc71705ae08645904cbd8a86317662e8572997726643f14cb984fe325418b86ee996f1f043a18cb58aea32ce33b825a99630a844ad829500820c9c0534caf86520b42656c41906f531ce63985729957152c11a871e922f05cc48b4ca78662029a652c54b194308d43b64c978c2a151431f8ca50d46325c2d287cb14ba25fc3f28699067a19b264bc63f194a1a8c65086a10a8a185465387e50fc61f044bf89550ae61a6420f810303be325a654c2a10529329e31f8ca50d42185429c866a994b151430a881d10361f0452e897f12aa15cc4d4869903be052420f81030dd61c9c48181769947130425a4c978d86325a650c63f0c2a08240ff89a90f9219b264fc52b0cae1ac264ec12b0149326e2b18c998aca003264bc441024223e264ac27f04120a02649c051046e097248ec54d123932461c48bda991f11e43604c8d8972114c4e04c8b88aa2702644c04100e5321e02b8936990b052c0ec81b699071c4c3d14c6f88de014c637475b8eb62052640c0d501a2017263fc227068931f62a3871e98f711bc4244c7987b60d841c94c7194ba1e746384c778d421efc31f88da98eb28844db87be98e71b4c37b49818c4e2602638c3a51853169433a84a497c32f8447c461b849a30a2174c2e90c361a6207cc0f9108131be04784a898db18643364c47988e17f2635c36318d3109c1c94c6789d63196613849698c71a5c35b40f981f22162630c3a507a5317e36f86e698bb0dbc2474c5b827e017228ac51507a5108623284210cd531662a986c498a3013c2494c41809e24da1cec39d0f752f761c68bdb897e123a5d9c4c309252b0e26887a09563108c3354a6388ce211a4dfc5930b2e173c1c8497b8dae2f32323c64707462ac44df47bb88f2129228ac7990efd04762e4869481f31ae4119831305ba03e442487bb0a0a142c28a85111096266c41284c9180e12dc421807d12f609fc3a087570ea62f6c08e88230d451eee3dd89cf89e621323ddc4dd04660b7418986a510361d5c15a88230dae20743a18ac317c607645ee40f98d720abc07c85050a161444426884b0982254c27584930256011c613806d01d903e624186b9062608cc352881d1036208441187430f3a1edc36b8c41104a133c07c884d14c6210c15187bb002e211c23389cf10962f245d9809b09720cdc61e4a6384660b741898757056e035406882b514c62b0c12e8203029e076462847bb899e0a8c3ee87a10f762144427884b0a8a11dc3b640f98906137407c4c5788de129262ac5cd1345314e3bc83ae8fbb13443ee4a798136132453c4901898a24024e7c4770952150403e89ce98a3017437d87310d7e2f140db4c4f96b213ba626c4cb181530be61784e88dff1bfc02e4c4b8b2e31263b08600988f1d842c94c45849e19fa621c8230dae31061898c3f85ba291a61ec4530a6930ee2338c3981fa1502231c4630c1619aa61bc24d186b15a433f4c33849a24ea618cc2709dd30be09784ee985b10742a04c2b833e171a614c1990529309e083804300e530960838496840f1d5c3b2411d8466097415b82b500a604741034c238c3a1a72610c6d70695282e30e859685cb08cc1728a0a983f0c4c4cdc23313350c7e11c831e979b0b8c5234bb381360a6c14b824d049e2f340064b1589fa2c521fdcbb307f5307608d803b01b1306e08f811901653066090850f11f1305e36587a8926f24dc12e4c158e8a1e141e94b9197220172609c03308f612a2608c45d0a81303e33e85c0981b21dc4178c071155302e1c6848e98130e1c2474a878e822a1c2494c0789922f1a4eac4430949147628e89d5137d301631c886a9807) (ReplayFast.packedGroup 6 0xba74ec7250dcd3a6e29680a30b7a12f2714c40f03992cce71482d0833b06742b2802f0cae2cca74cc02f065e201c3584ad995b23a5e03a801b03093a560cf832f05293a4e32b8659005d3a465ba84bc9d1f005c26980c8818b031408281409d1b0ca435841798292080c0ec81789d170924744c2470019294e2378a529d0f00b4015802101de1034115862b03ed3a165678d7b021e10bc010472389d613a40718407004105e60cb872302f13a0e151801496470be459141d183ce0742519c32f1c751b4632286d114652e962e08ba50b85071e0e3802e9d03153467d4e7f8b8e17042e583c69cfb15347334e7b85ae04b407749ed8b9627b273cc69d1cef0bec73ac2f9004139ce17d89809ce30fcc3724af1863221e2537c26f14de09d23f8c4cd091e0e2424988ef03aa39b41bf800d1816219c036836f015e033c42e80f301da2d64015802909d22b1c2b4890d03821a742fe82db0c6a39c443686b30cc621c43f48a910fe2206c3ab8af09ce318d42b48147196221c4326867f10d209342a2885b0d0625bc186880102ee33843f38727027a1bc43754e6f837e0b42723c2cd1c8d39b60318df29cd711bc67d4e6982ea25540f1825a9ccf08cc67d4db78a8e36da732c5630019398e0f982749cc3149c294802e9cbf201c14e4e5d885e125a72dc1f503e609da72cc90d0bf9395e25a84bd098e029272ac45109d1394e02080a4964b04d45924e518cfa170c59e8e4f843e06826f2c63f1bca26a2726c3190d51073630085fb04360732636c22918d939262fd8e490bfd392e1868a8a9c9315a4723c219039939163e7881f0c7e28f2721c511151d2a861d289cd154212b2720c0a1053938fe128800c9c7b00240534e3b8cb21ac270fc12b1c3d38e609a8e349c6f172c2e04e35825a13aa719c0e305ad38c61dc84b493af11bc4eb4e2f88c219aa391c72b0e452dfe0d98b7e9c5b06440bb4e2b8a9a1772432c46f08e2218c29188649c5306a42ef4e27898a376a712cb5d10b9388e42e823910b5388630a888e9c3f011c0764e1d90b6209c42e8e1b861a2f3270cc8a1152f0ddc54b4e1789fa22c270ac5450ae535b66b688689c2713a4212c447084a11a2708c10f0611383e16c81610345366e2378a550cf60eb41d587531515145623783a506ee119c28a89fc9b2f08c40438057027e24a43a480b096ab0fac1f6842b072d201e10f802e8c43176c5aa46138c26188232ec24f100d196e32d802d0cb932ce33b8cb298df015c6374cb18d3e03e25c4c24b19611fce1b287f2901319f44044b838a8e366a1acc35917050d761ae8b8896c7115c5b14a418a9a29026c0c5471b012d962b28b64995f15a46cb4cad86a632b208dc24b195d024608d8090973f15745cf4bfb842e2fea6edc44d1bb536a62c18da89abf056c6af4c9d808e32724f6c9ed005d354e0238d529c1b24fc37c4e0b85462b0a4e4c087027e14444e48bfe9c1314441d283d318521dfa703c2510cfd287609d8a1c9c0b119c6614e0389923806152869494f7119c31b8a7b139937fe1258329052937f6121809b053e0a626fdc00700e5372e1218ad91b96001c6cc4df985ce1a626fbc163034137d60b1867e8ebb056c0c2462d85ee1a72178c75d05e10ea61d485a4802318b40084df3899a124a6f8c06f04e937be03e896c9bdb090c493428184620a026f5c54b029215d26c7cd8f0c9537a6303866c9bcf00240394de594be1aa26f1c5450b4d32a61218ca89bc305640c24ddf8c3228026eec50b13b1376e1b383c893930c643d1879d0dae1ecc40e89c89bb308c412e47f3870e1fca579c3a515e5375e08f84a89aa3089c6a849d580fa031a28fc0850a3e12a2222c44513a9375618c89289ba7103c2744dd18bb216fa6e7c13f0cd319a42a04dcd847228a26e5c27300822b626e4c3690791371e2f784e89b8b011c2754dc386d20f3a6e0c299052e059469a46658c0a199434e82db068936fe31b860713a536f64b889cc9b7725c42d24db981d60b5a6dbc60f0ae936d624b806309b12a962378aa49b6714d425b4db186ca0e5a6d7c0eb09dd36b623383770cd632ec2b94dab86ca0e4a6d4c3651ad5369e3b6874b1251369623b8b851a81368e024867e9b430f1c2df4d9f819a032c02080ac9b3b0bdc12282d09b37181c2ee4c6991ea31a26ccc2991a6a0a5a6cbc1cb0c013646139826f021e36426cac24504de0bd617982f50041364e123855f04e609bc2c98595021e10bc6c8c1f50041363e36687de9b1b09446c5c253001930a64ac87991851362615280149b0f038c0884d8589aa360e00a83e89b03181c48d4d7f8a4a35f607384ea9af713042474bcb88fa2f2a6bcc24519a535de2ae855f001935d609980a4996734b411d86c48adf15bc6594d7380d201c40774a4b949613aa6b8c23104f935be08780729adb18dc4354d5184521b923ddc3510f751b7602b813f1aa202d45e786dd002535ae217839295571a245104a118a9a0e945088aaa9ad314643504d678a8e33ea6b2c4cd00e5358e21384109ac304240764d5f83ca07324bbc23112ed35762b0864d0b8d356e0c28274922f147c18e86a886f30de41b989169ab325941d583fd06bd110625584410951355e0b9823504bd355604380b093c7278c2454ceb8ac219446754d538256029a6a8c2eb02ea098a6a7c3a50ebf))) (q (q (ReplayFast.packedGroup 6 0x38e479c83391e7a00b429b86b5159e3a1c7654f3d805a2b1c79e84ec9e7f0d841e34f3d8fea00a474384931e721a3435a4f398d5e3ce279dc893111e2aac44a4f398fea3b2c0968e8709d2109c1b18f1107253cde2778f3581d60032798c2cb0cfd1fd63fa830503a213bc793c0eb059600341b2867e8feb0c1478a87f506720c1478a8909005d20666b0869c8feb00a418284ef1e4e13a435787f507c600b440c8f309e67042470f4f318a6e12e470f8f2982121a72743c0431d0d3c9e18284e90d5e1ada771cee311d13c8e02380a71d0e033278cc9af0d3123ae45c84fd11d91fd61ca839900121fd240cc3db06c20e520e8c1d11c7200bc40c8f2311d63c62791c55f0b1a3c8a78cc81903a238e4017832b1d960b0434e8ac709d21414128830b06de3b8478c4f0584a23b8240cc1d1103238e4017821904423c9c2af858d0bfa3ca456384e90d1a3c12797c8a711ca237c462883d15422212782c99d005e08642af816b048e0c2c3578f049543021c5504f058a0a3c12796c4af078d3c9e475881900523c9c1f18f29800e3ca2795c81319e53ca62498e871d953c9e014800b000e0e4c00e80ed1d953b7e4d78edf11ad3c9634c888f05ce219a475c5691e2d20660e8800b103223ac2af858d1e3e3c8c01780e9026a13b4563840703960e442fe85cb0cc53c8e128821d1e4307140b54f1f8656313e196802e91d720640e8800b06160dbc1828395195e13a409a802f133a0cac4758c4f0a0a3c665648859109e1a9440e87c10ae626bc76fc60711c9313e34e82c109dd23ae0e2850504a217342b2816b02da23ac352881d0ffa271e341885491d723644738edf11d520660058007103215fc1cb8305003a313c274481983a23c641f283e3103216342e585cf138e2b1c78b802f026a3c5c71a802e9e3b1a94351863f1ddd3c6e44a888b190e20aa78bc221043217f24e3c30b1e2e13a42828135128a00bc4ce85fb043205ac1178247049a13bc0678109020a1a744e38f0590b21a9440e87fd0d0a32c444a49c7826a0c2c29182a91b3e215c4208f050e963bfc3ab89c69033002c1cb83051e2a007440c4f1980160e4400e84271e2f206478ac135025a13b240cc0071031325e015802d067128d651a80f91132223c64b88909d0f041c07641d180563a1c01681d106713c4e434886310e239147764a3581f2225a4f1c8c711c228d445441d183a23a1c016802b000e149c2748a4b07fe03b408389e31e230f8c2494f0b9e16235a786c233138d3c2e51088e493c7002c1c9855f13c619fa508c46714213c064e687c98f922b72776c86910c621ac4e6885e9beb37d42e349e3849a0cca0e8ce87005a00ac0058eed0abe163478083ff081a26fc1c883e307ca172c0e8428993c61a0a0e8c00706161aec34e8ccd066609340e8816b03160a4c1448f0f1e1a22d478586869e1f0324065810b00f13c367858687112a20ec4cd886c9e17200440287cf0dae3c1c48e88529e1315342d34f07912221a461f88369e0b3b8c34187fb0eda13f4781c8b30a9a22c2780ce87005a00ac48483389dff2234237888a9dfb0f8c1ed84b49ddb3a1c016802b0016001c1cb8305003a03b477683389df715cc77ac4fd115d3bb629384ec9dcb234c45e88d1113e0e945204e8784a224ec1288ee51dc2292c160869d01c60b34743836f1dea1414290844f195e3bec1c48eec9df73be4774cee9114d3be656489af16ae31dc40e87c114ba3bde2b988d3117a23444e6889e96af22a447388e116ae32ec56e4ef584a2292c16080e3059a13a41ff8eed80423bb40af867e9de73bbc64b8ef18a2222f2777c511117d3bb6016822b03ed3b967038ee49dd70e944604ee991da231447288df1dcf39144e641a7834e05aa772ce87060a3b92564cac911a615344684ee589de0b0434e86b69dc713f445a4e078abe381a770c5650cfd3b7e2a3896e9db722f451088c09d0f094449d85271db609440038a4b059a0b0407184e90cfe0ffc0af8e869dbb13f44554edb9db60ffc73c4edb89da0b0434e474b8e961fec341888310762afc4614ed990da21ac55588669daf09146134e3385ea38ca76ac13102560b62769c12b008e02b2768c6070a8e31ca767c25305b13b362ac84b9096e114c6e44d2b848a34aa765ca4b158e13ba764cc41092d3b1e120871c9d8b19343584ec39d1619fa760c24900193afe33e82729d7b1564683470b8faa1c2a75dc09f09793ae626189d09a3304f409f8d1896332c6451b4b938b8e17142ac85d881a303445c94ea9860a0fa2753cb7515693a7e64d85c697e3025402649ed8ab227b25b9c093055916f6097824b05b22c940f381ce833b06741dfc52b0d5e1aac5b9852d0a560efc0cf85bd0cfa093475345bd833e0a7475484b316c90efe127802f033e39020cec19d1d3e0efc197833117e10efe74f824f0d6216f4720419d833a1ac47498aef1d5a12f20cec32f06621ab40ce8bf1001a158c1df82930b8d3ade1738df90eb71d6c15b4e31897e38c275ac32f066200ba759c4970176123a758c16916413aae74f852d1d550efe01783bf1d213abe198809705353ab61e1800c9d27028c7494eab9d3e14ac0174ea99a9a39047498c9b1d4f3a840064d4d86623532752c2ef068d3a8e3bd86e69d430f0c2e3494588ae04d44a24e9f814212f2327c6510c9e) (ReplayFast.packedGroup 6 0x30561178fd70926013c7f38889112e224442e888d074a119c1778c149fcf215c42882e3009e08bc420884b108e0e942338c15982a0972744ca931d113f964248fe389fa215a7f0c5d10b9e15fc7a9858d137e00747efcfdb0cfd3b7676e88c49fbb09d413782a500e93f6e2778c2f15593f6631f8a909faf3dc457b845507913f5646f88c51532229a7e9c7b90cfd17462e886b89c2f385c46f48e59f0a2392322c6a51f1619147c74fcf896e3f1e22983c89f8b011c0064bf597ea22627a5cf4b112d3ee609584bc97ef2fdc45c4b4f969e1a827b3c111004104160828aac9e3701b42494d3b881a34ea0e3c1c71e353d96288888c9ec304245564f1b8bfa201c7b345d18ba215fc35d869d1e363f3c79e81091f8d3bae46d88a3176a3bac1e94f3d89d613bc2938ac69e37174435d869d05b615fc0e8890b1e3614a429186ab1e7a19fc7d285fb0bfa3ee411784270352079c6668021001a043c086824f0092175c1f183e5071a031c4208fc51fa63d8415a4f1b9216174435d869d05b615fc0e884eb1d8a13a408484271c3e008466681bd005e048c33f822f0f723c6c2eb439f926e0f4c13e803307460e7c47e4f1b819e0f8c1f2838d1dfa2c3442080c71e363d947e9cfc310aa321c4124fd1917e294441b41dd8ce20774335420585720adc10281b69f9f14a40158ac709d13f3601780e1037a00827e5c87510fe22046de887892d30e944b44c6190ea21e42338c609f9321d44fe887e98c321d4630887e9f8f2ab433f4fc59e36217274ece9d02ed3f0e18688769f6f08e43b64fb5805e2d9400645d18d721744617802b158e101c63c81d11f72174a7c9c1931f07022c6674f4f9e9e21ca2e8c5d30ba207445968fb50bb23c441f183db1f6e3ee429b47f585561fb22e8cf931f0617441f18f9b072e0c143fa4f838d723e4c0e885270a462b1c2778f991f06124c1f185d89f073cf41cb802f003a007c32c8aad045a2d947c14fc18bf6086c3004b4f8c7e22445a7887e9f7f3e940064fbd8052198a0dec655037a17f27ddc6151bf13ee67628561165a14a43558d5d0bfa085c0174fb78ac22cb425a8525005e193c2fe85c7037a2fea7dac561165a0e5c182801f0c0230bc0e381cc9f6715cc792c8f71bf13c2e76f86830ff626644bf8f0b0ae63c927d8c6b11f5a13a2771cedf06de3b8c34187fb13323c2c7d7cef516a23e127c4cf9b1f113eb62288ac69f573e2476584930a523a1a7d4c31910e53e9e020800c9f4b15a40e385fc9f4715a40e086009f3b3e740104b73853a0a545b9800c9f4312e433f80a10ad200327ccc4e91f3213ba7cfc30d11053e765f3800c9c473a1c13a4ad195a2388a4d2c8c11f1626927cdcecb09263e660978e869f2f0eac2524f95833e0a727c9c4e91f120c127c8c1a503a6088a7c7c31311213e3663584e89f170c4c4494f8989d23c447c3c02b158d1fd6277801d0fe93e1627e88b29f07074c11185b10cfd3e0631f863911b53dfe564881110261f043ed857311a62d6c4684f75848a3dd2109c219042607da688c325049634427bec32b0a4e00ba7bdc1c30c013de628888c09eef363433f4beb97d622f27bac251030d3dce33e856918d13dc629184b4928b09144a24ec18cfe2d1c7604f6f826a14844ce802f0442171a7b6c88d1ed7021c4154f6991ca229c46289cd11bd3d9e0b5800c9ecb0adc7b0c7570e953c9e14f8f4298d301340064b578a86171c56447f594d603b219cc2391cd507460e88b5706721fd42bf8f1718d20e1c71c8f271eba0032793c4eb05961be2634cb570fea15fc78b833903a23d8409a8f5d18d20e040064c699ec204d419c8b570fea15fc78b8f531e4d251617a82748feb1fd471c83391ec231a47ae8b5703a225146d8c37f0019251663589451b6131a67b085050fea0ce45ab81d10616088419582191e2e31a46d8867d01d6101c63582d707c60b6c249806700420be442b88590d4a206c4bf86990c2a213a7b1c7c300193d860e88b5706723d7e3e18f319ba60032793cdb108ae00ba78ac5cd0cc536c62ff82cd09dd31a611088f500190ce66348e3916ae15fc78b83391c722d5c634857f0d5e3c5c59acb35005d31a66348e39067207445ab8db11c721abc788c4e909d631ac7438f1098d307445ab8db11c7200b41108b7911ea31a400683e307b6124c743804109d6257435785369b630c1478a8b79005e13a45b184571b62007c7244b7984422de47244b5796ae3c9c2bf8f311d95297e52f8d4a9ebb00bc2278dae9eb71f0c79c84e894e709245394f5989fa2c5c4594eb784663ada7abc4bd096a132464e4c05980a21c27a9c42706c60e427a6c63f11213c9e7a68b570afe3c9c19a8339005a2b1c7a9869d09de042462280ec9eab22544368233056d3d4e79386b69ea3239c45488c711c20e94237854d0c6e2a8a793c6af1e4d2a8645988ab10ee226c4588aa1105d3d3e77f888d14a220aa7a6c02b158e3c5252dc23314b53d2e27e888a9e9313f44304f4781f222627a2c02d06653c9e5ab857f03a219fc27584e900963ce25abcb5703a23c9c7654f3986c600325abc7f51c720c2c79c869d1d960b6c743849307c61a3463584e90a0a1abc19c802d0a6e130c42c86a5103a208c3fe86d70d16291c41d48ed96ae23b27a1c24304e53d06034800c9e7b0f6c79f4f398fea)) (q (ReplayFast.packedGroup 6 0x1efe4a2824503ca1efa4e1c545139524f62e485cd073123b610d8b2c91d70be449e41a784a206fc16c4129834e00241b183650b1a04a473a458d8d3a13bc617867f058a3582094c1a706c60d940e3858d001204a435b88eb11da0dfc7f248ed9e7a2d6400e83990d1a3eaa475c52306de0e041c385c9138613f442442158a421494017421188ae1982094c1a706c613bc0718c2f0a0a0d940e3858d025208542938523005e0844475836506de3b7c33f82451082215c48188110f823eba475c36506de0e042e48abb002e270c346868f1b3e13f45504215834e0d8c27780e30a0a0d940e388ed04223b8c282836506de23ac55d867f048a08540e84ee386ca3ecc55d88eb048a074440d897f10ae3d241778f5891db14141b18c2f005e115c29088ed06ca2aec77148ed86ca0d84005836f070e0dfc55d88ec9dc70d941b0800b1a0e23ac1b78c77103a1f0442b8ee31dbe2b2477d4ee386de0e047758e1691db341c47642159dbe207440d87c112fe3b8c46b88d3162e219a108c36506c20e1c1bf8383004206ec2ea867f058a3dd40fb82150422171a771cb5110a539d61b184e88b1b069c1b1858d09d1206615682968b1b069c1b180090b1a1aec2778c2f1031284e43b8a13105d36fe186888e8c8b19143504ceb8c0e151c31c8dac8b1b16340d3836506c613bc675869c9b171a741c18e748ba317444514d3b90d622cc69988388b1b069c1b18365038e13bc0718c2f0d6a149c017858d1dc60dfc2ec4281810e0a02675c2c50cfd16361b283610b1a0e041c280210376175c33f8659058a2e4c10881f68f7f0bd416841d18f7e0742596c2170b8d174645988db11820e5e23789fc83a3276444041c7985e34ec7e0802e834f17441b781c71b160b6c0e884e909d63d6c802893f07e22b1c1638ee105f207c401681a71dbe3dfc42b41a78afe069a0e8cd8b038e2cb42e8839703a214145ea8daf09de30bc07182c5058e33ac17c86b30d1a1a3c33f8fb30252150c0068ee102ca196c14a8dbf0a4200bc11682229b7f0be4010836f1b7e214442c8f81109e2124425846f0d4220743e0879d14ba1c7c2b98be51bc609ec78cc607110136fe1b78493071235bc6cf800f1cde36fc78c4ee5917a23647228ee49e3323844508fe908ce26443bf83d69b7f3c6445488c711b20e946df4f199f021a8440e87c114ba28847724e6f91b6239c45188c11f0239144e54ceb8ba2362c0e38bd509de0b146758ee11f662b2476f82db06de215c78c88110f8215cc42741a79576069a6c5c1c70ba207446c58f5b200a09447374d8b99d609441688caf82d219fa0e3c5d11b1632bc3e184e909d61c8c49f80e903e210340068569038d32be0e885d1195e3cdc0e885d1195e2abc8014d8b8ba2074457e8d8b1ec53c563318f150b9231aa706c2cf0c01362e0e885d115fa362c79b4b2d9fda17440e88e0d195e2cb48099011084e403a596c1d10ba23fb47068caf165a404e5578f36965b2cb47f68e0d1a76404c77986ab0bf5404e7f681d10ba238346578d8b89ce362c1694caf995e139c5f34aaf8cfa139c5574afd84a22bf2807d01109ce2f9c6c582d903860724010810f001a403c7ae501189de0b1c3004be784a22f9a807c1330099402e294825301d6344c7ae4e0da01617447f68723038615fc2fe858d1c1a07dc10a822a9c1b3fb470685d0a01b059433f4fed9fda402e59685d29eff3dfc78c500589d213ac21380e300413ffe18c888099d72f5479b4b2d8ba207447ff8b2d19d6401412881cb201300bc07482d8a00f0be434e50059ffe17442b09003801a4006129867e991f23e423d8c8e9fff174476580eb1ffb3c140064ffb88a6115c2e34ff984a21594790819b005d3fb62e8857f1d9603ac71f867e9fab08c44214e439c86228a4e1cfd513863da27f4c31910fd2c5e1778b169f933f2443c4be783960b621cbcfed0d1a17441cb8245092601a45f38ef99dc200325f3c397092601a4006836f0ba20e5c3168ef903a2124c5f38c6b195e0914541816905a20b6c427885311ee215a5f3c0711df209141c482f500420b4433f81bf038615aa1cbc5d103a22f9c6d7862d06de3fa41cb8395003a3fb42e6800d195e3fe416d8ac91dbe3fdc2b986d310263c6442b4ff9848a0b440ad8fdc91ef188447b8a269fef3bd446b4fed8ba218b435d4f219e4200ba7f4c5d11df309147d94ef38bf63f043314c159f96220a5f3c245084e0c1417a858d05a21c5c4a280eb11de06fc79c45d1982a3fc47f68be70ba21a7417f8ccd084e3f6c347867f1f323fa475f4b49805a2d22774cf99092523b64768ee91de63be27f0c19f052933567d38d9897cf30542e8857f0b9e005c7f68fe10d3a0e3c33f868d0d1e333411784931fde043c022802119aa003403980cb049a2f9c03e88590c6a2114548881d1feb1d3451488429dd71e0c52e8eeb1fe7290442383a510953d467a888b89fe303e44224fef9f323b2c563802b1d0d3fb660a86b69f6715fc33f4c158ba23fb460a85c90b9a31ac7d983949fdb1acc2e84fb39f321a342494c1590ae3f9460a8fb29fcf057433f4fb39fce0dbc42288511082213c2a286151f653f9e7f385d49fd7090c1508f430cfe3fa60af87ec9fcf0f8c7c484931d132d1c7a04c158ba23f942bf867f03a23a242e7836f0d1a30527ebc30d10fd) (q (ReplayFast.packedGroup 6 0x4386094848ea1bf130471150d982b2003263dcc7b1095435e864902ba056435a864c2a12191435e7ab84eaa1932d1c1218feb0cfe36642b38fa6a0cf301c6e54f6180120292711d02b096935f652e89cb108d162e2c5885493ff374c6be405980b241ba394c72902ed1d6e33687d50fc11cde11c82e319e60c343ad458b8d761ae439b85d30b1227fc31a90ab1b72175c27584e90d5a0fc4228880721ae162c711869d0c0a1a2c3fd87d710a643742ee4e2389d20fc40678f61021219fc70f8543053a2114711868b1f861fec42987d70bce212c158c2b11cd5162e27484eb20ce4324121858aa1af1cdc4ff90ab0ba6175c2c48db90d0e1fe4401871121ae436442250d789d2114427590ab204a432403e809b21ad43762a68850a1b7280c43550d990a2214c2a688491096421442050d7909221046998824a1a3222c42e8d3310554206228841293ff1aec35c87370ba6435c84089fe8b171a744c0858b21a1263624b901f1302263434e508189d20fc427580cf0d620c2c71c8e231ec21a74302868b0ff61f5c4298b5b10a1388e33f8e2305b61a2c3fd8757108a420442149ff8d0a1fec3ab89fe9f23002c7c88f58a1ab260434e859703e20c024ffc4eb019e13a4358830b1c723d1486a867f00962ab412a801d13fd435e35d84eb019e1ae42e984e9217642f43588f5906161ee433f857d0d3a00bc1ff8ccd0d161fec3ab90d58afa1a7416d8845056e434e1198840a1a3041c13a50cf827e20e2866c8911112224c4e6888c93d31a0c4f4880121521d643e78a5b1dd9432e8228eec991f34bc64750c9a04a387c023801d1cae0ed420950c78d9e223a862c8bd1706430e31b88bea18321cc446907d105542fe576869c9e8b00ac7a250bd865e1ac285dc3310d6137a64338d6d1bd142e612d88409f67308c27581f10212008239bc6bb0ba6156c30e85890b2e05b40e68687108a1fec3a08a03108107ee01a81fa813f40947d9809f005d07ee1a2834703f6045439b50b78b4e23427d9cfb3001942d681a84070bf540ce20f9032a167219c2a28868a163223c448888b111a1514735462186e61882857c29f014d42b622a845106da0032855c02b0052197a854c891111222346de88929afb35f400650a78ab619fc6e987b89833153c2a886c1199e306425250a587723dc2851d0111dba385c4e688e49f9b3e947e6800c96b715345ad50a1881a1e4a84fc3ad213b0eac49a4e4b8472392a84dc65f0d613c467888db8a133048c01750979c6a0cca711c5811c4613aa82ac4eb092e04b47434db99b7213aa6dbc55b1e2e17f46af85968c1f26644bf87d70c1d34062069054944f40bc0064621847e11ca307c621144e183c6db841f05b6040c0ef82d1140206a43c585df1a021792844d089113d425647e85a8a127002420950918f86395a847c3b92092395a846c5a904f61c72845c8bd10fa41f441a507fa0fe2302844c8d1115e0e5c45e50879136227442f908588de413a841c8b11156270c44d508184720ada647c74104660b745f1876d02a2323a83fc839110241f609f8d549f0b3d2c77a8cf30c1e3e1283dc2dd04663b2283cc32b0db600326dcce87092d071e2b3840f038d2ade0758ab71b71099e1338b44a0ef14a42755075812a0032723c6af1c8e13c2839c06d1be507f63e787e70c86378c0fe866c9ab3356435f50718e561bbc6878194a0df014c1bc506d9f32125a835c54512aa0de42b94b8b88de2e2a370c6e10ee941a66138492a0cf13ac81280471ac12ea60e18db897172e2c5d45065899a123a831c40f001941862888e4ca0bf101c73b505d8a8a1da282dca9113c221ca82cc90d0d392cae0718b2b1c650f3e1ff8403079d415e1218bc71bfa2ee42908525133941563c9872297e303ac1298bf082d7072c0b55053821604341384af995f23a2a7eccfd910553b1e26689d088e728042398ec70d7d28965128576a0a30864169504f84661c72826c1bb05a1412e2378876a093295c8004a25846605cc512876ca08f0be40e18f7b0cfa0b5a822c2dd0689410e446823310c54106288889c97e3018c5f84e298016159c7144e33848a38cc010503f9fd21a8a81ec0e909d540ee29281c9005d1b6e2b482510db53ece2b3840f1f6540e61208ccea06f10dc2d25035999a1a723d2c5670f4940ce2118572a063101c2184a6986de29a40944be18d860bc45f0475d83ca1d7221ec43d19fd3eae2478497099a309a4a3c7d71f56251a817c069092d073661181f10c3a156c0bf8ccd080e0732816c7db103d40ae6ed84e891e3133447850298486165c139855d0abe3352813c54f0b49409625e83df096d408e2ad8aa6a0432a4c006501f80e2125a80ec0e109d50b9e17382330569406e1778936a03303e44485017835e28022c4c5890251405635286a10c7e3fa2809cf810d45404645384fd11353d767ae87c29ef310244844d4b864e3dfa4c8c97313223bbc6a58f78a01f094416c82231fdb03a40174db984a636e2779c40f06da17ec22a8ef29f670ed41b64faf89d613a4071840300413eae1f884e89acb125c6b2848e87670ecc0064f7f864a00ba7bac48f092e01bc26c4409881200327acc409005d3d2638b82d70432073a77dc02f01d213c2775cd2711513b8e16e82b89ceb0c4c5fa4d17802e345a596c46711352a8617a82451fb9) (ReplayFast.packedGroup 6 0x2ffc25284fb09fe023404584eb019e0adc15d82df036206cc37386e5074e1b12148cac90ed90a3e04f910304e60a3c42c82a519c90a3e8818ad1051e2eac8818cb1051f2b4446388b911c222644738bf717ea221c438854d1b36413c3b1853b140d09ce7f291030cb609cc1e7849b09d613a430d83f104f2266c03e8e1f008e028c00d81091aee1a7433f8aa70c0a093414782910f72074c7ac8223044a1c2c7c08b8b181a1d6c4484c0d9f02332c3ad8c0d10d11d6e3ad86a3103a206c38787d716b634ea3adcf8b0eb62d6a665c837107243dc7ec470b9172238441f88e710e22d6c3858d32933712dc71384bc879f09cc7f2809f1336332c1e791071122222c4468eff1056224c42e8511147e04fc02b8a8f103a208444487970e1e1e743db8989016a12942a0836f001e0e6c6a343cf8542090c34a84eb09d22a9c2c584251e8609c42c38ccd079e3612883d10301f1332e4cd910304e6027c88382a10486364c33f84eb0aba00340238d989337440c4cd911b1131266e42591031cea332c78e881d0e9a444c2378843047228ac4cd88369997231c470883f11ce2fdc443854d199509ce884827309d6162c7f5861aa2230dac2b5461b8c3640aa139d10922220a8412184eb09d219fc2c5836b0ad6057c1395111a2062b248888f8122362a4440e874d2226445443e8835145622f288aca91103a207c425879d08de445288dc88d1dfe20ac43988930a222c1c51f5115a22a3bbc88ccfd110fd445e5248830a22b29744d6879d08de0eb41d5871f047208fc120882911021b0428f860703fa23e2889c8ab105e28ac43b5111918e226441f8bf7110e332e11c8ccb14552eae448888d1dfe2eaa887cf650d3a04241804f65885218ba672cf6519c9443641b8829106a42746f151079172441c44c510b917e289445e5109a2063fc2883c8c7107e1cfc43851058c0e36b2881c6b31fc9440661f8995157d2c2658488aaa1ff3bd44224a2f88f628ba6c9c17f1b25266e4cd88389757224c4cdc51117551cfe16e823308de04fc4cd89fb06220c3c39f87470e821e643db876515ce0d3447c8229179d43f61148d18a1f71c7c2a68852a1f305fc4a750eb9ea643967e08d5f0c0138062688e0095870a9456150e387da0fbc663845521a73d14358509f9c6a1ac2841c30d1051419e0ae8592979b3f0c4558877105e2f34820c995145708e451545718ae2098262fc7510e9a1c443b384fb01660d1c67c801305be317a818c8150dae386a7b2c4d10d29186e2628c9d096d162e021810700e9027e2c5861b013e1a3424984eb091e041c094890d1fdd027e2c5861b0d66027a779c99b10693b96424899b10493916433860710d5027e30d858b013e173c8718e089c8702846cc4e099fe2173c2c48581188621644288ce59f02390c2a68d7d103a07445488f649887187477945818b12160260fc88f10ce23644578c1f106930367c7899a9717222c4308c0d18862a420f5c7970f061e743db848b03d60f5a512c5450c7e33947728e451716186430b837708ce38244468a91103a206c3e08a249dcb218c818885e9c8b33942a28dad1717222444e9041171533964558e452105027e04f8ff083d72ffc2a0804f001e339204fc09f10a1052612b8149113e236477888af176222f20a4c5450292231c45488b917ea0ddc1d28a970f021dfc3c4899912b21b5c2b986650b49052631f8149111a07ac44441498c7e1514548881d0f3a297484185a50b4e0524820889d10ea427c5f241498f061f041bb895718c215cc0f081490472337c38f4e6fa1da2b2412b8ee51cde181c86990e500fa419c3038a91103a206c3e0879d14ba1f5c84185a7129236046f581af12aa410444e8cdf0951434e4548dad1171419e446888b111240c62888514a04b40c481a41eb9c8a270a04fc58b0baa027c0f590d3204a131427484b506ce1134814c413003a387c2754e5b83e6396c814826e83d7027c2c590e70486162c15085d50cfe419c81284e902be0dac0f550e7a1da211442c8ac9152220743ce8a5d0b4e062c4ad807d10922ffc425409f8b16027c86490d3908a2e5642c884f18f6210c31f8a910a8a2e522c0c2a10b022a9a30dc61b10a140a602280748f93217c77687c910d53fd6267848e8c37186c2c48fe52052162a30dc857109e186c2ea88450b1618542a284cb19e620443e08a69091d28d61d28e451359186e875861b146a439c812807d10ae213c56888450c2a3bd66798ff5102128d68758ef48c3728d48758ef50b16439c81284c50142028c25a83b9076a00bc006868f065e186a77ac8571dea21247a5861519e62044425854508de434c38f50f186ee31ca7dec02b1f7928d651a90eb8b163f9487590f09afb35f442550f790361f5c5ad50f58abe14ca878cfe50b16175426590f121e718ac87050f1968e43bc094838906fe18cc0fa81f314e60032877c4cb091d43b67c0863711cd43ae2c490298d1a123a2c0c5810afa40a2874c2430cfe0dac27450e7a1c6162a780c8b311363c044554cd199a21692872c95b130e062c1858a5f1239390e73788c10cea390a779c55b0b2e3bcc0bf9020a0cf0a8483350e38d1a388a0f5cfa70fd906961bb88a8813f17542c584c5096a0ed41dc8af9204a3bf48648b470cfe13a404f81a51f4e17d42fc8335044608b40f581ed04e9))))) (q (q (q (ReplayFast.packedGroup 6 0x242c689cf1f1d0a00bc5e8cbd104a603ac6894e8581d22f9c01485291ec638962078efa97a319540e48bd10ace103c3014c6d8a8a16942d38917075a41c43b749178a8a272c2d286f107560dea0f1c54508de2a8c1d687e5103a13ec0f189170dde31b45004e0f94ba1d341188d0f0e3e11e423d8ccf0d8a169432086f29c13092c707829c9b871d0c5cb4b958e9a1e746878d7104fe3e4c2524b878d4a1a8418586350db52d2e0468f8295bf08e45c341cd8c3a07343858a8f8b12165a2c2c5850cfd27e66bb867e8e9304fc51587491aa921c622684e88c8b159c6e18b548a3b2154428851d0cea05242828e850a8a1534322888d10ba223c449887111322a3c44485cf0e163d2a322c51d0a9a151433b86750292141488180f90d6e213c704870b11ce191487d881c8a3b05242828e850a3a22c445f889110d211bc7758b4911c22b7c5ae881d10361e745ff807d130e3edc43f451d82921414742851d111a217444589f910e22d2444c8adf0c7e261c03e8baf17fd27e6446888b1dfe0524282887310e2226431f83190d5220743ce8a5d17fe12941d683ab126a169a438c6b31e951476424851d02923d445a48adf169603e41508ca9130e068c003816502c227e45a1806b01761a5435b85811cb2439a28ec84b1d0a05244248f5110e211bc7b7843d0a0a13745ca8e090e1621645d890150a3a207440d874d0f3a1f5c42984a509f60eac7128a8b10853896120823f0d8a1afc3c784ff202e106a5cac8491ea22e52438c46f0a0a21c45688b851c493dbe35b8f518d663f8a7a4c83514b221f2799c935123929665288a5914553cb681190c89e4705640d14f21970618441fc4e859d0a215278ac8d90c3a239a777c0e102213bae45884fd0d66237a742ce8510893b9e3ce8d0f04fa09fc252819303223e0a74cc6b3112d3a1612b91069ceb18dc8824e6f8d66215a5cbca7504ba05cc5cb49fb85ba08cc4fd88249cd3002400582549ca310b423447b18a821ec46794e43801a0e045dd4e4196de1502188c31114b538de5e78e278c3205d44aa4c198cea3062700c0a31d31351e0038d468b7b04d42de4df58c4a411a658c3c31961366e2b38f729ac7093c7204b6b8cf22daa062ce87018935667c4848e96572cac01047c98b361f223f8cec70fe114761d6851c9a8f093c7214d3b88a23c5267fc2451e9133b60958f2299cb3e6c2474ccb8aca37d22dec0290b7932fe1228cbe831f15440c747bf803e1efa658c5631edd323e1288f2098bf002c7284c1f8a4613a2606c23114512ff614f905697a3195483c4bb18b3643b25d5d00b0f852c1e09a8f7c949f07d47424a258aca293a511c5591c6d10f61578e748833106421e49e388a63cb2091c41919fd04160918104937f0d8c6b1499b8d86280447c818f0d7d255e5008bef0d7e144c7cb475b88420df229ec1db03c2285429e86728c930c4409d8ce0875339a483581730c2e2fbc500864107521afa268c5990b2a26042ae855f203a00321fec61d17f90d7e34388050dae20043e787fb05ba22c44598f0314ee24741d68c8e831f190c0c785a6869316441c58fb285c3190c69785a6851f190447c42878e7a0d7c252850f07f909ce46e88d50c0e41aa0f5c05308de13ec734817320de006450087911ab1078e18d86490d51052604f8fe504e605240f1870b21ae131434a84e91b12109418283ee83c7027c7f282730292440c0f18e230a3e132460f828f220e224444588890c7e15146d6860509d213ac34e8f331335078e26284b7096a1a5427483b5084a101c0f1830517d23a0c05e82a683c7156c30e89bf0cfe0124143815d04a905267f28273013e13441a4851f0eb6052444888b1117e3e3c77788a111a2078c233846f1e3a0ddc152881d03d620820a4cfe504e6440c2688349013e147c3ad90c90291078e7f28273220613441a4809f0a3e1d6c17081e28eb71d6c65888908eb7442c51288af1de22ec444f451f8ab618742c890eb0b250d2604f91091c02027c7f2827322121c2c268910305c2078c448888d1dfe20ac439863f0a222c1c72641e39cea078c78e88b1117e3bbc43f881d08de1e747e842e1813e3f94139870b2191078e31f8a911cea207440f88230e9a29743f386d72226078c43c88bd222e08e458186f10a8a0b7c1708a230e3d078e31f8a9110461b5c40e881f0f3a11bc52e874d0c7e14445ff84fb09fe12941d683ab221a04fc515851f010221f42a2871f047e333c362822703fa1b9c0f1834889a3440c1398fe5013e231c45c88e1051e1c2c46c854509a222a427f84fb074a14541bb8a970a1e144c3c0877f133225644ab857313c633b44e144d1813e3f94139828f0e160f4470084d08e17156c30e81cd0b251346881883f04e60a3c45c88c7219204fc44c8bf5110e28ac0438c5e851f440c7a34273a206027c139828f079f277c1528ff0851f09cc0579103013e0a3c151869509a20f3c7c0870b0eb62b247378b8b91a222c43b1c8db220a22823adc2431b2636640498d77154d1c2e881901904e60a3c151809f0d2a134488180af079e03e444688931dce222230dc31315222f4452d43cf918e238447388a90c6e15341d289cd08ce3d446688a5d0a1e144c3f28eeb044e0042147d10310b23e041478891116222fc7c78eef11b621fc548846f0472207440d879d0eae) (ReplayFast.packedGroup 6 0xbe4116822302d213524a8c6050d362cca3b1cabb049612d41b4800d02ca05a471183b91a96403c16881ed04591cee52f8a40886b21244a5807700ae261439d843510b214144c289750ec6091417b895117fe09ba4bac2a50ec7213c4218ac9172a206c4298d2d103a1d0c3e08607108215d45a8823117b20de221ac4b5076a00343b1843512a30bdc59d4763854a10d642c843510851cee4278ac90baa0c6c34a8f81054a0a1418c84350a0a2e5440e874d14ba1d8c42085a512ea283a21ac319096e01f421a8a0f108110d67c08b2e850b2b244d0888082a719b43358229086a0fe43c8873b198225440a9828494cb1a742188e76934321f443f8e7510e91c3e78c887c86372b2447088d9115239d4473407780ee1c3c424407780ee157c2ae867d0636252c02b84c9001a03ac3e18daf0a4212c4209804d003a01ea3d0c54113422bfa387c0770abe157433e831b1296015c0068ab30a0a1484292802f18c6299415387a10d2a3b342be807d0d3a0b6c42c8b95103a208c387874d0dae308418c834704fe04fc118882694cb15742af800d01d62acc290867d012a3b340268a650b9e03046d78ac7084a2fa2631c0eb130a0284192804d05a6043c03d4c2190b634cc4144b9596563fa45958aff1ffd2ace6e284b680ef015c33f825315760c6c55984c900ee308429281431b1a2e542c64c21898a40aa559c0570cfe094c128894b1842141433f825304a2003455d822f0b1a260407184ef06ce12e403e88591f02210c7268319156620722c6c58d0d3a31662018e769843003425a8ba986ce13a21c2c5910d3a0e1473b4b9593021a6c6c34ab7993a13c2550c1f10311252e631894a94ff07d41844399885e0e624a5c0571296215a4c2c24b180e0a8c5dc85211a95252e4a5867d154203ac53f898505ae40ec55b4aa18ad2159c006494b929619fa53fce77080e36ba4b0c99d0531252e1288253001a1b6620781c71992243202bc05710951a0653f827c88330fe420c896080af21247a8805689ab0b1c27791110cfd015e35b885909aa2a8402b86810a3a0bdc4a5884f000e2b24122862d0c0a2bb47ee816d02b6367418586d917512a8635b894b09aa1a0428e8057048a0bdc5ca8a571542038c7ee8bff830a07cc3164ba98a222cae7c086a89543091467f82d7003e006c3ae8aa0924b03ac55b892509e1252e340851d1df61a0428e8057172a159c2b486b712570bdc4958ba9001924ae31686231655249620382f48f2f14a47b144d58d02147402b831b150a252c5ca855d0abe1e5c26a85cf125635dc4928d771d7e01843e1850509fa3cba3cbc797109113562af855d0d02147402b8d7709aa24961528925003e36bc3e1844f082513562ae86810a3a3afc6ca869500c213543e1838b16be16642168d848f2f2e542af894b0d02147402b8797150a0c6c6bb81810d02147412280eb0f8633fc282852904da013403e80ab17ca2b0c3cf87cf21452e56340851d1506015a4d4c01d135128fe27e88849353006c318494b8d02147402b8797150a091415083291bfe261c4a5855d0abe35dc7d380eb0f7e341416c494b8d022aec28e492b91623c0445b4925848a1f0c0758b6119fe09ac026479780ae1a0428e86b706371acc18d879705ee18b44c086270c52038c719898f197e0714495833a8f2f0c6c17b82a10b02364c316898101c632fa18dc61d0c59078e3598edc80af212c0f1884900ae21a4775831a8cdf156c5e8848b065a00bc329894a82ab143c28986f30d9a1e4409185e30bba055462c448b97a234e44d4431b8d021474470831b1c2e18d47c0855b0c3a17ec2038e788637385c470831b0a2213fc2379061063208c440e881f1042208c3a1874d0f3a1f9c3db86d71a1e35c413f84fb1432022c245822713b9122e37384a50dca0e9c57386c513ba0d0c0a8431b8a2213fc237887f04961be446d8a3f103a207c41088230f2e1e743f387b70dae2ffc25284fb0cde24946a8848b063627761a2834b05b614fc4ee869c924b04ec0428541106e119c70588a08cdf0e8457388a1027e382c41b448b88de129427f86e51aa21bcc30687070ef619bc637846709161eec1d840578d0214740f18057124a3f92579c2eb16dd249635986350ada18dc31f8bb11e2a156c57985fb0bfa3d4c0e181cb1249252e850840d1296391c3014af38c3a156c2e789899312164251eccc5039d015e8818057103a28f442c4989871639e2370c315044e0d2a05ac46701690e5e1258294816b35443384057908229741ab884922061e740f1856d0d02147402b8825016a0e941cb8af30b56143c288807d031624d47c98886816b15b402b8825016a30821abc3ab204d02d62378a5d160608c45ca885880af1e743cb8a5d0e1e015c09f8989016a13ec1ab86e1072e144442c4b958a220c645ca46e180261b841be4c21908e382c421435787560d5c2d249a99d0a00ba0f1c84103c6213a36ecd511841145640e87e50f6614542a041e39096078c42845158d520d0433841e39092440c340851d10b2144431f84ff0a2a078c52e89a903161e745ff807d0e9a151423785110c7e2a8c1d583ad1f121b7442188251f27092c15182989f1f0e9454b4f8b933238da641cd3319062f927c4c23106322a2a7beca5718891b7638787430db93dce335863710a53dbe113866c9df7)) (q (ReplayFast.packedGroup 6 0x326c1c28b491eb912be4168aff1071088602b807b0b1a326c07585610aca19f41c284af16920c6c16d80570b9a16342ac85af0ac2150c1c2850504420bdc34c830b0d1a12e403e885915c6213c42186a910a620745c28c058e9a283a34cc0570b1a326c4dc81a90ac2150c6d783f110b22b8c421885306321a8c81685e6895f0cec51e42219dbe1a6203dc0570b1a15642b085650ac619f42a183850a0a08841cd8453001a00bc29b80eb077a12cc257831b009a1a5416d804f04d6043c03d8daf0a4a0fc442c81d1103a352c6a38c049a97074440e878315be206c3eb85dd1c8a351e3a18cb19faa0972110c0570b1a15842b28563070a08840168f5d00190886658899d04421712658ccb1005e17140068d05842e26e2658c211043626e40064c7d805200341298a3c98c7103c617496190f22584252499388a6115c2df458d80ae3c1402b86b72002318c55d858d005203a400689930cc2341c1b38c2e95bf2b7c459458d80ae0e148008cbf001a00bc29b8ead196223b42c682d518fa39da2c6c0572002139c2c6836d127b10bc49e4c7d880613ba34cc85718fa1a6265fc5371d5a2aca51eca3d05b131f6408880b0f8225cc0e888b911ce23646c088a898df085c10d85c098c70e1402b802d1ff619fc55d8df69887219c55fc8bd10fa2afc41a4a13942622aa61ac3a70d7d2cde00e8b3697d3151c31c8be897ff11442268a2497fb2acc4ce894d0b810886110866097d3177481686a2969f13a427580e915660d9c0064adf95be234a47fc3c111fd0e1602b83850f8613ac64d867f157609447568f56870b015c5a783851eee2e2e016802b1eb213a25c2c86110be30148824b7190ce08c443e4385870a1ada5aac5c30b7e087c3304385870a015c5a7c7c319352ade1db8c5e951b18e4459438580ae0e142e68ab6927f17040cd816120110e165998385002e1f0c02b8abb0cfe13ac55b822f048a24fc34680e31da61a3c03c869d019218145468ae390a618e442c4a8d9092214c42c884b15c611bc4ed8a8d18fa2072546c8bd11b23bc443e8a8d10692ade33f84e909d62adc6c64b338cfe1c8c49f8b2f8c4a1a7257fc63922092b8e43b8875110221f42a38dac95bf2a5c4514ab786ce03a4559c5c3100e16fa1c2c0570ab217241c28abb1c0e19fc129800d1d5a317a1c2c6b700ae17242ac838509d22a76228844d0b7d26b62e084550b8526264d68e730b210e1602b83850b92156427580e3130226221c2c0570b9215643e184eb01c626042c98591070a3cfc86c85c293f313c407582cb13f129a62a685de94bf100c2184a4184622e124dcc253137126b62ca8bbb0ec226b24f0c1a9044526b612882d093430a746a982d8930b1f0c0e281bb1f5e00320a4c24b1576252c2ae80eb1b5e104c6628148923f239448f859092c3412c43c494b9c0e2aec2ae800c91cb16540f985908cb73e044f04309805200ac7124149803a0c2202bc05700ee148c0a4865b098a3dc41cd83b9076a1acc39d802f06562f4457b87c30c6a0034703884f10a226ac3e58857128e239232dc05700ee148c32d902a8e7700ac497832d1d0a42aa32dc05700ee148c0a48e8d157640f472a85231d1a201c6e48dff0d223dc2292c09b054625845dc43ed94c22d4a1e7c41309d10c6e82882d68627094461a4215907a34cc43740cd896a12dc6ed8ab680ef216410a831b019a005402b8077029214942908505169e3fc440e881f10421e0c3f387b710a218fc42488450626213c54e839b079e211c26284b9066a029472989f7000e1a3c3f643cf8de2119c1bb81dd07ae34642a0431b90b2033400a805700ee05242908ff110a20c6c26285cf0d6e1c2c422831310a60cd41cd873a866b0fb41f5842b08d10c6e0668077042a05242828b4f108e20843db84670a8204fc41240cd90b2015c264821500ee052428280cd1fe20a9434a8257169e206c3eb881d14ba1f04428863f108a2124189884f1bca151418d88530c0e252442189551bd606bc66f8ade86372d1c42789ad0a8a0c6a066c077019a2b0c7f840cd90b201dc02b80cd0baa0f3a066c21500ee05242828b4f108e207c3f3801708d6015c26483350a4a252c15286b70d2a162487a8c430cb63e04233866b0ce21814112869d206a0bfc17e843102823e440668fa70195252e03b8ff08b0315144aa85770c0a0dbc812431b873612e404a800d14d21e9210ac07700ae0854262831b1fe2090c1508dcb0b0219fc6a38feb02be3a5a18dc4c501360a8c4ef8ae30635085602b807702921494290894b09623fc410a895a929701dc7f882a10b021e862ea86948b030a842c0869486372ff404d82a31a8e3c3a10ac99d130d01de35b894b00ee015c8248215098a0c6c4248f810f422b244bac84f10a6254673a88468f432b245c54763a19e2ed42a0443591a620d444f813f08ce1e8218dc31b11710a161428876842b252c03b8057086a085414685050a4a029425c839b109e1b4642c83979f022e5440e8a5d13562142146c4b7193a13aa10ac43500ee252c32d805704962aec3b18215064a1b44259885900ae0854282801515760a341cb868f09a91b465b88165053913561f5836516a90e5e19283970316214c3688850851b3e0402b8215064a14842828abb04962b242ea8dc90d2a12e414688530d42206c3eb89510d3a) (ReplayFast.packedGroup 6 0x13bc0068d53049e3662177c7a5001a093c6cc8041092d0a3601d8051043e3e348648c66843f087c01d41498652122a028c03b0d6601440a48c33051a090c1508aa70aba00340348f4304e206042c3901f060d0a3601d805118660524177868d051a0f3e622833d97760e1c006428d80760144146814905de1a44619867d1aee36646a980411b590c0e622800c85df123c174cfef0925052601d86b30652252c07587c3134e149c0a48ecb205d0a3601d84cf05461a542c4848e80a300ec028821f899e0a8c3d040518d6601443e48edf1206204c3f3884710a22b7442940518076090c150867f14ae01440b281a3043e34d46cc8b430d610146150824312b6329c14a403b8d66215c01d86b300a2148c2608ca30e761c0c174828d1c620ed402f8bf1005e003419581c504a20b4459b83ce85d301440a9c52321bd01460288c4d00760144337830280a3014401d86b31df6132c15784dd1dbe0cf402f884f10a2210c429884102a60bbc11882e8867b18ac265840d091e04a455c41539c2a26643f186d310261ef448987d512b218dc58b88f714ee24745ad866d0de22524431833d07560eb449a8152881b3b7c122867f10a2210c42784cb081a1d462b58365091d103600a815f104a212c429813f010e103438687cb0fc602c453b8f73009e0e6c22d8b41128910364cc8cbc86ab149c329840d1a0213c42b38f3480a31acc01d80511df60d52381cbd1121600ba280c1410216124a1aac05f099e3b7c3e482ef0a02236c43f835511a1140676f8d4a86ab08c447b82e994da1fda0fdc173145d014601d805103f6210c1748837117e21a4245813f010e08c4185899485d30b9c412884b109e211c420813f010e151430a8231132a243c1858b0485cf149c68941fb80a20d543e440518076091433f805117a20c4c5a28797005e149c492800c80a31acc6c2403b8d66120c028809f05ce02bc267805f0d2a210442b81fb12a6437c05c8d1f071a00ea0fdc84505ce133c359805f1082215c24180af0076313426e83550bb6123c1b7885105de2b4442384670a020c3442583a507a61e043c4897f0e821d5c36b82e903f514061778ad118c22a1c3c0435590a62c5c40987e7108e2b7442841fb84b607ec12e42e780a20d54260828c83f70bbc75282e71e1a04f40a581fa86ab1acc42b850106a9182683484ea8a03132c028809f002a384c87143559dba0d54028809f10820c0c2ad867f0a021954329802f09d6156c06e80e70c3e419c12a45018ab61ac41858c4715a2181487f84eb019e3adc4468f6b10e50d5687a83030ab60d5469c83cd0f5a40821aac55b1e8a0f343d68ec086072144429854d0c6e35f2171c009001609545a240518d66148c29385290d56014442b805f015e120c1818841189a00ee56888451086214442785450c2a241439b8ef5102200ec3e0871f05c60d542b9430380be133c18185010ab619fc249806300da095430f8fa48a03133c02a42e385c637e43fb8737102203ec6e1430380be2b4426787c905de214c3048c510fed017e26789d080ab1fac77440518d66141429185270a521aac6c98051189a015444b8885107a2314453813f1456119c684854080ab148c35985050a4e14a43558d9300a2313454085230d66141429385290d56364c028855b189a19fc407814300aa18147d285fb080e139c2948527005e408400681bd060601147b34055904a1ec470d87670e9a28ac4254051890613740288897110a20f4462830d027e28ac7428a590e921d4412b847b0f6e30b4080850300be1c0c3d54051996e289c5b4888d112220ac447813f0a8a317442e8501120a204440a8cdb1c161f043ce86d700aa014450a81730ae61eec48c4c5d89962d1c7394b69899620945b4887f10fa151467988110f82317265bce210c2a20d445e8ecd10f9289e5138a8105c63bac6798837105220c40178835104e20440fc8545196e05cc7074a27968e0f345138a81911a22444398889150220aa513ceeb10521cdc0678a2718d613ba775cb690f6304fc43a84670f613b764278615108a33cc408874d1d2f212c4128a2b1085364e29185050d66364c3598e969b2731346c98ed390a618dc4284ecda082386a74bcedf10ae210c422882516d340c46794a81827e0e942338b6915021502705cad1102220543a186d71c163872742c897110a20f443791011189336e5688811102a1d0c36b8cdb1c3939ce24784930fe63d02726cc6b1c8e17fa513c7a5144d391e6358da90c05265613f89951d4938ce41a887d111e1d2445e4e179b5204a2349c38717761a4c2474e0b85de096a6e5cd6f05a9364e6c990dd10a536b679e84968f931f244344d939e5e35f642888531afa1f9456e88469b0f18ac0944d859dbe21446a5c853108e29ec4254cbb997619aa6a3c3c715650e464a78bbb0306007c1c84b85953a0d9c559493d80ae24f40944ad995b21fb2328c6510c052d960749076961b002c01783c70cb22d9257fd10300f51f7615287dc927f1594128802f1e3e196449f4ae386c22eea354c659001a0edc59e4699a0a605022c6c32b1c7514860718b0d0282031a1c2c657078216fa03dc057070a16342b185650ac201ec074813518f908862ac83bd098a135425c8695017a005203dc0570b1a0e1403d85b11936088434c85211efe358a34cc0570b1a))) (q (q (ReplayFast.packedGroup 6 0xec0a485d9156505261e383610292123a028c3cf0f5215640288157023a00ec2748797153a2b1a3d6c6b109161eb42b18bfc8f5b1ac4199848b043a0f1c2e247a9823a055c01d84e918d63dd435d84e918d613ac01d84971b72443c027802b213e007c20986350ac619fc11787890c0a391434e82db126e238c30388d48f13271c40085b58fce05a2028c0510b12156433f8157023a00ec27484eb009641546dc8497091e1ac42da87a7001a13643c480c31d5d1e9e005815d210210a42cb479789d63dd46dc80dd21a91c0e274802d00522b1c6dc45ada0aa1ac2028c03b0d7600ec0ab84e918d63dd4275811d091e125c788905509b2010c061910f00561ac400f85ad00a22a7c20941578f2e055c0d5c5270a522c342ac8703070e18c20abc03b1cc21aec01d811d19ca136434b85270f52158c1e385430f2e14a458685050906137432c800d0b8a00c4031818b092e0dbc1c9841710aa3cec34587fb10021fe440189990f321edc76d87850fce211c23383d7073a30ec2a085030f4e1eac3d686bf003208fc0d581e102ad1eb687e86728f531e5c2948527023a18c45598b8506c241b23cbc5270a521e5c01747a18c0e330a3cbc5270a522c3408e803b0f2e158c2ac8e171ab236d400647978cb2149c2948b0d023a00ec672867f029230ac2ec8789001a01140258dac8f1300241c38f7504a905264f1836106ce41b208ec14902390bce03482f2823b1e2408e85591c0e19fc129858d09d63de47f64789823a156433f8253007614a42938b0d08d600341c38497091e136403686bb081b260434e8c5914c9047608e803b0bb1047608e8789081a3e323c4c5590f030e1c7039002881b0474293852917aa24fc206476789d21f0c39d43858ac60e1208ec11d0b1a13ac27487c301d200bc39dca9d0aca3de208ec5270a5224fc08e87038076156447285951eea060a08ec11d091d0f3e01d86ba823b00ec26c86bb1eea149c294893f0076137424b80630d2e00342b1867f045e0156427848310aa214c4208ec915560bb420f85030f520bac365403b80aa132c01d85cd023a158432689270b7e17041db816305d30034022849284cb420c415411d80aa047426582e921dd047602a84cb00763c1408e87c31b62123a08ec26500763c1402a84cb0b9a149c294802f0d5203ac765848e80ab00ec02a852312a6328c1e283c3023a0d542b08ec5066e2ff42e48f1086ab40a4274411d8076148c65183c31e0a3d8a02ac03b00aa04742b0864d04ca0f3c293852906aa00bc79f88ed1746391c2fe43cf8c9a1584762848b1ba60f1c6ae8ccb043a341a1aac11d04ca00ec49385270a522c3424b8f99008a418a132c03b0293249c1898bd104a60d540068e611c49047602a803b023a05242ac85c90cfe0f3c13283870c62122c79f8d470b8600a46fb46318a4e14a46a342658b2a09940ae8497008a09521e7c03b067b156433f85c91e0a2a0c129833c829304740a4863118d60f3a318c1491f1a04740a4868f00763c1463585270a52103679f8daf1cca2aca0a4c14902390bce122894505e6079416b411d8076047420685590b920e1c33f8ecb009600340b189ad1e7e170a206c11d00aa3b2c067840d0d663b7c42b88430e6e2112206c11d18d600ec3188f051eb6242479f840c8c631a543598d86881b00ec7828c6b1b5e398432c800d0d1a2cf208ec03b023a10342ac85c911ca164435984970c6210a47cc4693827e20d2337c367167910362068ff5023a015424b84e920aa013c1f886b10d6618d476f866f110a231444b8749107919be719866f110223044498749107119be4a38b830e1a1f6c79590c08917195c869440d891e00ec7fa85270a522c3408e840d203e1fbc5ac800d00761a342b18b8509dd103602a86b3092e013c76f885710a6336c6798b1710b90c1e2b1867e823b00ec782811d0ab217245418bba823b3fd408e848f00763c141838a830fde3992183c05516c214a4293830704a603ac017804d06360cac0338cc51a390c1e01d8f050a5200343468563170a30c424b411d9fea00ec6338a830fde326a02ac03b043e01542b0864d188a2aec006840f0d661fcc83640558076087c08e82a1060e15646228054860f04740a48c6b060e0f3e3488ee8860f31ac01d821f1576158c79b4153865e3e520a4c691091d047601d821f023a15642e48aa9079d047601d811d02a605246358fef09263b2c2748c2f1212354c3468f3f15661abc5cc41498076047424781490a4e14a434686af0d5600bc0cf8c0f1fc1052601d821f18ce1fbc874800c823b00ec267811d0291087e1268ee082d3298c335415386522aec1258565052e3a546a98a3c8293133c34a86b321e5014651986570b6a3abc017403b807601442918c070982254c0a48e311d6a380465486088293054c028c03b00a2132c626816902921a3c741821f12160a366638334829300ec0288c4d02d230dc0a484cb0d2a123c1bf8129001a31142f78ee882d300ec02884cb051a0a8c10f837f05d20ca455d824b0ad605a40b289a085df354c14e428d8d6618ac02884cb21c21a5210fd0ef00a31acc028885680ab1a4c006405180aa00ec028855b188a30dc10f86ab101e003210fd0a70075015601d80510292087c3488054843f014410f803b186e1acc14685270d560f341778c6b0fe6) (ReplayFast.packedGroup 6 0x149c28280550bb6120c34f84dd0d5e0b9c0088f7506de0e7c635820b1dd21364423868310021e1440187b70ff626643d5802f117a07e423385451c2a160481983d30a8207841d18a1c8f571a0c400878515d61fdc03e8c610486192e14f82968417228445f802f03f2082a1cfc5890e15082e23386831002200c3f387850f6e0f4c61d8541074204ec36687ab0fbe140c3258ab08023015417386ab0d5e14a429385230a0a014401d8011080e082c26c848f09261fac2ad8c230b12043c3c4420b80aa00ec02885050a46149c29486af0d560b9c0088407081e02bc10587f306de31ac2ad8c230c3a16242c9867f05b63e940b6800d049e0e7c43a897710bd1fce24b843980c601b44868f9c8417120c43488910fe60dbc83d40119dd213642418f99092e0dbc05787f30022227442f8889005e1a0c16e823303f21fe432489370f320404609805d0df61bbc32083ad185100462418f99092e0dbc05787f30d06200440287850dae0e7c105802f111a218c0fc846707a60f5c5f183a30021082e13c86830ff21e6440087cf0f0a1fec3ab80af1f32125c1b784ef019e0e9457589fd07a630a403e86750cf211ec21c85a90316082c14e87090cfa047c30181a9057621121cfc68310021e1440286d70ff2244c5688c610fee22344318c0d08ce2f8c18682dd073d1fde34187f90f3220043e78785074a2bac1ce89fd07a630a401f808d0cea10e484a47f3914222fc4348891005e119c16e8687046607e4324893710021fe408087850f320f4c60983a117ad16b6468889f139622f2103c31711f904767aa8207148d01561e7811d00aa014401d84eb09d2376c2d68e23097a130c64e812b008e1ec46dc8c6b18663ce23d8c4e909d6038c3f78e8d065236747d68c648b5b229446e88e30c6e119c2a688c302ae0e944e6860d0c1633443e88a5d0daa1edc3f283d31a4e0dbc1138d191eea125c2a08c11184e144c057801087ff21a452d889082fb157c0be8592823b1ec4028805509d2376c275811d1c4612f42618047025600bc64e8f791eb211443dc8e8d127631ac6dc411d80761aec01d87b100aa13ac06784e900a20ffc04f811d0b5a3eb45638363084e00ac358830b06661ee433f8da9206a27a23c4c98100421a740f88592823b31ac08e43ff80aa00ec3d884eb09d201443e180e301d23d6471f87ef07fe0b0434e86051da61e221ffc2d11cee0ffc01747ef858e250c34e47c986561ac23d8c03b0d7600b402a84e9158e00a427580510076125c6dc810700861ec44c08d7715291ec619586b10c6a1e243d4c84f0f4f181c42947978d06200440187b70fce1fec4cc8ac91142236c46884670c0e30ec3d086730a8240cc31d8767827635422d6c497091e3e6426c806d00c635dc48f440d8d0624e470a41ab84a200bc0e28f1f05a101561e781ab00aa00ec291805119ca1364206836f0b5a229446188e3142223722d6c03b0a4601540d58ce509b21034765838f070e16b487a9035001a03844c045ad8076148c02a81ab19ca136420683870d561abc294852700a216b4006802f127630cc0b18167044608948548c150d0e0c3440088050f9e1b5c86545ad8076148c02a81ab19ca13642068ecb019e0e3c1b780af0d561abc294852700a2120c018804b01c200bc33f89810042150c34e82db03ce07b411190a90b5a236c46088a3176a25a434145ad92e2062c77682330d0e1fec3a087570eda097415c81b3123a22fc0808a2f174d10367ba849700da018c6bb90d483570f3c02a846b0a4600ec70381ab17aa0e1c79b41ab892e123c26c806d00c61034006405580aa14a42918051007616b41b78ecb0e062b240d5470394d6358485f8b588b5b01542918051007604767ba81490d0642a440087cf20f63bb202ac051160e0474730805506ca15ac0e281651b56007c29386ab045a403a02ac051023a19f401d8b070a4613747ba8497091e013c26c8eb301860a5c02a8edf02ae305434188010f9e3da477682312035015624784d91d6619f414b80550293238c46a860702ad015634b8f750d063f2c40087cf1dda08c402a411d960e1aac01d80511592148c08e836f029206ae76f81570d061fec40089990f9e3bda0a4c11d1d96038c5ea8daf06de00ec02885230cfe38fc6c582cf1cc20e0c302862f03de088c0c5814902af229446188e314f623720a4cac90d061fec40089990f9e15cc468891d11a5047601d86bb00a2148c29383cd007619fc24b848f2092136471f806d1cc20db4273840311d60082028c051023a055c29181491d8a158448584eb20aa04b42c48bfc82af19342b085230b1a3404497802e823b0524028852302ae04742ac867f09d213ac7d687a7009636e47568fb882af0524028811d15ee156433f852309d213ac3819055025a012c01785890e7505260a480510a4613a42758c6b1b7235fc0958c9b12f212dc1e1800d098619fc1238c66829301440a4852302ae195c3e18c9b09d62d3c074893e82af148c2c6892f0ece00ba0a4c0510a4613a42758c6b023a05242d98fb91e21052629185ac823b148c27584e90b1a1f0c0748f591ff901460a48051023a055c7628dd30c9a15844859055078e16242df415780a2249c32685270a5206ac40783c71f6a162402284968293014408e81491f1a415476241498a4e14a40288561023a)) (q (ReplayFast.packedGroup 6 0x9446948e8d1c6210cc80281bf06de10e473b82d10d3a1a1418586050ff620043fc89990f9e244c2b98edb11a62dc443e88d1151618dc1ab403f807e00ec42a403f807e05f410583ce8537156433f420b80220e348178d77131905f61e7803f00220e3424b8c0b099a309c27785230a4e00ec35786ab02fa06ec1fc84130aba19fc10585e7053618dc2a6818b1315179e435907b11250fe6313861485370e3424b8c0b099a309c277804508722d0c209800b04aa0ab414d41bb8b9627c45118159037505f62948527005e004401f86af071a0fe424b804f18161334291821702fa20e434390cf10061c44058907f00fa2af20bec011007e1abc1c683f9042e06a429184971816133461384ef1c0e06ec1f8804f0c1e094c020867f053a150c34287fb10061f5c388882502fa179a307c03f0a46004460584cd071a125c61384ef07e2381c0dd86af07f206a40278d6f0d3a269c302868b0ff6200c3eb8711104a178c0bed0c30c6e05f21fcc9b90efd06ee2e58559177500fe0dd8bd500220e241bf836f07f200ec01f88e30a523b2c3b28fef0d76116e81a8aed0c5e2ab402841bb87f20044478803f007620ec2918e61118640bc24784970e8a06ec7cc81c5884a187a0ddc03b11c6237431b8497009e148c00888f1205e2d0c41d901f11aa181c2a38e6109ba0cac122870d11d218ac30787e30cd6116c0dd82d905a2139c21882f4837706ec0e2802114be0032386c245007639841958523118636740d48217053a04fc4418d550e1a1f5c5344745809e196464d87ff0cfe067c12288830e9222521fcc74517aa00441c4837f06de00ec01f88d510da238c30385470a46230c26e8ecb0eca225411987d111ba15cc639863713a61ef44cc847b08f20eb43ea87e316b629a43788b7f07f11f4601d803f11c61d141b7801106fe0e245ea8ecb0eca00ec7308659112a3fbc76580cf10da00446728df307b20f8c41d85c505ba04740cf8f9e8ecb235429485271b5e038c006802103560b6c73b81f111d23fe447b4745807600fc46a886d11c6181c2a387d10e891d1e197829c8e8b00ec4718895046614140088ce5092e13340278f9910760fc416e813f04ba1d143a387410fb61edc3b285dd0a82199c1a647d1807e0f3c01d8e61065621b429188c30022123c24b8fab099a013c27788eb10763d9409f869d05b635bc4dc82530082085c14e88830462267c6aa403f8d5600fa3dac43b02451dfe2478497099a309c6e54481993627ca0fdcc9b03d900fe2948527007e00ba0f3c54703f6413a01fc0110076079c01f8249205e01a41c48ecb01c2008435d8051a06a3334731403f80761aec02885290022339401f837f1d960f8c1ec800d13ea1c0a01fc03b0022079c3578ec700a2148c5a184dd092e3e6401f8243053a19fc0cc836b001900fe763842507e2013c34587fb10061c44845907f2182151c01f84810c3f12441b38b5e8903151c3eb899907a2326c33f82690d3a18142b985e50366120c33f822f048e00343b6834f083e0dec3b78a2f090100fe120876d08f600fc51688308ae3225c827886e85031fac46f41ed876e0db20f3c051002215c4736861f06de0e24765804b01c200840f38d291e15079e2918d530076079c197881883cf1a1476c87fb0ff226644898edb0daa079c694857283cf1814387869d03da079c357822303160a0441246d590fa36fc55f461f8076002429384971f32104c21486bb0c2b2b9434e457180a214a4008857106de0dfc7f78ecb001a124c5ac8d6107b22bb4665869d15923c2a2b8c0110076125c6b2810f15da1a7435d44918ba6360a21cc01d07123592028c5290a4e0144017439f993619fa02ac4cd0921014601d86bb00aa0cac29180110c5a1a7416d8e7705f60e246b28051092e001c1298e6d1372013c7d38217053a1a143fd88030e821c446588863104e41f442d40558656148c008803b0c0a18ac57680551d8e09146ce82f7131e354c0dd821700420a7433f85431cba013c34588030e22422c3b4816d14dd070631b891d0cda076c716417da0fa21fa02ac5290a4e00440288055082639dc6d781ab001901561c484291f5613ba028c00906fe3592008c77f00a2004404f8055087207046e984e909d6101c06e80e70042187c0be800c8383014401d839f11ba23542a2843900562294233877f112a004402a84e90f6a3e344618f75074a21b411981c10c6a17ac48789c30c2a1f2c3e888e90e821b5424b869d07a6013c16d8570838301540088dd3007613ac073800d0ad213a420380dd0042070472c86ba887301544858439005d1fae43488911f7623423d5c12d0d610e7e3d5877f00aa0044028809f168e0f3c4ff839e8fbf039c27847b59ba613ac1e4812b12d91eae3bf83cf00a2004404f805509d613a41cf840701ba27fc010890d0ad21a740be82db18d619fc1178ec910811dfe02a80110e460f3c2c0c625200d10e601d8051002201545e8809f00521aec1cfcdb91f1a0e3c7d983fc841721a483d8890802300ec29180510a4e0f3428280550022229473088dd118607e45e88655074a119c1cf83d306de082c35d439f88ce0e943bf878512b21e6461487b513fa0e7425686410a8219d423d8117027e16a449a87088417125c24787a51f3213642038438802300ec35d869708d600ec29180510a52) (q (ReplayFast.packedGroup 6 0xf1c1b3800909de3f6c6b090be81db1aac07641158bc61ed45a840ed8656149c076820b022a002407589b91b5e104c79e842920921d842cc4115841603b408a85230416149c19586bb08d60044294850509ba150c33e8d7702921a0c3fd88010ff226643eb87cf0f323bb42e890890f2e066427f81571cee1a6c0d58a6514be139c4a0800c83570d941ca41578c261844500878b0e620abc34e81ab0c0a00342b98575123641ac1a78173113a11d420c81be822b1aec14084ef1e7a19fc1f8832b11d6148c00881f90a0a08bc128824b001a100c73b80211cf218bc16a80f70c0a16540d4815702da3f2c34387fb10021fe440187410fae1f3c48987990f6e3bb42e8825b04be178c175804f2186044408a8d0f027211bc6168ae70dc90a062918527079a1aec00884e701c619fc12882c5001a1a741b689810731082e076832b0a4e148c105800913720f1c10b85c48417149c2918529161a03b400b832b0d760044269800d19362cf42e08b851e7e062c0cf84ef015a14841cf822f1312071642988550d061fec3fc89991226284c0d3c84f0253360442340ed8d7614a4293852301da2c342eb40ed865611ac291852701da04a473c843114be139c1e3800d1d9e085c5c985d6833322ac44d89cd116104764178b2d141103b6195869b01da03ac59440ed8d360034076834f0c0a0cac008852303f2141457680e30afa13bc16989a705aa0fc41b3822f0352085c2e381570d063f2c3fd88010ff21d043eb87cf12261e6477685d10bc6430c687811508de2f9422288f901162f3c36082eb0aaa05bc0a886f4822b226c53d88b081db26042ec40b3805200b4762856117f900fe19686b080770cac0d34013865e0664126829c8023004408e8389002602cc01f803b079e001c4ff80ec8077004c008811d071200fc01d852901661aec076c069002240d46668e6d02863bbc48640b3807e004408e837f0416004e00980ed000e004401f803b09d627fc5d58e6d00862cd42498655097e42f4140401380761aec01f852701da14a40178bd10a46004401d8e6d050200ec42a80ed188a150c2938529005e0cbc127803b0a4600fc08e8655038a00441c68e6d17a207e4282800706fe0dbc2ed83d10d061fec40087410f9e0ab45b98297031601f46a984ef0bde1a7416d88510b4e2114427840d002602cc172882480271a0c40187110ff61d5c4cc840d0aee02cc1198013104902ce40286d710061edc6e788268027078430b864114021b9c39886ef0dbe321400980b3183604541594281850221b444a88c31076220c186910085030b9c42241c580221584493804509260f641f185be81db0f3c01d8011023a07141bf803f09d603b407480dd001a243461b869d15a20b6c1408c27092612fc422885505cf1a0c3fc89131d2d0a062758df30fe2013c49b885481db071427484eb023a0a04008838906fe0e341b7803f007603b407190730212182434e86050bd612fc30782e710da235446e8ac509010b9e34187fb0ff2266448982e71c2a22fc41b886910fe22440438c0c85cf1b5443340ed80421604076428180220e241bf838d007e3b142b0864d121638e45fe8c791f69071601d803f023a0dbc008838d06fe07141ed82e70a52149c7308655001a3e94302845b0d061fec4cc897f05023854433888f101a235a22dc86d112a235447488dd1e4a38521edc03b0a46004401f811d06fe0714294852705ce0f6c30786ab06fe0e341b7845a8c1f30dc006445b88b621b444a88d511ba00344418fa5061a1814240c74b1332385222dc6830ff2244c0068fa50c0a210436a840d10a10f6e008803f06fe14a42939073121a1aac7df41c58a52149c3268fb51cc200341ed8480823b047401f8dd3038a0f7e817820b968e00320e2c011041604761e785290a4e148c01f80110076123c24b84cd05ce3e642078407023a071480f890d206907160e2855b21aa043c611417d808a003208ec9270c9a0114006802f1f6a0f7c240403f807e05f408e845b02fa00fc315811d0c1e090c33f870da05e326a307c11d007e183c0be803b112a0044478883b156a230c4418497009e1d22307c60f007e05f408e845b807600441c683890d763fbc27584e91f0e116a315c4eb0c3e36e2307c3cf023a05f401f84eb1b72187c27483f1092e013c0088bdb20aa40bc4788c9b0d62263433f8635048609a434e86050d0e1fec40187d70e22422c83f85470bb9047601d817d0c562254436860f1fde00fc00884eb09d237cc0678fad10760b74562811c8c57183c01f801102fa13ac067838d06de00ec7d8830b0d0e3cec3fd875714b6210230fd0ab0f55183e008803f04174194633417d841605f4008838d203e0f3c2f3c9810c59082e1e7817d0022082c1c482f5048a00fc01d862d1d8e40140f987b114dd10e6195904c8417082c1e743f9930a3492105c03b007e05f400888f1048a0bdc31687b109d23d940f98a6e837f18dc0fe81b50bc505f6008803f02fa0e34105417d807e00ec0be81bf0d75082e27587c301c635920dfc03b11aa21b447186070a8e00442758fab09d21f0c21c80e306de0dfc7ad8ac71f5a1fbc73b8e3f086638c42268e8d05a2230c66588830616237411885730c6e1ef44e9891307562a2a0bec03f00761aec27480110f8613ac0718d651f5a3d6c563844d1996) (ReplayFast.packedGroup 6 0x8a460b40458656091435d898f01d60e7a007c0110a46003c022814911c621b428e832b055e237431b854d002222d42828523118613fc23783d103f21374551839b075607143ca897f0fae045458b856d11d21aac0b78c83095220ec3cf87a30fce1f3c3a9891d031603240d68883037606fc33f80931aed06b61d583ad08de32e40c88d0f0ede333c3ad8bec82df18dc237854d15460eac1d681f900fa06fc4418231126a0234045891d199e23e43e98753035a05ba0e2c63708de153455183ab075a1e6c3e58be5123a01f40c58935157a220a08ac8d50c0e237431b89990fae09cc30986110002006437587910e7206d408a41ad835a2f3a0dfc24b037e19fa0b7c3ad1a1e022c66788f90dea05bc5e741498022148c0228149038a074c45f88c1111a218c11982dd1cfa121c49b41d3829201140088523038a11bc26e8505001e0f4402c86830ff620043fc897f0eae1f3c3cc8c5717ca01f40e9886b1ada21a41ab8f090a9a0eb40c589350eda216c117874683a714143cc8be5122607e427f81d311b6224c16e83ad075608cc39f8649126e392c029870883a714143cc8be500fa11bc26e81eb0a9a24741d683ab209e062c49a8873162e0cbc14e80130ae219f4127800d0702435400d81d3045a1aac11141eb88de224416e86490466413c39f893706b6155402986c10d8a1c1438c808f183a0c341ff41c5915621841af888a82930cac0088523008a141434188010ff21f3c3cc814910c221ac6b6886910c60d5c6148f09075a2f940c5893500fa2af442d41498022141429186830ff21e6448987fb09ba003c1e8804500b207e40a488b31182236c62b8be5038a150c33b85a10cfe092c440827d1a1e022c60c41c580fa148c460801111660cac69e822f046219fc44081bf9aee341414e41498a46212c0088523008a1374282800f07a20164428854d02921a0c3fd84ff0ff21e642828be500fa315c1cd88010f9e1f9c3eb832b10a218dc48e83ab03161aec35581bf019308dc11a80c90d7e182c5d041bf837619fc6bb80eb0636013416d8c40837719f46c6838106da0fc427384031cee39e416a8605035217820abca19179d052600885050d061fe43cc88010f9e1fec4bf832b0a46137445588b1162e18dc48e8a77075a22dc1ab818b029212a403e8935157a21da0a4c68310021f3c31b83570fce1fec3eb87410cf205241768101126d052631b81490cda330c5ad822908ca1b8a0a4c6050c16183434e8a0105b6054451740c98cda177c11289e080b307e4076868310021f3c3f387fb13321fe4564805910c221ac6b68e4510ba21a443388631bd2169c378835709fe08a46f5847280b31a0c40187f90f3220043e787fb0e82266456480591166230446988db1126436c27f82dd046607ac49b40598d061fe448988010f9e1f9c56480c900b222f4842888e80b31a0c40087cf0ff61d044cc87f90d9e28843098149111a01641198bc0829305cc3cc846f17ca13fc8278bcf06f22244396808b032a2472076c1f906561a0c3fc879910021f3c3f387fb13322b24076886110d635b4722886910ce218c6f485a70de20d5c61484ff075a2f941148d511bd62804086c0890d7d03b634187f90f321fec4cc80ed1166230446988db09fe11bc62b8be51c4e0eb427d83ab14021b940448ca50d7d03b634187f90f32244c40087cf0fce032407688bd11a2315c5f2891d075a0eac03e893503162af443e40ed8d0620043e787fb13322884309861106e603b445f90c314ee1e8427f846114021ddc1d740ed8d9e05cc34187fb1332181c308861314420abc3fc87990fae315c5f284ff06f2280404487310f162fbc0da863b0229032645588af11621b3c555863702e631b2022c85501da196400780110a4614a42938505021a172c51185590316067c0cd8ab315a20aa434386a907361fe44898799037619fc4b083dd07b20114024827d01920c347a7410d8a0a1a0c3fc87990ff62124086886b10ce218c432854717ca1db403e822f02a62b42086c683100a1b5c3fc87990ff61d040fc810d1182234c44990db09fe315c16e823302e605d427d8a010d862f8c49b88f900a630d2086c683109e1fe42a3884518f6413a076c00f021a03b442a410d8a52149c2e5893f0d52094c14d40ed8d76003c42980110a0a148c42484ff0d061fe43cc87fb13320cac32c85290a4e03b449f86a9006226e410b85c50736043462b8eda821b1214252810c81db03b434187fb1332288442740ed8022212434187fb0e820cac32c836f091203b41cf867f000e002407585b116e60c6c16d8cb11081043643188bd06f21b3a076c67d04a6094400683b703f6171c2738403042e39dc16a400f8022148c28284d301da043428e90a90d0620043fc88030f0a1f3c3cc87b71dda174416e82330332052449b8c8708ce013c24484870a820f5c73e8139001e22fc41b89d517c90526450854d210d043635d810d0d5e055a086c6590a4e148c2948b0d021a15642df8f3f1775043629185270a52196407680110292005c269867f0ac60f1c2e2818b033e0aa40868d9f037d04360a0810d217d06fe56881c48293149c2918529161a196433e81490c62067c004825482af149c2918529161a196407685d90b12156486a867f003a006c0e9822d0446067c12a80090096290a0a4c67d0b8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e640cd88050dae244c3fd87411332195410583ad0756392c10a81cd10fa42d42a286050ae60dbc3d28ec0842b2f94568885b05ba321c12e8be318261c22105c68310061edc28284ff0ff21e645f287fb100a1b5c48988010fce1d0432a81f910fe0c3411c8b7b011602340f18869216a13ec302816f041611842218cc283c70b7450c81511a462fba0e2c0110a0a148c0fc800f17a2147434187f90f32066c40286d7122620043e787fb0e82266462b8961117e0c3411c8b7b04fe13fc0c8819f10c6073445e85450b4a19944aa8e151436107c74e419f84720c3416e8a7504ba2f8c50c803317de2ce432085a483373bfc448888d10e61294254808b011a333c2a8823b1cd5047643b8fc304721a2c3fc89130f322dec13f8191011602346678c29094a190423c8e4a822b215434181eb0a46212c00787f90f32158432a8bd10a0a315c1cd8d5d1856062c33f822f0ff2244c4228ad5108503263fc8799094a11e433a84ad10061edc48988010fce1fec4cc8573022a107c3ba80c906f5030e4458bcd116d01d644a8eff15362232022c82514b2210a007c00f008a004402b86590a4e148c2e48559174601d42e0819b17763cfc33f86a900963cf2022c853001e004402b852315fe07ac08e80450a0a030c3ee884503c6067c3598a3e833f11bc52c882481870114422884b109e210c2a382390186211a08ec6590a0a04742e681c5044a067c19785c10b8a1acc33e839b1dbe3a5414e82a300fa212c10a846f094d08563cd87a312fe1c4c6798214844b2b44421884b08de08942a3884e844b0c3452a867b07361d4c4f285c4838b13f474c411d8d66404476f8845023a36047fb411d8da6204c6798856818711bc30390f080eb004402b865915fe14a429385230b92156408e8ba30c623cfc5c285910d6619fc4d48fda808b0a841218e94801f0114291801101861474195800f044a141446e80110a46230c45a846f11c618dc2a68aa30736147419581c513322a9445288d50c0e13f470a857511d20dbc03a40c38a46212c0618852840f1a0c3fc879914a2023404588f90dfa1dc402d8289083e0df2061c045001e14140f581fb21ba030a0fdc46f0d061fe43cc84a900fa20043e78243065e0a740c5891d10a1030e291804503d611bc28286830ff21e6425488030f6e315c40087cf0fce030c2b6800f04ae07e40fd83d1040e21fc27f822d10e60cac112422d875618dc23786830ff620043f3876d048208fc35f8ccf0df61dbc042805b0eb60a22112c2450cfe35dc075898f0d75081e34187f90f32315c23784a910021f3c1038850841711bc34187f90f3212a4045808d14a2315c47c86f30dfa1dec02d83b10f760a220fdc46f18ae12a460a808d03f6081e4b2909d123907ee27f88a109f60e840b7860d0dc907ae0088848837711ec33c82071515030e291804500222b2434187fb100226643f387cf018622fc45588c1218622f476d8e7509fe29dc3d086f10c0e0dcc230866d075e08a475140c38022141402285230d061fe43cc88010f9e2b24007825703f2149c0cc81bb08de315c5f2839b00fa030c46d88d309fe259427d81711102090c1978297053e174c26b8015066905c61d5808d0116266c667861902e21da203ac16d00e9030e02280110d061fe43cc8505001e095c0dd8be500fa315c23788010f9e2b2406188d112ca0eac48e8935031621f412187468187011400885230d061fe43cc8505001e095c0dd8be500fa315c1cd87fb08de07e40cc88010f9e266456484dd0c22181c3678a2102da0dbc1b980c303a6090c1978297053e174c26b801507d5074e3eb80c10eda090411c823f000a21fc3c8841916b5030644880c110e5030e022800f00ea1aea060c9651e6501d619582450a4e004417b898f1a564124137869d01c601d406180c11ca20f9a0ddc68310021f3c3f387fb133222cc45888af0c0e1b3c5108637123a245c3368deb0eea08a439441998d061fe43cc88010f9e1f9c3fd8999159242243cb85d1033211bc62b8be509fe18444b283ab0c0e18dc48e866d1bd624d41148914808b011442a415391c6235430388b5118611bc6c087bd0f8a266427d84ff0f321edc3f1816f094901164298523008a212a063c99904720c343b6827d143637ac66f4045801e011406386830ff21e642828be500fa054c32c8c570736200c3db891310021f9c29485270292156408e8ab30b8e19fc2c4818b04923ed435d836d080640d4302898101ee13ec422816f15ae21d20b7c467074228dc3b3854082931a0c3fc879917ca01f40a98c57073611bc4898659108a05240b7887c82a7090c0a9416f847236fc735827d03162d5a0a4c6830ff6151c3b6822f0472054c42140c780221414291868310061edc3fc89130a52149c26e88ab111605244578559023a226c0638aa90cfe012459f411d8ab2172c55983b71d85031e2ac80111116196429185290a4e14141e8846709a62c3408e854102722aa433f88771f8608bc124827d001a062c2e38367002e3e6406341498d06200c3db87f90f32244c40087e70ff625fc4cc859b0c0e2884679841f0f7603241bd876f0eea05bc08a8149065e21da0b7c7770ff21e643fd87d7095212b451783b1036618ec21d85e2829301f408a887704863e5208ac239061a022c13e8deb0009032661d8a370a06) (ReplayFast.packedGroup 6 0x8e456a827f0eda022c2a98555143d0366434823305ba2f8c8278a03126e150c2a9855502da014c360859311f21814230863b0cd5013626e81f90022126c0a481eb017a003c28e804d0caa42f42ed88510d061fec40286d710060554289850f0d9a1bcc3c8819b09f61ac418580588007143c1868e4b000603620cdc46f0936223c439854509f642c4696823b1966333c1b9828682ab07e4008849b029207ac28e800f0caa42f423786830ff21e6448984a5038e066a02cc1e311f101360a48ac90022126c0f5846f017a147434187f90f3220043e7878503f200a4016800f09ba05544b281bf1126234c27d8f8f00b2013428988f9038242f47be8807065e090c14a90af05390706440830d040d013612b846f0ff21e640fc8029005a12a427f804d00fa220485e832f0486397a02cc46f09361a0c40087cf15921fe43cc89650ff626640fc82c500b106fe0f5846f0022126c0a480bd0a3a1a0c40087cf15921fe43cc84dd001e05544b287fb0fce26640fc891d037e095c0e98513004e1b34393872f0f22085444790c70c0e37ac0e0819483a71a0c40087cf14ee0eac48e8ac90ff61fe43cc8913133211bc25481fb03761c3c43e85730c22074a0dfc49b0d0620043e789cd08de2b243fc879912ca1fec0fc80590a261b3447c8791042a223c7c5885c82ab2b2423786830ff21fec3eb899903f2236c44888d11442413c303829110d208e4120887f217a07ec31a8154817b02f442a41ad848a0bdc1fc40bd801e1f2431a81eb029202f44288bd110a61a0c40087e70f9e11bc3fc879903f215344b281998a2623e429c81dd179d03b623180b4817b05240f5846f0d061fe43cc891310021f3c05e832b001e1f2410d8d9d0c6a2f440fc84a9094a01f40df885101da22044358d0f16063e0a076c1eb0d060524237832b10021f3c3fc87990952129400780bd0f9218d403e81bf10a2244c78481bb108502f60f5832b17a211bc24d8149002207e4014802d09ba2b2434187fb10021fe44cc87cf0f320a0431a8807043636744dc80ed033225942d2839b058a06b41258dff053a029c05f80bd0ba60cd44a885ac858b234c43585131c6e23e20d6cac90d0620043e787fb133211bc3fc87990332169c4e585a512ca144c34187fb1332009c47c86f30e4e06b443e8e3710b506b634188010fce128c3e783570ff21fec3ca8913160632cc16281ad10cd0b1634188050dae20043f387fb13321b3c71b853d02ed066646d88d10c220662140c32b04e7003c358419991b6234443485130a1e184c27f86e481db126c0fc819907a203b212ac243100e0a7414a829f1b8a029a112c68b10021fe43e7891306ae392a10ac6370d061fec40087d70f9e29dc1ab849d08361db40d99038838b109475441bb87560eb40dd89350951052632c800f1c7608742c681ab03d6052442a850f0a2600b424d8659043a01d4197830b03f213740e2803101b221cc47c8683040f201436b84fb03c733e410340d98a1e144c34387fb100a1d5c36b8cf90dd223e4377871b01b2078c11c8b8104170b7c1a281d70565081e6a886c305be0d120f1c687100a1b5c40087e7111e13ec60086c30a7a18643b441c5865e0c2c2cd81f9001a051c42186830ff2244c013872f108a065c5bd41ab8ac62ea42e3414983d6126c0078e3b065e087432c858d005a06ac004807510aa11bc32c81c510e61a0c3fc879918ae0e6c6ae8b571102413c0a4885a838b196434387f90f32315c1cd8d5d16ae0ce442241ab88de38ec10e86591936171c1cd84a50e7a200c4e341718ac2045680e8e5880eb156473f400f9cc2003c27e81ea801f39bc007404d8d061fe43cc8c57075611bc40087cf12ca2f940b88206807b11bc3fd87f90eda1e642a88c5716962f92007c6bb0a46212c00780110a4604540f5803d0ab615a42b3800d17a2147434188010f9e1fe43cc88030e2219f4026832f00ea1414293852917ca01f414b85d3108a082c14f84d702860054322846b03564094486869b01c2019408840758ab619f42a185230a0a004462b88bf0b52062c14e807d0126011c41884ef1a660c1421285ef204a218a026c0110a46003c5e8851d0d061fe43cc88050dae244c3fd87570e8201d442580110a0a148c0fc800f17a214740cd80310caa11bc5f2807d038a01340e3c3ad0756392c421404d8a0a21fc88c830d0472018402680cf09ce0384486869d0bfe0b6c0d482b2838b2f9456881c5075a0eac7258214838b21fc434830d011a078c56a407580221414291800f17a2147434187f90f32315c425403d83d6045401e800f038a2a9c008850517a2148c28e8683100a1b5c40087cf0ff61d044cc81f9038e01d4105c39b0d06201436b87f90f322f9403e801310a20eb410584ff04f207e41128be31081089647c8709027e13ec5e78d5105be0d32105c46f0d061fe43cc803118260034144836f0f49071e34188050dae1fe43cc88010f9e1fec3a0899918ae01d645f886309fe0b741198a0317c624dc0b6805300ea22f430e8a8f07f901d62a283a8807b003c0088523022a07ac0e28aa70a0a2f4428e86830ff21e643fd89991dfe2244446807510ba12a427f83ab00fa004c0e3888f0a8a389c27d8d3d140200f46a441c78c3a071c18141c5838a148c425839b0022141429181f9001e2f4428e86830ff2)) (q (ReplayFast.packedGroup 6 0x22020cfcdbf10f905c630387a10c2619b40ff8b6e81b3013400790970d61031667a81548187217c76c837710cd02ce56886870ff2244c455888b11663f0c43b88af10c228ac690827f0d9e0b740f3808b174e24da056c00f009a02b474683290496195c01780e9131e0b6451e816115de34dc6ff40ad801e013400880b306160cb406185590d5a00bc4f6843315060aa405680c501b222d2056c01709a6367c0a0810b0f8602b474740c589a60aa4424885310821a1c40286d710021f9c00b80c50c7a089c338834b0272367c233813f1059031634388050dae1fe448987fb0e82212c4218d0f0462055c47c40c381660cb402680c30189054e305860d05e1031642a800f01660314026884f189e214c555836f0f860eec6658e65076504a668c83d6822b09445c5800c818b003c06282450bb20134059832d005e0e143e18ef8818b1764008804d01660c2c19680c5005e10cc08a88c311c6229446a81531b02144c3e384ff09f614ec36e41158022013400780b306160cb4062802f0252050426986830ff61fe44cc8913002e0aa46cf81148253038c3e1873b09d90456429812918850366461888310da365c41d40c797163be2062c8b5115600bc4598877115e226c43086830866181c5558d210ff22c641ba89131a1e3542061c657005d02ce00786b10cae013481e802e80eb22d44598b2d0f4222ba026c00f0022013402b8aff1c76196410c86b300ea030c2b080b31e2e180c2e4868d085218cc25b84eb0036387a061c04d001e01d40088057120200a432c8aff1c7608740d586b3065e0c2c016835509d625b425b80cf1d0e0e6c34684c90d222ff433e85590aca1fb442b8f851022202c40a87830eaa1b5c0dd8f0d1c3901d60078011009a015c32c8e3b043a06ac0168075016633646ae4075805a004402680570cb2003c71d821d15fe06ac03a86b31dbe0cbc185835509d6033c0618f4b018a215c7c28737102a25ec41440c58fba215c75b873710b5030e01486591c761acc19787ad002e1a3c0628fe30185013642a86bb02e2003c01681ad018e195485e804d03822bdc1858dd303d6036479881151b8e2de4203800f0d061fe448987fb0e82210c11c827f00fa25b425b83c9098e27ec81a884081b3003c32a8af704320c2c04f80d9217a00a401685691f4a396430280f70cfe2d1c11788510d0a1fec3a088050dae1fe448988010f9e26640cf885b10fa0b74678906a833f07e413f807d12da0e6c0cf884082e306b442241158caa1ac410c8114809b003c0638655217a176c0d6804d03f2004471d85610616087410c8dd30b8e39642fe8171001a0e6c07b86050c3a051c42583bd0cfe2d1c275822f019e1a0c3fd88050dae20043c287e70eae06ec0de820b03a60b7415981b70e7213ec37541d390be2a5c43341bd90ee22bc44d8b2d10c228dc68183d521fa281a0ddc88b111e2a5c44440c7805a00a400781ad038206ec19790bd100e358c2748ac7084a031c04f86830ff620040de87410f9e224c0e984d11aee2a9c0b690da83a7236c85e863500222b242d2839b038f25b425a809b0922136a0dec02d0052003c0d681c103760cbc85e88071ac613a4563842507e218d4063809f00221fec40087cf037a15342d2839b12da12d404d8d8309b506f63eb874111222e0c4688d77154e16545de88688377214c34381ad0382031c40087cf0ff61f5c007802d013e06ec4288a77073613a44b683f1158e37146bb89e716b506ee3fd87d7001e06f456481bb03a618dc0e341d38ff621fc4688239155612143b641c789d20fc45c1884e837720043e787fb133200a444881bb14ee0e6c4b68dc51cad06f600888b111163f0c43b82390d1620043fc87cf122629dc13f839b1bdd031e0e081ad005200b400780111c761964185832f043a06ac1aa84eb12da12dc743839b077a136c0de88490d0620043c280c715bd06f62ac867f1d86041468b40c78d061fec4cc81bb100a1b5c3fc8913019e06f412b81c710ea227c2a38607018e1b3a0e3cd81109d06f634387fb13321d5c0dd8a5b10be360443341bb9112360444741ad8d760cac007804d005200b40d681bb1d1a092c4038dff053a34c442541bb837a06ec007868710021f3c0e087c3038e381c0068faf003e18a473c41c786562bdc31a800f17a21f0c2c68029159216941cd8e5712e90706026884a837b003c2c688508377004400781ad0b1a0cac5e8804d005200b445588b111663c0c4308af70d0e18dc3e1880710021f3c2d2839b12da01f40dd809b055a37fa0ddc6370d0e20043e785a507361fe448987e70ff61d0401488771cae08c413f889b062e0e8c58e80ec8293143c2a785510d82022c529859d033103060cc81ba817b144c67e404d8d76052400780bd013e013406080d9805200b432a855b0c3a2c9c0de8e291f9a13aa060c011093605240f580bd0a3a01342b6800f03f203640608853037f11bc34187f90f3220043e787e70a9a18dc6de8e7d14ee25940cc84a909fe08b2060c011093605240f5846f0a3a1a0c3fc879910021f3c3f3800f013e07e486688930a9a18dc48e896506ae062c0cc84a900fa03040fd832f00260a7433e824f1c85036604f889111b611bc24d81f9005200b434187fb10021fe440287410fce1b5c06c815510fe42f4197825482ab1fe448987fb061a) (ReplayFast.packedGroup 6 0x23a001c0030d75008e0b081a08007008c485800280a7218461f882e8007000c425403d8692147a001c023001e000c6e98053007a30dc1814053809a00ba01ec56913fd000e011800f00a6025c326809f0006156c0e683fd15a205b434387fb0e82308c16d90b88007008c04b864d0022014c05686350bb613744218683007a11bc3fc8799017a000c428403d88de1a0c3fc8799017a244c40087cf10061fec448888f007a0d5c6f1808911fa08f454540ad80221a0c40087cf0c9a18d44458877116222bc5c685a5075a089204bc27300a6013471c833280071a0c3fc8799007a1fec489880301122dec11281930b46000c62b4089861a0c5447c86f30f1a066a02dc02f065a34e4358802f061203a45f38b33001a17dc4dc40539df6008a012c6e714021b1406c808b1929008e35d88551096014c011802510a2003c026805b03d6214c26e827908661a0c3fd88010f9e1f5c3fc846f0a9a18dc48e8357108a1c74120823f0d8200143968791083606c40ca405b8cbe42ec017402580a6008c026800f1d1a197c2288908804721540298011004622cc460888111b61a1c3fc8799004a00f61d680c4804b004445986870ff2244c40087cf11b600f45818357004a064c18a8680804b11bc3fc8799017a20043f387fb11b623e437986c119660094696403d802222cc23786870ff21e6405e87fb11b6003c31a864311f21bcc37e803d0d620c2c02d85a30b3e12ac13d876c807b1a1c40087e7046239ac012c1490079008e029801109ba008c425802508de1a0c3fd88010ff226643eb87cf0f32214431b854d06ae259404488730eda090411f86c50f1e3c8420d81b1037d022634188010fce18dc237854d0ff21e643e7896506ae24740c9893503322f92012c8b1111621dc31b8225004a143c08e40238046212a01fc2290c1a19b2011c03f00a6004434588010f9e1fe43cc884908de201436b89130fce095c15786970d3e214431b854d12ca022408f8cf9012e008c17081530159025e34588050dae33e440087e710061edc0cc80970276032204bcc2d069608a45f0405b8d161fec40286d719f211bc3fc8799017a244c40087e704fa0a0c11e8cb3010e016c14484fb0f7619946a885390ce5022631b80c0807f014c007868710021f3c3fc81eb0f321f9c157804d0d3e00fc219809702260222060ca77123a064c06040898d0e201436b8cf910021f9c21987f90f3204e443f81230d0e201436b8cf9086611bc40187b70ff21e64011851302762f94616834b011208a43e18957028e3de209cccf908de02f4091c0ad0c1635444ee4113823e13fc089411f90fe2474104819917ca047c191411388de02f418a80c991f202b43058b9c815b19b4335841d1aa1025e007804d00a61a1c3fd87f9122607ac01f8433100a1b5c3a086350c6e18f46b6887f0462343c47c86b10616055a01fc65f007e00ba047c1931bc5014e029885480b3090c0b84053811e014c554805880a7214c008805904f202b4007804d0192044c198884900a6210434387fb0eae211416e8a5b1dca33840678097027204da029c8410d0e1fe43fd87410f3221144258c7b04660b7439f830f00a5032601784330cae1ac418588410d0e1fe440286d70ff61d5c4228c7b0245023e0088059015a003c02680c9005e2114424808f02a905c604b864a811f0cc442986b10c6a212c34387fb0fae05c44274053a09e09742a9855500a61b1436086f30e0a023c22041718a8e0ac44a440c9802202b4007859b0866195c358830b019221240aac8531096213c34387fb100a1b5c67c89990ff2151c3678aab0c2239ac50d8620824708cc16e8be314b641148278937006a089c2a9855511f5032634388050dae1fe43cc87fb1332222c4468893111e3cec86384fb19f203246c0837314360064289877d0762315a02cc05910a9036637786bf0116110202cc0590ab22b4c42180ad001e0134245802f03d605c40bb859b01b21ab442586870ff2244c13f807d100a1b5c3fd875708de214c0aa81b102461b820bbc30d108505c6056884482470aec09c80cf026d0366007909e816705e415a4059802202b4007848b0b360134059802f116a230c471888311aa2254089846f0472151c30386f70da613ec6c0823908de1c7c3ec87210e7a19ec36b8753061a09fc06c808b0bbe17740d881b306b20164062c50f18ad02ce00880ad0d2e137406280b310a5036611c830d08de2c7c222805881670134007848b005e044c05982570b36137434387fb0ff220143ab89130dae05c431a8123117a223c43e819f01b1048e34388010fce1fec3eb86070d9e2aac3d0866d08c2076c11386f30d9a1c943c881770246052c2f14171809a003c245909f005d03662378cf9047209fc13e81551cd6022c0d8818d0aa62fe415d40c98d0e201436b86cf14361fec4cc86110ff21e6440087e708de33e40d686c30c7a111447c40c59156222c4598fc310ee22bc11c86850a8e181c3fc871d122609fc24f84a1019102ce008800f0916166c0268ad10d0e02cc06c8635005e044c06288530d0e201436b88010fce1fec3a0899917b205c450c81b6818b2b443fc891310021f9c431885d1c8a21ac42d846f018906de40286d710021f9c0d688bd111e21f42379045044e05520d6c6070f42350c3364171833e05c40d5c893061a))) (q (q (ReplayFast.packedGroup 6 0x23844638a7b11510aee7c08b2b132220743d78a5d0b4e0ac641b8a4d11410aa612282d70d2207962478493085e23ba0adc62d0d66018412282f7003e006c31281e90c5203146ce82d705220054150868f0d2203a464e848f067619fc6d5802d19360a3419a884f12a60e6c28286d080c3091417b82a504e201ac6bc8aff00c20a44137815b03ca1acc15482b10052073c159c90d0c590ac612280ef06360cec38b4291848a0bdc14842a9848a0bdc152827100d609bc6bc8aff00c20ac4154875c8563091417b8d9d05ae0c9c07742a9848a0bdc152827100d6179a14ac75d05ad0a4673d8d9c8513112419a41579c06132410d809b02ae12ea143c89f0c0e228a142cb0f115d0a0630e855b189509ce6a28519175d01e623c807884c728343708af30699095628281ac845b022c49a85ab0b52190c5e94225896604cc559421b854a090c53c8bb9024e1a6210ace4f0b85082e33e82f5128a23bc16b831b0be23ac2022c0451095082644388c7107e296444c42078a22141c443800310f507fe05f883483f719bc64c8a9d1b4107e63f6804115b107ae46284f711763ebc7b141db8a22076c4ed41e793b6298451541db903a1d343ce81da83c7091c77041db962237520e9c4f310f5073628889d6838f2fdc001811883770b5c168812d1a2904660dd8119115507065fa843d1f5106fe5bd8f6d050506f618c887a8377046457a41b7998a384416941ad93b20c64602881c832f12e425a8133032d06660cc8e52834b1acc0d28d7b159e0dbc0cd806d00c601f4010842f070600340db81ad11b222a447088e708ce2ec43038cbb1c2906de1898614835b2b240d68f810e9e1d343e7881d172a1414651839b0b4a40fa0d6cf81037e06ec23387e50fc21e0c4b98b950a0a300c65141a58d6613040d684b9096a01f404a80990a0a06940db8f81172a207440f874d0fce06fc0ddc1bb10ce06f443e41bb837628e20dfc85f10ea06f618c8a0e83773914303870f1ffe283a0dbc8d9115206dc47041a580362434870801b121a2d9c29a844f1bea06920dbc46711ce2ec4303866b0fca1f045a881b386de35ea0d6c01f18f235ea0d2c2e31f4600320cdc4c1191a254a0ccc02b0266270465141979ca6124a0c6c6171bbd05e652c888682b305645d2417182da098a08acb150229055e1f0801682ab15543b641538eba09ba0a4ca9d0825051e099811c82730edc1c083e8824700844c08920823f19f41b64115822a22da08ec531000614da08cc47108de22ea08ac4f31199044e038849281b3161c24b40cd80ee15642e489f102fe19fc5498aa91d16317c1b388ff018f13a46178cbe818b09141388d9500e207cc01040c3917213cc4674027832e1cb439786c1004e11e428783a7094903062ad861d0a3e030422a85b30cc6376c7e040c18ab617ec2fe83671ea6165c7618760817f11dc68540bb8d561ab409b40ad896a12e4295852d0092003401786551011025e329864d0791023e08c811704fd01e62a9876c80eb22e40d288d880b7000c35c40538f823602026c1810b2500f632a90bc802315647614003800600447f240038d66000a007ce9b1a99000e42a86bb001e000c01e805300b630cc026807509d23aac2044075801e21c401e405b807a000c007805b1caa3d1457b405b80a600f4001800f005601e48488003001e00f4029807912da0134703805b00ea02547bc407988aa11344fc8af680b70f1432b8ebc80a700f44858011007a000c007805300b613a42268447060a071a02dc03d0006003c015804d00b639541998af680b7014c01e802b0006003c02d908f00eb004426d80cc80b700f4001805b098e429202dc00f0006014c00882850d0620043fc87850f9e244c02d8075061601e44b684b500fa02fc05d8a0f01860bdc122827080f300441cd8adf14ee02b203ac03d0006003c72a8af680b722cc458863700e9014e01e8003009a327c1e2865712da014c75582931d3d014e001800f007a0f144b6802b0916014c3e180a480a70f144b68095022a031a01ec6bb009a00bc71c800f009a000c03c805b011e027c0088af70182014c2ad803d07f9014e0018af7001e01e4026802f00a6028c4b68097076a039c3dc81131031025e007804d000601e402d808f15ee18d40178053014625b41cd84b700221a0c40087cf012e03143c287fb0eae03046e48ddb09b613c43008059019e06a433f822f015a36ec77190b2815b3864468405380f2003c008800315ee013402d802f015a307c4bc840f00fa0264089868515a21fe4401880512261c4436b90d100a628a461040539f86014a056c08f00f2003c008800315ee18d4026805b005e0e6c05683b501ce044c3428801100a1f3c36b80d9012d044e7608b470bea1f7c00640e7813233da06cc0c5019236ec2a290b3033e3bca064cfd71e0d031644788910a8a36ea056c08f015a1a0a060c5eb09d102b6008800315ee18d41cd88010f9e025c3c28847152e213a04bc8b1135622ba047c00f009a01e40178e391d8901e6007804d005e38d40268003005e2bdc32f80791d263a6c4b68aef1ac63ab203cc04d00062bdc007865f011e00bc008809706aa13ac4b684b72132039c06e83bd0b723ab426d853300f2345a04bc04d00062bdc007865f005e0f0c66b8978811f01345b2802e8007000c42a40898c86) (ReplayFast.packedGroup 6 0xc12070c047091e133c2658073092e3e643468d7b00061a6c05c859901c240bc81a826908060034770885910a2213c4238a35109503867cc8c2701c62b94065ca4b212502e608781f104da0c02023c07300063fbc7658493159e033c34686910996011c1c780b901c2333406540e180063b2c05c80cf1fde1a742c7827701973c4c42c88451f02186a023c0731fde124c2658ecb18d630bc274870300e63fbc24984cb18d613a45678c2f023a115c0018c970a0a3b2c2678d530d221a34067836f0906264c2a1867d1b5236ac14b869d05b62b9475f816d008e239c44988c11072079c440404780060704023889913de05e441f888716d6021c50b8758808f074440d87570196011c4478b6b10f9032e40e87c10af102e61c3838f0ab22e943c4867f02c60384006407390a60a4400180b90982133c065849718ce309c5a48a4b0a6e38e407580731ade038c00d82d51c0e073a075c00704a5038e0398d6f217d032e05c84cb0d1a133c260833900060dbc76580e301d603a41748c6b09d214145a4811d0422114c0a08c7710421edc06541419e0a2cf400640cb856231d421a40b986720a44247849306de3b2c07180e9184e0504174833b0172032c42786071086214418c8e15136e404a065c2a315761a5406583e51c2d02e62498291091e3b2c61380b7017201f419c80e901c60504174833b10820dbc0d28a79109e212c2888c74834b367c4ef81a51086095477e433b891e3b2c07180e90282124c1488c2701d60ce47828f5b001a14142b1837f06c22aec105868f002e032c03e8841035a210a19cc00310b10c1647388c111b6228c5da8f810a2231c428a42e9871e260473c41d3801a158c001849703a60d9c0894253800603ac12987c314962d2429b8e3914790a0616b831b039d092661f88248183194c32a802e814b156c30e82e90b92029402b80c10d661a34124861d0ab6376c1408c8b0bf5092625a84b902662d3429a844f0bf5030605282e90ab6007c359868d01821be455384b5097209246ba40a585d2187437c86b31af617242ad838703360124006824d02ce029430085fd005234ea174c3fd060a0ce426086f902ba0ba219cc55b0c3a16441fe851f1ea6007c62443058ab618742c883fd070e0d8c28f801f06090cd612182491d5a0852199c3f51ce10cc6423884b13fa21420bcc89902f220fa195cff310a501de03b84ef09d6113c20985631595027604e800c844b13142e683bd1202115c1124215842a16fa193c08704e50a2614484b4864b002c2af90f8809b18a4026430982720edc234844b17450c162ad8c488247173c09143038b92247a179c00b0aca2e92178c9bf08a217f20abc24305462ee46fe89b502ad0b9e32090370cd50186015806085cb091416b42df94822762162c3251a350ace16b82d1025a0cea154c06700190a5612182a11b3200a409881a319510a362a78bc284e342a444a4125824a0442112c4b9044a12d212dc1f30309082e4c98ab280cb158432680651ab9074e2df90ad16a9056e75685c702b626720c0c5c1135a19820adc1351599037606e84ee82a7392435841139f323b5c27740ff911a08e443c40c39a82258c6a2406982e600046ab825b01fe2e42032cbfb0c05011e45e8f49111d01061bf848e803f0bdc12286b30226001c00480650b36056c0e9804100d2011c1388d5b054236243478691003e1254179839301ca0a34030c02d067501060ad81d3061601942cd82910226001c3598061048a0bdc105858b00820c6c0a9867f0186060419d802b164a3aec25b84c51b910606030811300ca056c10580070b16054c2cd90c88187166c0c090c90185056e1228113000e1be40a980df0bcd054e12282f705ae0a5467f40658522091433f806502b6156445884f3119501960a982450226001c03082f7008e082c2c5806505ae0a541598cfe852b07a4316420b8226001c12282f71ab6014600f8050808f074c08982910d66091417b806914e6130419b8feb0eba0cec16b802d008e36ca0a9c1531095060645d84f31155054e0a9815b8226091417b815a82a70bdc12280610226054c003820b04de09c40c0858b0df233fa105c0610d66044c0a980090542004410541538d660a440898061048a0bdc0a988cf02b613cc45c42918226002400386b300f61f0c6d7902f12562f520e9c113000e091417b898f00861efc6ad415382a609140adc06904e21a442494153848a054c41988ad139221ec15081d282a713cc424411380c2091417b811302a6056c0e9c26f04e2162c14a40c384162df406181d3115a21dc584863f04e5074e0e989c9106a20cc6f285451b4a18fc13d8272841720dc14888e082b7054c0898aff0c5a1acc12282f70542056c7ee801d0036082c33f4291917e22c44e4887e82b7091417b81f30eba06146ce82d703760a44005815f025a0074576833b0c0600b4208415382a618b4314861d05ee091408980610b1624ec67f4153848a18b42c28d2a822718b417b81131302189c03880c51a561a442c784988227056c15481530c5a044c31782bb885e123a089c1131219054e12282f70d22054a154c15b0c5a18143598061048a0bdc6ce82d7061604b41548271018a35cc3118429085e13a46bd848f0a0a2d2429b868d09960cec1088453167619fc0068b89167a150c0c582bb11ce)) (q (ReplayFast.packedGroup 6 0x3664262807d02322df40a3881d0f3a12a4425404590b20c0c422801520b6214440e8a5d008a13144af8288808b04645be8044809b173c026859507023b0a026c5cf009a048c00e8ac3002a05fc761830901c2090c4dd82a1052a36642628e3c81c3173c00f838b158600541c8885901c221121c8c4c5076a0a22070c1c101c220743a689cf22250e2e2ad83fd0c3a43942c889bf07160e040168d5f04390e161db8d8c86fb090c55b8e8a86f3071c24b43778926123c036890d1b1508962608ca3097204cc112437380c6124a075c38701d50ace0968156843b17f43008451082106ee16881bb056608742e0435f8022273a042c085010223ea1aac02d005204742c6434b800621341a4c4f71cdd0cee0398ec286730cd43598858866b1adc192c857060f000c162417782ee2112182c5630aca3d02174c2e9060718e442942e990b21acc174430191a218dc46942e980a60b9e42b82c589ee2132149c8a10c6e228a148c1c70afe1252147c1e71fd509de1258b45157630dc7af8f3501be13bc525802f1c722aba136c5c9173509a62b0867f1d16011c20783c3127a047a12ac255063613ac277844f005d0956074892c84a718e45c1424f922227f2126cc27036d091e6c6829a838f157c0e3422d870e165a06cc2450c5a26043138071128a036433f42259ca63d841c984948367196c0d9881a8443043c16a421f8c860a3a108c4771b4d082e5508c8e8413158455d41b3933206cc2b9420780fa1e1a0fdc4770a36021425440e796ea38c4073802e83f30a7c66941f3878a28120aaca2501420a4c2b185c6825708ec0aa4009801204ac0ab40099f8a04ac00440398072316a0f3c243043e19fc2b18f4083a7125c24781d1899e379a0e6c0a10335071e2ae8f40838b22246a7888c834f3a2c13a41a5898a00542e683bd051105e630c82eb02ea32d20b8c0030d69058e099864e811b023411640ad800602b2064c0c9112105762a282e682b71ee47d040f5825e187a032c64d00c903be0728c7c81bf092c162400d81be0032072c0e500190286050800c80c7018c006404980920032021c043001900c6018800c8013002407740f3801203d2003c00701e5055e00380ee814f001c0534149902e28e201ec02d0052047401e41478d422d747a640a99b4602a20a0c51915e10416285884c81f323b432840eb9b1a1be2071c69d0b320b6c0b840658ac21e4c03240cd8cfa3702063c06f1e4d025617f8ae080cf17345f98067012a326a049c2a309922f1c47983c5012604d4063867d0a49024e32e8092818f132447983c5178e04d4292894d049a093c0ad40939d5a12cc577407b8eea13e400c4077904e076c4314075840e21e2033c2251345014e008804b80061ada023c2470669004602580e3002e0044025804700ae000c03d80670cfe090c02940678546000c33e8c9b01260a5c0a4829880a700440238057043e000c03d8c4500a6019c2748993018d019e03b806680a700440238057043e3114006867f0096038c02982a3000601ec49e88ff0d1a3c3c0a384eb020a33b2029c2a300ae000c03d84c9013623cc0ab89df002e3c3c2d78c448023012c071804700ae000c03d801100a617242ac829b1c0639a44a7815d0721014e001804700f6012c071885300a6069c14280eb1115014e0e087bd12e6343442c40118006012c071804700ae01ec03a80530b92156442280f9064a0854549801106ce0f040634053909e21240e080e1108e2074029885280eb000c02580e3008e01ec4738899038e221c11c80cd11b201d476840cd800601ec7a380570b92156406683251ea6085427484531e7d038e0238057000601ec3ee8ff081c334344d2404b808e015c071804b01c2000c0048e8b02c62a4c2a1800700f605e434686910fda3e642c584eb0a0a113c20984290d3a0b6c0a08859108a074441186d7109e212452484ae828300540e08221038a05041cd81a5109105e600a8003008e01ec0e0805702f2173411084d50736212442c81a5839a212a0bcc859108e21244278ceb10a5058e003800300f60a840fc8003130e256c0a4ce39136501de21486148097038c0238057000601ec2ac8c45152619fc02584ef09d601dc5ea801d060505060e3820881d722e45968877151a29f2071c04700ae326c071800300f63f7c023805701d6172464d80e30282264c2744141808e015c07180eb0282002c64d8015003a172423481490cfe299c0ae894e8293038c27480e3185e04720a0c5c91936003461784e90416264c1e1811c81d7000c023807b1fe203ac00e8aed206903ae071804700ae000c03d8fdb01d60c1c00640eb81c6000c023807b1fb63b8402b40e381c6011c02b80e1206a100c0068e8b1dc1038e0238057000610a403385c90c5e2bb40fa868f1cb603860238003019701ec7f8406780ce19bc64c814880e70f0c59e406788a21984840802919362e12023c003090601cc023848f1af6125c267868d09963e641f880e10d3a1814065898100e2019c6338505169208440fd80e311ce27bc4548a7b11c1038e7c08c77103620843eb87b70ec638ac15840cb80e6011c24b8f9901c21a74214848f099e03ac61380cb01c503ae023848f0996133c039868d01c21a7424b8f99085218bc0f986910c0a0fc46bd8003205e364459d8a3b03a60704427885917d2) (q (ReplayFast.packedGroup 6 0x56e0ff824b0cfe007c2b5819505f642fa000c2c510ae05240b5818703fe21340c4815b0a5e00020c4c1ff04961d4433f418783fe092c33f801f0996061c020801b031206542b5418985f218940e181f7039e08aa0b5c1ff189a092c0ff867f0ab20e64125867f0ab21be45be816a8293092c49d814882d7216463b881d14ba0cac42841499e0a2164426850b10a20b441628857003e2164426831d03122a840b5881b1332207c3f387d703fe120c420884f0c7e389c4298607029201ec63a416b8ad205aa0c4c81b0fae007c34e81cd0c4a15a40c4816a863b2e1c63b41cd95921a7457681cc85a3092c806427984962d1418980a0818b0bd40624261909a09cc42541ff95fe01320adcabb0626159c0508fcf02b50736174801104961a7430281cd0352177c42941cd83fe0b420cac67f06ca074a000c3f50c0a1a7416d86b310b2137400f8209039a2df41f984230d42207452e84f90002227c42f889d114206342a2847706ae1c7c65582370d7d000613c848310a21a8440f87e708ce19c40ee88230dae207452e874318e2218c45e8303044e28043658de30c8e1cac3778701032a0c74000823502e6291c02e826087eb1acc42c84dd056608240e68b7d07e20fce31f885087e30fac35041cd84962d146bd831303990ace00f83f10d3a0bec1fa82b307e50fd617483ea87e30ba41f883eb07e70ba442c8d6910950fc66bd8abb1b560e0c6b543eb8b6a207a175cd51069a1b8417586e4838f071c0d343e78a761392128c25109250f9631e8f6e87c730b458e8a0087c3119c1af41a7892e069c1c7858f20690ef63208e2e874b062c6ae423f8ab22aea01bc037047d0e7683a89ea86f30e3c1bc438b80fa3732141c567154d08f620f837a84771a7416d8ec8845b15741164193899a010205ec799122624a414186770cf208ec11e838b032602f4667424188be1904335404180820902031c0631e820ab21bec041072502363cc839d074a30a42568641011909f614f898f0b1634aa128c37700c5002600482d883db260c1c9417f9bd608ec13e4101820239020b5c25102d504e62e585591816133400a838d13e226c409c817f1302125c7f382a882ff172c1de837d124e05fa09cc38d0b9615644d8813903da111c728417f8b960e344f8817f0ab226c44d48497123e07b47a043bd8b9615641c683bc8483123c249838905520082070c6d91b1a03820d7c76d048206ba1eec63d11f1044e33f86b10bfa0b242fe85fb1b6e059c6ed8387009212f207cc113081e15846e9849716c60d8407c802e87b7064c18a827c811f201436b87f912260c5c047834684c708c43fd874104ba201436b87f9122628645078a470dce00cc37f4083810632e2081c53f069a040c13143d98caa2dd2071c497009e038a1e2c24d0925048e0e58afd166e048a159cacf179232244a9423f806609fa0ffc2b305ad05560ff88bc81f70f140aa84bc806b00d407d80d6835f1f5438e85dd0bbe08fc1fb83f3035e24620aec7cb0fc626ac581815d0d82314a1e7c5450eda1bdc63987e30fb600fc03d4023842e008a1e3c3290db50ef65dd8fe713e10eee00583c11d79047608e86b087670ecc1624009821200221d9c69700950ec642585110a0e21641d4c003109907f63fd87f9051a244c54540e98d06200420681fd083e0dec074876e80f718dc5ad86f100f632b20cccd7b03322b3a1d3c0fd16dd0476016802902390e2e33c89590f320e2a0acc55902b2164a0cdc50509da2df20ccc19903350e7e3dc80a11b310a567a082951c7902060fd808087330e641c38d7a873335ec61981cc81db04f409d80ec8293052458043958a5638c20fcc24303f10bbe19482ef134d0e4e7a0849286d73c6c4864289805a19fc6fb89ac842720c4526889c83ff23240ff887c839f084c826407780ee216a0b8c56303d902e605c8596826b1f943d989c50ece28da086c06d022103be09989f681d3043437740dd954e1ac414e85bb0345016e01480e901ba002c077805b048a28f409a84f106d619fa02dc0ef02e2004402d417181de037400580e902e20a242474171a07a05c42678c2f01de03740158ac7092e073c00d8de681df318c06ec0e909d603bc6c681350266037461740ef9b1a40f409a80e905b232bc07740dd81d20b4c662840717ce037401041cf801600a40e78c2f092e339c2018e771c210e462728bcb09f21b9a1c5d08d09550e062a2885083b7076c44e40fd85da03f2181c303117d0c9e45f88cb064e20da0edc1db10590d4e74584cd00de0d4a061c31901850d7e31b8cc2834f125c1c78387199a069a022c6b300890d4e1bf849482c715841e185c7096a058c25c430995c6317a181c54511790bc61218dfd1a6a2ee2144cf5b17aa13ba040c4f90102266a12acc2f023a13a210ec3b1176e0dea107c54b047e1c720dec4610c761e820d8c8050dae1ff41138d2f061e18f40d8820e836b19f411789308283151c37586e70e721b141a98b830bca18f40da40dd821e03742078c688247002c2b4821c823307c4087802081c33cd4277905f04a9032e35086a3028206f2022c0450d6d01364e78848808b01342e7804501960d7c42440cb8ab60ff430e87610b220bc4300404d819601162e7801f008a1c2c008404590b2007c56185cf071601342a1867d0ab2157c02289bb0542) (ReplayFast.packedGroup 6 0x8c446088311292094c18c8a1901fa0c841018332801307fc189803d02b600240218f770926132c0068f3500260394060849706de216400085610c6a210c0658327103a1e0c4258a99108d00f60048b450ace0b3c01e860106c630940048b45059e159c01e860106c609140e9403d968a0914004803d092e123c08381d0807b0dfc01e890d066900f600985eb0c0a002400686350002210c664807f01b6133c060885916fa1a8440f87e71472076a004c013001203845a28245007a17b416a81f51246016c1c183870c65016e24b848f021e074201ec009002603845a2803d00b6125c1c180ab0041016e004801301c200f45a282451bce133c02d81c31306008202dc5670c020d8c247403d807a043c02d403d8012004c070803d06c6125a01ec009002603842b383130c0200f44268b4505861a74030404b81760302006c01300120004189804b0152003407040a98982123c00e837f070e0d8478d8224809702a418980130012012c0108acf0186037c070cd8d0f9a3dda06fc04b00420e0c6bd40c380862d142b384051c19012e0548313098200240e1848f159e012c055c67d1b1a0d8c7bd40a98982004c00485e90bda293c7bb82d500fe2434260848f06c212d41ec86b680ff006c0f240138002004c0e1807f1b1a02a426080ab05760084247837f070e0d84112806d176502ae47a848e8153004c03f82c300b6004c03f82cf1b1a19f400486db007a072400080ab005e037c1b080e10d66243429784970186042c054813681c301fc6c680df06c2004c05582450cfa002436d81c30002125c24784cb099e0f346f3801d0c661a3418440df8026002436d803d05ce01fc6c680130be62e7c0e1811f070600841b781c9015600bc30282cf0cfa002436d803d0002210c359819b10b214bc06180a9026e042c249868d18be213c80a881d0f821e742b98e150cea3f42061c4cf06ed02ae00985f300fe0b3c6c680090db600f4426800101561acc311819b0a5e2164061811f08b20dfc23640c387360f0480a881d0f3a2c6c42540ab8026002436d803d05cd01fe00486db0026070c5a2867f0df201fc16980ab0726123c0208dab166e002436d867f0ac200045a2815b0026070c055804103320f2c2498fa705521be42478dab085601fc2fc803d03921acc297814508b204dc01740ab80121b6c5a2815b00fe004c000867f0ac217e42a1803d109a210c26084cb0156007c359885903364054420881d104208c438f87b708ee084a055c0090db62d1403f80ab01be31a2055c4c100121b6c009803d109a00045a2815b038601f405581330d6221640008843018607aa06fce89036d01fe33f8013058e17c402dc69d066900f60e481c300b61c8c017844f14963cdc1678b448027002436d8013007a012e5a2804305b100f600980090cfa09146c6860306c6123c2678de7184e0882009c493092e132c0758e4c8013000400482cb059a04b45a2831300861be401e8493092e132c726400986260024000804b168a159c1648013066e00f430183670816328c78f85348027012c5a282bd00260024426830b01be1acc5be80e10d66216400086a5103a1d343a18b45045e0d3c4219059184601fa070c1270a02133c0a1407f81ee0444086804f188609fc03b84f504ba355c12f81df0dce1b14045807f1061012e009830b1b1a3ddc02585f905ae038406f82db1eee158400088430d6639dc42c842702b63c7424b881d009e01dc3a18dd881c336347bb804b0bf20b5c06f8e77084e35ea025c009109a0d24025406189ee215a025c04b1eee3634000806101be038401781311b360aa44869059057e17fa070c2190636248c2ff40df80120b9a025cf770ac2000401e832d1f79004e1228b4500020c4c5418a851d1231a40988013007a012c0e182bf1ab5012e17285ff1cba0bd201ec0c11a29004e2fc82e505ea109c24b4009862603840254001800209dc029800180020ca412586b30012004c1e38afd17ce072c06081091daa261c53f8122802707fc000824b00122d1435983290cfe056c49386f9219209341e28acf092e132c01e8dab03462cdc177400980020ca40ff824b001219fc00980df01420d946bd40df81be3f146a983651d65037e16c8cc5147a2ba408e4013800207fc12586b30652261c14b82a30d220f12004c0010652092c7828009053a004c5858e09021203d40ab400980021acc19481ff049600246ff8ca90546093406f8acf014d037e85581331d1900260b080091615000642681ff049621641628857003e052433f80010412158c17480df1096056c139807d030e309c0b5869d05ae0b4c0f48d1082d705ac162885703fe00040a48189109a082406f852f05f2214c42780410c0e0aca0c4c2c510ae05240ff824b0cfe00042b1816b109a0824174885901be212c0ad827300fa209429784cb0d2207fc104885904960a5c18582b30c0a1a7416d8bac830f07fc125867f0926125c63484cb1b521a4434e82c1052d056e267837281bf07fc12581490cfe00042b18209098202844a984b90b7a30f204ec715140100060ff82c510ae092c0a4816b02b62d140c3867f0002416434e82a91b52125a000c1ff000213041628857029205ac0c3824b02b62d141e58691099e14bc42c8e771b3201f46a9809d1f4e098406f802f092e18d4200842b08b1))))) (q (q (q (ReplayFast.packedGroup 6 0x18e5ba86b11d6a090c61b867f0ace028425e84b70772018c049409d9d6a195c1df80fa80c302743038060826704cc09a87a8826f230430388bc826b2aa4420402f9a7e20c2007c3bf193e1ac471d800f005d04ce6f68840826313e43614023804606842fe86030016188c22780ea824f13d4091c467187204d431d8a38821313d408440ed8c1a182c09e80ed0d860f7208ec68b10021f9c58c8a39044e363a05ac68b10061edc4e2813b08ce30e41d484f5100a1b5c3fc879910021f9c34f875f074205bc05a8d8f041a199207cc467138a03e461c813b0239047e1d787790efa1b040c786cc8083324425f83131cee2cbc020411d8dde063451b411989be271208ac4f90319043623b824e820f119c3358671020e0e8c07c850d0217108c084c4f91aa1041e2338671044e07741ea83d3084234644e2850d0a1213e437241059bb617ea07cc4670a8213d403340258cea0092034c23500d101ae25f806a81bf195c06f400789ba001a079c4dd02ad03c626e80f281df137420a40eb89ba1042072c4dd01e1009633b802480d70d4c03540e184960bba06fc02d0775036e1a8821c80c70a7c178404d80e20132000c00100c5032e00087f48187000413840bb80023dd2055c0011e7502a60008dd0814f000415540a580020ab204fc00110a9027600088e2812b000426c40938002136a03bc0010bad018600088d480bf00042ec405b8002174a02bc5611b91014e04e80d6809b124c24b84bf1ad500962a4854b0049011e39886bf190a0dc2022c7fb0b3608c40fe83030ed900f61bf836c8007000c69f884c803f15a42b380e501c1005e0008a6e8023000435c400d81a201fa000c34b0002007a002c47710950006023805b00be000435b832500031acc000805700222134002804710b2142c026819900190006023885100ae004442686b310b2142c0028047000221145ae881d14ba005c1954005800a0cd46268044800b00140238850800b00f442684f3000900f602b8052800b0014424834900ae0ba415084dd008e2b2400088590a16051c40e8a5d0b4e16940c5839b12b632a464b81310a6a328c053803c800b000442288430472011c02b8ac907a2213c4128853061a0ba43038933032208441e7847d08fe00140ae877513321f5c2b98cad1705015e0308849008e018402b89ce80d73a2c57c83b501de2572030c06109962d1c1be406180c2011c19a806b014a2d1c2ea8acf12fa099c7a0406b866a1acc03080471e5a0ec4006c85900020fb40064067827a1d9a030c04700be016e02b804c808f000419a8061008e18d4174856100b601dc2e482a500be024c359806703822164426850b16a6206c3ab809f1cb2006c0358094813f00044228843047206a4011875d056a3a8416d8e8b04dd01de19a8061008e18d4174856118aa029403b80670099016e31a82e90ac20cea023c06100b617242ac8047053501fe27a839080ef13040f1828f159e065c1e18f4080cf09a4008405b80c20cd4000884500b6019c3ee80930d66210c42c8907103e1f9c0b480770022273c142406780c20cd40d2807f0022213400088450d66019c42c407f80c2016c03bc2690099016e03084c100be01dc02d85611bda19fc0cb85b7008d01de0008845066a1acc42c806100be0694008884d00cf142c03387e112e61a9a033c7a902d1018642580611092273c001807700ce1ada03bc0030d6e01840088561093619fc745840f00ee126c144825480ef00442078561127a23fc12a40679bda0042030c0610002017c029856103c619fc745840f185e03e2030c05f00ce01845ef884280c30184033c24305360a3a030c84d1a7e1e8c3a98001108a3734421405b898215840b18ec2807b090c3f682951b31007e0008ff0802f0a8400b821b10a200044228847104a119c09f801f10b218fc54888210f6e1504282810500ae027c4be401f8542000c3598115098225f42ea8291154d0036000884510860c7c5ef884a8003000419c4009908608c44204001807a212c000800d10a100061d98857003e21040048011109a11dc01e800d0002210c18c8f1d103a1d3434f8b7d04623b9a01ec03d00120ba40308857003e0044426800d00b60004421806710b2142c42088531bba0e5c0d68607040e0faa033c0611cdd00f601e884e80c30c1c004803d135e016c0068ac90002210c42c81b3109d016e42484fd10ae1acc57f884d08e2003401e801f00122b24000884310b2210428582de807b07fc2608c091c0e130401e8fa7092500f6260800d12a612e42298c4d079100360068605007a15640ff878104d900f601e800d0c0a00244d7869d10ad00f6004800d0f520034302803d03fe156409c85c904da164c1c78387023207c40c18acf02b10036006833d03fd003619a86b30019010e1188b96801b010c0008009066a00445be82e910b21a8440e884d007a210c425800d08ee2104118871f0a860c641f5885900120ba401e81ff0002210c2e68b31031626b42e18181076e00a46378d8d02b6082c0dd40438012010c029884c80870d240ff803d0002010c42c800905d2142c1f840438fd2019c153403d803e1adc00f83248027209405f884a801b000442186b310b200241748011019620743a68077046233a441186d710361f5c3ce8743109a05540068477017e1c7c2a38838801b) (ReplayFast.packedGroup 6 0x2e417b8015013d002e186800a802b105c16d81770d16201436b8345068e08a411390cf0d2606f450e40078056001a005c82b017e2232003c007013e1a7482c8c230c0a188c03880110016090c13a8b4502da1d7412d801510a2417442740158ad20ea4326811a8017001c82c80710d3a1814611800b013e0314026849710860dbc1bf8e8b04ea249c0b680150d1620d445e819f11a21fe404380bc802b1a242bd400780160364003835300de015434e80510c5d001e06c8015000e090c13a869d04b6057c5534015800e0364005869d092e0e241bf862f1d160082003c01101b2002c34e8015000e03ea00ac69d01b2213c302809f0022036402b81e715921a2c3fd89990ae60dbc02d80150ff21e641d4800b10a60064317842d07d20e6c3af884a80331a2c3fc87990ff60f440ea8ac9133215cc3eb83a9090613d427c80190eea32b41bd90c506a21d7a02bc0110c0a013c06c83a9013e029c34587fb10061c44845805715921da40b6826f045e00143b6405780220ea4005810f048a3a2c06d842901de113c22890d2805b14fc339402b9d8e002a014c06301ca12f40158056804309d40bd80ca802f23f456d400b8016308c008802101c20a0c00b40219d7202ec0058c230d3a181404f80111d721a2c3fd89990ff21e641d485db06de00840148e15114222fc28380b48053227c45e8d4f11a10086611869d1ad60d84635812100c9005e1d4905900e2308c07080c50266125c2b383610cfe04947488029028603c4088400b813e004406c869d0c0a002c12181f90d16200440187cf0f6e005c007867f1a5236a4247805f0ec605243b4816d04de008435784b1053a062c48e82b08043090c04f868b10061edc40087cf001e1d8c3f38021097a0e6c016405f8c0a1a2c40087cf0486003c3f3850510a600b41cd84bd00422cec12d826e805b29dc428402185161ac431a8168802f090c33f8da90175002e008869d01b20ea404f802d00163ae434587f91226005c1b78d6b01560d840cb8843091a008405486ab071612f200bc6051d721a2c3fd89990ff2244c40087e70752125c421805f1592051c282850d0a12029c4238b3b02d2119c12d8635060219cc00b86b1040208bc1858cfb0de605fc5e541478d162b243fd899910061edc3b18149028e107c5a84149913e1a4c4e241478d16200c3db88010fce1ff43fc87fb0fae0ac4091863716b613e444484e1035d017e1d481e31e82027421480ef1e8a327a005c0110d3a03641d4809f01761a2c3fc87990ff626641b78da91ad63b6c00583610a0e11dc02f8215066104d609a814586de02ea09ac68b10061edc3fd899916a23b6c2838762805b036434e8245005a3ae405380171676096a016c69d0c0a036404f8135005a04840b68ac90ed2213a09ac68b10061c443fd8999048a1814099804f211634a454480ba82670254249412f968a0f7a02ac06f00a9046e3018bff01d5038634e90591ad6407a05ccccd05ee189c1c783790172125a035c0e102360ca458582171641001e1218c91072a19fc25f862f1d6a124c1be81e903de001c0b286ab04462dd2026c04d00d62d12092cc9d024a27da062c62d0c46029c062412d872a10e478f8b751d4e426a087c3050cfd02a624b810f1ad60d8405441219d7201bc122802d00a2378402f82f3030901ce02f8072821f36a438640fb897e0df40538b3a81b3069c0e380d900e2260481a869d071e02e202ac38900a903ce6f0829881cf1514320896a81bb04846eb40b78b2e05b452240998a1a23e2025c8050dae03f4131403b87521a2c3fd89990076228444f82871c2900ee01d88db1556234201dc68b10021e1423383d31006201436b87b70fce2b2408383a30602190c07c896f1c2a143421184f90a7a1b92010c68b1002200c3f387850f6e00844688301020e227a010cac90d161fec4cc88030f6e08e42b98cfb00960464143401b8c5e0082003c09f156a016c25f84b7096a0ed47d3839b159232441ca84690036095c57c806f199a05ec59d8015002e0a2c1f780070d620dbc31a86850ff620044cc87cf0ae61694468401b956a016c25f84b7096a0ed47d3801b009e0ea44208c8901ba026405b80e701e60fbc01d836f0155037611982dd126d00860108493021e1a7206dc37f02e1034620f80da81471afc0c6407b8d061b3c20687fb100205d43eb87e700f502762b183c306d900063dc800119a9024e5388fc71791003e04e800e810313d40684063825e0392030c4cd132d01662b28f76807b19f46c683b5007900b617b82451be10036099800710820ea409b800d005a20043fc87cf0f321e9c3af8d3f15920c0446988d1106a0d5c306860b075a0202016c68b00c100360308243053e1a0c56483a90ff620043fc87cf0f3234fc03e8299052e062c75a83290866003418090b6801b1e643af876b0a0e11dc30386190c2e236c44983ab041e13e41fd800c800f04cc3028841000e0cd43d4832f005200b412183a90caa3e9433f856701420e7c14e82171b3a17fc075801d01ca1a741358c68800f04cc42083350c0a001c3d4404b8c0e433a003cb7504860ea40038b45186e3a240508c6901ba12f40968eb506521ab422680e50036054a003c2430752018c32980c10d5a353402c80a3052e3c8c0d1827d001615a40b0860101d600740a280070095)) (q (ReplayFast.packedGroup 6 0x21040148d3f00fa244c3fd876b07a20abc2cd8355004600b446984f900a2092c0238d291941014623b876b10fa2dc4687808b02562f141ac86c509ca1c6406b402d87521a1c3fc87991a7e01f423b84a50ff61dac1e88ca5005a011e2cd83a904962aec1948aef0ac628f401880cf06b21392016c3a908ee3f546b3885280470d541d48047041219342b080231ab9007e0018029002221041d485050a0e143428488bd07a20ea4241802d117e0c0c00b887904960ca4746867f00a2007c0604051917a230409b807a802f1a1c40087cf0ff608c41468cfb08fe047c00b402d917a1a1c3fd8741133205e440286d710021f9c15783a90d3e011c460813700a20f9443c8323074e00b2023c9271d8a011c6c64051846222f434387f9122620043f387fb17d6230409b8cfb0d9e2f1467a847f02e623ea023c0db08163c7a014c029013d00be30b8a3080530044014802f113e013445e402f8006004434287fb0052200c3db88010f9e1e143f38741133221041d4802f008e092c33f854300a2227445f84f5138a05e407381070c862872028c6850ff21e643fd83a9090611dc3af8d3f09f232943b68237009a228428b83ab014603a2026c3a90d0a200c3db84f90ff21e6469f875f10021f9c086802a808f1a1440187b70ff2244c40087cf0ff61d044cc83a9008e227443c88bf09ea27140bc823101ce0f6c50e40478d0a1fe43cc83a908ee3f241188cfb1ace151405a88a0805f000c00886850ff61fe43cc802910061edc40087e70ed621041d4859b06aa00bc125820915760ca42b28563006228f4067884b08ee1d7c69f84f9194a13940158358805f00441aa80030d0a1fec01488030f6e20043f3876b0e82266415788410752120c023802f113a084c43c84f508ce27140bc80af04620c5c18a806909f20cfc1a080f914021b9c49b8671087e1c545e5803509c900be2cd868510061edc3fc879910021f9c1d4875f073613e401740478d0a201436b88030f6e1fe43cc88010fce0ea424180fd008e227443c84f5138a012c16d83430d3a181458c40478b360ea43af839b005f00bc6ae8313034100be1d48d3f0ebe11dc0158875114608c46b3402b875213d44e280b5074205bc08b80ec8053000c008868510061edc40087850fce1fec3a08999100a0abc42083a90a0a141c2868509113a22f40bc8029060622fc0838635043e430c3218e8d0e661bcc03a81b904620a343b6847f179623f40b986ec80530ea4283889d08ce22f4282802d00ea00a41858ec500561ac2014c685100a1b5c07e8028805b0824746802b918218d43d040298d0a1fec3a08999117a05e43fc8913055e0ea41188d71031600ac7628561005100ae45e86850ff2244c3fd87d71332230476d81371ace0dd40bf847f028100a67bb8d5d07823c7a003c4cd000d009e0528b98804b1bcc0b98bca803310fc03f400d896a12dc1e1805920e9002e24b83870b063f4a003c06106d639e2001c09f000e0bf405c800b00de3ae4008868b0ff626640068243018e0a7c0b680f300fa000c45e8aa7092e150c57d40038d161fe43cc8002801b027c0038ccd0172002c02a80111d721a2c40087cf0ff20bdc16d800d0bb600640128879061a2232012c7990752141c00a830d10ea353c05a4019813e001c16d82f7199a02e4005801100aa00342ed8eb90d16201436b87f912261fec3ab89990752105c1a28347004a227445e8879111a03fc09e8b7b162608a415b82b51402035400c4025800e0b6c04f8ccd0172002c02a80110d16201436b8347068a0bdc00685db0ff21e6440087cf0752105c09e813b0ebe00541138229004a1b941d0889e804b0ea434587f90f3234fc2838477122620043e7820f1086211c5bd808b011a009a00ac3a90a0e21cc444808d0169003602a8eb90d161fec4cc800d033e06ac0a28a20801b3ae434588050dae105c1a28347001a230445e81bd00cd003602a868b100a1b5c1a3834510061edc3fc879910021f9c3fe83a9082e141c3af813d02760094006889f11a60e8400a400d875211dc34587f90f32244c3fd8757082e210c11c8cfb001a0ad2012c13b1126223c44481bd002b03b4091400d83ae0092005c007199a02e404f800b048600441d4800d19220054007867f0d0e200c388803b06de125c027826b019a01f45168824801b001c0058243199a00bc1c4812f013e001c005801101721a2c40087e70052095c006802b068200b2015c09f000e00441d4868b0052200c40286d70f6e1fe43cc82db069a212c23b80dd005500a604f800705b600a2017c0070016004466680b9013e02540f6884f168e0ea412b800d026900a66718824804311742848540802b090c17f82f7186e2d14744867f014200a4634400b800e333405c841705ee0b6c04f801107520054648802104ca1a1409f87f9100620143cc87b70dae0d34005887908ee07ec015cae70211008634287f9100a244c3cc86d7068a0d1c114813f027604f43498829106200bc01281bf08ee09ec67d4015800e0bdc008809f05b6333405c8015004209943458803100a1b5c3db83a9027e0d344218317061a22244e285090211008620b88430d16201436b87f9122620043e78785068a0d1c1138229027e04ec09e80670d263464416882b16de039c1ea8b7b106e0e6c1d24019829e011a00ac007199a) (ReplayFast.packedGroup 6 0x1a7c00a867f003a00c4024896715a20062004c873111220ac0178467027e1b84010800880331a143fd874119de1d5c652876d0a92337436486c70e721c6c01487fb0e8233bc3b58873111200b4047825d0ade047401a8e050a120062016c2ed09ea280200ac01b0006001c00882e315a2210400e80310029007649385610c9a0ea40b38ccb1cb2180c00e844d01d5005634387fb0eda1524652874119de1d5c2ed83a90d921ce400a802985ba009e0408204802b1a1c3fd876d0a923294363871b19ba1d0467788030f6e1fe43cc891310021f3c3b585db0752223443980150a0e1d7c27c8d0f07a20f8c1ae80d707cd007e6978a1e8037000c00380110036067400f884e804b0b74011c68709ea012a00fc8410752120c3438ad1003e11f423f87fb0e82201436b88030f6e20043f38025112622040d582dd0045009623e847f0d9e06f4555860702e60f945e586bf0de61dbc28680f90479008e07e8a470085007e34387fb0e82201436b87570eda359c2a48893110206ac16e80fd148e296c06a80428037001c001801110820ea4241801b0d0e1fec3a088050dae200c3db87f90f3222f444788d30a0e13e423b823314060b74827807904ba053460986bf0df6017409f8a1507c5006e0018007002221041d4801b0d0e1fec3a088050dae22348218beb1182280c5f182dd0eda06c40de80248037004434387f90f320ea43af85070b36120c0268853155606f406840178752141c026400f89860e7425a83d911e9003650e8008800f001c04f400989f215043618098800f004400380090082324473b8395097e0ea400d80ef007a04b2004c00d0022000c3428009100a1b5c40187b710021e143f3800710820ea444f88d1020e0c040118029002e21f2006c0090006001c00888410752003c011800d1576024c1b48a70801b120c00f800c8047130c1898250803f1a143fd8999100a1b5c40187b710021f3c3c287e70e821ff45648179005e007c08380e70c8618dc07c8a1d11021434011401f91b621fc30382310246137c3b6400f8022000c004800710820ea4241800f002e003400480110006001c007801700760dd400f40178652005c55d401f8d0a200c3db88010fce1ff41d48467008a14142868509005a3a3200bc279004d003e00880030d0a1fec4cc8009100a1b5c40187b70ff2244c40087cf0e82001c24d88410752003c43a882d114205e42a28089008e14342848016801f0ea442186850ff61d044cc817910061edc40087cf0462003c2a280e7011200bc50e811919f5003e34288050dae200c3db82b1106e1434284813f0dc2007a006c8a3050e01ec45040098006004434288050dae200c3db88010f0a1fec3a0800710820ea4007800910fa2dc444f84670052130c0068505138a13d4249848f009e0dbc12f893707ae077c68c4029913e1a4c0a480210a1a13d4011c4f905d5002600880070012003e125800e8013001c0088009124e19340398d8c8013000c00888410d0a200c3db88010fce1ff400383a909060024261800d0a0a008c01488a315560dbc5df40298d0a1fec3a0823119de200c3db88010f0a119c4e284f5177e0dbc094402390ea2204387812680131a143fd82af0752008c01488a315561b3c0048d6680531a1440187b70ff2244c40087e700a2151c3b18029110101461d482af00461a1440187b70ff2244c40087e70ff626643fe802f008a00a444088291ace04fc08c40458ec6181c091402988ce0ea4282850d0a1200a4358802d8c6a3814085867080530c2c78f81f3141d008e34287fb0fae1d044cc8677046208d411b887511021c3c0178179008a2aaa003c007013d007e47c84f50261001e01483d100220abc00188410752120c34387fb003e001c45e802d004622fc1818050808f04fc02385411356199c08140518d0e1fec3a0899902f20f441d4848300a621e41258329186e2c8c0c9883109f213d437387070ee601543b6828d00a22f2a02ac13f0d0e200c38887fb0ed6120c33c805506de32b424b84e5009e024405840558d0e201436b88030f6e1fec4cc896f0ae6096433440538d0e1fec3a0899902f21dac118876d051a13d427c84e109c61b9c03f877300a305cc11e896e808f08c409f84f90a820f8c5b78437010500b645e8741133205e43eb88c11db604dc367841f005a05cc11b804589f20502011c023070a249a016c8bd13322fac4608edb0eda1b3c004cbc5047a11fc0b98b8e800f000c00888410052007c1d486870ff21e6469f807d08ee129440087cf0ff600b400388d10a2e0eac004804504960ca433f829d186e2c8c2a1818b03261db42d38835046a190c04240458ff21e6428b847712261fec43e8b7107b6343c045804518321db2004c8d115920c043b685a7045e2dc40c58ac0800f004401680030d0e1fec4cc88410052007c1d487f90f3234fc23b84a50ed61d041e882af09063294023800704960ca461b8b45164600c40c980090a2e0eac07486bf0229002623b84a506b220dc27c817909ca07ec27a8052800f0ea423b80090eda151443f80071fa1011e00883a908ee000c42086870ff632944cc87f90f3234fc03e848315921db41178231046e011c194867f053a05942b5834f0d7e1dbc11e81150ae5011e440870f00f621fa016c0030d0e1fe43cc8011075211dc00f84a50736))) (q (q (ReplayFast.packedGroup 5 0x21d4009c30d0049003600b884a8003000c002800100422102000c013001a001409c838d0006210434e823b1816125c17d8231099a210c6fd8de70001004e0028011001a1a6c5ee86870ff21e641d48c0b099a01ac0098842801b001400188410042001400180111082006c00686870ff61d0434e8e77071e01dc071401d875213e400e400d855e003430288a111461a1c149854d06be1fec40084650fae1f9c3e7803f003e2472006c98101ee1a6c31486050d0e20043fc88030fce1e643db801d0046381c0148497177e309c140822f10823b2434387fb0e82125c0278bbf184e269c42189bd03be200c3db87f9122620043f383a9004e0f6c2338241001900a61c385831eed009e34388030f6e20043f388db08ce28e41f28b190c7608a4006c4f50019008e45f83e1118100761d485071a9e34fc015875e8037000c002801b002200144c08627003900862ad861d0d3a0b6c73b838f092e013c05b401f8c0a26042ef80f719821cc4500401b8ab2210433f8247045e006a00ec3a9047e091c1c380df1812125c077806d013a025200dc3870475006609f8109069900260698310800f0c3c63f4005813e001c001801110820ea424180050012223c468823305ba1a1449b87fb10021fe440287410eae0a343f387cf12261e6436b8a0317c6006400d801d143628540f081d9061e04fc1de82b90dd21c04640401d8a86280c02782dd0752007433f87b91672324c41a84c301362dda00ec8bd0a0e304c59c401b97c60b741198e6705c211fc00d8bcb0d7a1bcc0f083bc8037052c27182b88033223c3a08a030466067c43e8015143200dc59c401584661d5c3b684e314b50026002800300221a143fd80150702002200ac0071089002642082dd04660ea424187410eda33bc501825d08fe11f40b98bcb0d8e1c04004868505ba200c40287b70dae2f8c1a3830f0de614240804009827a00e2002c003000e004442083a90b36006c2ed8005111e08cc16e8009033a22f434384770a0e1fec3fc87410eda1e64501825d029a1d7c609835b0d92155a004c003002221040028007111e0b741d48483033e008c43e40058022006c0018007001206741d48005033a176c42083a90d0e1fec3fc89990e821d5c3cc8179108a08cc16e820f0eda097400a80331a7e212a00ac5490d921ce401340098036000c003801105c60054493801d009205f41d4847d08ee11fc33a8ad10bb6166c42086850ff61fe4401880513321d043ab89130f6e1b5c677801912ce2ecc00482dd140605cc5e5873509c6081200cc88d10f20b745018ad702e6007a00ac01b0006001c00882e30ac2176c2cd88410752) (ReplayFast.packedGroup 4 0x41c31a85fd0bf6044c0b38ddb0a0a271409f823b001e20aa004c6850ff61d043fc879907520024501816d00ee0ff2004c1c51121001e0008003002221041d480050906003434287fb1002200c3a087e70f0a1edc003801704660b74501893702da013c00580091142228c43a854d061a0052005c3a91866002c11687b9014231a407a8f2901c9002616e8233126e1a143fd87570012201436b88030f6e20043c287e70026041c3208637043e00644408b6d0dfa3202009c01310fd005e4488889112618dc08340078d0a1fec40286d710061edc3fc879910021f9c3ab83a9018608cc16e8009000e24dc00b850708ee00743af8c130eda22842a88cce802f227445f868510061edc40087850fce0ea400b81070c6e2302006c00d000a000400180111082006c008819d000a156433f822f0006210434187fb100a1d0436b801f05ba09740278bb310860c34124401f8002211200dc5590cfe08bc2cd856d0d0e1fec3a0801b1fa60e1c0da82dd1112005c446401b8d0e1fec3a087f912261d5c1d48483003e005c00d401f911a007c43c400d800a156400080030022210433f800d033a08bc2cd856d0d061fec3fc87410eae244c4228843003f0b74501830d01662dea006c559130200340058fd300da0254604400d8752120c006801b9112)) (q (ReplayFast.packedGroup 2 0x18dc48e8e81007e054423f86bc800f0004001801110820014003861d0ab6003434287fb0ff220143a089130dae2b4c004867f00160b7449b81b5070e0e3c3dc800f015a025c082400f90821d0450183a91086130c18680370192005450c8b388017156c33f868510061edc40087850fce18741d488911112) (q (ReplayFast.packedGroup 1 0xe340048a0b02da1a143fd874114062112004c005000600441d488410002001c09c856d0d0e1fec40087410fce1f3c422823305ba280c4298bc510a2) (ReplayFast.packedGroup 0 0x19a8011075213cc424809f000621040028001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2209013 : (runProg 6 (evenMask 217) (s2209013,get4 s2209013 0) p2209013).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h20 h28 h32 h44 h46 h48 h52 h56 h58 h59 h61 h84 h105 h120 h122 h123 h125 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3905 u20 20) u84 84)
  have u66 := (R (R Z3906 u20 20) u84 84)
  have u3 := (R (R Z3945 u20 20) u84 84)
  have u67 := (R (R Z3946 u20 20) u84 84)
  have u8 := (R (R Z3981 u20 20) u84 84)
  have u72 := (R (R Z3982 u20 20) u84 84)
  have good : Claims4 f s2209013 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3862,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1120 7),Z1881,(R Z2751 u125 125)⟩,⟨⟨Z478,Z4072,Z478,Z478⟩,(R (R Z1346 u28 28) u59 59),Z2086,Z3052⟩,⟨(R u46 (R u6 Z651 6) 46),(R Z1528 u96 96),(R u48 (R u46 Z2343 46) 48),Z3417⟩,⟨Z889,Z1722,Z2571,Z3653⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3885,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1156 71),(R u6 Z1924 6),Z2786⟩,⟨⟨Z516,Z4107,Z516,Z516⟩,Z1405,Z2185,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u7 Z706 7),Z1553,Z2419,Z3486⟩,⟨(R (R Z945 u67 67) u84 84),Z1751,Z2610,Z3722⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R Z4032 u20 20) u84 84),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1235 57),(R u7 Z1976 7),(R u56 Z2812 56)⟩,⟨⟨Z567,Z4127,Z567,Z567⟩,Z1457,Z2252,Z3319⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R u32 Z1595 32),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3564⟩,⟨Z1037,Z1784,(R Z2642 u123 123),Z3778⟩⟩,⟨⟨⟨Z450,Z4052,Z450,Z450⟩,(R Z1294 u58 58),(R u56 (R u48 Z2019 48) 56),(R Z2856 u120 120)⟩,⟨⟨Z613,Z4157,Z613,Z613⟩,(R u32 Z1484 32),(R u46 Z2281 46),Z3359⟩,⟨(R u65 Z830 65),(R u65 Z1670 65),(R u121 Z2525 121),Z3613⟩,⟨(R u6 Z1076 6),Z1835,Z2723,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1127 7),Z1889,(R u56 Z2755 56)⟩,⟨⟨Z487,Z4078,Z487,Z487⟩,Z1353,(R u46 Z2135 46),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨(R u70 Z667 70),(R Z1533 u96 96),(R u48 Z2384 48),Z3427⟩,⟨(R (R Z897 u66 66) u84 84),Z1730,Z2579,Z3660⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4017,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u56 (R u32 Z1178 32) 56),(R u70 Z1941 70),Z2797⟩,⟨⟨(R Z524 u67 67),Z4112,(R Z524 u67 67),(R Z524 u67 67)⟩,(R (R Z1423 u84 84) u96 96),(R (R Z2193 u44 44) u59 59),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u71 Z721 71),Z1573,Z2424,Z3496⟩,⟨Z1004,Z1758,(R (R Z2618 u52 52) u59 59),Z3746⟩⟩,⟨⟨⟨(R u65 Z408 65),(R (R Z4037 u20 20) u84 84),(R u65 Z408 65),(R u65 Z408 65)⟩,(R u121 Z1252 121),(R u71 Z1993 71),Z2824⟩,⟨⟨Z577,Z4133,Z577,Z577⟩,Z1465,Z2259,Z3325⟩,⟨(R u1 Z795 1),(R (R u32 Z1611 32) u64 64),(R u57 Z2496 57),Z3572⟩,⟨Z1045,(R Z1795 u67 67),Z2675,Z3784⟩⟩,⟨⟨⟨Z457,Z4057,Z457,Z457⟩,Z1301,(R (R (R Z2061 u72 72) u112 112) u120 120),(R u56 Z2875 56)⟩,⟨⟨Z622,Z4165,Z622,Z622⟩,Z1490,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3376⟩,⟨(R u65 Z837 65),(R u65 Z1682 65),(R u121 Z2532 121),Z3619⟩,⟨(R u70 Z1093 70),Z1848,Z2727,Z3830⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),Z3876,(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20)⟩,(R u71 Z1142 71),(R Z1900 u69 69),Z2759⟩,⟨⟨(R Z500 u3 3),Z4084,(R Z500 u3 3),(R Z500 u3 3)⟩,Z1362,(R (R Z2165 u105 105) u110 110),(R u128 Z3097 128)⟩,⟨(R Z682 u110 110),(R u32 Z1537 32),(R u48 Z2388 48),Z3437⟩,⟨Z913,(R Z1741 u66 66),(R Z2588 u122 122),Z3670⟩⟩,⟨⟨⟨Z368,Z4022,Z368,Z368⟩,(R u57 Z1220 57),(R Z1952 u110 110),(R Z2803 u120 120)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4117,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1439,Z2203,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u71 Z729 71),Z1579,(R Z2430 u112 112),Z3517⟩,⟨Z1019,(R Z1769 u3 3),Z2624,Z3759⟩⟩,⟨⟨⟨Z424,(R (R Z4042 u20 20) u84 84),Z424,Z424⟩,(R u121 Z1260 121),(R u71 Z2000 71),Z2845⟩,⟨⟨Z590,Z4147,Z590,Z590⟩,(R Z1476 u125 125),Z2269,Z3333⟩,⟨(R u1 Z806 1),(R u1 Z1644 1),(R u57 Z2503 57),Z3578⟩,⟨(R Z1054 u69 69),Z1799,(R Z2694 u120 120),Z3791⟩⟩,⟨⟨⟨Z466,Z4062,Z466,Z466⟩,(R Z1318 u122 122),(R u57 Z2070 57),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨(R Z630 u69 69),Z1506,(R (R Z2328 u105 105) u125 125),Z3384⟩,⟨Z852,Z1696,Z2560,Z3633⟩,⟨(R u70 Z1100 70),Z1852,Z2733,Z3839⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3881,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1150 71),(R u6 Z1912 6),(R u56 Z2766 56)⟩,⟨⟨Z507,Z4089,Z507,Z507⟩,(R Z1372 u123 123),(R (R Z2169 u110 110) u122 122),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u7 Z694 7),(R u32 Z1541 32),Z2394,Z3445⟩,⟨Z935,(R Z1745 u66 66),(R Z2593 u122 122),Z3716⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4027,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u57 Z1229 57),(R u7 Z1968 7),(R u56 Z2808 56)⟩,⟨⟨Z556,Z4122,Z556,Z556⟩,(R Z1453 u61 61),(R (R Z2220 u105 105) u123 123),(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128)⟩,⟨Z739,(R Z1584 u96 96),(R u48 (R u46 Z2437 46) 48),Z3524⟩,⟨(R Z1028 u5 5),Z1777,Z2632,Z3763⟩⟩,⟨⟨⟨Z440,(R (R Z4047 u20 20) u84 84),Z440,Z440⟩,Z1274,Z2005,Z2850⟩,⟨⟨(R Z602 u5 5),Z4152,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1480 u125 125),(R Z2274 u112 112),Z3341⟩,⟨(R u65 Z821 65),(R u1 Z1653 1),(R u121 Z2516 121),Z3593⟩,⟨(R u6 Z1063 6),Z1827,(R (R Z2699 u84 84) u120 120),Z3805⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4067,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1322,(R u57 Z2078 57),(R u57 Z2928 57)⟩,⟨(R u6 Z635 6),Z1516,(R u48 (R u46 Z2333 46) 48),Z3390⟩,⟨(R (R Z868 u2 2) u20 20),Z1710,(R Z2566 u58 58),Z3644⟩,⟨Z1110,(R Z1874 u5 5),Z2745,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3863,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1122 7),Z1883,(R Z2752 u125 125)⟩,⟨⟨Z480,Z4074,Z480,Z480⟩,(R (R Z1347 u28 28) u59 59),Z2117,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨(R u46 (R u6 Z653 6) 46),(R Z1529 u96 96),(R u46 Z2354 46),Z3420⟩,⟨(R (R Z892 u66 66) u84 84),Z1724,Z2573,Z3654⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3886,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1158,(R u46 (R u6 Z1925 6) 46),Z2787⟩,⟨⟨Z519,Z4108,Z519,Z519⟩,Z1411,Z2188,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u71 Z714 71),Z1560,Z2420,Z3488⟩,⟨(R (R Z947 u67 67) u84 84),Z1752,Z2613,Z3724⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R Z4033 u20 20) u84 84),(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1246 121),(R u7 Z1977 7),(R u56 Z2813 56)⟩,⟨⟨Z569,Z4129,Z569,Z569⟩,Z1459,Z2253,Z3320⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),(R u32 Z1601 32),Z2488,Z3566⟩,⟨Z1039,Z1786,(R Z2644 u123 123),Z3780⟩⟩,⟨⟨⟨Z451,Z4053,Z451,Z451⟩,(R (R Z1295 u28 28) u58 58),(R u56 Z2023 56),(R Z2857 u120 120)⟩,⟨⟨Z616,Z4159,Z616,Z616⟩,(R u32 Z1485 32),(R u46 Z2283 46),Z3372⟩,⟨(R u65 Z832 65),(R u65 Z1673 65),(R u121 Z2528 121),Z3614⟩,⟨(R u6 Z1077 6),Z1839,(R Z2724 u61 61),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3873,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1129 7),Z1890,(R u56 Z2756 56)⟩,⟨⟨Z490,Z4079,Z490,Z490⟩,Z1354,(R (R Z2141 u44 44) u58 58),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨(R u70 Z670 70),Z1534,(R u48 Z2385 48),Z3432⟩,⟨Z898,Z1731,Z2580,Z3661⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4018,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R (R (R Z1214 u72 72) u84 84) u96 96) u120 120),(R u70 Z1944 70),(R Z2800 u120 120)⟩,⟨⟨(R Z525 u67 67),Z4113,(R Z525 u67 67),(R Z525 u67 67)⟩,(R (R Z1426 u84 84) u96 96),(R (R Z2194 u44 44) u59 59),(R u128 Z3245 128)⟩,⟨(R u71 Z723 71),Z1575,Z2425,Z3498⟩,⟨Z1009,Z1760,(R (R Z2619 u52 52) u59 59),Z3749⟩⟩,⟨⟨⟨(R u65 Z411 65),(R (R Z4038 u20 20) u84 84),(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1255 121),(R u71 Z1994 71),Z2832⟩,⟨⟨Z578,Z4134,Z578,Z578⟩,Z1466,Z2263,Z3327⟩,⟨(R u1 Z798 1),(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u57 Z2497 57),Z3574⟩,⟨Z1048,(R Z1796 u67 67),Z2676,Z3786⟩⟩,⟨⟨⟨Z459,Z4058,Z459,Z459⟩,Z1307,(R (R (R Z2062 u72 72) u112 112) u120 120),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨Z625,Z4166,Z625,Z625⟩,(R u32 Z1492 32),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3378⟩,⟨Z840,(R u65 Z1685 65),Z2537,Z3620⟩,⟨(R u70 Z1095 70),Z1849,Z2729,Z3833⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),Z3877,(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20)⟩,(R u71 Z1144 71),(R Z1901 u69 69),Z2760⟩,⟨⟨Z503,Z4085,Z503,Z503⟩,Z1365,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3098⟩,⟨Z686,(R u32 Z1538 32),(R u48 Z2389 48),Z3439⟩,⟨Z916,(R Z1742 u66 66),(R Z2589 u122 122),Z3697⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4023,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1223 57),Z1958,(R Z2805 u120 120)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4118,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1449,Z2214,(R u128 Z3291 128)⟩,⟨(R u71 Z730 71),(R Z1581 u96 96),(R Z2431 u112 112),Z3519⟩,⟨Z1022,Z1773,Z2626,Z3760⟩⟩,⟨⟨⟨Z431,(R (R Z4043 u20 20) u84 84),Z431,Z431⟩,(R u121 Z1261 121),(R u71 Z2002 71),Z2846⟩,⟨⟨Z596,Z4148,Z596,Z596⟩,(R Z1477 u125 125),(R Z2270 u112 112),Z3335⟩,⟨(R u1 Z809 1),(R u1 Z1647 1),(R u57 Z2505 57),Z3579⟩,⟨(R Z1055 u69 69),(R (R Z1820 u44 44) u52 52),(R (R Z2695 u84 84) u120 120),Z3792⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4063,(R Z468 u66 66),(R Z468 u66 66)⟩,(R Z1319 u122 122),(R u57 Z2072 57),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨(R Z631 u69 69),Z1512,(R u48 (R u46 Z2330 46) 48),Z3385⟩,⟨Z854,Z1701,(R (R Z2562 u52 52) u58 58),Z3635⟩,⟨(R u70 Z1102 70),Z1860,Z2736,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3882,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1152 71),(R u6 Z1915 6),(R u56 Z2768 56)⟩,⟨⟨Z510,Z4102,Z510,Z510⟩,(R Z1373 u123 123),Z2170,(R u128 Z3199 128)⟩,⟨(R u7 Z697 7),(R u32 Z1543 32),Z2395,Z3446⟩,⟨Z937,Z1746,Z2594,Z3718⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4029,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1231 57),(R u7 Z1971 7),(R u56 Z2809 56)⟩,⟨⟨Z557,Z4123,Z557,Z557⟩,(R Z1454 u61 61),(R Z2221 u123 123),(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128)⟩,⟨(R u48 (R u32 Z749 32) 48),(R Z1585 u96 96),(R u48 (R u46 Z2439 46) 48),Z3525⟩,⟨Z1032,Z1778,Z2633,Z3773⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4048,(R Z442 u2 2),(R Z442 u2 2)⟩,(R (R Z1291 u28 28) u58 58),Z2011,(R Z2853 u120 120)⟩,⟨⟨Z609,Z4153,Z609,Z609⟩,Z1481,(R Z2275 u112 112),Z3351⟩,⟨(R u65 Z824 65),(R u1 Z1656 1),(R u121 Z2519 121),Z3596⟩,⟨(R u6 Z1069 6),Z1828,Z2700,Z3806⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4068,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1336,(R u57 Z2080 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R u6 Z638 6),Z1517,(R u48 (R u46 Z2340 46) 48),Z3412⟩,⟨Z876,(R Z1715 u2 2),(R (R Z2567 u52 52) u58 58),Z3645⟩,⟨(R u7 Z1113 7),(R Z1875 u5 5),(R Z2747 u125 125),Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3864,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u7 Z1124 7),Z1884,Z2753⟩,⟨⟨Z481,Z4075,Z481,Z481⟩,(R Z1348 u59 59),(R u46 Z2122 46),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨(R u70 Z661 70),(R Z1530 u96 96),Z2382,Z3424⟩,⟨(R (R Z894 u66 66) u84 84),Z1725,Z2574,Z3656⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R Z4015 u20 20) u84 84),(R u7 Z297 7),(R u7 Z297 7)⟩,Z1163,(R u70 Z1935 70),Z2788⟩,⟨⟨(R Z521 u67 67),Z4110,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1417,(R (R Z2191 u44 44) u59 59),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u71 Z717 71),Z1571,Z2421,Z3491⟩,⟨(R (R Z948 u67 67) u84 84),Z1754,(R (R Z2615 u52 52) u59 59),Z3735⟩⟩,⟨⟨⟨(R u65 Z402 65),(R (R Z4034 u20 20) u84 84),(R u65 Z402 65),(R u65 Z402 65)⟩,(R u121 Z1249 121),(R u7 Z1978 7),Z2817⟩,⟨⟨Z574,Z4130,Z574,Z574⟩,Z1460,Z2257,Z3321⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u57 Z2490 57),Z3568⟩,⟨Z1041,Z1789,(R Z2645 u123 123),Z3782⟩⟩,⟨⟨⟨Z453,Z4054,Z453,Z453⟩,Z1297,(R u56 (R u48 Z2025 48) 56),(R u56 Z2863 56)⟩,⟨⟨Z618,Z4160,Z618,Z618⟩,Z1487,(R Z2302 u61 61),Z3373⟩,⟨(R u65 Z834 65),(R u65 Z1676 65),(R u121 Z2529 121),Z3615⟩,⟨(R u70 Z1089 70),Z1841,(R Z2725 u61 61),Z3828⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3874,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u7 Z1130 7),Z1892,(R u56 Z2757 56)⟩,⟨⟨Z493,Z4080,Z493,Z493⟩,Z1356,Z2158,(R u128 Z3095 128)⟩,⟨(R u70 Z673 70),(R u32 Z1535 32),(R u48 Z2386 48),Z3433⟩,⟨Z909,Z1733,Z2583,Z3663⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4020,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R (R (R Z1215 u72 72) u84 84) u96 96) u120 120),(R u70 Z1947 70),(R Z2801 u120 120)⟩,⟨⟨(R Z526 u67 67),Z4114,(R Z526 u67 67),(R Z526 u67 67)⟩,(R (R Z1427 u84 84) u96 96),(R (R Z2195 u44 44) u59 59),(R u128 Z3246 128)⟩,⟨(R u71 Z726 71),Z1576,Z2427,Z3500⟩,⟨Z1011,Z1763,Z2621,Z3756⟩⟩,⟨⟨⟨(R Z417 u105 105),(R (R Z4039 u20 20) u84 84),(R Z417 u105 105),(R Z417 u105 105)⟩,(R u121 Z1257 121),(R u71 Z1997 71),Z2843⟩,⟨⟨Z579,Z4138,Z579,Z579⟩,Z1468,Z2264,Z3328⟩,⟨(R u1 Z802 1),(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u57 Z2499 57),Z3575⟩,⟨(R Z1051 u69 69),(R Z1797 u67 67),Z2681,Z3787⟩⟩,⟨⟨⟨Z460,Z4060,Z460,Z460⟩,Z1312,(R (R (R Z2063 u72 72) u112 112) u120 120),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨(R Z627 u69 69),Z4167,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1493 32),(R (R Z2326 u110 110) u125 125),Z3380⟩,⟨Z845,(R Z1687 u105 105),Z2541,Z3629⟩,⟨(R u70 Z1097 70),Z1850,Z2730,Z3835⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),Z3879,(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84)⟩,(R u71 Z1146 71),(R Z1902 u69 69),(R u56 Z2764 56)⟩,⟨⟨Z504,Z4087,Z504,Z504⟩,(R Z1370 u123 123),(R (R Z2167 u105 105) u122 122),(R (R Z3102 u122 122) u123 123)⟩,⟨(R u7 Z688 7),(R u32 Z1539 32),(R u48 Z2390 48),Z3441⟩,⟨(R (R Z919 u3 3) u20 20),(R Z1743 u66 66),(R Z2591 u122 122),Z3708⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4025,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1225 57),(R u7 Z1962 7),Z2806⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4120,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R Z1450 u61 61),(R (R Z2217 u105 105) u123 123),(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩,⟨(R u71 Z732 71),(R Z1582 u96 96),(R Z2432 u112 112),Z3521⟩,⟨(R Z1025 u5 5),Z1774,Z2627,Z3761⟩⟩,⟨⟨⟨Z433,(R (R Z4045 u20 20) u84 84),Z433,Z433⟩,Z1263,(R u71 Z2003 71),Z2847⟩,⟨⟨Z599,Z4150,Z599,Z599⟩,(R Z1478 u125 125),(R Z2271 u112 112),Z3337⟩,⟨(R u1 Z811 1),(R u1 Z1649 1),(R u57 Z2506 57),Z3589⟩,⟨Z1057,(R (R Z1824 u44 44) u52 52),(R (R Z2696 u84 84) u120 120),Z3801⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4065,(R Z469 u66 66),(R Z469 u66 66)⟩,(R Z1320 u122 122),(R u57 Z2074 57),(R u57 Z2926 57)⟩,⟨(R Z632 u69 69),Z1513,(R u48 (R u46 Z2331 46) 48),Z3386⟩,⟨Z863,Z1705,(R (R Z2563 u52 52) u58 58),Z3641⟩,⟨(R u70 Z1103 70),Z1866,Z2738,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3883,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1153 71),(R u46 (R u6 Z1920 6) 46),Z2784⟩,⟨⟨Z512,Z4103,Z512,Z512⟩,(R Z1374 u123 123),Z2181,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨(R u7 Z701 7),(R u32 Z1544 32),Z2399,Z3479⟩,⟨Z939,Z1748,Z2606,Z3719⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4030,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u57 Z1232 57),(R u7 Z1973 7),(R u56 Z2810 56)⟩,⟨⟨Z561,Z4125,Z561,Z561⟩,Z1455,(R (R Z2222 u105 105) u123 123),Z3317⟩,⟨(R u48 (R u32 Z755 32) 48),(R u32 Z1589 32),(R u48 Z2444 48),Z3539⟩,⟨Z1034,Z1780,Z2639,Z3775⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4049,(R Z443 u2 2),(R Z443 u2 2)⟩,(R (R Z1292 u28 28) u58 58),(R u48 Z2016 48),(R Z2854 u120 120)⟩,⟨⟨Z610,Z4155,Z610,Z610⟩,(R u32 Z1482 32),Z2276,Z3352⟩,⟨(R u65 Z826 65),(R u1 Z1659 1),(R u121 Z2522 121),Z3602⟩,⟨(R u6 Z1073 6),Z1829,(R Z2721 u61 61),Z3823⟩⟩,⟨⟨⟨Z474,Z4070,Z474,Z474⟩,(R (R Z1344 u28 28) u59 59),(R u57 Z2081 57),(R u121 Z2943 121)⟩,⟨(R u46 (R u6 Z648 6) 46),Z1525,(R u48 (R u46 Z2341 46) 48),Z3413⟩,⟨Z878,(R Z1716 u2 2),Z2568,Z3651⟩,⟨(R u7 Z1116 7),(R Z1876 u5 5),(R Z2748 u125 125),Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1126 7),Z1886,(R u56 Z2754 56)⟩,⟨⟨Z484,Z4076,Z484,Z484⟩,Z1351,(R u46 Z2124 46),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨(R u70 Z664 70),(R Z1531 u96 96),(R u48 Z2383 48),Z3425⟩,⟨(R (R Z895 u66 66) u84 84),Z1727,Z2577,Z3658⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4016,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u56 (R u32 Z1172 32) 56),(R u70 Z1938 70),Z2796⟩,⟨⟨(R Z522 u67 67),Z4111,(R Z522 u67 67),(R Z522 u67 67)⟩,(R (R Z1422 u84 84) u96 96),(R Z2192 u44 44),(R (R Z3235 u61 61) u64 64)⟩,⟨(R u71 Z720 71),Z1572,Z2422,Z3495⟩,⟨(R (R Z949 u67 67) u84 84),Z1757,(R (R Z2616 u52 52) u59 59),Z3742⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R Z4036 u20 20) u84 84),(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1251 121),(R u71 Z1988 71),Z2823⟩,⟨⟨Z575,Z4131,Z575,Z575⟩,Z1462,Z2258,Z3323⟩,⟨Z792,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u57 Z2493 57),Z3569⟩,⟨Z1043,(R Z1794 u67 67),(R Z2646 u123 123),Z3783⟩⟩,⟨⟨⟨Z454,Z4056,Z454,Z454⟩,Z1298,(R u56 (R u48 Z2028 48) 56),(R u56 Z2869 56)⟩,⟨⟨Z619,Z4161,Z619,Z619⟩,Z1488,Z2317,Z3375⟩,⟨(R u65 Z835 65),(R u65 Z1679 65),(R u121 Z2531 121),Z3616⟩,⟨(R u70 Z1091 70),Z1847,(R Z2726 u61 61),Z3829⟩⟩⟩,⟨⟨⟨⟨Z141,Z3875,Z141,Z141⟩,Z1132,Z1895,Z2758⟩,⟨⟨(R Z495 u3 3),Z4083,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1360,(R (R (R Z2164 u105 105) u110 110) u122 122),(R u128 Z3096 128)⟩,⟨(R u70 Z676 70),(R u32 Z1536 32),(R u48 Z2387 48),Z3434⟩,⟨Z911,Z1736,Z2586,Z3665⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4021,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1216,(R u70 Z1950 70),(R Z2802 u120 120)⟩,⟨⟨Z527,Z4116,Z527,Z527⟩,Z1428,Z2201,(R u128 Z3247 128)⟩,⟨(R u71 Z727 71),Z1578,(R Z2429 u112 112),Z3505⟩,⟨Z1013,(R Z1768 u3 3),Z2623,Z3758⟩⟩,⟨⟨⟨Z421,(R (R Z4041 u20 20) u84 84),Z421,Z421⟩,(R u121 Z1258 121),(R u71 Z1999 71),Z2844⟩,⟨⟨Z580,Z4139,Z580,Z580⟩,Z1471,Z2265,Z3331⟩,⟨(R u1 Z804 1),Z1640,(R u57 Z2502 57),Z3577⟩,⟨(R Z1053 u69 69),(R Z1798 u67 67),Z2687,Z3789⟩⟩,⟨⟨⟨Z463,Z4061,Z463,Z463⟩,(R Z1317 u122 122),(R u57 Z2067 57),(R (R u56 Z2883 56) u64 64)⟩,⟨(R Z628 u69 69),(R u32 Z1494 32),(R (R (R Z2327 u105 105) u110 110) u125 125),Z3382⟩,⟨Z850,Z1693,Z2548,Z3632⟩,⟨(R u70 Z1099 70),Z1851,Z2732,Z3837⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),Z3880,(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84)⟩,(R u71 Z1148 71),Z1905,(R u56 Z2765 56)⟩,⟨⟨Z506,Z4088,Z506,Z506⟩,(R Z1371 u123 123),(R (R (R Z2168 u105 105) u110 110) u122 122),Z3158⟩,⟨(R u7 Z691 7),(R u32 Z1540 32),Z2393,Z3443⟩,⟨(R (R Z921 u3 3) u20 20),(R Z1744 u66 66),(R Z2592 u122 122),Z3710⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4026,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1226 57),(R u7 Z1965 7),(R u56 Z2807 56)⟩,⟨⟨Z555,Z4121,Z555,Z555⟩,(R Z1451 u61 61),(R (R Z2219 u105 105) u123 123),(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128)⟩,⟨Z735,(R Z1583 u96 96),(R Z2433 u112 112),Z3522⟩,⟨(R Z1027 u5 5),Z1775,Z2630,Z3762⟩⟩,⟨⟨⟨Z437,(R (R Z4046 u20 20) u84 84),Z437,Z437⟩,Z1269,(R u71 Z2004 71),Z2849⟩,⟨⟨(R Z601 u5 5),Z4151,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1479 u125 125),(R Z2272 u112 112),Z3339⟩,⟨Z814,(R u1 Z1650 1),Z2511,Z3591⟩,⟨(R u6 Z1060 6),(R (R Z1825 u44 44) u52 52),(R (R Z2698 u84 84) u120 120),Z3803⟩⟩,⟨⟨⟨(R Z471 u66 66),Z4066,(R Z471 u66 66),(R Z471 u66 66)⟩,(R Z1321 u122 122),(R u57 Z2076 57),(R u57 Z2927 57)⟩,⟨Z633,Z1514,(R u48 (R u46 Z2332 46) 48),Z3388⟩,⟨(R (R Z866 u2 2) u20 20),Z1707,(R (R Z2565 u52 52) u58 58),Z3642⟩,⟨Z1105,Z1869,Z2739,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3884,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1155 71),(R u46 (R u6 Z1923 6) 46),Z2785⟩,⟨⟨Z513,Z4106,Z513,Z513⟩,Z1404,Z2183,Z3211⟩,⟨(R u7 Z703 7),Z1547,Z2401,Z3483⟩,⟨Z942,Z1749,Z2607,Z3721⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4031,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u57 Z1234 57),(R u7 Z1974 7),(R u56 Z2811 56)⟩,⟨⟨Z563,Z4126,Z563,Z563⟩,Z1456,Z2251,Z3318⟩,⟨(R u48 (R u32 Z758 32) 48),(R u32 Z1590 32),(R u48 (R u46 Z2450 46) 48),Z3563⟩,⟨Z1035,Z1783,(R Z2641 u123 123),Z3776⟩⟩,⟨⟨⟨(R Z446 u2 2),Z4051,(R Z446 u2 2),(R Z446 u2 2)⟩,(R (R Z1293 u28 28) u58 58),(R u56 Z2017 56),(R Z2855 u120 120)⟩,⟨⟨Z612,Z4156,Z612,Z612⟩,(R u32 Z1483 32),(R u46 Z2277 46),Z3353⟩,⟨(R u65 Z828 65),Z1661,(R u121 Z2523 121),Z3610⟩,⟨(R u6 Z1074 6),Z1833,(R Z2722 u61 61),Z3825⟩⟩,⟨⟨⟨Z477,Z4071,Z477,Z477⟩,(R (R Z1345 u28 28) u59 59),(R u57 Z2083 57),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨(R u6 Z650 6),Z1526,(R u48 (R u46 Z2342 46) 48),Z3415⟩,⟨Z880,Z1721,Z2570,Z3652⟩,⟨(R u7 Z1118 7),Z1880,(R Z2750 u125 125),Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2209013 ok2209013)
