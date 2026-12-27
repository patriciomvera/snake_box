import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s2466228 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 208915598770236) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 16107217008) (lf 15235113123) (lf 15235113123)) (lf 139100906021045) (lf 12839352759550854397980)) (node (node (lf 385041) (lf 3490073) (lf 385041) (lf 385041)) (node (lf 8560118009301034107016) (lf 109961363914776) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1630279) (lf 15772442819)) (node (node (lf 7822230220957885309060) (lf 3342661) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7583703085) (lf 138553095848026) (lf 7583703085) (lf 7583703085)) (lf 6241787981) (lf 130307900137643)) (node (node (lf 4093878299) (lf 3285391) (lf 4093878299) (lf 4093878299)) (lf 991289) (lf 1744981) (lf 909391))) (node (node (node (lf 1089541) (lf 25636487262) (lf 1089541) (lf 1089541)) (node (lf 99517413499043) (lf 12483354682) (lf 99517413499043) (lf 99517413499043)) (lf 175925887434784) (lf 139103053717709)) (node (node (lf 139273) (lf 3375401) (lf 139273) (lf 139273)) (node (lf 837765199746654370) (lf 128654135607336) (lf 837765199746654370) (lf 837765199746654370)) (lf 963883583378350214) (lf 125909316706469)) (node (node (lf 963857191877664902) (lf 3375437) (lf 963857191877664902) (lf 963857191877664902)) (lf 483379) (lf 8707854109071898132676) (lf 59930565189709)) (node (node (lf 14832345237) (lf 3449251) (lf 14832345237) (lf 14832345237)) (lf 136901614280857) (lf 1761367) (lf 132507192107241))) (node (node (node (lf 1368199) (lf 3449251) (lf 1368199) (lf 1368199)) (node (lf 3154452519) (lf 16644104312) (lf 3154452519) (lf 3154452519)) (lf 13624729795) (lf 122610245099727)) (node (node (lf 3422773267) (lf 3375413) (lf 3422773267) (lf 3422773267)) (node (lf 12684992683) (lf 117660227125306) (lf 12684992683) (lf 12684992683)) (lf 128106595131529) (lf 196819963920422)) (node (node (lf 101715631349909) (lf 3539287) (lf 101715631349909) (lf 101715631349909)) (lf 33538661720085) (lf 13893198023) (lf 132507057873069)) (node (node (lf 12819095707) (lf 3441023) (lf 12819095707) (lf 12819095707)) (lf 103916399648939) (lf 1108007568553853078) (lf 8892402629997261095088))) (node (node (node (lf 630789) (lf 3244303) (lf 630789) (lf 630789)) (node (lf 10920724719606218129416) (lf 14362484822) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 97926681115943859833552900) (lf 1153043565163184288)) (node (node (lf 46732801187861) (lf 3195197) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702699) (lf 119860995244116) (lf 11879702699) (lf 11879702699)) (lf 129206509478091) (lf 1117024664621220008)) (node (node (lf 10404369013426366930962) (lf 3539301) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 846777897163456660) (lf 16174948559) (lf 9298240007368015970476)) (node (node (lf 2885984291) (lf 12080685108) (lf 2885984291) (lf 2885984291)) (lf 8389107771) (lf 122610379350171) (lf 25233924152)))) (node (node (node (node (lf 548899) (lf 141304224653501) (lf 548899) (lf 548899)) (node (lf 55528088969251) (lf 16912523388) (lf 55528088969251) (lf 55528088969251)) (lf 139100905971869) (lf 16980353243)) (node (node (lf 9961593105864873607174) (lf 3244315) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831861283) (lf 125354526933016) (lf 58827831861283) (lf 58827831861283)) (lf 5302198343) (lf 59930162520133)) (node (node (lf 2080579607) (lf 3342663) (lf 2080579607) (lf 2080579607)) (node (lf 132503030849709) (lf 138553766936676) (lf 132503030849709) (lf 132503030849709)) (lf 7315628109) (lf 129207851638955)) (node (node (lf 6241394717) (lf 3457393) (lf 6241394717) (lf 6241394717)) (lf 3825639465) (lf 1531274456545771588) (lf 131957436268750))) (node (node (node (lf 565253) (lf 17249050865) (lf 565253) (lf 565253)) (node (lf 125905692598437) (lf 14228185172) (lf 125905692598437) (lf 125905692598437)) (lf 1597507) (lf 6376087639)) (node (node (lf 1187977) (lf 3522857) (lf 1187977) (lf 1187977)) (node (lf 3288703019) (lf 102266661453876) (lf 3288703019) (lf 3288703019)) (lf 44535120437257) (lf 130307497435301)) (node (node (lf 31337759301653) (lf 3277139) (lf 31337759301653) (lf 31337759301653)) (lf 3959840787) (lf 6376005711) (lf 68727060930661)) (node (node (lf 2214846491) (lf 3187075) (lf 2214846491) (lf 2214846491)) (lf 136351858458776) (lf 52232641372183) (lf 141303419363561))) (node (node (node (lf 79790579942186610048679940) (lf 3383707) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 385063) (lf 10201735192) (lf 385063) (lf 385063)) (lf 1613893) (lf 17248805085)) (node (node (lf 12013707411) (lf 3506485) (lf 12013707411) (lf 12013707411)) (node (lf 15906250925) (lf 131953878499386) (lf 15906250925) (lf 15906250925)) (lf 1044949476249747592) (lf 132506789388457)) (node (node (lf 720660063086346376) (lf 3490139) (lf 720660063086346376) (lf 720660063086346376)) (lf 11363464594523139899412) (lf 16040714439) (lf 139104127639757)) (node (node (lf 14966841503) (lf 57349) (lf 14966841503) (lf 14966841503)) (lf 105015911276699) (lf 52233044189211) (lf 811091))) (node (node (node (lf 9887797121271134814212) (lf 3178773) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716705222821) (lf 15302008932) (lf 101716705222821) (lf 101716705222821)) (lf 117111747289283) (lf 827491)) (node (node (lf 99516071190675) (lf 3408193) (lf 99516071190675) (lf 99516071190675)) (node (lf 11745452199) (lf 136353669906516) (lf 11745452199) (lf 11745452199)) (lf 120410416439491) (lf 61030211084331)) (node (node (lf 120407060603027) (lf 3457383) (lf 120407060603027) (lf 120407060603027)) (lf 170428060811302) (lf 16174948553) (lf 7584211051)) (node (node (lf 3422871587) (lf 13422862408) (lf 3422871587) (lf 3422871587)) (lf 68723570860077) (lf 122060556427418) (lf 141303956300009)))) (node (node (node (node (lf 1597573) (lf 140754468700348) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 1187975) (lf 55528894308389) (lf 55528894308389)) (lf 1135011022429847708) (lf 121510733455517)) (node (node (lf 1302663) (lf 3178785) (lf 1302663) (lf 1302663)) (node (lf 129204361732267) (lf 138548666662936) (lf 129204361732267) (lf 129204361732267)) (lf 5839118407) (lf 1603340847750594628)) (node (node (lf 5838659603) (lf 3457353) (lf 5838659603) (lf 5838659603)) (node (lf 1080961229026328720) (lf 136355548954736) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 14832738507) (lf 1062978719843958954)) (node (node (lf 10805813403) (lf 3424627) (lf 10805813403) (lf 10805813403)) (lf 66524279119913) (lf 1531274456545656852) (lf 1974385))) (node (node (node (lf 1613957) (lf 3187075) (lf 1613957) (lf 1613957)) (node (lf 8412490009117514285188) (lf 14630838362) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 6644342851) (lf 6376054863)) (node (node (lf 1204243) (lf 3260715) (lf 1204243) (lf 1204243)) (node (lf 3288703013) (lf 119858847760436) (lf 3288703013) (lf 3288703013)) (lf 1477220814650114056) (lf 1062975421309026468)) (node (node (lf 10330428900450345598996) (lf 3473749) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12550824099) (lf 7449731147) (lf 68727060930605)) (node (node (lf 6375596059) (lf 3416479) (lf 6375596059) (lf 6375596059)) (lf 1414163272303001642) (lf 1540282755446259734) (lf 132507057856721))) (node (node (node (lf 6198790635083801870468) (lf 3178765) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 95668720124038) (lf 12080783412) (lf 95668720124038) (lf 95668720124038)) (lf 55530505150531) (lf 17248805025)) (node (node (lf 801725406134829203) (lf 3424567) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 8707709976289488486564) (lf 117661166649416) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 58829174300739) (lf 136905372803273)) (node (node (lf 1269787) (lf 3318163) (lf 1269787) (lf 1269787)) (lf 103916265447589) (lf 62127843434573) (lf 132507057823917)) (node (node (lf 2214830105) (lf 1187845) (lf 2214830105) (lf 2214830105)) (lf 855787295844221082) (lf 52232909905995) (lf 2023651))) (node (node (node (lf 1286277) (lf 3162391) (lf 1286277) (lf 1286277)) (node (lf 101716705222793) (lf 16107315312) (lf 101716705222793) (lf 101716705222793)) (lf 125907840344261) (lf 876643)) (node (node (lf 117110136283283) (lf 3547567) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452263) (lf 128657222615126) (lf 16040452263) (lf 16040452263)) (lf 981897982156300482) (lf 61030076801067)) (node (node (lf 120409073901723) (lf 3391851) (lf 120409073901723) (lf 120409073901723)) (lf 170427658059798) (lf 5704933443) (lf 7584211023)) (node (node (lf 11208532131) (lf 14362386518) (lf 11208532131) (lf 11208532131)) (lf 8389107765) (lf 1810525) (lf 140754200477928)))) (node (node (node (node (lf 1335443) (lf 25636487262) (lf 1335443) (lf 1335443)) (node (lf 88255274414894044026257412) (lf 11275395112) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 12819218590) (lf 16980353237)) (node (node (lf 1695903) (lf 3195173) (lf 1695903) (lf 1695903)) (node (lf 102816082649251) (lf 116559507521576) (lf 102816082649251) (lf 102816082649251)) (lf 118211393167559) (lf 1603340847750348836)) (node (node (lf 118208171548823) (lf 3195211) (lf 118208171548823) (lf 118208171548823)) (lf 434227) (lf 15906513101) (lf 68727060930667)) (node (node (lf 10805813397) (lf 3252619) (lf 10805813397) (lf 10805813397)) (lf 8120639513) (lf 14765695124) (lf 1657386792662171696))) (node (node (node (lf 319495) (lf 3260675) (lf 319495) (lf 319495)) (node (lf 1368103) (lf 15704580202) (lf 1368103) (lf 1368103)) (lf 97322144410151951708749891) (lf 14967070927)) (node (node (lf 5570207763) (lf 3211569) (lf 5570207763) (lf 5570207763)) (node (lf 7315234853) (lf 136351522422836) (lf 7315234853) (lf 7315234853)) (lf 128106595147973) (lf 7449665575)) (node (node (lf 88520954929301) (lf 3408215) (lf 88520954929301) (lf 88520954929301)) (lf 31339638579237) (lf 14027448523) (lf 110016824881924623630434348)) (node (node (lf 10805829783) (lf 3539325) (lf 10805829783) (lf 10805829783)) (lf 1414162721943142426) (lf 135254830145734) (lf 141303419314353))) (node (node (node (lf 368657) (lf 3293453) (lf 368657) (lf 368657)) (node (lf 26940786647049) (lf 13422960712) (lf 26940786647049) (lf 26940786647049)) (lf 55531042054213) (lf 17248690337)) (node (node (lf 46732801122323) (lf 3359035) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449485359) (lf 131954818023496) (lf 7449485359) (lf 7449485359)) (lf 12175328513094859710530) (lf 1117024664621449416)) (node (node (lf 50031738740763) (lf 3391845) (lf 50031738740763) (lf 50031738740763)) (lf 846777897163571364) (lf 12396716465226540220432) (lf 139104127590573)) (node (node (lf 10805813401) (lf 10201636888) (lf 10805813401) (lf 10805813401)) (lf 1548349) (lf 12765570287955625000986) (lf 16712130775))) (node (node (node (lf 1679517) (lf 3375385) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123428) (lf 16912621692) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8412634141899923931268) (lf 7181459491)) (node (node (lf 117110136348821) (lf 3457347) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288719401) (lf 125358956118106) (lf 3288719401) (lf 3288719401)) (lf 5167996997) (lf 13355938164155175485482)) (node (node (lf 981886983818403986) (lf 3195245) (lf 981886983818403986) (lf 981886983818403986)) (lf 3825639449) (lf 5839151123) (lf 909419)) (node (node (lf 11476983971) (lf 15301910628) (lf 11476983971) (lf 11476983971)) (lf 68723570810909) (lf 68725718605901) (lf 140754200363192))))) (node (node (node (node (node (lf 286727) (lf 208915598639164) (lf 286727) (lf 286727)) (node (lf 8338730055520019054755) (lf 16643981317) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100906021037) (lf 12839492372788972978204)) (node (node (lf 647185) (lf 3522841) (lf 647185) (lf 647185)) (node (lf 1400875) (lf 116558433779736) (lf 1400875) (lf 1400875)) (lf 47833655337027) (lf 15772442787)) (node (node (lf 1237015) (lf 3162439) (lf 1237015) (lf 1237015)) (node (lf 7583703081) (lf 128658162139236) (lf 7583703081) (lf 7583703081)) (lf 7315529805) (lf 131407411962059)) (node (node (lf 6241361947) (lf 3375473) (lf 6241361947) (lf 6241361947)) (lf 3825541145) (lf 51132995625029) (lf 909359))) (node (node (node (lf 73733) (lf 25636487262) (lf 73733) (lf 73733)) (node (lf 125905692565667) (lf 13422362631) (lf 125905692565667) (lf 125905692565667)) (lf 175925887369248) (lf 139103053717661)) (node (node (lf 270353) (lf 3408169) (lf 270353) (lf 270353)) (node (lf 1053937981860438178) (lf 131952670539816) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 963883583311200390) (lf 130307766132933)) (node (node (lf 963857191810515078) (lf 3178833) (lf 963857191810515078) (lf 963857191810515078)) (lf 417827) (lf 1695823) (lf 59930565189677)) (node (node (lf 14832607389) (lf 3473785) (lf 14832607389) (lf 14832607389)) (lf 136901614182553) (lf 52232641470535) (lf 141303419363565))) (node (node (node (lf 1630343) (lf 3482023) (lf 1630343) (lf 1630343)) (node (lf 335911) (lf 16912449543) (lf 335911) (lf 335911)) (lf 15235342531) (lf 122610245099679)) (node (node (lf 5570256915) (lf 3391797) (lf 5570256915) (lf 5570256915)) (node (lf 15906218155) (lf 119859250413626) (lf 15906218155) (lf 15906218155)) (lf 1044949476249747652) (lf 1612349146315407398)) (node (node (lf 101715094446217) (lf 3359067) (lf 101715094446217) (lf 101715094446217)) (lf 11363464596172608782372) (lf 14966972619) (lf 139104127639781)) (node (node (lf 14966579355) (lf 3473791) (lf 14966579355) (lf 14966579355)) (lf 103916399648923) (lf 1794139) (lf 9445818464107209818288))) (node (node (node (lf 368669) (lf 3260687) (lf 368669) (lf 368669)) (node (lf 128104447402149) (lf 14630469649) (lf 128104447402149) (lf 128104447402149)) (lf 112713432342723) (lf 140752388227232)) (node (node (lf 83417800140907063963435012) (lf 3277117) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702695) (lf 125358553464916) (lf 11879702695) (lf 11879702695)) (lf 120410282221763) (lf 1925227)) (node (node (lf 102815008792731) (lf 3359079) (lf 102815008792731) (lf 102815008792731)) (lf 3825623079) (lf 14027432137) (lf 9298226494919463764140)) (node (node (lf 3422855203) (lf 12482723845) (lf 3422855203) (lf 3422855203)) (lf 33539064504365) (lf 121510733373595) (lf 25233924152)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304224522429) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894275619) (lf 139271) (lf 55528894275619) (lf 55528894275619)) (lf 851282596235411612) (lf 14832853149)) (node (node (lf 1302673) (lf 3277083) (lf 1302673) (lf 1302673)) (node (lf 10994520702001000833058) (lf 128653061865496) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5839069255) (lf 59930162520101)) (node (node (lf 47830836387863) (lf 3375433) (lf 47830836387863) (lf 47830836387863)) (node (lf 132503030849705) (lf 131957099724906) (lf 132503030849705) (lf 132503030849705)) (lf 100344827939109294114947140) (lf 1071986469458690250)) (node (node (lf 4093878293) (lf 3482023) (lf 4093878293) (lf 4093878293)) (lf 3825639449) (lf 1531274456545771540) (lf 131957436268718))) (node (node (node (lf 1122437) (lf 17249018097) (lf 1122437) (lf 1122437)) (node (lf 125906229469349) (lf 14362001415) (lf 125906229469349) (lf 125906229469349)) (lf 4765294659) (lf 52232909938719)) (node (node (lf 1319057) (lf 3162411) (lf 1319057) (lf 1319057)) (node (lf 3020251173) (lf 109963242962996) (lf 3020251173) (lf 3020251173)) (lf 1477224663142154308) (lf 1062977070778040516)) (node (node (lf 18143619768329) (lf 3375445) (lf 18143619768329) (lf 18143619768329)) (lf 12550840499) (lf 7449747535) (lf 62129722662989)) (node (node (lf 2214846487) (lf 3219847) (lf 2214846487) (lf 2214846487)) (lf 136351858360472) (lf 1540282755446358086) (lf 132507192074449))) (node (node (node (lf 79791760533807327459983364) (lf 3178761) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 96218610196643) (lf 11274616849) (lf 96218610196643) (lf 96218610196643)) (lf 46734143692867) (lf 14967087265)) (node (node (lf 10403111059) (lf 3522869) (lf 10403111059) (lf 10403111059)) (node (lf 12684992677) (lf 136351925076026) (lf 12684992677) (lf 12684992677)) (lf 1044949476249731208) (lf 136904835899593)) (node (node (lf 828746454143238280) (lf 3277149) (lf 828746454143238280) (lf 828746454143238280)) (lf 11363464596172608667668) (lf 16040845519) (lf 139104127639725)) (node (node (lf 8191210140627843104918) (lf 1105925) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911211163) (lf 51133398278219) (lf 811059))) (node (node (node (lf 1286289) (lf 3195157) (lf 1286289) (lf 1286289)) (node (lf 97318121808009) (lf 15704342545) (lf 97318121808009) (lf 97318121808009)) (lf 125907840311491) (lf 7181475939)) (node (node (lf 117108257235091) (lf 3440961) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226795) (lf 138552693194836) (lf 12819226795) (lf 12819226795)) (lf 129206509461699) (lf 59930565173323)) (node (node (lf 120409073885339) (lf 3506535) (lf 120409073885339) (lf 120409073885339)) (lf 170428060811286) (lf 8855378520966094717072) (lf 7584211051)) (node (node (lf 6644097059) (lf 14227767301) (lf 6644097059) (lf 6644097059)) (lf 68723570860061) (lf 999920078253801626) (lf 141303956299961)))) (node (node (node (node (lf 1204359) (lf 1153060608667254972) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 10200743943) (lf 55528894341157) (lf 55528894341157)) (lf 1135011022027194524) (lf 139103053766861)) (node (node (lf 1433735) (lf 3211553) (lf 1433735) (lf 1433735)) (node (lf 102815948431523) (lf 98967321215016) (lf 102815948431523) (lf 102815948431523)) (lf 98530627489893313900199942) (lf 1603340847750594596)) (node (node (lf 5838725143) (lf 3490121) (lf 5838725143) (lf 5838725143)) (node (lf 1080961229026295952) (lf 138554572243056) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 15906480331) (lf 1071985919098699946)) (node (node (lf 10537361557) (lf 3473779) (lf 10537361557) (lf 10537361557)) (lf 66524279119897) (lf 121510330671253) (lf 62129856946225))) (node (node (node (lf 1105927) (lf 3195139) (lf 1105927) (lf 1105927)) (node (lf 8412526037914533249156) (lf 15301640199) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 5033746499) (lf 6376054815)) (node (node (lf 1543675923) (lf 3309867) (lf 1543675923) (lf 1543675923)) (node (lf 4094042157) (lf 125356405981236) (lf 4094042157) (lf 4094042157)) (lf 1477224663142154248) (lf 1062977070777794724)) (node (node (lf 10330428896601853558792) (lf 3490133) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12550824083) (lf 6375989319) (lf 68726792429645)) (node (node (lf 6375596055) (lf 3441021) (lf 6375596055) (lf 6375596055)) (lf 1414163272303001626) (lf 12617996332616565440534) (lf 141303419347153))) (node (node (node (lf 7379382255801213173892) (lf 3195149) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1384489) (lf 12482723857) (lf 1384489) (lf 1384489)) (lf 55531042021443) (lf 17248788689)) (node (node (lf 1220629) (lf 3473719) (lf 1220629) (lf 1220629)) (node (lf 1433647) (lf 119860189937736) (lf 1433647) (lf 1433647)) (lf 58829979639883) (lf 136905372803241)) (node (node (lf 32437673631771) (lf 3342687) (lf 32437673631771) (lf 32437673631771)) (lf 103916265447573) (lf 62127843434569) (lf 139104396091597)) (node (node (lf 10625473221738958618640) (lf 1089553) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 855787295844155546) (lf 52232909905947) (lf 2023603))) (node (node (node (lf 1417349) (lf 3211543) (lf 1417349) (lf 1417349)) (node (lf 128105521225897) (lf 16643981329) (lf 128105521225897) (lf 128105521225897)) (lf 125908377215173) (lf 811075)) (node (node (lf 99516339658901) (lf 3359043) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040583343) (lf 131955757547606) (lf 16040583343) (lf 16040583343)) (lf 1053955576194228418) (lf 13355938164705535475786)) (node (node (lf 120409073868947) (lf 3441003) (lf 120409073868947) (lf 120409073868947)) (lf 1515577) (lf 5704933395) (lf 7584210991)) (node (node (lf 11476967587) (lf 14630469637) (lf 11476967587) (lf 11476967587)) (lf 8389107757) (lf 51133398294605) (lf 1153058410315186360)))) (node (node (node (node (lf 1597587) (lf 3129454) (lf 1597587) (lf 1597587)) (node (lf 95119098552483) (lf 12080021511) (lf 95119098552483) (lf 95119098552483)) (lf 4094042145) (lf 14832803997)) (node (node (lf 1695919) (lf 3227941) (lf 1695919) (lf 1695919)) (node (lf 129204361715875) (lf 117659019165736) (lf 129204361715875) (lf 129204361715875)) (lf 118211393151171) (lf 130307766132963)) (node (node (lf 118208171532435) (lf 3244363) (lf 118208171532435) (lf 118208171532435)) (lf 3959857203) (lf 14832738501) (lf 62129722712141)) (node (node (lf 12684894365) (lf 3375481) (lf 12684894365) (lf 12684894365)) (lf 66524279021593) (lf 14295793812) (lf 13577312605488510795824))) (node (node (node (lf 581639) (lf 3293443) (lf 581639) (lf 581639)) (node (lf 2751782947) (lf 16107044871) (lf 2751782947) (lf 2751782947)) (lf 13356277955) (lf 14967070879)) (node (node (lf 1812127763) (lf 3244337) (lf 1812127763) (lf 1812127763)) (node (lf 7315365933) (lf 138550545711156) (lf 7315365933) (lf 7315365933)) (lf 110514274869385) (lf 196819964149830)) (node (node (lf 101715094462613) (lf 3424599) (lf 101715094462613) (lf 101715094462613)) (lf 33538661834789) (lf 14027448519) (lf 132507057873125)) (node (node (lf 12819112095) (lf 3359103) (lf 12819112095) (lf 12819112095)) (lf 105016045559987) (lf 122060220711062) (lf 132506789224625))) (node (node (node (lf 630801) (lf 3326221) (lf 630801) (lf 630801)) (node (lf 10920724719606218145828) (lf 14227767313) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 55531042086981) (lf 140752388325584)) (node (node (lf 29139004497941) (lf 3391803) (lf 29139004497941) (lf 29139004497941)) (node (lf 3154468903) (lf 136352864600136) (lf 3154468903) (lf 3154468903)) (lf 12175328519692063703115) (lf 1117024664621449384)) (node (node (lf 50031738707987) (lf 3424613) (lf 50031738707987) (lf 50031738707987)) (lf 846777897163571348) (lf 132505178595533) (lf 9298240007368016167116)) (node (node (lf 725166411895472272) (lf 11274616837) (lf 725166411895472272) (lf 725166411895472272)) (lf 4094124085) (lf 12765561280206010400794) (lf 16645021910))) (node (node (node (lf 1679533) (lf 3408153) (lf 1679533) (lf 1679533)) (node (lf 8560081976655523119240) (lf 92369177608216) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 8412670170696942895236) (lf 15772459235)) (node (node (lf 6641530511650192507012) (lf 3490115) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7583703087) (lf 128657491050586) (lf 7583703087) (lf 7583703087)) (lf 6241755211) (lf 131407546245347)) (node (node (lf 1286173) (lf 3244397) (lf 1286173) (lf 1286173)) (lf 8120639541) (lf 6107586627) (lf 7449960495)) (node (node (lf 12013854883) (lf 15704342533) (lf 12013854883) (lf 12013854883)) (lf 95509714816837451367415836) (lf 68725718605853) (lf 2072701))))) (node (node (node (node (node (lf 286739) (lf 1711436585126035516) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 16644087928) (lf 1351717) (lf 1351717)) (lf 139100906021021) (lf 14832853205)) (node (node (lf 385055) (lf 3162395) (lf 385055) (lf 385055)) (node (lf 58827831877675) (lf 117657945423896) (lf 58827831877675) (lf 58827831877675)) (lf 4899528771) (lf 1053967672365564066)) (node (node (lf 1677910035) (lf 3211591) (lf 1677910035) (lf 1677910035)) (node (lf 91882494582086001678942224) (lf 131956697071716) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 6241755205) (lf 131407411962027)) (node (node (lf 2214830101) (lf 3408241) (lf 2214830101) (lf 2214830101)) (lf 8120639529) (lf 51132995624981) (lf 132507192090831))) (node (node (node (lf 172037) (lf 141304224751857) (lf 172037) (lf 172037)) (node (lf 125906229436579) (lf 13422878792) (lf 125906229436579) (lf 125906229436579)) (lf 175925618933792) (lf 9298154428528259072156)) (node (node (lf 401425) (lf 3424553) (lf 401425) (lf 401425)) (node (lf 1053944578930204834) (lf 136350717116456) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1646665) (lf 130307766132901)) (node (node (lf 1253401) (lf 3211601) (lf 1253401) (lf 1253401)) (lf 417811) (lf 5436465227) (lf 68726792478797)) (node (node (lf 8117414157133615939732) (lf 3506553) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101716906541208) (lf 52232641470487) (lf 132507192107217))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (node (lf 3154436131) (lf 16912539772) (lf 3154436131) (lf 3154436131)) (lf 15235375299) (lf 1004422578034032798)) (node (node (lf 10134659219) (lf 3424565) (lf 10134659219) (lf 10134659219)) (node (lf 11879686309) (lf 125356808634426) (lf 11879686309) (lf 11879686309)) (lf 936859236700815496) (lf 136905372803301)) (node (node (lf 101715631349897) (lf 3391835) (lf 101715631349897) (lf 101715631349897)) (lf 11363464596172608782356) (lf 16040714443) (lf 130307900350669)) (node (node (lf 12819095703) (lf 3506559) (lf 12819095703) (lf 12819095703)) (lf 103916399583387) (lf 52233044189267) (lf 9445818464106941382832))) (node (node (node (lf 630813) (lf 3293455) (lf 630813) (lf 630813)) (node (lf 128105521160359) (lf 14630920282) (lf 128105521160359) (lf 128105521160359)) (lf 117111478853827) (lf 140752254009504)) (node (node (lf 83418980732527781374738436) (lf 3350935) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819243183) (lf 128657088397396) (lf 12819243183) (lf 12819243183)) (lf 129206375243971) (lf 61030211084387)) (node (node (lf 120407194837147) (lf 3408231) (lf 120407194837147) (lf 120407194837147)) (lf 3825524759) (lf 132505178579145) (lf 9298240007367613317292)) (node (node (lf 6644080675) (lf 12483338298) (lf 6644080675) (lf 6644080675)) (lf 33539064504349) (lf 122610245001371) (lf 25233924152)))) (node (node (node (node (lf 1204357) (lf 140754468831452) (lf 1204357) (lf 1204357)) (node (lf 29140078370853) (lf 1187847) (lf 29140078370853) (lf 29140078370853)) (lf 1135011022429913260) (lf 121510733455565)) (node (node (lf 1433745) (lf 3490079) (lf 1433745) (lf 1433745)) (node (lf 10994736874783114616866) (lf 131951596797976) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5302181955) (lf 55531981545509)) (node (node (lf 5838675991) (lf 3408201) (lf 5838675991) (lf 5838675991)) (node (lf 132503030833321) (lf 136355146301546) (lf 132503030833321) (lf 132503030833321)) (lf 14027432139) (lf 1071986469458690218)) (node (node (lf 6241361941) (lf 3359091) (lf 6241361941) (lf 6241361941)) (lf 8120639541) (lf 1531270608053633044) (lf 131957436039342))) (node (node (node (lf 1220741) (lf 141304157634800) (lf 1220741) (lf 1220741)) (node (lf 125906229502117) (lf 14362402902) (lf 125906229502117) (lf 125906229502117)) (lf 5033730115) (lf 6376087631)) (node (node (lf 1450129) (lf 3195179) (lf 1450129) (lf 1450129)) (node (lf 4094009387) (lf 116560312827956) (lf 4094009387) (lf 4094009387)) (lf 12101424440460528091144) (lf 1062977070778040484)) (node (node (lf 18143619751945) (lf 3391829) (lf 18143619751945) (lf 18143619751945)) (lf 12148170915) (lf 5302214727) (lf 62129722662957)) (node (node (lf 6375612447) (lf 3375485) (lf 6375612447) (lf 6375612447)) (lf 1531963) (lf 1540282755446358038) (lf 132507192074417))) (node (node (node (lf 79791760605864921497911300) (lf 3211529) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 92370185240710) (lf 11275477032) (lf 92370185240710) (lf 92370185240710)) (lf 55530236715075) (lf 17248805073)) (node (node (lf 12013723795) (lf 3359031) (lf 12013723795) (lf 12013723795)) (node (lf 15906218149) (lf 138550948364346) (lf 15906218149) (lf 15906218149)) (lf 1663051) (lf 136904835899561)) (node (node (lf 828750302635278472) (lf 3342685) (lf 828750302635278472) (lf 828750302635278472)) (lf 103916265447603) (lf 8781650092566125297862) (lf 139104396091621)) (node (node (lf 1318945) (lf 1089543) (lf 1318945) (lf 1318945)) (lf 102816351084699) (lf 51133398278171) (lf 679987))) (node (node (node (lf 1417361) (lf 3227925) (lf 1417361) (lf 1417361)) (node (lf 128104984289445) (lf 15704662122) (lf 128104984289445) (lf 128104984289445)) (lf 125908377182403) (lf 6778806339)) (node (node (lf 99516339626131) (lf 3473729) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040452267) (lf 119861129461846) (lf 16040452267) (lf 16040452267)) (lf 129207314800843) (lf 59930565173291)) (node (node (lf 102815008776339) (lf 3539303) (lf 102815008776339) (lf 102815008776339)) (lf 1396146674166186006) (lf 5839167571) (lf 62129856929871)) (node (node (lf 3422904355) (lf 14228168788) (lf 3422904355) (lf 3422904355)) (lf 4094074925) (lf 120960977551514) (lf 136905775456441)))) (node (node (node (node (lf 1335431) (lf 139104060407996) (lf 1335431) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 10201653272) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12819316910) (lf 139103053766813)) (node (node (lf 1695879) (lf 3277089) (lf 1695879) (lf 1695879)) (node (lf 129204227498147) (lf 102265856147496) (lf 129204227498147) (lf 129204227498147)) (lf 113812943986883) (lf 1603336999258325028)) (node (node (lf 84023517438318590189256710) (lf 3539273) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1080961228892078224) (lf 138555109113976) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 14027432133) (lf 1941613)) (node (node (lf 12684861595) (lf 3506547) (lf 12684861595) (lf 12684861595)) (lf 3825541145) (lf 14765695172) (lf 62129722499121))) (node (node (node (lf 73735) (lf 3219847) (lf 73735) (lf 73735)) (node (lf 8412526040113556504708) (lf 15301927012) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5570617411) (lf 12913148743045081579550)) (node (node (lf 1812111379) (lf 3326251) (lf 1812111379) (lf 1812111379)) (node (lf 7315267629) (lf 128654940913716) (lf 7315267629) (lf 7315267629)) (lf 1477224663142137864) (lf 7449894951)) (node (node (lf 10330428900450345598984) (lf 3539285) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 837768498751226002) (lf 7449731143) (lf 68726792429613)) (node (node (lf 10551960966121102983190) (lf 3473789) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 1414163272302936090) (lf 122609976533143) (lf 132507057660081))) (node (node (node (lf 7379454313395251101828) (lf 3244301) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26940786663461) (lf 12483436602) (lf 26940786663461) (lf 26940786663461)) (lf 46734412161093) (lf 14832771233)) (node (node (lf 29138736029715) (lf 3506487) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288719403) (lf 125357748158536) (lf 3288719403) (lf 3288719403)) (lf 58829979607107) (lf 132506789159081)) (node (node (lf 50029859676187) (lf 3514795) (lf 50029859676187) (lf 50029859676187)) (lf 101716973625493) (lf 62127843418185) (lf 139104396091565)) (node (node (lf 10805829789) (lf 1187973) (lf 10805829789) (lf 10805829789)) (lf 846779546229620890) (lf 50033349713947) (lf 1859763))) (node (node (node (lf 1679493) (lf 3227927) (lf 1679493) (lf 1679493)) (node (lf 128104984289417) (lf 16644186232) (lf 128104984289417) (lf 128104984289417)) (lf 125908377247941) (lf 811043)) (node (node (lf 117108525703317) (lf 3391811) (lf 117108525703317) (lf 117108525703317)) (node (lf 8781505959783715651750) (lf 136353804124246) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1679437) (lf 13355938164705535475754)) (node (node (lf 837756402579759250) (lf 3457387) (lf 837756402579759250) (lf 837756402579759250)) (lf 466997) (lf 6107619411) (lf 7584211023)) (node (node (lf 12013838499) (lf 14630821978) (lf 12013838499) (lf 12013838499)) (lf 8389107741) (lf 68725718605909) (lf 140754200477880)))) (node (node (node (node (lf 1597603) (lf 3129438) (lf 1597603) (lf 1597603)) (node (lf 99517145063587) (lf 12080701492) (lf 99517145063587) (lf 99517145063587)) (lf 1441184869865881632) (lf 16980353229)) (node (node (lf 927837191354318982) (lf 3309861) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167055019) (lf 119858042454056) (lf 129205167055019) (lf 129205167055019)) (lf 927851487757353094) (lf 128108474425541)) (node (node (lf 711652314142883974) (lf 3293515) (lf 711652314142883974) (lf 711652314142883974)) (lf 3557187619) (lf 15906480325) (lf 62129722712109)) (node (node (lf 14832378013) (lf 3408249) (lf 14832378013) (lf 14832378013)) (lf 101716973658265) (lf 120960574849172) (lf 1657386792661942320))) (node (node (node (lf 1122439) (lf 3350935) (lf 1122439) (lf 1122439)) (node (lf 2751782947) (lf 16107233392) (lf 2751782947) (lf 2751782947)) (lf 13624713411) (lf 14967038159)) (node (node (lf 3422740499) (lf 3260721) (lf 3422740499) (lf 3422740499)) (node (lf 11879686315) (lf 109963645616186) (lf 11879686315) (lf 11879686315)) (lf 128107132035271) (lf 196819964149798)) (node (node (lf 101715631349911) (lf 3473751) (lf 101715631349911) (lf 101715631349911)) (lf 33538661834773) (lf 14966989007) (lf 139104396091627)) (node (node (lf 14966595743) (lf 3383707) (lf 14966595743) (lf 14966595743)) (lf 105016045559979) (lf 135254830145686) (lf 9445818464107210014928))) (node (node (node (lf 237573) (lf 3162383) (lf 237573) (lf 237573)) (node (lf 10920724715757726105608) (lf 14228267092) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 97926090784102505085681668) (lf 122060556337312)) (node (node (lf 46731190542357) (lf 3440955) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468971) (lf 138551887888456) (lf 7449468971) (lf 7449468971)) (lf 113813212455107) (lf 1080992018976014504)) (node (node (lf 10404224882845128286226) (lf 3457381) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 828761849185206420) (lf 14027448521) (lf 9298240007368016167084)) (node (node (lf 1335331) (lf 11275378728) (lf 1335331) (lf 1335331)) (lf 4094124077) (lf 12765570287405265141786) (lf 2039929))) (node (node (node (lf 918828892453732484) (lf 3424537) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118005452542083208) (lf 98966247473176) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8412670172895966150788) (lf 15369789635)) (node (node (lf 7822122132367603810436) (lf 3178821) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3288703017) (lf 131956025983066) (lf 3288703017) (lf 3288703017)) (lf 7315497035) (lf 131407546245323)) (node (node (lf 2214830107) (lf 3309933) (lf 2214830107) (lf 2214830107)) (lf 466985) (lf 6107586579) (lf 7449960527)) (node (node (lf 15235080355) (lf 15704563818) (lf 15235080355) (lf 15235080355)) (lf 103916399665325) (lf 68725718556749) (lf 68726792364093))))) (node (node (node (node (node (lf 548883) (lf 141304224653533) (lf 548883) (lf 548883)) (node (lf 29139809902627) (lf 16912449541) (lf 29139809902627) (lf 29139809902627)) (lf 139100905971885) (lf 14832853197)) (node (node (lf 647199) (lf 3195163) (lf 647199) (lf 647199)) (node (lf 58827831894059) (lf 119856968712216) (lf 58827831894059) (lf 58827831894059)) (lf 47834058006599) (lf 1876069)) (node (node (lf 47830433718291) (lf 3227975) (lf 47830433718291) (lf 47830433718291)) (node (lf 97318524526761) (lf 136354743648356) (lf 97318524526761) (lf 97318524526761)) (lf 7315497029) (lf 131407411765419)) (node (node (lf 4093911069) (lf 3441009) (lf 4093911069) (lf 4093911069)) (lf 8120639513) (lf 46734814781461) (lf 132507192090799))) (node (node (node (lf 303109) (lf 17249050873) (lf 303109) (lf 303109)) (node (lf 99517413531813) (lf 14227767303) (lf 99517413531813) (lf 99517413531813)) (lf 1441184869865881632) (lf 1826911)) (node (node (lf 663569) (lf 3457321) (lf 663569) (lf 663569)) (node (lf 1417261) (lf 138549740404776) (lf 1417261) (lf 1417261)) (lf 40136939708425) (lf 128108474179749)) (node (node (lf 18143619768341) (lf 3342673) (lf 18143619768341) (lf 18143619768341)) (lf 3959840803) (lf 5436465223) (lf 68726792478765)) (node (node (lf 1302559) (lf 3539321) (lf 1302559) (lf 1302559)) (lf 136351858458792) (lf 47834326425623) (lf 132507192107185))) (node (node (node (lf 40134926082057) (lf 3547567) (lf 40134926082057) (lf 40134926082057)) (node (lf 319523) (lf 10200743953) (lf 319523) (lf 319523)) (lf 1017924579749298371) (lf 14967087313)) (node (node (lf 10403094675) (lf 3473717) (lf 10403094675) (lf 10403094675)) (node (lf 12685025453) (lf 128655343566906) (lf 12685025453) (lf 12685025453)) (lf 1044945627757707400) (lf 132506789388489)) (node (node (lf 6789122479188201341064) (lf 3440987) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11363446580124630417428) (lf 14966972615) (lf 130307900350637)) (node (node (lf 14966579351) (lf 3539327) (lf 14966579351) (lf 14966579351)) (lf 105015911276715) (lf 52233044189259) (lf 9445818463007429755056))) (node (node (node (lf 630829) (lf 3326223) (lf 630829) (lf 630829)) (node (lf 128104447402121) (lf 15301640209) (lf 128104447402121) (lf 128104447402121)) (lf 125907571876035) (lf 1859683)) (node (node (lf 86321931657363) (lf 3375425) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040468655) (lf 131955623329876) (lf 16040468655) (lf 16040468655)) (lf 129207314784459) (lf 61030211084363)) (node (node (lf 102814874558611) (lf 3424615) (lf 102814874558611) (lf 102814874558611)) (lf 3422871575) (lf 16174948557) (lf 1957999)) (node (node (lf 2886000675) (lf 13422362629) (lf 2886000675) (lf 2886000675)) (lf 68723570860085) (lf 122060556427466) (lf 25233924152)))) (node (node (node (node (lf 1335429) (lf 140754468831420) (lf 1335429) (lf 1335429)) (node (lf 55528357437477) (lf 1105937) (lf 55528357437477) (lf 55528357437477)) (lf 1135011022429913244) (lf 139103053766869)) (node (node (lf 1695889) (lf 3522847) (lf 1695889) (lf 1695889)) (node (lf 102816082665643) (lf 136349643374616) (lf 102816082665643) (lf 102816082665643)) (lf 5839052867) (lf 59930162274341)) (node (node (lf 2080563219) (lf 3424585) (lf 2080563219) (lf 2080563219)) (node (lf 797232803100295312) (lf 138554169589866) (lf 797232803100295312) (lf 797232803100295312)) (lf 13758980293) (lf 1071986469458493610)) (node (node (lf 6241624093) (lf 3391859) (lf 6241624093) (lf 6241624093)) (lf 31339638497305) (lf 12544200348022960848916) (lf 131407344681134))) (node (node (node (lf 1351813) (lf 3162371) (lf 1351813) (lf 1351813)) (node (lf 6641602578041397330052) (lf 14630469639) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 5570601027) (lf 6376087583)) (node (node (lf 1712273) (lf 3244331) (lf 1712273) (lf 1712273)) (node (lf 7315234859) (lf 117659824472116) (lf 7315234859) (lf 7315234859)) (lf 12101424440460528091144) (lf 1044961022799544484)) (node (node (lf 10330320810210796666888) (lf 3424597) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12148170899) (lf 6375989323) (lf 68727060930637)) (node (node (lf 2080595991) (lf 3391869) (lf 2080595991) (lf 2080595991)) (lf 33539064487963) (lf 1540278906820018198) (lf 141303419347177))) (node (node (node (lf 110512261243017) (lf 3227913) (lf 110512261243017) (lf 110512261243017)) (node (lf 95668787273862) (lf 12080021521) (lf 95668787273862) (lf 95668787273862)) (lf 46734412128323) (lf 14966988961)) (node (node (lf 12013756563) (lf 3408183) (lf 12013756563) (lf 12013756563)) (node (lf 15906349229) (lf 116561655005256) (lf 15906349229) (lf 15906349229)) (lf 58829979623499) (lf 128108474212521)) (node (node (lf 828750302635262088) (lf 3162463) (lf 828750302635262088) (lf 828750302635262088)) (lf 103915996995733) (lf 1712209) (lf 132507057823949)) (node (node (lf 2214846489) (lf 139269) (lf 2214846489) (lf 2214846489)) (lf 855787295844221098) (lf 51133398212635) (lf 203416228479026))) (node (node (node (lf 1679505) (lf 3277077) (lf 1679505) (lf 1679505)) (node (lf 128104447385737) (lf 16107044881) (lf 128104447385737) (lf 128104447385737)) (lf 117111747322053) (lf 6778806307)) (node (node (lf 117108525670547) (lf 3522881) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226791) (lf 125358687682646) (lf 12819226791) (lf 12819226791)) (lf 129207314768067) (lf 59930564976683)) (node (node (lf 120407194820755) (lf 3359083) (lf 120407194820755) (lf 120407194820755)) (lf 170428060712982) (lf 6107603027) (lf 925807)) (node (node (lf 6644129827) (lf 14362001413) (lf 6644129827) (lf 6644129827)) (lf 4094074909) (lf 122060489179290) (lf 141303956185273)))) (node (node (node (node (lf 1597575) (lf 1153060608667254972) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 11274616839) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12819316894) (lf 14832804045)) (node (node (lf 1433759) (lf 3178789) (lf 1433759) (lf 1433759)) (node (lf 129205167038635) (lf 109962437656616) (lf 129205167038635) (lf 129205167038635)) (lf 118210990497987) (lf 13134568224772871192612)) (node (node (lf 118207768879251) (lf 3162443) (lf 118207768879251) (lf 118207768879251)) (lf 1466419) (lf 14832771277) (lf 62129722712165)) (node (node (lf 14832345243) (lf 3539315) (lf 14832345243) (lf 14832345243)) (lf 8120639529) (lf 120960574849172) (lf 1657386792662171728))) (node (node (node (lf 188423) (lf 3227907) (lf 188423) (lf 188423)) (node (lf 8412526040113757855876) (lf 15704342535) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 6644392003) (lf 14967070935)) (node (node (lf 3422724115) (lf 3178801) (lf 3422724115) (lf 3422724115)) (node (lf 4094009381) (lf 131953475846196) (lf 4094009381) (lf 4094009381)) (lf 114912455614661) (lf 6644359207)) (node (node (lf 10330428900450345582600) (lf 3359063) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1482805) (lf 7449862223) (lf 110016382146554406048989228)) (node (node (lf 10805829787) (lf 3506557) (lf 10805829787) (lf 10805829787)) (lf 11584825526706189451290) (lf 135804116066455) (lf 141303419314385))) (node (node (node (lf 237585) (lf 3260685) (lf 237585) (lf 237585)) (node (lf 26940786663433) (lf 13422362641) (lf 26940786663433) (lf 26940786663433)) (lf 55530505183301) (lf 17248788641)) (node (node (lf 46730922074131) (lf 3522871) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288719399) (lf 128656283091016) (lf 3288719399) (lf 3288719399)) (lf 12175256455500821782594) (lf 136904835670185)) (node (node (lf 50031738724379) (lf 3375461) (lf 50031738724379) (lf 50031738724379)) (lf 103915996881045) (lf 12396576851988690042896) (lf 139104127590605)) (node (node (lf 10805829785) (lf 10200743941) (lf 10805829785) (lf 10805829785)) (lf 855786745484361882) (lf 12765570287955625001034) (lf 16510632114))) (node (node (node (lf 1417373) (lf 3277079) (lf 1417373) (lf 1417373)) (node (lf 6789194545579406164104) (lf 16912449553) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 7822338331541218279556) (lf 7181459523)) (node (node (lf 117110136316053) (lf 3424579) (lf 117110136316053) (lf 117110136316053)) (node (lf 1450033) (lf 138552827412566) (lf 1450033) (lf 1450033)) (lf 5436448843) (lf 13355938164705535279146)) (node (node (lf 981871590655615122) (lf 3178861) (lf 981871590655615122) (lf 981871590655615122)) (lf 3825639465) (lf 5839151171) (lf 7584210991)) (node (node (lf 15235063971) (lf 15301640197) (lf 15235063971) (lf 15235063971)) (lf 68723570810925) (lf 51133398294557) (lf 136905708339384)))) (node (node (node (node (lf 873787397950718084) (lf 25636487262) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905424130211) (lf 12482723847) (lf 125905424130211) (lf 125905424130211)) (lf 175925887434800) (lf 16980353181)) (node (node (lf 1187857) (lf 3326245) (lf 1187857) (lf 1187857)) (node (lf 129205167022243) (lf 125355600674856) (lf 129205167022243) (lf 129205167022243)) (lf 963880284776317062) (lf 128108474425509)) (node (node (lf 963853893275631750) (lf 3342667) (lf 963853893275631750) (lf 963853893275631750)) (lf 3557187603) (lf 15906611405) (lf 68726792478821)) (node (node (lf 12684861589) (lf 3424633) (lf 12684861589) (lf 12684861589)) (lf 136901614280873) (lf 120960574849172) (lf 1657386792527724592))) (node (node (node (lf 1237127) (lf 3416479) (lf 1237127) (lf 1237127)) (node (lf 3154452519) (lf 16643981319) (lf 3154452519) (lf 3154452519)) (lf 15235326147) (lf 14967038111)) (node (node (lf 5570224147) (lf 3309873) (lf 5570224147) (lf 5570224147)) (node (lf 11611234469) (lf 116560715481146) (lf 11611234469) (lf 11611234469)) (lf 128107132035269) (lf 196819158614054)) (node (node (lf 88520954912905) (lf 3490135) (lf 88520954912905) (lf 88520954912905)) (lf 29140480991253) (lf 16040730831) (lf 132507057873101)) (node (node (lf 10671579287) (lf 3408255) (lf 10671579287) (lf 10671579287)) (lf 105016045559963) (lf 135254360244374) (lf 9445818464107210014896))) (node (node (node (lf 368645) (lf 3211535) (lf 368645) (lf 368645)) (node (lf 10920724719606218145800) (lf 14362001425) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 97926681079912863791333380) (lf 140752388325536)) (node (node (lf 46732801155093) (lf 3522875) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449468967) (lf 117661971955796) (lf 7449468967) (lf 7449468967)) (lf 120410416455883) (lf 1117020815994978472)) (node (node (lf 10404368998033204142098) (lf 3506533) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846776247694688404) (lf 132505178595529) (lf 8855504637150434525356)) (node (node (lf 2617548835) (lf 12080021509) (lf 2617548835) (lf 2617548835)) (lf 4094124061) (lf 122610379350219) (lf 3080313))) (node (node (node (lf 253969) (lf 3473689) (lf 253969) (lf 253969)) (node (lf 8560118009301034123400) (lf 102264782405656) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8412670172896167501956) (lf 15369789603)) (node (node (lf 7822230220957683957892) (lf 3227973) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62125695672361) (lf 136354072559706) (lf 62125695672361) (lf 62125695672361)) (lf 5436448837) (lf 131407546245291)) (node (node (lf 1946378261) (lf 3342701) (lf 1946378261) (lf 1946378261)) (lf 466969) (lf 102157552558725185994768402) (lf 7449960495)) (node (node (lf 12013887651) (lf 16107044869) (lf 12013887651) (lf 12013887651)) (lf 103916399665309) (lf 68725718556701) (lf 208915598770268))))))
set_option maxRecDepth 524288 in
private def p2466228 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x26ec48888811246206c40e81370ede1e0431381cd13fe15642dd8663090215a4654494f9352253a5f1cbc9140604240818be3140e0e1c3f1899b109226ec4148c2c92a7254c433c089107a219a5f1c023004a280c1c387e3134a21144408137039a268c4218911133a20fc4d7899b109226ec3fd89ef00c2017c4e78029105a1e445f7881d0c4e14dc2dd848113921de442e8831124625dc2ac84ad13ce15a432e8be30be21cdc3ff4bc9821a2f2266fc3e7076533764b189bd1215336e3ea870c991305cc2f74c87998627da5e4c37f179130c63e6858c9793040c4f78c310fb216f42df8627090200a40118bc90fe21b5c4ed8243190d30c64f78103191227ac3ec8c3119b324ac659c849137630ba644c9ef0fb2040c4e585bd0b7e151c65986491911335e21d849c9967189c0148027103a26ec4248957104e20ac3248a0713fe16542398cb299ab32bc6614cd382e60f5a668c74f00f922a642388a8914b26844524ccf97d2255a666c7811031332e4dd884912ae1a52664cc011745331e466884911420972662c7151001330e014802717b5330623986aa997f1d3c3e34c938ea6324a65ecb27118932ee593892e99731dbc65bc6690d7532d633486be996727dc3948698996319a43b786bc995f32544514cad903632ae59d89ba995312b44f34ca785de0272652cb5f1375328e4748420994332744744c9f908a26943f14c9d9362230a64dc6271933303c40c4c31986227cc64bc6370b7932564d8895899271d5403e4c9192aa22025e4c81d13ce2f244e24c8f8fb216f2646cbbf1035321e3fa87f10da2321c6164c8b8da21fc2644c49d08761652643c027004626ec4e0884910822284468825d06d2276c18c839f13bd32163bc86c2990711bc2ca4c81919a26f44734c7f9082267a442c9a9110931f64cf89a111d531ee3b7881a98f31b4c12189da98ef23ac63ac841133e1f82639c6d717ed31c60e4841898df17c4636c3d9102131ae19583d098d302240af885f110f26ac4434c678e522e82632c8491376318e3b7881898c31f8c62fcbeb103931762d585351031316e3ba881898b310041e84c57937621244c1879898a3009c01283f1069623044618c5111893156453841f108623b2629c029004a312a628c849107e21044dd88e91366206c20f87931001313e11586cf0d59313623a807c989715b42c64c4987c2200a623c843114d31163e788c1137a2632621c6370bd131062348594987f1d6403e4c3d908e24d261dc7e5100630e64ce8c37936226ba61ac83f135e200a619cb89137530c60148025176d30be4158c2d90361dbc4ff4c2b967e2302614c83f12c924364f389f70cd22432613c6270b792f2e5e5825c9393273c4e487e3133621244dd881d103614dc60a4c258b7a308e313881c98432f544664c1f976a0d0a60ec849183726ec40d4c198c0a17a260bc85f182b1e0c04448cb908e232a609c92d107e30464ce87e2981f2fac3f14c0d8fca26744d888c3068d302e2c68c09908a24ca603c8270fe92436014802700461a544ac883f121a30162588c03890216fa600c58d17ff25744c5893097fb24cc5fdc95511912fe64d8892c97ef0e7c3fb4bf596de231a5f9c78110352fc63b78bef8fce2fb640d8beb93362fa64de89ba97c719a45f14be78d762f965d3899a97c700a4013869517c32e0c3f24bdf933e26844c34bdd89121aea5edc6690d292f66488898b13452f5e1d888d9909223625eac84917a7266c3f24bd186362f3e0138025068d2f2e453884317952f3623984ca9797268c3f24bc98962244e4228912978f1d0c4074bc5892216ac29b86ba9787208c5e0c93b177f26844e04bbd90c2241e4cc8906977719c43e74bb989021aea5dbc56f0b192ed63f28b819702230a5d9c56f13d52ec641587f0975f222c458c98111612eb618d83e706852eae18c837704860d1c5d4c6bf11822e9e4de8962974b1f4c2cc859b06b6068c28d807c9747116434a4ba18cd21a4a5cfc56f0f9d2e1e2888b86973b0c644dd89c11092210446088e711a20d14210812706d52e6e16a828a97331abc356851d0ea201f25cbc6af0d5a147423b4b95853e1c4a5c9c66b0e2e1bd25c8c66b0e3e1bca5c7c9ad12df26f44b74b8d8a260b0c03e4b8b8a2617b25c4c9bd11412e1e289880c970b0f0c2f44b8392b22e064d8899c96ff044c0888b2e96fb0da435e8b7b91a62de64c5896896ef034c2c54b7587a207242f44b7382e617a25b8c69116df210c4ae4b6d821a0daa5b5c24306d12da606f8b678b5a162c5b2cb5f126d2d8e41f88c306892d8641f892d0b152d7e424892a96bb1ac435586cd045d2d0e005821316852d6e309807c96b3101459b4b5786620ccc00f4b558e1a1c4c167851300f92d4e177820296a3217c41ac069106a214a5a7c7690d792d36417800a96971a04277871096931a04341801e968f03845a2c00b168701a441789a910a12d063f2836913362cfe4de88cc96732ce442e4b3d926e2cee424899b0fbd2ce64d48922966f1d2c3a4807c966b1ca4599c3f110012cc624a84e9088d2cbe1238249165b002c04488331356217a595c85f01112ca63ff8b27908226ca592c7cf0fc226344de899a964710fc21e870a964303c42cd4b1f843a0d7258ec0f70b352c6e1c087e2963308ac3574b1781f203dc03e837f1491) (ReplayFast.packedGroup 6 0x29b26f5c76f14e137a61c08de78c4e31826f2c849137620726f1c3db0765378649f895511a935ae6b58369131e26c44674ddf86323776424898d0f9d375600c801b0d09373649c89b1131d2d9e2b6848b08b22d962d58b650b11211652e8a610ada189c2f880af01522d9c4228a751b9a1f8c4cd899d109220fc49b892d0b5616242408449098a122c52c4dcd815602a41b98399029a2922422c64914ba02a45b380ab108a053452487f514c215b431385f1011e022c3e986451b76182449b8a79109224ac4d68db51baa30f61ec8802908b2d9c5308a5d0c4e17c405580a906e621145288dcd149205241d180d3149a0c64121836911ae30f46da4ceb99d636d26e6c84514a215b46e64dd984222f6a422c3730ada0e841cf8a49149a04342d6893f108a23546b6c24306dd35463628a7104862da6181825e96cf040c52e8a610ada189c2f880ab015237645288b6914ea16b45b3893701a6037c4248a49133635425b4ca5d0be2189c6ec8a51020629842b68d6d16d229226b6ca5102062974530856d015602a40458a1102460c64062814f06e60e8c5268d6d11aa211449f85ac9bb302ac054808b142237646ee8a7502420e840a74ddd820629842b680ab0152022c50885ad126e21244cd81211aa335440a74ddb87361f926ecc10314c2034c5b3c56d16cd375e617899a9bab034c06f835b14a1374e2b68dba9ba30c641a24dcf8b5a327e64f893e9b9b037c6da8dcb9256043442489370b5936fe6df83449b930c0c3cc4dc788b216226e2c7670f81370e1ec83429b8315b42c44dbf985e23026dec76b103136ee08685ac9b73343c5d14db7873e1fca6dac56d0b1536ce68786929b631f9c5c186929b5f15b45924dad8c1220426d5c7e3133621244dd8da98ef220626d3c66b0d25369627985ee9b470e643f24da18032006c6cfc6850fad36764e388ef8842211e42388ee9b37090c35e4d998ef21aea6cbc32116d536565938d709b270c641b44b5f8ade2e7c2c68b5f131936460868d8f86420daa6c6c2550f312c9e593895a9b170da412a841e9b13115c3484d878c4e179a6c2c8291019360e41488169b0312046bfc2430d7d35f62b88573168935ee33587211af3116c3484d77919a26f443c4d7581a60d726b9c48b0b5d35c638f88009adf28344e8809f01ae03745a24d6d84860db26b5c3210f9d35a63358d678e2e1a42419c9ab10652d465a88088916b04342d7483d916a135c41e891e9acb0c641b54d638fbe35864cd8d5f909226ec6aec7791035356e3bc86bc9897037c6254b3b9676258a6acc3db0841355e50689d1013e0da41b781e3064a04245964d55871a0c6c1ed83429aa721440344d5186e61f926a7c3f1071a30ea6a6c3d91a97341c4014d4998721f8a594cb29133d351e3ef8a749a8b15b406f858a9a8711643484d4187261f8a69fc31f10612d366008690906320c45a64d3d891616aa69dc71f0ffd34e669c89a4936f26dc69ccc090b1534de1f888029a6b037c1a24d3388b21a44698cb2912b534be3ff8d079a0e26ba696c4590d222ffc2c44d2b850a0a242ec85d702ae056c26a84cf1689245e4d48916881f10f4287847c881b103c03b840c9a53204440786231925349e4018d25983a26b265fc567197d348e066811c9a43146428a86aa9a3f147c03e861f0ec5347628d84769a37146c23e4d19871e33d6023813696b718545ad48c399ea230a68bc225003d34561c687e2981b0dec6064d138f8e344617387bc9a1334244f54d0f9a0e2562686c24b04f934266848c529a171634684c92d1a0f20fc682c99d0fbd340e63f87de9223262c4884d018e2a1aaa67fc651029933f6239859e99f727ec38f89f699ef2fe44ce4c51859601f25d2c76f19c124361d087f490870e843f943659406210c4868cf719f21f644f78365174a277c1bb89db0d9a1b5c6284ba58fb22e944f74cf986e61fd267bc3730ff124364218375121933663ff895d97d226b2486ca0313be24343ec87e912b924364ef8843140624341b987f706ca0df44ed86cd18e631464fb89e70cd2122c6618ce90d7d30b63b78c1c921b27bc501884306e6277c3fb810306fa276c3668c731219257666c89ee9087280c6288c2d13be01844eb8027004a33dc18c83471186231c41f8843114625743fc8cc313ee1b3467789da99ef009c01283a313b60c641a388c3107e228c6774c51940630b44ef88271056281c62889fe99eb26c44514cf3937a255a677c027004633ba678cbc10b5524ee4d0893a99d72d942d54c2f937a24da616cceb185e2e9603089d707421fe43fa8ba513d6314c49589311092210c4dd895d19aa30b2617cceb185e336603089d707421fdc5d289eb19b2314a677c24304b92e963e989d1004203dc5d2835b05960d72676c30304c133ae4f787d900c2275c1d087f5185e1fda674cba712ad33563628c869967257463cc81b1086270a617c027004630bc4ed8c7913fe0c0c1308cb3114131e6013802318f21b1412e8cd513ed30be36689f71986333c6174ce78fa2339611586c90d5923864d588e080c304340304ce38ce2338624586ba995319ec3eb4c0d804e009418c8c0c97c708ac3648bc98cf61cec35649c98b260d7a030c1031792280c0848be3070e27bc03089cf0052009401187e31392266c4d189a510ba212442188451062)) (q (ReplayFast.packedGroup 6 0x1afc24e824313192d5e3eb870b0e1a13bc0ff8b569d53199c35d4da58036032c6d24ea78e120f5a752c0cf02e93a8e1f883449d4319a43948d429d3f1d9c3864e9d9382206a743c6671829348e0458a11023a348c06583d090a314c405780ab00d601bc42886250cc620a473c8e8714e1214630c88509d372de449e4bd597aa258a74ccbeb10313a5e1c08c609d2b0cd43eb4e8b815e02b43b387c30e7a39663bc8a6c9c4b19a43b78bbf8f9e20645df89909a2f293436b84c89103207468b89c090a322045348a650a6202bc05585f114f2198c4288e4f14e21ca43ff89b31342259c72c8a751c4a29843ec85b9090232e272cc88114d214c405780ab0cc621447278a7114f217c43948d2e9c9f20ac1c08a7490a314c405780ab0cc6299444085f110a229847128a751c673a2c3f04e2594f229a44158a710e5218a471248518a6202bc055866314f2220453485f110a229d441587d914e216e439484811bdb1ffc4d98d179342259c65c4c158ede1aea428c88114d229e42f88a65141a027c4e887e1133a267c4d889a1135e27043ff88030e6a1ccc1fa806910a226a442e881b103a14dc3178c14914f352462448819cf601ac037862514f238cc29885f11c9e29d44408a511c623912440ca750be214c453c80af0152275450888810fa21f4c71887e1133a268c4d8898b135e229c3ff88030e2a0f646f68a5908e613142cd86b1092e03c468b4ded8a6237b472c859301ee1ac4524820504562934121804704b939662cd86a706bd37b64ea8a111d2a1aac35685bb08da08141158225149a007c121811704ba011c5244bcd933a267c4d889a1135e27043ff8d5d10361c546f6488194ea02bc055866314f2284404785b90b7a040c4168381110212743638bcc9103110c21d84970b36296406980f714921f844ce89a5136225544d788810ffe04cc38a80471cb21aaa727c0af0156198c41587d91c9d3a56508808f179a335c3554e4f94e23a4c52a8e4f1d2229c2749cc491d2330b44d64e8f9a0e3122746c6cb179938ce5308a650c5215d473d8a790be220744df89b1128a17640a88e329cf714c405780ab1cf639cc5384e8b8c52317a744c9c1103939ee73d8e8794ea3a163ef8e83933e26844e08c7a979b02bc0548bcc9d0312042d54e7f86061e7273ec9c30f3a26264c589889cf714c405780ab1cf3209c3314b5796ae0a8267bc7df19ee162273bc32f0fad39d6278871099831b1c6604e739052198a5fdc3970fce268c4c589691b3524ce4998bfb0689217e3b5881a90a7022442f89ab0602214c0344e718c522d9a737c48b196d39b63b7848b1cd733c440c4e69821a0dfc6dd8de106d5399e59f892a9ccb0f644074e638f960da2730c36b16fe0da2430c86101112f9e5f387de9cbf122c72ec5ab127a396e4c589690d7539663648a4c9caf1d9c3e14e558ef23832729cc3306d539460458a1101ee03c408e4e4f9c9234dc5368a511c9b19ec725c32b0fad392638c87fe9c8f006c0b98da4971f2e3c37a4e459a9234da721c4ef16960f342f74e238e521a4270fc0ab01520e847174b8987ce200a594c99d107f20fc4d78d36931b1b5452648d18e2a389a420c7cf04ba2e244c64531908214c4047808b0c0a1912420c6491082234453a89bb8fb21fd2468c5310c4e38c463048418c92388c53c85310c4e17c41b9884118c229d2424c7e10e522ca2420c7d90fe223442df8481108229a436286cd14e229343b78243103237d43604841903a26ec4e08849108226b44b387ff0e5229c43698a4d1bbf19a46bf48d18fb21fc41b9810311a229a46ef8e1f121a2944720c81d1c7f0fc47164ddf8da229c4394876f0ffe377c71ecba71359234636286cd14e229343b782431032270442088d112ce0db43e586bc9c7726e446583429c731dbc40c8e378f2e38d64dd8983937a260a712ce250ffd38ce046808b083220744dd8849135a200c1ec83f107c229446358a549c6302ac054837306f60e1c5288a491c5f03dc0a74e2d92ba200a715c7ff1c53257440c4e2796521f82712cc651359388e30c853092b325645d04e218ed219c435d4b958d062e5270fc08b142201bc4ea811d0036031423c859a9807040c6014e1d86320d0a70dc3d90e2a203a709c0d31c253866078835e9c2f0e9c07b83aa9c2b21244b18d9a9c2711242cd4e1184222e82707c7d708861272679ccf311991c1638283d69c1b32ac40c4e0b815e02b43e288070f8138261e88a549c0f259c4208e0593822062701c78d0e15380638a86909bff2e9c4954bbd89262ef40444df981be0d1a6efc6cb0dae29a452688458cd2366a298c84514ba189c2f886490c6e29942b78de914ea1f643fa87f10a6229446fc8a691bbe29341d186d71492296406f84590b2237f6652881c9bbf29a433482111bfa29c43688a591746377c4ab4dfd94d219a43b783191bf7090c3e786bd185330a44c74df98d9a29341b983191bef090c6abc81d1aa30da4619c9c1125b2684468453186e624341cf8a49149a14c453486cb0d8a296453880470ede354461988228a63090c2b786691bee29c43688a5908b2011c2c4892b125a26f441f88cd1286258c45185d70d7a1afc12e85310f0612146ab4df78ede207c35e8df5938237ce4d089669be308441a18bf5174537be06f8d399a721f926f6c7670e16) (ReplayFast.packedGroup 6 0xc468e4d1b8062346a251c0430945127e021849e8943010c250449d8086127223dc03108f5015601e80548ad702bc2b540fb805a03ea07ec02d01f903fe01680fe861f02b41874313815a0c4a18ac0ad0629076e05581da80a300f40284053807a014a5cdc2a91735047601f811c824300fc090411f807e047a127c041049d048e01f812288ef00c423b4101805a0402188c0ad062108de0178236849b010412642518082094223ec03108f911e6018847888ff00c423f4235805e08d2118c02f046108ce0178232845f00bc1174f27805a3c9a75cc50f1d71103e018840e9ef31b343fb482f8cd219cc33a800b042e20bc4d488969eef1f2c19182150d253dd615e83109ee701ec2094bbb9c6a206a4c7c9b1131e2eea7b8c54b0a7a1f127b7c7bf0a7e1f1a7b6c04f09913dae276854c9ed30de45b64975931625d27adcf5b0fc53d9e313865c9ecb013c0a74f638e0217b27b0c343118b26844624f5f8c522b824b8c9b112e13d7614782f49eb726bc4ce4f5983860f427abc57515bd3d5639f874100f93d4e59b880e9ea30a5c1e7485d90ba02227a7c2c305453bde2458ef69e9b146c3584461896612d421584609e970fe44014f4985be0da27a3c18d06892166034895110b13d1631485750b553d0e3e486909e831c644004f3f8f7e14643e24f3d863204341bc836d1bc216c279dcdbd1e7325747244f378ede2b9a79ac66915c520ce419800a99b7336c1e748ff933223fa799c2d706d13cc61ec83ce9e5f034c1a24f2d8f9a36ea795c6d70ff13ca638b8ae49e4f031c0c980fe9e4b07ec0fc83ce9e47013c0a64f21821a2a0a78fcbc11b753c7602784ca9e37257440049af936226bc4004f19857e0f3a78bc2470cea1af259ccb3901113c5614f83ce9e27189c7064f11892e16fa787c62710313c3619583ce9e171f643fb4f0988ce1aaa783c4970b713c1634987990d7a081417b823904ed3bfe3ec8efe9e0717c47244ef79dee1aea780c6cd0fe5260e394880092c7260c4b14eff8dae1fda77ec4eb088d3bee3388ae49df315d45704ef78f9216ba77ac79910023bce61b89849de311c43554eef87ae0f3c0ca8b5499a31c54386475d8ea233423adc75b00f61d72481c9a91205259e4d089670d793bb619083b29dd701e403b875e9dd3183c4088ee78bd2179c1678195170e01f2772c1c5082f07242de4415882e025c20a4ee389161f7c6eb85b09dc318cc40e4e379c6e206a76fc7cb1c12206a76ec6c1191b32344b34edb8c46188403e4ed98c3a187c03e4ed78a4e16aa76ac07900f6102a769c7e117ca1afa768c35d06b2067c07e4ecf87c22b1a5cbcb971d9b00c43574d2d8cd234b2765c37d1d930c841b44ec78da636da762c98f0f9d2df63388b7c9d87087c3564ec18d8a1fc2653c041194d3afe01680310b353af63ec8c8a973f1b143594b7188b22dc45cf4ebb84223aec7084caf995e0972614c48b0f9e30a435d485d935221725b8cb7113253aee5fa83429d7310f42794eb78d7633a43484eb5805a067c6494dcd8f9e37342d54eb3805a00c42ce495993622562758c31b06852ffe2c48bff0d293abe1028ba092b739ec4ad479f86061e7a756ca551d5717c46244e238c0a214260dc6691c4525a612186c092b721443028a790a6202bc0558a5d0cc623342d080af0152284404785f1105629c460d8a591d5629a4334872912d21ffc24089b3098a2684224895b0d213aae36584cb0992119c2514c1b94e21dbc466856d0be2122c4b48a69183626f449589ad0b1239243ff8d3718921124536871514a2295433d86ab06563a2e3f487d6926f26f449b85ae9cb71ca422c8e0f8ffe32ec2c4492f934224ba705c9a112b531e663c8974919b214430488cc90fb268443e4e099cb6270a6f6c2111755348e38485ee919b14c453088cd14ea1f642de810314f202bc05585f10cc620ac5388c2114a237ac40d89bf136226bc72487ff189229b43948a551c9a29a2610c3191a6e0dd44cf49698e5237b2487c9a1121d233653088cd12d12d5e3b3881a969302bc055866292d30e044b4498d8ce21de46cd496992d2040c53c808d01162d2420c8d490fa61f4442885f1100631241ec898d14a92d2629885bc92d329e47428a710a62023404585f112d210641c085bd0b7235241c08b4914aa200c69b83d914a2348c1958b57179b30841b74b57815a02a4508808f0472090c526839d04fe1b547074b4998920c844cfc9b3125a0daa4c6c3d10bc62f343f049698fa61f4453c8851011a022c2f8841907021f8c4ce8bcd1362178c4d7880318920f6470448cd9d0a29c4428808d0116183c52e89690fa21f4c1c087e3133a267c4cd89b1134226f446d898f1382233420c8d5d14da1cf44c6880b16920dac40d831906421d9c5288a550e16178c62c4b4990a2283404f89d110361d9c3c0870b0e1a178c14183d114aa0c841dc881d06d206c405d86b5165e15c43e7496994c23a1453888510a6225a42e08103011a022c03689d514222634405880708320e043f1899f133626844de89c1119a357440d836b14da1d9c1908b5714aa2d2408b8d22931b3a2c65648d791e2235a4b4ce8514e225a43b38cac92d312044288e0b0fbe268c4cf898b134225a44e0898d100e1d347458cb714d12636240808d00da2754508808f1aba29b45ab86670d02))) (q (q (ReplayFast.packedGroup 6 0x4154146506381b21632830d04b14c1417e18d83db1d752ebe0af8baf051941764fc87430e9a27f43b58a00a0b72c143b58b02a0b311642c850578d961fc282ac57120a719dc47a505199420d12827c683209b0a54386504b8ada16b2824c10d14f5411e2b688f4a08b0c6c1f2904381c20d12820c0170026010281fc6f509fa1be281ec67b0e8e1ac281dc047096940e61088bb51d6140de1088698a06b2704819cfb718e940c63b78b1298d30b746344ee790223b9c406502f8a863ae2774c60f102220341678eb31dd240b40cf807d170e17b40638f96a05b183c2cc502b88b22aaa814c6711bb9409e46f89c6a04b11242c6502387220f8e18d83e28b0f0d1c3e485870d2940866158a14a03f15c42b98830a03b189c80dc103191d40668058929202f15f441b5015872e3182809c73900d225fa808c7d90fe1403e1088e12a01b1da46e44e13992a327434a8e13068d402e33b90098af624a2803c241047a2cb2802c6af0d560b341175003954a3fcc58850018606107a7fdcffb0b310f8e1f18fff841a0d0a7fec9171aa53fee2ca80d30d460d141ec88169ff3211c4e34ff78ce2397a7fac6c50d593fce1818389083d3fc643688889fdf0dd41a24fed8ce21de45df4feb8ef22bc27f4c9291a09362e18d881d1382271c462892d108e0e241ed8d8b1d613f9e3388b029fcb1de45814fe39702345241cc0e5107221ba7f0c9c11fbf0c8447a4fdd82b62d127edc319125129965328017002600544a44fd9860626f27ebc6691bb93f564608a149f8b0c6c3348fc49fa70c6c4944fd18e4626aa43ac87510c13f3e4df881c9f9b24a44df4fcb970e111c28e851b10193f2638a880c9f8f19a447a4fc58f9e232c50a4fc386363ef27e0c45b0b1121163f189a316f221127dfc83712353ef633489289f77221c5954fb98fc23ede1c2837b152528561ed8a149f6b0a443874fb38a7a151c2644fb19f3e110c2df4faf853e3bba7d6c387070a29ea7d5c39b008e09827d4c75d00fa11d43584fa785da0bc41014fa5853e3d543864fa39eaa1c2a7d0c09b0a861c4c4ea82a09f3f010c01f85be9f3b071c0904f9b8a8e128a6adc6711ab53e663b486f29f2f070c0ba4f958cd21c7c3484f938cd61a427bbcf7716161c7c5824ecd805e3b327c8c0970f193e3e017802d06b93e363418f8b865a1f5a7c4c7a90f5e1c2a7c3c6810fad3e160e381229f070cb43eb81f706b1015605480549f030df41bf8a7a9eef1c643948b029eeb05d42f64ec5821a2a1a640c6810d06007a522c59b03421652520c43d08d228b2510c019065e288251ecb890ffe1ca45594a39997a200251ac07902e928c6017802d06c128b638589d50ec928a635889cb83e6272a512c211175928860788a1d86ba0d6c1658230943313bc27385df08f2165250ac31b071228461088342941f0df420f4a0989de111a4fac6cb0fed275638582c30e25272e15f822e937b0c841be824306d2320420f49b1964619ec23a84f10e1526ae1078ba093530c647bb401f9402007a4d0c9f1134126664f68998932f28244cb4995940a26524c9c9fd132526464f48990931727844c5498193b226024bcc9f912f125564ee895492a327944a8494993ea25224a2c9d51289250e4e98942807b00ac01e4033939a00ca472c02111c902761708f7480ab00ac02a405180560142029c02b00a5012e050804a80930284024404d81420132025c0350095012601a8048809b00d40264017802e027200ac0150139004e009809c803f28f400f49a1945a007a4ccca29003d265e522801e932b290400f49939472007a4c8ca25003d262e50e801e9303285400f4979946a007a4aaca19003d2546510801e929328c400f49459422007a4a1ca0f003d024e049801e8123024400f40438086007a020c041003d00f601e801e806700cc00f48e59396007a04ac095003d00fe01f801e80d32394034489f91ca227a044c9510111002e4a8800a923b254448e48579302215a41dc981107520e64c08838917b260445e4837933220da44dc999113521d64cc887490db2664436484f9332213a49fc9ab12f124664d58918915b26ac456489993562262435c9ab10d522ae4d488aa90e326a443848f5934223d2446c9a1111924a64d88ec4911f26c444749219362251246dc9b111b5218e4de886291e326f44a141b591e206d246fc8f111bd220e478888290cb2554432485b92aa216a47dc955129123e64aa893e8873262c21c47cf932e1f3a47bc9950f9d23d64c887ce91e7264c3e7457f925215fa285c9210a1510e647c8438911f23d421c488d91ee10e2432c8fb0871218e4798438836b223c0da485b911a06d2044c8650111215e431808880d3216c034485590aa01a241dc85700d1002e41d800a907320e40054837906e002a7bfc66b16e12e761bc8b9c9d6f19a475b4b7f806e2dfa597c039165d36860678da0962f00b458b482f804e20ba769c6691da53df63b48ce2990b19c46424f2b87463caa791c3a31e4531661958c58822b00dc08a4305814a0c120e9c0a303a5039601280e48433009c10c4215804e085210bc027042d124e01d849288bf00a422f445d805211722abc0a70aad012e011804a8093008c0244559814e1562026c0230099038e01280e29ef71b2c7854ee58fb23b927bac0ad1ee9335e0218cd69a3b) (ReplayFast.packedGroup 6 0xf9c18d88d917d20ecc8ba8bf30362425a894c3b10dd2206a7fdc28d05a61e32741c8df13711bc674186f1154e2a8c7fd9128a1cb302447b4ffb8c4e209c50b8a4b06360eb48c883db06ea2a74316862f0c522a6c7fd8a990ade46544608c9d11b22fa46ee88e9076245d440d81ef083e2cac3b5830121c946561ed8a1714960c6c1a2904501be03648ca892d10ea0dac40d8115138e21dc423885705f6107a8cac8eb138210848ba90f29a6b0e2c69a512987b60c6c40e89bf11b60ecc4e38847138224b44628375068a108489480d302fe02d40d491691532037c0e9889110e204541b5512987b60c6c40e89bf11b60ecc1d889c1118a285c1a28eb101a602d41559169153215b441788f49b1715b454c46f19d060c6c6c586f1148629dc58983db071244a24dec5390ad51bc637883891379464e64e88e922a93f5e2b78fd69ff7209c30c9169191e3fec09c865e9ff7209c30c9169191e197c062819901f526f68aa8c2d11cd1bc61c483db14de28ec413862706360eb48c88afd0c5a18bc3148af3137a230464e88d917d223a41d883b31036107c2e982dd05fa377459586f103de43924dec8270fb21fc41c483db14de27fc51d831b142a3ac41a28b05040e3fec573856f01b226f412182f91d922cac46788330ce624a28c8c6090cbe2034408819b231f0b3c205518d8b32166c30b918b8972462621d8478a30f18142cc495392a618d28c2cfcd103545661c491589ff718647fd514d9be624ec8a651838c2e11e28c0cbfd0b193a0e7418aa5154645fe7db8bf0a2fb248c2ab517b9ad2333c6de517981a61632741c38906363a0a894d12922a945de5b788f2a22f029c88b51758eee206a61fc757187d45ce22c8d68a2e30664332516b88aa12aa5a4d16b169145be016803113da45b630c859ea2d702ac05785310cc945a630c8598a2cf18644085165807600dc2d751638ade263a8b0c6090c6e197a8afc55700d2249a8adc5dd0bae056c0ab85f31689455e1c8913e9d07455c741915aa2bb17cc2c4515b87120c6c5888a3b13fe29bc1ed87e1133a266c64e88db17d20f8c6aa834507660ec45f9881b040e06c405a817f05ba022442b8b2b106622cc445828d2016057a8abc38922ae45668aa8ff91039455e80a8b10a007139c2b54e839d061f8451f8a7320060f6c894c8eb11d2239c46288db17d20f8c75883b322520ec28aac3db2001454e50a8af8a2a3037c2c6514f8c0a4292801c3db20054536245914b8d761f242d5514987d2451e39888009b1b32c43948d8d1741451673e881aa2870ca41d951418cea08f435e513f8fc63196632899aa27b165489dc43d2273143c23c504d8fa2413289bd0f10b3944d614683b0a267213c42a51318ada34f288ad11509553d3633d8f4d0cf61ac435687a90d8e2c8c23b511f8ade1622241c483223d44be0598114a1e743cc0e9512d911622cc33d8b4b0e22139c8918205069203642c2815f11ea0214856c1ef2159430e18d85f10b9216641d980d3218544ae4628344a137084484d907ca2532fcc40d820703620b74595876b21c9449e28785eca24b30dc46751238d5a1ac43658476997b32f45c44e098f0212247048ccca24311cc2cd511f8aee16aa88ecc9d184d446e61b8c26a2330bfc3988798a22f02943ce5115985e242a889c56d0b5544462458af69fe70f6c7f9510f9f2e17b2886c59921e217a287ad0f50bcd442e39d86aaa2131ac4883c9cb0e214416455828ca2072c343358b06a203155438d8796a1ff1a0c3eb50fd8bb213ec2ee50fb8ef22c3a87cc047096143de0e180d0a1eb070c2f650f390ae2252878c193018e03ea877c1930b3943b646d88e8a1d7090c12f4f4786363d1a634c31b068a0ecc1d880d9036231a2874c74310293d1e1f28f46a1cf142441a50e5915a0a32871c4410a821272870c7430d61437e141870ca1bb0fa440082af0761436e1d883b50652057a86cc3211683090c5a050d786fa2a4a86aca510026005c00a898aa1a7083c39a8ba0a1a32fa466650cf986e3122866c95d1039432e0d780bb02bd432624584b2a18f221c0af50c586360f9c5c488010a122f5c85f8183031a0ecc861c3452183231446e50bf8c0220ec4a550bd831a2ed65da8344a17700544aa50b9802a26525ebc31b17ad42de5938800a16b19ec35850b38ef22c32858c0d30b3142be33888f4a15b1bb414650ab804a008c0308132a15311cc35950a7896a295a852c4730b29428e75883e32143081c5a2509f88da165284ec88b02bd15fe00280090afd426e06c8348a12f0c6c1f3885710ba222c84b8b89100217f42ff8d5317af0f8c1578bd71181425e18d89b3135a231446c909707654266378828ca12f0c6c822834501b2057a84ac57301b2162a849ccb121232de4479508f8cd237c262ec63118b9423629a85aa99e318c46788ccc889f21742278b2aa11719ac55a5089956a1dac55b50878206394a842c0dd026d420e3b78ab6a1032044407875916b5113e6a9844f106541fe48c8b2aa0fb19bc3368832a0f715c42b98832a0f3112435750778cf61ab2613c8cf137e0dac40e8103184d41d6427823d00960972839c669174541c62b68fd6a0df0ecc836c1510bd141ae16c82df04b541a621889289027204c2f4906787b205441d9444f8ae2113c2c4487586d63d2443a8114a0cb)) (q (ReplayFast.packedGroup 6 0x1cc03883731f92278419592249f930dcc006800f00220d344cb87d30fea1fdc415801f071227743668ebb9b1a27e21a6c7d3104e1fd4413909310220f6440687151d6627b44f883170022003c0068373069a262c7e486272472252491a89f91b7e27641d18ebb12a936fe2b680df1b7e36ea91ccfc90c4e209c8498811001a003c1a6833507863acc4f6801113160dcc4f8856d07b2203438a831700ea17b431c84f30e7a1d0c00f89f9246e27741d18e69130148de1088303238223ac20f4fc9801a003c413909310220d3419a80111f922e144a44fc986e6003c0068011104e424c408834d13160c5c1ec8eb313da27c491a89f9246e3f244aa52378ada0c5c008800f001a0e8c4c086291cd1424e41389f10fa60044007800d0c3218244f68949246a27e491b89910fe21b4436b801f12aa15b433483170486424a91bc5f113e218644f6800d0022003c3048949246a39c44fc523593da15b43ea80310022003c03a800d005e448c35786cb0d8a1d0c4f4801f13fa122c33887690c5239723cac79504c148ce69e8fbd127148c61218954a45f1afc0859006a45b1ca400f522b9b1a007a5fecbfd0b1148a6008800f001a1b4c3688955211e27a2913c07300e20cac1d09225882228c2911c0e12443116c2298b44a43f0044007800d189225441958d371315487638a872924371ac44fc52199bba26b290bc5430bd948564f0832b12a1369e1098da6a4271d1c3a2807ca423090c339836d022220da907c0f706b5483603c80770ec5482e2d78e9b0d7d482666e84b2a40f090c086848b116a48164a0920391ae0dba900c6d1099547fe2478491165947f6203840900f93146407880d0d5a068c62851fb925647e659f836aa3eb100c20291f4a3ef479c1b551f59db601f428e880c9dd33ba43078811101a100c202851d00f947ce0b585eca3e326cc40051ef8ad213228f6c43b094547ae2b48664a3d326cc7058690a3cf24a446751e58ece1efa8f1c9650d79478616183d4a3bf0dac5b1cb63119d47763e983d107ae0b0420951db87a20b041eb51d98632475e1f88ebaa3ab0f847ec499f821a267a5efc79717be1f828e9c1b70cb9474616d81e70515473e63583d505d63d3a8e6c22b0d59472e33391930d21472618c899f1665471e6e48c95130947161fa81d1084d470e40087ff07ea0fcc280915ea383382c46291bf8d2646f63e583429433461c30290f10bd228642f651bb903e38d46e451b98c32203440882cf237201f428c81bd8cb619940de81daa373067c8b45177a2ee1a428dbc66f063a23d25a1c20b168546d61fb91b38e6a20028d8c66f063a24a26c6c76f10361dbc3348729138226fc4e18e0b1be630dc4c48ba10d22330c6588d8d0ffe200488b82b703be14140c78859113a2ccc10a51af92c61e628d6cb3f1bba0dac1b48673020a46ae0848b2ea3530d145fe858aa34f06fc08e40db87e20e2c4628e0b06960d0c06d80d50f960c7434986950e661cd42268b44989b16642cd81a318992d3e3388b4ea34b1a943538520a347186432d51a1802a005c01f519f8c5a33328ccc575233146768cd85bca0730e4481c519b8b7e151c66b51998c5234f28cac63119993f267e48ebaa32711242ca51558962288a853c0a70142429a896c74d101944a63168818a18b18a457750c38ade176284dc0c501f540d63b38c988de320a440841ef8de2000c0f78aa2a06740641d841ef83de40cc5528c7b0b02276c52583e7063627044df88c5186e236c5c4880122920ec41d985f50bfa17fc38a87290e320a0c54e883b10b22a7c8968aa0a06707bc81a909b206626ca84dca1713b6292c1f3831b171245242fe85ff106a340c46e89c1076645d45f981b11655414e06f8d4117032e041a25035a06a20720f7ca1713b6292c82981eea0330784155828c83df2a644ed8a4b07ce0c6c40e89c1137e231461b88db171220048a483b1076617c40c1872f0e5242fc42c85cd113a23d40f7821721620d22735c775090e39aa6e7c1e5042d0f8e2b68dce80071bc480c83e30712000a84bd09b1655414e8299065937e31ea829c3e7063630dc46d8b89100245248ca83b30e5e2f5e0c190be800741948298bd72186000c473915480072e242ff91490bfa216445983e710021c642fa831b11b22fa484b83b122ea000c1464bd7a18641945eb50c38636464c5e750658ede2eec88b4bd797ae414e4dc884722a92f5e1f38b89218a46548618a2687c7406453789ff1476414c1c483e706362f5c4d989ad118a23645f48bad068a0f8c1d883b310362fcc10380d903620b744308089106e22cc8324bd787ce0c6c5c488010bfa17fc5eb8859106a25f48948737144a230446c8be907620ecc40d8bf3232f06c416e8b2aa2530c6c89488c520aa0d14851c0d9214544a646e89c12251414e1c48ae714de27fc51d83e70636465c4d989ad118a23645f48bad068a0f8c1d883b310362fcc10380d3016a06c416e8861011220dc8c388b315fa0a342e99052a32f2b9c53789ff07ce2e2486190c4a2b3220c4a05019a2b20f9c18d8a3b13fe29bc40e89c1137e30dc46d8b89100243741d883b30712060c284885912fa215446283e7063628945d683450e6e081c05a86ed106e406482a90bea32b18bc31683e706362e248a485c90bf217ec1d9883511be2cac4e39174a12f) (ReplayFast.packedGroup 6 0x269c4238be906e60c5c015802f06d60da412189dd04f60bdc21281cd02060044007800d0fa600b401581491302043461289a0a4870dcc18b823906d149060398373243d48fe03983730022003c006834d132a48de3f0876717d948a62408b3f17d20044007800d0fa60c5c1b588210206189c2d485c11341489e61b87ff17f224a43448588a43f0044007800d069a051e3f1899480e70044007800d00e6262c0a391811331475e11f8b2aa3030044007800d069a2654018802d0b3a17c48b6c38d0fc6267461b8d371c2a265a8acc011001e00341a687df1329051e008800f001a0d344ca807313160e340a383d907e2265c407873d13fa40de6b087e09f9308446d84a318392070c1e94147801e0034008807313160044007800d069a26541c6831720a62764008800f001a0d344ca8317005a00ac3f1899b134e2cfc423836b0842040c0e6814680e701cc038832b146227941ec8411180e38544f68011001e00341a6899507020c5c4e989cd00421f8c4ce899b134e2fe446d8be9167e211c77683b110362fcc764836b0842107c0d882dd03ce02ec0be82a9165620d422788870be6432a70ac031005a45b2603c011001e00341a68a119d2e26521a6ca1113c20d34518832b0fa601cc0388c07082137b680f889704290d3650889e106562794008800f001a0e7c4aa83a113020dcc1a68ebf13da37b43f78e1514023af436289e913f2011c22c8ecd8cd2090c76488cf11a63254623891116f21a4412f84b50d7a1c5417b854f1cad385650889e10022003c006839f12aa0c0c6f683a113020dcc18b824306d2234c6238b7904be011c4c886cb196227e26f6ca1113c20cac4f28373069a1f4c18b87d50022003c0068ecd0fe227e4413882b132e007c1f0872918df26bc613466d8cda19bc4184a11801a003c0088a11132e209c3e98c6f0fe133e61088cf898df0044007800d18de27e436689550d8a007c50889970faa00bc03a8ebf22461d0c4fe87690ce21c5468cc303048646bc35e4cf988b22e8c1a387c9230131be68c89e91d7e27b422c800d001e00445088997062e33e46378a01247e1b4c1ec8955101e19a4108873d17b627f44ab87791c2933e63e98cf898df34644f48ebf13da1164006800f002228444cb83171bda19a47e4898101be31bc3488715101a203c2f883d912661642637c31712be258460488cb068a31bc2c84fc98fa63a8e1d187f49bdb1e4468c86870db93466006800f002228444cb87d3062e1b2c36b86d10fea27e44aa801f06e6084468c89611c221c5440783d91bb30d0c4638243188e0c0c12d4d1986e622a41818cc58486096a508c3170022003c0068a1106ea33144c886cb0dae1b444fc8955003e1ca48eb4cc5998a27e468c8011001e0034415922a9a331f4c3fa83f11d7e27b466289f906ea284418b92290022003c006801f1d7e27b466289f908b2129450886dd1d420e8c4af89811812037c7514cc594223afc3ea8011001e01d4006802f22461b343628715003e0044007800d12aa0fc41818ba98ede3bd2508c7d314220dcc3fb4a118faa3b344fc8ebf13da1f4c18b803100560044007800d1422131c3fb84810cd2331406f89d90746255410883f104862ea41a14cc58cd20044007800d198a37b44aa4cc5869a3afc4f687d3062e0044007800d07460fc41a288c51366376490f4a118faa3b344fc8ebf13da1f4c4f484591422231c4648b6f1812331468c89dd0fee3a8e1a68ebf13da1f4c008800f001a0e8c2c88dd98be217d44a486370bd2469c2de4d198faa3b344fc8ebf13da27a422c8dd8998b27a450888c51366231c5b787d51d9a27e475f89ed08b21f4c18b89d3139a00440078021001a037c06c80e113b21fdc1d1895507e2487c81b8df10bfa1cd4336866f168928463ea8ecd13f23afc4f687d3062e0044007800d198a037c4ec87f7074625541f88a10998b0c5c751434d8fa60c5c008800f001a27c47e48ebf13da489c4c58cc5130245644fc834d140220ac3f880df0022003c00686d10da627a44aa82111a320d1a8acc00f001a0044913898b1d7e27b4662898101be27c42b68fc90faa00c401786af0d961b344f48955008e122c08688b522b204ca68cc48b008e037c2b688c7118223244888c2f181232442598d3d0b1634642a786270be23aee0e6865c869b003c0068011244e262c75f89ed198a260406f834d132e3f2418b87291d7628e651c83449d770034008800f069a265c91383f113153316007800d0022489c4c58ebf13da3f241a689970fa60c5c016802b00ea0fc491b87f1247e007c66281cd02923e140918663013215ac82b8ebaa47f1b1491489f8998b48f4007800d0022489c4c5834d132e0fc41d189551d7e3f2418b87d500ea00bc181842711d623a44628c37068608446625237801e0034008922713160d344cb923d07e20e8c4aa8fc90faa20ac3f7801f1d9a27e43949236a47b0034016802b029e48e60a581d70245489e1a69239244e276291cc9f10656279475f89ed1f9200340078011069a265c18b807300e2043491c882b0822007c1f08a3106d60e7c496895511d648ee1818a0ea4730c5c4f8810d1f9248d41b588d70022003c006839f12aa1f4c2b687cf0fe219a44fc86cb240e27a291ac7d30fe933164fc8cc522454896245909391ee23e445a4fc9869a)))) (q (q (q (ReplayFast.packedGroup 6 0x49de3c18822a4eb0fc420f527386320dd4089836aa1430834850504387de410a63ec7e318fa10826bcc631090e16aa4fec011001e00344ca893313b20dd4016802b0fc626744cd89a7192a2fe45f48b3f108e49cc4fe916d029127f6008800f001a07346ac89fd12a135661ba8d5893fb07341ba89fd07b210824fec93313b2075c0e68ebf13da0c641ba807300e20044007800d08420dac924842507da04440898f331af20f441e781771b5a182441486510bce205400f870110be27f26bcc07313a627340388011001e008403a800d0832026c17583d502ee36b430488290ca2179c40a801f09e61c541ee90e9165627e46bc8834a4e70dd43f189a7108e266c59f893313b200b40158011001e00344cb83f122da05248b7c1cd084145b618c83751c37040c1b549339c360034008800f06ea0c64499899522de265c8b689990be23aca8fdc453106d45be0068011001e0dd449989951c3617c418c916f07b200b4408881510521c5400f87e1133a268c4cd8c9d13122fa459f924306d64954086859913da037c1a391fb24df274c4e69251903a2fcc4a951fba4a2417440d516f86320044007800d20a63acc4cc4e1b8022003c0068933132a0dd470d89ed01be45bc4a4856f1a7145be006800f00220dd418c8933132a386c4f6916d132e182406f812500e2414c69c83db0ada25444d086370bd205c40ed9161105249328b6c3f120a5386e0068011001e24cc8b6899492670c641ba8e1b13e20434937882722de037c8fd8dbf12660d1431385f11192324409881cd0cbd47ee70d89f124de45bc06f810d06320dd493591fb13c949be006800f0022265c1f88e1b13e20c641ba8031005a49bc2f889330b362662938c6d3074924ce06f89331a8949be1f88e1b13e2043418c8375006200b42cf89ed01be477a70dcebf13da386c2f880df0fb20c641ba926b223a0d12936c7f50fe21b341d2526b8022003c00683d907e2265c41388109c37003400780111c36265c934c3f106320dd406f9267868a23144d98d369c371f64092831906ea0cdc413916f0fea1fc406f83a50d9a1b5c4fc89e908b219a42c88931126a2dbc46586911c360d126e5c56f1a8a18a46e552658da248aa931c1331aee0db28f1c24323c53cf6121848b1e794986357925f8fa21fc23bec77d10b949761b5925b8366207292cc5050ffd495e05a815ca28f0fdc8a3525582120daa929c7e31baf375c2d748e39076238a928cbf90ade16343468928a49f18a446a88f91b7549365f8801e9b9b19a46e652298bfa1ffa90fc2db10b9486e21684d6a42b235c1b651ad86e609da6fdc7690ce237ea8acc76f003d301e1c9905293cb0044007800d0be218244a4856f0b150f763ba8631104101ce18b8011001e00348d6921f13362cfc1b58103180e269c423899d17f248a44f6807307ba492492289a0869b10940c3841e80e70c5c008800f001a01cc00f91ad243e268c4c4899b167e27949268c0706d6485491489ed133a32548ac87d513a62734018802f24361e5c9278b2b069a27e435887430ed227f21a6d21b069a27340108d79a0fa35e290dc011001e0034039801f0faa00c401787150e56486a1eec3170022003c0068073003e46b490f89a31312266c59f89e5249a301c1b5921507ba274c4e680211aa6217492791ad17da487a927c011001e00340398775003d493617d8f490f3927968d6921f13362cfc18b83690492301c18b8011001e00348d6921f13362cfc1b581030fa649046038317235a487c4cd8b3f06d6485491489ed07ba269c4238c2f133a2fe48ac89d3139a00844f292492496354c42e85291dad492e27f85011b8149269238421031206146da5247831e062c6da52458fa616f290ac1030fa60044007800d022649021eec011001e00348d6921f134e211c039801f06020f7420f4c078c4e301a1eec011001e00341ee83ed2429490e17d8f490f3145660068011001e45644cb4e6b8c6239aa612c3e110010d36008800f001a0d344ca8381184947e66838800984b47e40068011001e04444d081030fa6487c4cd8be9184947e690f831723f2266a914c011001e00341a68995006200b42ce85f10c32265c9148e26a48316f44d052298022003c0068073003e1f5490ec031005e4872039c011001e003403992291052265a91fc21307da0d0a914c011001e00348acd159232f3afc4cc5159980e45644d3884713362cfc5f4899d11b6327461b91ad0022003c006831713a62734010919712a20cac4c583f11a6e2ccc1b58369068610840c485fd10362fcc0d582df05722d428cbc9d3139a00841f0881b189243745f983b3076210840c485fd106a465a8d6c011001e00341a68381132946067a4881a9c2b0a7438649e5806200b4008800f001a15d42b689491332183c2ce40738faa00c4017924113362fa403989f90d621cec6ae89fc80e701cc1b98011001e0034920899b167e2fa44d18911133a30dc64a831713a62734018802d24860dac1b491810656279440e881b17e606cc7a48b2b235a26642ce8e150be231244cb51ad86e62cfc1b48011001e0034918837313a62734008800f004200341ce8981048e41ec8d65181a47e01cc1b98011001e00341a6898b074e460413986d513da27a422c86690d221c543e1854f09561ae4914524380e649044cd8b3f2486) (ReplayFast.packedGroup 6 0x18a474c529d8eaa203a94dc19702ed307e1bd8319183d4a663b58caca52b4a544ca838117de1cf48ac529786b60d7c1cf8230a52b00343a58945166e10244138ed910214a4e2b68e68a52318cc4104b4388b6114c5a1528f83b619825e2cbc5091e136c432425b8cd24a344d5928f04b54a2e2d785330b5926ae5d089ab2515096e8038b2b04b60ad441a528f848241ac35e528d841e4a2e1048b44a51318a4631528784160c741a34c0181be300265ec6d317612eb665e8baca50b18a46de52838f4a1982600c459180233e2940c3ed04260d2a93fc5f11a6d49be085926ea4f705640da526f8c56412a930c2fd041e096a7c7c0471f1d48f61fa85fb100548c6317881ca1c315d48704cf9842233e43e58ba2a43b0bdc3e0516185ee107a870c6290b593e3e24284b09d6737cc6584a05938620624f8c6690d7927b6314881c93d315b42d749e58ce619d441b49e18bce27762a5870a93a706b440e49cd8ed20c0c1f88ef480eb107c4008073986e23a2038c1e903be0d0a018c2d7083d00be33d90e0805b0c942b98928805719a43484021896a12c42938558802302cc5a2400f88962d12006c00d001e004403a89e100560c844a88f8f132e01cc016802f06ba0d7c1ec8021003e00c44f28800806300c403a89e1136626e463f88470fc2107c5028303073e2772010c07513c201cc016802f06be0f64006800f002200ac19089511f1e265c19183250f9600c44e989cd004201c440189b3135a26e46f98c7f17d2211c3f08bf310362074210841f140a0b6431381ad039a20ac93d8b2b0cc620cc2b486bf090a27a2038c07513c201cc016802f06be0f641ae800d001e0044015832112a23e3c4cb80310be23acc4f685f512924584502839f074220ac4aa8981048601c43138637103a27c44e0810d125a0dba038c011001a003c190895100e2197c0ed919782e217a28b0c00d001e004403a89e100560c844a88f8f132e17c475989ed0bfa17fc01889d3139a00843f0899d1336269c61b8be9108e200440d8bf3103a108420f82d9035a0ad45a84f8f80e600b40178ebf88020d7a500c10d06dd27e6229858893cb1c64394921d132619ec4fc49d98be2196a015c02b006301d44f0807306e63e3a015c07513c201cc0168011001e0034017802b119e234c49688d7192a2fe45bc88eb134e1f84502835d06be0e7c1d083d912aa2604210841f05f20c0c17e81cf03a2280493d882b006227e4334919713a6273401086bf0d7a14d4595883508b62f6c34882090a1241ec2c44031806200bc362926080570044007800d06d200ac4758c7f13ca265403a89e100e600b4008800f001a00bc1ae8da313b20e7491849e5a4f60da20a3c5f5100500ae1b4802b24f62812015c7dd06d60da40a38239020601d44f08073005a00ac008800f001a00bc1ae835f07b2108420f81cd03560bdc79981490fce26041d5899d021a049c13d8bf913423afc4f6926f132e279475f89ed0022003c0069161129215bc91e5161806200bc31b8c9722c216ec32e87d11052202425e86b10db149be937927d8ade17d42c541478022003c00689c118fe051c93dc07513c201cc0168011001e0034017835d073e48c293cc8d511f234f27ffc3ed1ffd49361f6834324830ac420f50879136085a636c5330d7524ce41f88e880eb0034007801118da265c1f8893313b201d418c837513a62734016802b210e0dac0818149039a108447588e7118a2fa41a2881b17e649740598874a10f0fc44e989cd0042233c4968c37193a23ac4e08b331a6e0d0c93a8421103a206c5f982b90a12062416c81ad16a131b649989d906320dd4016802b2482189c6368651103a421c0a44c6da482189c49989d906320dd4016802b103a27044e3892d108e0dac0818149039a192c6368420a4830034008800f06ea49044138829249a2652920c93313b20034008800f00ea268418c8375005a00ac92087d9132a1f844d1899b134e2de45f48b3f108e35741b58993020605242dd81cd090210841ec880f178e1cf44fc8cb9003d490649989d9001a0044007807513420c641ba924102060dac46988d716f2269c2dc8481028e01cc008800f001a1fd41d187d712aa199c6bf5241801a00440078075248148f64ce899b12522fa459f881b0d6a0da284bc8471ab127f61b5893f925a3a723c9c2f308311b962f8865e80eb49e4008800f001a24cc4ec89fd0b4248f41d189551d7e27b42b6831906ea01d44cb926b10362fcc77086e524f60da2372c9d3139a2cac49f83f10042233c4968c37193a24a44758b3310060d0c372909724ea1e4c15c85fd0e6d49ee008800f001a24cc4ec85a1247a0e8c918526b87e20c641ba89c1138e4176462892d108e0d0c1b4825524e939062fa86291c8101d6008800f001a24cc4ec89fd0b4248f41d189551d7e27b42b6831906ea01d4017926b129218a41218369119e24b449489c10cce19a441189f920ba448a935c9fd0022003c006893313b2168491e83a312aa0c641ba8b6b104e1824406871524d60044007800d119e234c64e8989068608444fc905d0e9a372400f52798022003c006893313b227f42d0923d0746255418c837505f208fc1b4892d11d649d44cb927912921824935841ea4f30034007801106ea24cc4ec85a1247a0e8c4aa8319047e0da449689c10c52)) (q (ReplayFast.packedGroup 6 0x15b4524933314f214c404f89d1133a268c4cd8bf9186e311c4888b79185e162c2c48d4510061ffc06e84490a0e294415d87150e5201a453489010d6208141158a4d0862122c02385af096604a43ca443188be10c42158c1498cb1f7c3148c6490a302ac2e18851015e35bc2d0808f0116191432e4d6f94924ccc53c80af01560234045808f14c2233499f8a751692197441586270c6e29c4532934114d215bc2fa93450d961b3452c8a4d0ede20644e089c3125e37cc4c4927d0b12450488c8455089635ba9a2c531103a34064e089bf125e30dc2c487ff089234029a1ccbb24f94d065a4882b265629c299fca490732233405780ab1bcf379c32e533d87e6107a99dc5290a6e1e5a999cb49104e29d44149332a67313bc2f353378cd2350a99ac78d0e194cce7428a70a66319c437a4d47815e02ac32e863726162982298c5311a8d414e1ae80c51da130c61c9905301be30c273dc443093914c62988a791cf64c32997c44309454c060ef82149d5b0ad420f4d178fbe2e0c34a4a6d8e7a36124a2c1cf084114c668b8a751a0e29b433f867d128a4c04298885100de023c33d8e471d5929b668b8a75260223349978a5d0be215b4534806f19ee116452c9329015e02a42d0808f0fbe267461b8d3b14da1a0425184c4a65f388c980532d82e60f52980d301015602bc32e53238e3e1a4a980c6271a8f317c68b8d469ecf17d47244e0f8e32383a743c5f50ffd397e2b68e5e9a2f01bc4ad932314ba165421f8f6708f229a49968a710b32034c22480af01520234045808f1d0e1a0c4a280eb01e2292486a930d18c6270470588c51be60e2c9808cb90422345a743ca6d265a29c43b48f6714d21c5c037895b264629742ca843f08f202bc054930d1b7a27044e18df313123a1c6e48d178902345a7b3d32d14e2256c9918a5d0b2a10fc2cc87d10cce02bc055808d0116023c037867b0cfe429424e8a6d09e6251452c8769018e03142f685bf14ca29842ba8f671cbd4cb64158b48a64f01cc210532396924c9c9918a6916924cae4138d8d14f14ca621f847ca6472d249919327905629c2991c67f0cfa2514037808f0cf613cc536895b015e02ac046808b264629e438c865d0c4e36f44df8c370ffe20042fa83e114ca2954992c1730bd94c8e4138b48a64337cc6cd531f94e23634534531d887e11e298dcc9512714c662ca8a5ca62f0c8484853159252233c5b653138aea3f344f65311815602a4045930e98b72fa462d530f829e05340628122a61b02bc0558f66a6173a5c3ef899b17d2022c046808f0c5229940558627015e19743028a5d0ada182453c85f10c6218cc506809f13a21f7c67b899d17f230dc2c587ff1006062c28382bb261320d4983cb2b260b1e0c40d530381ee1662980c6950f960d1a97fc4c923da132a97ec74508d61c2c2a48446a5f7100478652f98e2e1bca89ccb2322714bde4c68ac6a5eb068468e92f3803603f2876c321141e43b41d852f1853e1c42974c35d06b2067c97452ef86560d64976c3fd07fe01f2975c32d0cfe0d741ac86ad0d5e067c28e92e9859e01f25a9c6830dfa0b345a98eeea5cf0a741e782f30e194b961ea85e50e2148be3ff88030e5e0fac6a9514b8fa60f441eb81a3058201f22d5cba7185e452c2d585b10f021f242bb8579245d452e5d38c2f22954b8e1cf83a100a123ee47d89c4a5c319fc35852df8a3e068c03e50178af6405a96ec32b241d4b6e0c88174a5b34b5c30f8ed91926100c40752d7902220342028c92a5ab2cdc2048810a5a7382c46292d1a37a1a52967c5690cb536263998d88a59b071c08e52cb90362fcc4e982d916554b2601480270d314b1e0168323106d4b16034897f0e6d35a63f08b831ad14b0e07880f902ed485e90b85e8a583292400a8017002626026e6c3191b994afe18c837506d14af60cf80faa5732a4c55b8fd915513ba66cb8ac0801b003477451f5801a47d28fec00d23f9468600691a0987f003461f5213801a484a7a9c00d1ea531460068c50989b003462651b9801a46e2773c00d1dcd42060069080a08300348204fa9801a3ea27d2c00d1f493ebe0068fae812700340494fa3801a3e8a048c00d012100fe006803e812b003404a4041801a01027cfc00d1f3d010e00680429f6300347d84edb801a3b6a3aec00d0eb93b660068ed89ddf00347774f55801a3d52768c00d1da134a60068d289a3f003468f4c93801a324a5adc00d16b52e360068b8c973300345cc4b5d801a2d7203ec00d00f92d560068b54966f003459b4b59801a2d62838cd1513360c6483852b78346065c1e951d986ee476259dcb3b1ef94abe28e84789fc7003495b89790c323f8c4a285950892147423c92b919262cdc00f92af1326204441389952577343c6b452b99fc618642ca92b7089216644bc8715033e20440158b6f13461f7c4138994a56f003430c8fe3012a25143a68c3f0eae42942b58599256e066432e52b7801a02547f187430eae13cc4a28c3f0c321f4c0488f9f0b32064c2f68644a56b18a440c52b3933a325401552b1889200aa957c2cf19061d7a7f1c6191fc54ab600687d31f3d3f8e4068827102a26547f18598a557143c27852a9858e0c427f1c34f25523f8c4c552a987b20c5c069834f13164a9e1c68344a54b06540ba52a38c323612950c2bf05414a7e22c8cf69d33) (ReplayFast.packedGroup 6 0x4d6e1908aa8a6b31444279535786ea0daa9aad2190ffd2eee5648ac517762a529a9cac504222a5295ccaa907c24ae29a8cac90e522b129a7c0cb02e94d363948d3715654d2e69b8ab69d432adc5568ea115554686035801323414d262b8820b168d4d1e0cf8412a68b15bc62253418dae130a99fc06b002a005c0098996a667131c264851508f94cae22484c6a63f013c13f52fd85e2410603590408007094c00144dd8d02137297cc37f16d936fe18c8dbe9b4f1c8c6d34fb18fa23ec23c5c06b032601f23c4c78901361e2a8adc56f22b54b1e3e592c69a6719a4699528d804e4a325a1c0271685481e1be9206a3ff00ec8ff41ef866e07ba7a6c73b1e99401e01c900689bb137497e51c986ea47227e4c3911f9136fe1bc8dbe948310fc52052f18cd64be282fc38920bd3ffe1c48ffe9f43152c7d04d998ce23662856c68325e10abe15790aca54307cc95051a78196469a653c06b194d410600a9040a63300741175311845e1ac2986c48f10654c2e4418934a5870fc470ec3751c394ace19887d6a5630d0c1a5831f01c948564e583cea3af006407d51b387ce28e2825c3e124753da65ce881c9e8703dc746c39d06b939661f388009ca348544b64e4f87e228e2718c56d1cb5388e2b68d2c9c3f24c45b7802a9bd707ec1284de783e608c26a3c4011029238e47183fa97732ee42624ced81a60d82663c29f0e19326e1ec91f8980b03dc1af4b4997f232545a44bbb8e5247625a4cf430b112c5e18c836c94f30fcc4004a758cde077c3494a7187d246ca530d2b10b2925663ef89591339297695987de94b332543484a55998e0db2528c3191ed1293600d80fa949315b46ee490fa40247b4264453188b633da159c2b50576109a095c2b3060902be38f866b1ae21a4c056c3d9040a0d62055c72d1aa5027e4e0893b2095023e3b5808d97763722045c81b138219a4990406d8e7a2032035d33314f201ac52e8b4900da29640568a7510563a3498f406f83121082036c06d015a29d2036c531266629e404f8a5507c2388c0358a5d015e02ac32e8627149229842ca85990892207419089c1138e2314496890f108e01b464d836b0842040c0958c0480db0234045806d011e01bc58b837521a9292604f8a550156388c057806b14ba1974313933314f220744e0892d118a023c04585a10c8a461c06983e1011a0c845248fef21a92926036806f1c3e2c5c5b68a488a632d2471180af015602b453a882b0fb219745388a610c4e1dbc6a340ad9c4602bc0558de700d638c452e409f969201ac52e933314f20234045808f14a229d44158a710a620dcc0568a491c3e027c86a87f707122932298c0ab1c4602bc32e86270a6233b45308d47903245344e04ced8156388c057806b14ba294453a865d0c4e4ccc53c8531094a0234045808f0b32034c40c89c1118a33b44d890d499db388c0358a5d0b321f642ca808f1ca2335c2df4a4d949a1b346764c9b811e0234045806b14ba292470f90d51c46166418c8f2e94a314c471180af01560e0464d865c93630fc46e845319cb22d246f58e4f1bd62d244158a75266629e40358a5d1c46023404587e1133a30dc29887151666200452883d90656166420c8d4725860f42298c76713621294298870b2272388c035931893632d246f5882b14ea01ac52e87671c46023c39d8d4713621652520c46d1481388e0358e2314b941861fa895b8bfe200a466c3f30fc63d6c4d382b5108e109a054c5fd08aa1622035c06b14ea02bc055930b119a1974313881d00d632ac53a409f8fb24c42035c0ab013e02a49998a790b02256c057865d0c4e01ac1d0814d020620744e089bf127641844908c3723ad01ae046808b011e435403583a3149a4c1e935881c80d702ac054806b029e053406280fea3af02ac4ad80af0cba189c9998a79011a022c0478637083229942fa81471a6e312486183d914a229540a88c6aa11b0e041b7485385f6214a6b7c73106021e62534c56d19ed28362eb87ff099a1c5438549d1872e1f92218d22708bd027e04f8b488253122c2d5890a813f35bc2b68a49266629e42c08531011a022c035808f025217fc2fa85fd14ca423453a882b14e2106488c8a51013e0f641f08a5506560f440b980fd06b61fac3eb409f86fe04342988a0d013e27448328c3710021c54394873114d220d421891cd149a0c0c20f88eb11ce24b449d81b506de2d948eb443188621b2c52c511986fe037c1f8831916c72d8c5b640ad815a02a41b98395071629345288d8d14d208ac3668280a11b29241cc933314f204a42fe85ff1ade15b45248a0d013e27443f1899d13362cfc617810d0b5e42341f9885506d61f2c24792c6a11b4ccc53c8f5b0fc6269c423899b17d2027c4e8841f056a20d4506809f2596108262ec3f30e623d6a60ac0df06952d9608586330b59214629b908c836b30bc5f48c5c82c308941af412990a235bc2b68a49266629e404f89d1025229c44158a750732368c69c899d1336269c06b80dd17f230dc5f4858910061ffc6248507057620ec41a888b02c206d4506809f232a4c1a0dac10b0c66274c0da41298252305452c8b650fbe29d43658ceda65629a25b2cd6f0ada02bc05487df14ea256c98684cb099211242408b64982b04a46b7856d0fbe10c453a4795808e0e54676443192b64c3473641299ade))) (q (q (ReplayFast.packedGroup 6 0x4aee55b8ab525762acaa51c40500f952860b5819f07a9527e5978368a45748ac4bc549d86561c3439f8f55275f4bb49d7549b838a06fc1eb549985de1062a4bc1bf0196048aa4ac48b0ada12ac48988f6a927053c7bc8054a92308441c4825c97ab2f544f8548f86660f5aa46c5bf0b7a151c73d477b84821dec35e548b8a2a146c3325349974642542c893490b114a76203929c9d7f0cac75f5489a42e3ae42f654878c1e42044068743187e06540cf9485a42e17b475c859ca2731f447d18f552271520e6e085890ade2bb2a40c5690cc551fe36493eea8fb1f541ae547b844e0d827eec1571fb940061cb9000a8f30f9c72c94779d060ecaa3ac3e71e8151ce2cd8a4501f551c63248594a8df037c51c546d8896456aa35c3f1084151a617287c2a10b074484254678f8a1ef4164830ea8cb226c42a546389de4f22a30c3031de9517e0cd81daa8bb005c00980151341516e62483b328b317c48365457a76e198aa2ac27f04fa0b14188545380fa11d42ca545180f20664a27c56b0cb92f2e1cd8047179551369ea8598a89708b497486b0a77f18ec9df54498f0e0c2c3e0477d8efe1df28b5d24b22d53fde3bc8ff69baf15b46eb87dea88f03cc1ad54458bea176aa21c7b90f5e0b42a20c5990b2a067c28e807ca87f17a42f3816b09ce01f2873cb1b160d004635a867300210ad61f888eb1366270493a8421166634dc15a92cb0312439a372c3f111d626cc2108d37039a1b92a1ec92d11ea19cc730543b883e32841a154398fb216e27a8c4031ea11d4e6948753286f203c406862123f900461f883750632206c4e089bf138e23144968c37108e0da41b58d37166649341a28071031a1424008543587720ed4193832907d60fa45a25433843e1abaa18c7791c0e356aa17d0df076150b63b78af2a85708741ac5429902220343a9c75323f93ba67748a9aa84f0f846248c250842107c2fc85fb1d5a20d4965429b85360052a12cc3f1029508e3db865ea8430f540e08176a83f35745785029955e0c64814541d83b61972a0dc3d91c39506640a9417880a5056201807ca827133c5a8541181323e42a07c205183d50361ac8e1706bd502e3b48af2a5b320a496c4b8f8cd635c438f8b8ea813122c3148ad29d5b0aec7565241856e4902a03c37d064608ec1b4540585260f3aa01c7850f0e004aa00d4010d021a0c4aa54018e161c44176878521752d4e075859880d701ac5a952df80d64b7a971c06b25c5452e035914aa5d301ac97452ef80d64bba96cc06b25b14b5e03592d6a5d701ac975400d80d600328fac06b23e947f603591fc987f01ac61f521380d6484a7a9c06b1ea531460358c50989b01ac62651b980d646e2773c06b1dcd420603590809f5301ac7d44fa580d63e927d7c06b1f5d3e8e0358fa2802b01ac00a401380d6004a00bc06b002d3b6e0358eda8ebb01ac3ae4ed980d63b62777c06b1ddd3d560358f549d6b01ac75a4d2980d634a268fc06b1a3d324e0358c9296b701ac5ad4b8d80d62e325ccc06b17310146035805080a701ac029407d80d601f25aac06b16a92cde0358b3696b301ac5ac529b87aa0f3c0e0929aa7ff15c42b98b2ea7fb01ac308860d00f94fee07b819d0b314f9607b93e482a721540a98860a64719ac99153f9859608d29fbc67d0cfe26529fac06b23fa203c9f9c2cd06bd42e6035801721714fc628e851f0b394fbe035822b239a1abc28e92e88b6b16d47ce53ed974e2cfc6bf93eb8f960db29f4c7d1278944161c09104a7cf197c33185170ad5441688287e09d7b20ac75e52ed80d64bb29f2d20f06ba0b2c0d18410a7c70b3c166836090d721ac44953e180d62cdc38652838f464a0a85dc06b002e42ea9efc197269d4f762de93db818a04727acc1c91eb14f666578bdaa7af0ddc121866904221a544ab8b3f06d1445688a85aea7ab01ac30b861b00f94f4e41093d19bea27c29e7c76f1c0e32c29e6c60d0bd94f2e0358013002e4a529e4c7110e160bb415053c780d60054009801712a14b5603592d510194f160358473214a1aac3578a450a3e0b3403e53c389163df474d85b0a1ef1f540e390f6a783150422084f089d7007427582a2a77f01ac273807d0c164ef60b285e8a777087c7d353b986660cc44c5534f837e4d3a3d9c65f0f6619729dbc19903b54ed638c8ab4a76707249d353b188b212aa9d7c16b07a94eb614b870ca7534ea455b53ab809e4c3a9d4cab31b1a2aea9d3c1c10bd14e965f489eca74733646ae53a187c2051a980c2432601490e1f98301083d26a66a9885510ba226c4d49242a73f226c10c5105934e211c4cd8b3f133a236c61b83e10642312461291491d920ecc1d8850903061c646a9803103ce44129ced2c71251495e2ed85d70362495a9cdc23913e14e6631e863f21a94e5e08d8090a72b24bc6e05393838a03429c8c7150a9e1ef2487c90f271f01ac1388050a71b0e8c7b2538b9252309a9c4c9bf10354e1e1908370a5b706fc06592daa70b43343ff53839b1a2ada9c0c7bf26ff0af4187537d818205729bdc81b12ba30929bcc4811b314dde22c8eb69c5338a469d5375816220c29b9c1ed05194dc6245936f8ef23ada9b6c06b09de139c0b5817300fa2d4c049536b8ef22ad29b4caa926cf43346125365986e30929b1c77901154d8622c935f89163ada9aec6d10985) (ReplayFast.packedGroup 6 0x3a5c55c93071549472ead193b3082a52cc7ba844926722dcca1f85e90bce024c4bc8095052e0efc89d8815267e568438686671b1a007c36886d52172255496791cb28862dbc11989a32606376c4c055a1812602543b395a1195a42e28e5d1cb0d2a1ca41029443003d568e20a94b31eea103ca7f93250bce5674acf854b002e189c23d809514225686368878cab3f1c3c1e585ecab3b0bcc5918092ab37004cac655998d8a1e32ac7d57d2b1e11daacbce9721715656aa785e8ab2744ac4e0552b960e54ac58a5591870e2a22ac7c07b279156363138a10ab17264c00f89552af3534cab1cdf51ab946bea6983030ed21c648d754b39eea52cc35384152af2558c20c557981360bac1728eb9264a17b404983bf02d611acabc55898026150c992558796e6556c2f3547595962c3458a8b1128ea2ae270cc32f1c3155c656b8aa115e255c454555858dd20ec2ab9d4ef0ada55caac1cb0f131a2a9aa9ad5832a6a2abaac1c31903de2b1ca738a951bf62b22a9acab715522ad4556953515253fde2b68ff6ab030d84a7d85ecaaff4bdc54a557d8a1e10f423b557b95962ae418d83b2aaf30b4403e5577959a07bc55d5575958207bc55755738e322bc2ab8c48b21f155be5868adb15ea55b66ae848b1bea3662ab5d0ab13ad55a656387191591559ea738ac1157a2a549038a7ea7872b9456f8acf15064f0c5735565a9ce2b046dd8a7eaac7026475c94feaac3557c3f0899d133631fc46d8be910364dac6f189e3143e294c15a8acc9bc70c6c6f1555f95d22b2c5868af515720c6c2b6955d8ce23f346ae4bd197a2278aa70c7d70bd2179c067955aa96752cc20a8f75291205ccaad85e7077e05ac1e593b308921064172809308ca11a403e82d10c6e081431394e0aab73ae421e8094a6a74d4c55455599382555e7058df30d225362aaad54f0bd54dc65838b0d162a2b6c57a871f26e1554e5878abb15ee2a443bc8a512aa330cc411554fa9f61662aa6d13b0bcd552e56491b3156d5526a7d9488aa8f2b545818aef27862a22aa2cac7158a2b2c6b48ac8aa870e741ad54b3881e52cca7f8418aa8318e400b553f8026007aa9ed22b132d54ee1cb90baa9a7090c5a754b3882a103c7ba82f305d60b942f685e702e60efc0b583c90126205421f9529089252cc231807d05a20814a698d6729bf1b5ca8a4d678c4e359aa69c6d121cd52ce31394d30c6e359c36e94b3103a53244e0820529bd359e6b3881d138231fc3ef9102a9a7189c3e18e8b29a554e695288149acf20744e08e0b18fe1f7c5838b0d1ace2c42a9bc195269d53ee06394faaa6b0c84a99c56d1bf554c6348917716de539c4da8c24aa5f2c245878d67162554b67bb8800aa5736345884a3588f611fc00d8a34aa5312fc28a847eaa47345ca8555218a2a1f0aa86c07900f610427c1c4b9087611ea7bad4b72766005420a8f832a1a3dd27c1c67f0d4e545a7bac415296e3dd49d9801529120efc40a8eb90bce189c0b5833105ca0bac17984492a423e0ca59cfe72a461b4ca948b09161e2c4c40e8717296554a67bb881d138226fc7058c370d222004a93c3f11565548ea62881d2a16270470594da9f0700747c1952328561b74237807d2a4b088416855238da21f0c28a84789f071fbc3f48f82aa431054a4483bf102a52dc75c85e72a3f189c22494d2aa3b2b745878af716264f0c548551b958e54665508ecf1fb13cf65518ad9151a3cf457953c3821a4f0aa89cf772a262c22a86c6832a113dd6a5b801d1eea543433f86a72a2e00540b881c90bd63ae4273829f08ee1c34363878caa2f0cc4177950f8532080aa86cf75003a1124207847b215a179ca8686d70da2543ca8ac6271fce542c40e89c11c161a447bb9513961e1c5c589550daa1e5432a88c3191cd1543e40a83bf0bd9543685694e2aa172a7c58195079aba37d44c6550195ca2b8c5738a99221f1dac0454f75803a00647ba869d08fa103c03c910f0bcd3dd6a5b95011eea1a9c36786cb0d8e541c75c9509002a0724a8493a70029542617982eb0e19541e2f386270392005465382eb04060cb4a82c81d138231fc7dc9503954a2b2c0018ab89eeb007423e840f00f23dd2a80c01d08ee01e42878f759eea53fe0e481c10bd53dd600c8f74a9fb2b146c68ac8a9f7064c0ba54f98636337aa7bcaaf156a3df455554f5954a2c3458a83030ed21c6477a54f3829605340cc80fea9e319c435e54ef95ce15b457954ed962a2c4c5878aa729d71da43388bfaa9d32b9c55b8c4b1519539e560856d157d539625c85b8a9c7189ca6954e19d12537e7f38e0b1be61a54a6c54dd9c1637cca6c94db9fce5352a6ccb0315de2b54a6bc48b1b31535634a8f95156a084455054d39d2e333e5868b07162a35746678f94a9a33f9440d50e79fce439c7f28d172165439e40d89c11c1631fc34a90e6a99f084468b54cd8d9a52f2a65c243286150ae1cf942aa9930e7c1ac54c79eee2c2c5828af3297e4dbaa62cb09154e2aec9ebc31927ad530e4e08df31ab61b0456b848b15e15306a188b0aa97f122c56c4fe78cd23f9aa5ec24f040552eea188b0ea973526410154b7813652d604c8418a967333c34854b18fb61f5aa57c35906be0e7407e54ad96262c3c8bd8b08a9570e34a54c3191681529e25f865aa5774aec55c54a596262c3c584838d1ad1)) (q (ReplayFast.packedGroup 6 0x3262b12c63b2c2d588e5c18bdaac431c34b0e829b2c3e0a44b0c933eac3f01f415080ef0125587607c80f100fa413c4aa90151329586e2f3960d0bd9586600990bb278e42e486a897907c240e2b0bc5e92b2a1e2c0639615a09e0242b09c9552b8e2652b08c47d081e01eca8685ed0462582ea7d835eac1301e423e859901ea03e40778f8126b625545a08994ab2f2bdc69e8adca6b70c649ad40cfac1257acad4960b2c1e11f403d840f0bda01e47cb8019054a375406786d507760934a5881c30c82574440687a92b2d583ea44902d2c1b070ca7d560bac1257acad4913b08f211ec2f680791f2e031c8165609aa3e582291cc7df1a1626742b68c9515de2bdc7ca8af09443053c5109238ac13572cad4c5e72b52103ab03c8db07c23bb2b02d13b08f2146c2f3560184222aeaaf5c60f1a3557460098174ab432c5455383852b4156a62f3959501323ae2acbc7b905e9367e1c08ed296a7567c4018d3b1d9d0eee5a9851b082a0eec6cf801b087a10fcad495972bd61a9c23386c50d9a56f4ae88418ab771dbc3bc8b0a9c7b53dc71e95baaba301542f882e52bfa57441ec83bf08061f5c2f787d90fda189c3258123029a5474affd0cd100557ae5a98605082a367cad49597087e10f41dd8b530a36112423f86d10dae57ac2f895ff2c01580e31c854cac03544c7f392651eea2594ac155ff8806106440795fd2b8a3a2aaf5cb5b00fa05aca8a85ee9b3f0eec20a8b530a36538c6cf95eb0d3a1a9c89195dd27f957ae5a995cb8a36181423e4d9f87762d4c28d8d9f0d3a1a9cae54d9f96a6146c1dd94e3082a17c4224847d08f2164c30793fd0dae367caf555fb9fce26cc4da8e0b12ea1a445818f991609367e19592ed224e0d6c11087ed1b3d57aea8992652989571619595eaa9c71b14368847887775714a7186a7082a56a4acb843f087a2d4c28d860b00fa57ec3ed87d707920eec2f795412bfb0bac17282d09c1f2ba45868b1115ea383c58a54e9a9d22bcaafdc6370bde0f2c1df82d105ca1062a71c4152b8a538cad4c43f087a1c44a848b23079617bc0e495a8a9c72d4c3048b5329c617c422495131fce49947ba90651625548e3488b6f192a26d44c28799162634ec58554e396a61814ae2843f087a10545a994e316b6548cafcc2970e21548ea71841516a62d6c28d847f0daa1124acb840308320bac17282d1040a548caf3cb07161a4d8c55255239fce548aa71cb530a3611fc20a95c5087a10ec36a843f0be21124a7185ef0c160f2c03e8b4b2bcd57de2a68016abcf0f241df83cb0fae333c3ed8fe72bce542c17282d1040a1a544ab8b6f174e268c4da958313a234ec55054e3ab8a10fc22481c929c654245918785002d57165a986052b8957d636486d508f157ce20c95978392565aaf8cfb71f72266c5f4881b26d63574a54d4a9154157be4ce8c9529b557b68d385baabd70cc411955a38faa1a0cad155e996ae1c32af3c419038a07242dd55e5961a2b6c5888af5162a392471e8f7cabc756c469b94f6abc32bdc55d8a511521449e1959126ab8b2d4c20a851b1a36347434e86a7097e1b3c363860b00fa5714aeed509052e1c3438895d389da1e32ae2c6090be25714aee55cfaba62c52ae2c60906564bb497795c506be20b4ae783aaabbf07148d055ddabb653b2abccb0d154a55e458855dbaba63ee44ce8c372bb334dcadd55d796b6100c84055d594d22662ae9cb0d154a2c4455c89cd8e322732ae8c3c707760b42ae7c1410cc557362ef870b0a961e32ae5c605224557265658b891571571e1c28b40ab7b182c03e5569ab7a55a43ff55c58c6e52c4196832f2b15570e575856d15ed57063e9832d065e3e7a707c56d1c1d56fe6ae8ae4ab7b2e24addcab71c922ad2adccaeb14d22bdaadbcd5d161d56d60d081a306bd56ce560810d14fd53dea7b8ab6ab632c3c56e8af71efa2c4aad7cabf29ce33daad6c203012556ae55f81ef1559304e6098dc0ab53152c00b4e8387ce2e2474183b0ab4f39dc7c68090ab47034404855a1959a2c5486c8aa6ab3f31245624d97925a31fc3f08acb1b2e2a92a34c2f328d156762dd934f0bdd56661cf86dc9a0b34147bad5131ee9565e04c81c11d7217ba74ad1fd1d2956365718a69160d49967f39264a9672bac57b8a69162949963ff89b3135a382c5f491cb8d2253427bacc95186e1ffca974b539eea52cc20a8b530d3a1a9ca8491cb08da4ecc239847524ca562404a959b0d8a15ac3c6870d052e0f1c03e8e8b22e21662932d50916e650fc2f48095052e0efc38682d10f5a1e328e5d4b316a61a74a8484151eea472c0e4958924ca1b2c233958ca4cb472c0e4841529662d4c34e95091eea55f4acf854b002e5664acd51cba9662d4c34e95090d4e10547ba933916e6179c9d3809509ce55f489186c721723a1400f5127a5da0d7a5a9c41516a620542018405077e449c03e4b53ab464ecc20a91cb16a65624a598f752b3a11944bc899724ca02543139596ab3b4eccac486272276567c2f687670a960f2c00b87111322199c3e88823138237cc6708f9f28b92d4e8e586272b461054a598f7508920bcc17595092b3a567c3ea817309ce44ec1ea84bf16a60f64976859901de01f420181bd2b421b4436b94c5103a26fc61b88012b4a1ca4559926b153d5696551926b156d568641686d5298a) (q (ReplayFast.packedGroup 6 0x5a0e0fd968316221dbc58a8acb0be25a22b45cacb2d133494624568383f6033cb4196858c0a3472b41c5f10d4e112423986cf2d0a5a0ab43c39119315a1625f84b90be220b4b4386372d0a16ec0d080c501fa04e433156879f6e1f844ce8c372d0255dab42c4bf097218dca7285bb0fa60d741d5813d0cc55a0eadc8e8f9d1e56ba765c2431d955a06401967987c20fc455455a7ab623b3e40187ff1d9e1c646248ac8a05b3fe440d41fba05a033c0fd88152b4e59e4ab7960b1d7255f4b3dc0992a9159e681681fb101a20a415050019f6e598c3f089a7108e59e48008a94acf307bc8008a92a05b033c0fd88152b4e0f6434e967904a61b24b1f847513c247f424e95372cf628fc5658adb16222ae457a876f0636122c40d89c1137e231449d8df311b63384abd83b10f9205442f486270b6640b405d80d306920aac417567b902a59a4b3d561387021f6c3f087d71336584c5f48c230bd159ee3ef89e113362fa440e86270bd20654ae8807d05222d5c9f05679901a2054ad388290dc1569e36784710d8e47f4a81917fa2fe598a4decfb717dd07ee0fd95a72a9226f2a82d5831bea56daa70cd632a0926f606789bd0d8e59e4a705507961a541c5525561991a2632a82cac72ce22a82a70c1fb019e26f436486c72a0a55f4a7095051f6e37a42f581512ac154165658b0d154a2ba457a8321131a19c42b69090a9c307ec06789bd0d8e569c23b957d0d4e1a74a8694e097cb1de45f28ce0a9eb062421349bdab4e07ec06794f52a0a26f4b3d567f8a8e12725eccbd920755526aa49186937b11d44168637137959f6add8becacf75414a7a9679aafa582e31b85e6ab031c643cc54e1ab020dcc3f0899b17d2207431385eb2c161f4c19694e0aaab034c1af5505a9ea54124dec65b137a5552a7ac6cf105a529ca769653070253d29dbd3b70cbd59deadd8c98a9eb189cadd8c9929ea2c42b31cac903de2adab2bcac703de2ad2b0fc0cb007d4ed69da8ab6a9eb53d456583e11629569e0fd80991d7243d2a82d56f054356ec65641fbab4e033c34e82a103f61b243539504ab4f033c1508475108a07eaa82c9e12a0a1c34b0a95a70bd21664b0f959aab4f595c7d482912ba1563e0b485e8aa0b1d9c3c39403217642e440d8397181d211631d85e9108a06dc3d487ab0cc10a8606781fb0d8e1a74abe958f0e161c443c290f5053507ee15080cf0d4e1a74a8286e12c7e11d40fd510581ea16620fdd6692cca15acb3986370fb61f5cad381fb019216620fdc335220a07fc0fd961505ce0b44b31807d2ceb03d4a265673905a196a4f0c4ed13c159c619095c6acdf0a6cad65505819e1b3c416869d294e189c31b86390fb61f5cad3950493bb13b44ee5617ac2e53eab36cf47217d58feabe84772b1e1c2c388964100f20064b1f80990f19584e0ca8ea4aa6f18dca9b55a78fa60cb419795a72cd90a86a8680cf0d4e1a74b098477081a5434b32966905420cb4197966d81264412150c2a101e2461ab09c82d2c2554de2f495370b7559ae04c96170c8617a2b09c0cf0d9e103434e94a70c6e1f6c3eb8f8d062e0cbcb095669acca18ecb0b85e8accf25440f7898aaccb13b431c85e6854356b414d82c1054156b638692fd2b5a1e32b31c053075209da882d0b9002a4f1c99f801f11ca250c8825661979e277ab2fcb791afd59762458d7eacb7044c8ff565995be34f4567565780ee05a4150c0930541595606f8d0aaca72b2c55291d516215946a328214ac9f342c0c68cf6a3a70c0c54f4da1864224a2067c0cf2bd6368487a913b097e18ec8e985e89b43033caf58da12c9e2054aca83d90c4e461c069961b09ce47f49ad8e97157220741ba9592ac9f033caf5847d08f6103c03c84c10bce17b4b0d934f0c4e18dc40686510292593674b8acb15ea2ba4547856d2c1f0c847344b819a2a0e045c055a9818a00fa6d0c0cf2bd656a431c86371d7217b4b07847d00f205d43ed8da0ac970eac50e56499b7e2a3ab23cae31ad22b92b22c63b2c6158fe0ba829b0a9617aa067d5cb019e18ecb0285e9097e474a067c0cf2c7e37a4a95564395c65896b128aeaac3f590427396150e1a0a44b0f56418e160bb4388563fab96179caca840ea457004c99f8015245558f61489639012558ee6878c1aac73092c1014c1b80264cfc00a89791836007ab1bcaf715d62aec6258a90ac6b086c1015617812e1e344224f918bce13b42cc95951f22585ab19c16f012158c62f5865d036e05d2b17c22706b158b631b85b8ac570dd495d56298c6e1f6ab12cd8d15cd58862a28eb8ac3b18ec07dc6390029033e06780fb2bd629b21dbc3e7076d58662df80c51f3d5856341829b0e1903eeae580faac231a0c14a871081f703ecafa86d50a1e11ecb04d61b0b31581e87a84e7108a385e31d85e8908b05940b7961500f903ee06786df09721304422960721ea103c38185991c2e18ec2f48193018e4d3c0db85bb029a1f6cad380faac0f211406786df2c0e11bcb128598ac0f103c87a4845819e581c3b3878728061e1400a90bb217225e41cb8844ac0f033c36f95a109720eecb03846f0b325654b0d862709da5874b1086830e125824b0c824d00fa0c2417a5607ab4211f420780790bce17b4385862702a23a949a786670fa21a0c2df961126b620744e089bf11ea581ca7356279f6e) (ReplayFast.packedGroup 6 0x57ae067869d2d660cc43eb81f1077657ac40a84032c525aeaaf5c69d06621f5c35396272bd65aec81790f52d7a5afe31c950ead7b092c3ed864120815aee2f385e90a1e05ac03e55eb86620a4cab883cf04720f6415095eaad7359f43f056b797d25ad6add881aac4f1a7435386e108e25ad431395bb2c4e573ab5ac3310bce17a475c816b013601f41279570abd72c3458895eb16295ace06781f12b0e189c8179325132a262c4c9837b1b55455e3eb833322ad58eeb1d807cad3b033ca1f963b880620528abc9951316007c8ab8954a60f189cac490d5267e4c1c85d5601961a2c0c55a8aa12b17084460f4c579b7a1dac62b55718526080a6ffd5b11bfe58daaa3c26305e953aeb008aa69f073f6c4ce4f1992e21bd277ac3f11e8107f614f83d683e3033c1dd832b03e207f428d859327fa4bb478c9126825329ac51b8ad713f62a2c55081292ae12f96aa38b0483fb07c45f2918701e203e41dd9303019e53ac6a384491f0644ec23c960521ea582c28a86270c7207f4a9e882b037907f60298d47065642b400a8299079e0f641ab8353037a20ac74586dd2a3a544c0fe8277298e0bdcadd8ef49f070cac23786d11f0553ae195869d0d4e11d43eb87ed25dd260631389809dc711d48934be583e2033c6a383bb0b322f94078930329d6562c89d86df00a6581487a960b0c4e18e4b1d8981932a26444c089a1021a3b8ab1dc32b043a005414c824b06160f3c1a98276ab171664a7580f101f24c0c195846f0daa4bb403e83cf052e0a4c4ca89932b0e26044aa8627073636aaa75cbe501e203e419586d908de3e0e976807d079e0a4ca9e4be581e203e419586a708ea4bbc976807d06e60f3c14b8293132a264cac386271b5507c606783bb03e2146c68d8d1d25da1b2c3638c6b02e653aa107c995132226844c987df0ce22f920f8c0cf077607c4ac5847d08f654a47c1807b041e1b4436b93251a8e0cacb53953d215a3f9c3c4960324560a641e783d9062a56ec17a82390d7a58c44b28c372a5936566ca8f949acf2c1c54f8fe52d392f164ca8093012a0244b1d420fab1611f427a80cf1a8e11ec1dd81f1264a1124b0596a71ace1b541078bc524725ac42b68fe7199e48e4b5887df133a268c4cd8d172c9e32545bc8be9185e06d4ac180271f2a1a448b28a6b0e6a3b8498456b195364d8c578523995324d8c5724bc59fce27dc5338b0715c62a7c4bc8aef160648e47f281dd0fbe0e5c4d18c991b5e2de431980b70ef647fc6cc420f8b861b8c8569401132a26644bc803311ca250c4cb89a10cd229a43ef856d1a2e17fc4ce89a313362694107885500d224a45bc8c2f123e2f149634d67819e0eec0f8958b1a8e4c94224953d215a359c2f356a782e218ec2f55239960e48e4571558b819e0eec0f8932506561a7435396a70d8a1b34365912300f23a94992832b2c1659ec2f683c52d6208e4101958aad6356ecb5696af903627046f98d5aad5b2b5c57896ab89163b72b54c76928c1543ea878014ad4f033c19583bb03e25a8634e960b29615a761cb8c98acf742b404a96678e1659043c655eb9e8226cc6f98b4ea9d71a9c19586cf08e24bb489383cf18d61e2c14b8293132a25544c994eb003d07c6195850f081e4bb435383cf18d6449c0b9878b052e0a4caad40cf819e07ec0f895eb2299591656293d7152955fe4e08df32afd58c65848b13154e56ae3b7808a9f231f4c3f6967b05960d6a0f8c0cf03e2461c0fd95cb1f221b44aa44f9183e2461c0fd95cb1f22552689d961a9f2307ec0f891872b9658b40fd80cf0dae55240f8846f2b963e44313881d2aee270449696671775552606781f1230e03c407c81fb2b964c0c23784bf037a1fa4b1696692cca3e34049922a83e307c406781fb08f61b5c368840f1a3655249ad963f2b56582c33395750bce15b4a43c62711ea3a220f8c0cf03f611ec36b86d108fa01ec03c840f2a52346c1dd950d03e25a740fb823083e3346c207847d00f601e4a8683152d3a08c40f981f100321c44b2296310f1218e417a922a83f7033c0fd96a1104e521ab52c9c12d4724b49ab56a183f6033c3658d1d229b209c40641fb83f618148a6569fa4d6206ab4aca9504863b72b3dc7d30fda0d72a9acd9b15254536a9a81fb08ea033c36586cd0d8a1a9c34e914d2a935414aa481ef07c22adc7ec8a92ac5b586ca448eb92c2f0264a7d5549952a2b2455489cd158d45364f0849d229a1f64b16514d93c21664b0b85e90c4e5524064833503fe1c343b39575103a27044969667229a2af2b33c1ef1d962a4aaa4c9e10b3215ac74589e12cd219940cc81db01d659bcb33553583f6033c362869d2a6a58fc87a9548ac7f59044f08e02aa6b033c34e86c50d9607ec23a86cd2a6a59ec75c553589da15aca9a87e90b324c0c07c81bcaa6b39dc7c6969483f7033c36586c50d4e1a748918d1d2c7e07eaa99cb13154e2c3c57b953315d507ee365957d1a3a1a9c34e807903f61b34362950d2d3a1f5c3ec9534ad3b07ecb0d835e97772eec554569ba3aa2a7a79ecf3d156d5a6656b94d3152d5a5e4608b3f1d955a564aa8951003e47544cb568595ce475454c4ea586be0d641d080fc83f717b487a8ea4819f07ec30480cead07211c7f940cf83f6033cb4186c72d095a4e6ad8b0cad2331244d9968f925a3b2ab46d0cd1891)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35a25f0caf5138219c45e2cdf319c1278687a89e12c82005a4c0c31922ed03ee4c080cf03e211245e280fb07b22f842f385e92b0e5aec5c284cd0a1e3ae41e284030596538c04d914d2c0a544c36b95eb2989453634e94cc97c326048a68be09d4f366c54f4d698d3a1f5a5f0c0cf130203ec5e2902f0bda0f0c1ec8be1078a189c2248d691d4e3f9cadd8819138226fc7058c372a5a54ba753c6270d3a1a9c36587d704061f6411c8ea6a60f2bc46df8a8a9d4f5304add94c318c535a65e280cf03e2260407d902f0bda05ac7b994e297c340bc3138d6917c103ee5e28981019e0eec40a80fb2b0e5aec198940481f740bc87a8ea701f62f8681793250c4e264ca9e93250d9a2f82753d02f21ea189c6b480fb866203ea6b4c6d3264a264c5f0d4cb12a92f164c080cf17c22f145b985e70bd250fcb4e8b8502e20f14165850f29c613b46b486832cdd35a628794e309da024c3c6870d0d3a54f25e2c981229a0eec067958b178a2f841dd80cf2b1635a49838d690776033cac581f10a861794753840f0b320f040cf91dd0fad35a61dd80cf2b1626040f8869d0d962784ad6957d078217941eb8ca9052e47740cf8c4c978b2f844c080cf0d8a1b4489d847b0bda0f1438787a9001a2f125f0c0cf07763c545f088151ad22dcca1f8093012a0a5c3c68cdaa06b0f343884d6997c20eec0678f151ad240d4983d3252a7940d62f283d1066654f26b4cbe10776033c78a898103e21a7436689e12c7e17941e883d306660a74048930697c30eec0678f15102a2f164c086c5019e1b4489d93250da607c404a80932c0a43d498349819ad2033c0f883bb17c2562c81a89812d663a9c99285ed012602541e2878d0e1d26064c090350776033c6b48be12b161124a008ea7102a4c945e25401a06a35a44f096671ad2260481a83bb019e2f84ac584490bca20541e88333178940d61dd80cf1ad22f84ac5862703e25004a6795f50a1e4c942f6899513160f141bd90350e1d533ea0083bb019e35a45f0958b130207c4a67558ba15a17940fe54cf87b2533c7539325132a262c4aa958b12f13a9e3ea85e51d4d533e22495ad0bca189cb2383d7053a1c1cb1196072b1150065f086271ad2033c0f883bb1e2a5004afa850f264a26544c5837b18c13c561988f14a80326045f08d69019e07c41dd84492c56199c3ea83cf07a23d643848173280226544c594cf12f158ae4c08be11ad2033c0f883bb0c4e1124b1585e507a20cccb11498197c235a40f880cf07761a7435389e113021b24b2496b3ab5a143c60dd5ad0bca07f44f0862707820f5c14b829d00fa067c8ab8c1b2b11455e4ca915713150f0619983c1266b024c99a5649ac92529631396670bca0f4419993b9132a455e00f913f86f644fa4c0c6a70d3a2f846b480cf03e20eeca5291570d8e2604b24c331053e3c9410149818c4e58ac28785e52afa0f441e98333052e01f431b9675130158ae99290f50e1650044ca898b0ece5a1a8abcd69294a1a744f08be10c4e033c0f883bb2cce17941e881fd0fa6455aa52c69d17c235a406781f10776529436395ad0a1e1794abe81fd0c4e58acb23c333078226547db90350e1958aead685e507ae0a5cb13c07d033e1662ad6c5ed078a1c42a52c69d17c235a40f880cf07761b8425f8471282e2784b3385e5294a07f619881fca94b189c8ab87d307ae0a5c03e819b105a199260dc1c701a12f866b480cf03e20eec2248b730bce17a4a1f969d0a1e13b40b88297294a589cafa8c1b079e0cc49dc899501262f8260dc29702e22dcc5c282cb2b5a1a0ca9e4be1871a2f8460d5627a94a07c46b480cf287e0a5c2f481710bce13b41dd84490db6589c1e78cdb2b8a1eb4168562796e62e1416596230d063ebc7d38014ac4726544c5897912aa3ee41089622a94b07c46b4969d019e50fc14b8b7307761a7435394a50d92589c1e782d106624ee417b8995132e0e043f083f1134e211c20f56278bce13b42f48171287e0a5c5b98b852b5952960678d69287e0a5c34e870d0d4e529416887ad05ce0c4aa52cd69019e179c27685e902e250fc14b869d0e1a4bf435381f116e62e14ab889951f72266c5f4869d2bd135a66b480cf25b25292b00c24b05e952b63bc8aa0a94b033ca52902f21ea5acc19883bb01f635a4a5695f500f607c406794a5205e589c2f654bd8ece3832a56d4bd03e2033ca52902f21ea5acc19883bb295a0f3c79289cb04025afaa56c6270892359e1ec8d67295a2c346ca8b14a94b35a406796b3066252f40f883bb08925814b5d86d505260f3c1ec8403294952b67dc899d192a3f9c6b394d529d61a52a52d50b298a3654b004d69a97a033cb5981f10776529481790f5295a205406783bb03e252f4b5994a5205e17b40b586d921ea52b4201807d08de0f141ec84c10f121b6c224801901fe189c31c8637002a092ca4b82f504e653cc0ed8d68a95b189c1988449295a58aca9683d901f70f3c14c80faac5726b45f494e9ab762062a52c33108925aec14983cf07b2100ca9592bb2c5652926b4d497257658ac0a48d6915d2592457a4d698fc226745fc94e92c8e30c45458d69151157ee5868b151b2a2c1aa52d5131eb65292af5d5fb2a5952f634e86a72d6657ac36480cf06621f5ca5e902f2c161f6ab13c16b082552f619885e72d763ae4149809b2979) (ReplayFast.packedGroup 6 0xf64693503f81f6033c8a6851b00ee55f423b87ad0d3a57e400d843b207e17c4a5e87b7ab761edaa5ecb1528873a1458947b79a4a57623d6c6c50d4e453406780fb0a361b1cabe8477003610ec2f7819702e201f481f87ad080642043db87a9297a510a81fc6a7224e0cac97780fd1ad204ec722c5bb0fb51eb68a680fb0a361b1cabe80cf08ee17bc0cb869d00fa57e40b8843b003a1b243c886a70be20eec22485c31c8a16841268f5d0ece1eb4a828d2510060f641689515054e10a4141828f207e148c00b551592ca2de461b89a31f7234dc55c503fa07e2a944c68b0ca07f3ee44ce89a317f230dc4b889111006530433894f1207e1aec37c84d71236245c48394df0926248c85380210b22008c0c58d52a9bf090c54c54c19a6e2ad27aec5ef02e25304a678f5d002d39168a6869d0d8e55f407d851b019e11dc2f7819700fa57e436486a70be21124a5994df0ece545457a8fb71c895456a8a896516f22fe44d18fb91b822ba2722caf51c8a2abaa8ad51519c62b6c5348aceaa2b2c345348ae4a9bf03ec28d80cf0bde065c03e8171087617c41dd94c1299e005c14782f505a208e41ec8803136637cc63f8fb92d25533e2b09602a9831eec18495f692df089c1ae43c1a24e0cac15f896e854b57e414b85e309da0a948ed83c107a552f614795f6a6e3010c01f85baa2af17bc15291db0666556a707c6c50da211fa706c2c10e21033e31b80ce887f2a8c12194c0819f03ec30480cf1c1e03ec2ef86270be21124ae5843f29c659047f394e91eea26fa067c0cf0d961a7470780fb0bbe189c28d85f10776181430586390c7611dcb33801729d227044df8df3186e569c3668e0c9c1f033c07d851b0d8a1b44302847e860f2af47658a96819f03ec304844901f617c406783070c6e45347078a498c4e4dc2067c0fb0a36182c03e86470c92033ca71914d060e17c422483090f861d9c8ab8a490c6e189ca598819137e4a9661b8b529493453407d851b22ae11fc36a80cf29c61924323860b00fa0c243e182ed060e18dc2f083bb0892476c1e983fd1491455e06794e301f61924323851b0c1601f418487c305da18dc8a686270be2112435382d1296637966f289ad1879453630280fa860f033c21f80fb0bbe5904a7140cf81f60eec06781f10a3617848a586270c0a11f423b8d690d8e0ccc1989156854b0cc414983d681f703ec00d843d087e0c1c8a682a50bcd453640a880d0bda43d474583c3254928d66e48aa6854b52f451a80fb087a10fc4f083070776189c2248637054a537ca898449299d3e5e7f39556854b538c21e801d00361b343c485ed1f2e01dc15283152299538e31c863b002d53565738af31b7e2a32a5ec0fb087a10fc4f083bb060e18dc51a8627089252f436b86cd2a26533e7f3955929d152f621e90f50c72005c31b85ed02d6189c22495151c1b0074233846b0f12093403e881d2b760a3c4e089c305ea37cc4c482f7058e56c41e7832b2b4a1e6438c8aa104865ab26fec3c32b8a0b4251ac3071056203407d83071bfa10f431d86d10d8a582451a85ec9bfb03ec31d8639002e0c1c415843d0bda05ac70683bb087e590436286370da61b44313801d089252f432794cf08fe01ec0ed94d506560e8450e80d32a1648e4b58856d1bfa1632a6ac413079e29267f38317298a542ca6a92392d6229244ab54cf90561124234807d06121f0c3b381db26065314a6e8e04a99b1f4c1e754bd887a17b40b5863b0c72005c41586c5297a54a433254bd90561b4c00e84690cca01f412687bb0f563d72183c0fb087a0c1c2f35423a8461972183c0fb087a006c18394bd0bda43d4a9c54c38a122002a5ec0fb087a10fc4f0951f08ce189c31b8e972add50165748e5f15e90c1e07d843d0bda05ac1839405297a118ca6186d8a9972ab41088a98a82b20542349414a9874b641834e559caa55baa5ec0fb087a17b40b5963b060d5016235963aa8030fc46f8496fa5da0f3a183c96f01f610f421f89e10c4e0c1ca9593719a06359e4e094e8860f03ec21e843f13c225bc3c485ed02d643d41dd846708d61b8431c807d002e0c1ca6183c32d4125be07d843d087e278487a85ed1ace05ac1dd896f078a4dc422483d90c4e50129b8c7b90f5200743648639002e453612682f492df0eec8a6832b079e0a0ca008fe708924dc458a8b0d160e3e5438f877912ae25bc37a537186560f3c313937108c611a431b8e54a6e352f403e514da8021ee43d483bb0892453436a8639002e530c03e84690c4e18dc9b88e559caa2b5c59e8ae522622bc2a61c28f2a8e0b428a6d401003a1b7c1198463229952f61479540a8031a9c235914d8c7201f400b828f2885383617094009acf03ec21e85ed21ea10fc4f0914d02d60eec6b3832b297a118c03e92ed079e0a3c15e8e0d002d52f619586270776112436f8639002e0c2ca0083cf07b24bb4afd8515297a1f0a706c53d0a961f0a6b3c0fb087a17b487a843f13c245340b58627003a112431c8637002e383423186d500fa08cc14783091ace0b42706c0fb087a10fc4f085ed02d60eec22486df06163834a0083cf07b2501674b95faa8030a3c176952100f9383636f830b08920f0c1e6940105a201f428a87c30ece38349b8540184c60bd43b38e0d199d45360b586a708d601f431c8017051e0c2416883c32c52)) (q (ReplayFast.packedGroup 6 0x1bd43cb8b9b0a4a13dc219883c968328c406786b1044a08b40f882a116222c545868719162a55044ca95232a82265419585f11682178c3ff8447136612046f981faaa8f4ff42ce5541865605cc5a08b72aa73125c2234f3996222c5458693f716e617c479c881a967719fc33e87d1077602544c980430122024c4c8801f0b822cea518ca310d9e07c4add9539103627044df8c7f186e25c43ef8b11162a2c3433887191c9253b437955398c4e53a44e08df318fe1f7c56d8b11161a3df4a99c63715e954bea5595238bd2179c0b584e300f92cee59d945caa432c3c7108b12a9db17c426685e69f133e249fb54b182e62dcc8ed94aa9f1319fc33e866717f62552598c16b074d28c60f88f892b9d28a659880948b6f30dc7a041f183e219ec70a94a90d92033ca768a292a2a05c40e4864303fa16dc19594b08b6f072435889cb0b6e08ba514d4ed03e219ec36480cf14520cac35882251462190ca584a318cf63854a5480172b3528a633d8e15295228a4518551fab86565a518c62716961c3438887670bca547c0e48a3103fa591c1eb551f8c4e005400990d52d0e2552a76c1f10cf63854a5486c9019e53b4a8a81712a3e1ac411693bf0bdd53c60e294f0aa3f19eca548e152a2a1ac40b8867b13962d2c388951f09ce50fc4e5951f045e01f419881a307a9547e165822307aa0ccc4ca5515802642e2a76c1f10cf6033ca7686b1045a52caa78c1a101a153b667181f0a9cb1d9c8274e158f0e3852a59d43f2957181cade4ce38d92033c3ef899b17d2338aa54c4ed0f0a1c2a671c67b0d62272caf441f1a95207c431386c71bd22b6c5868af50ef2381c67154a98c6e07c29a7c22d224d4ca6a548ab4a4cb0b2c9fe41f183e245360678fb98c0a1652682c4e9002d2d062f7851125da083e63583d505d60a8a0f8c1f116e61b1c36480cf1a0a083c7dc832b16824fdc3eb4b418d921b1c6b18ad715e22a8424583970fca2d044d187cb2cbd083e5b987d10d62179c2f4816b1f7208b4112807d09c6083a7dcd56f1f133edc7bac7e1133631fc5f4881b26d635747aeca6b146e27ec15a8b0e9a0b07c45b986c7019e582c2f490e302d634141958f5d0b820eec3eb4f5d8fa21ac4116822500fa138c9b84d058d9232266448ccf954e2c54a558aba991357c45528b0d157249ac6ae43a78596104a0f8c6c903e22c3c5538b15072e40da0f8c6c90d8e181c305807d0be207c41d392ed065608b4977835f06e6034cab787e1133a266c5fc8be92b7e36d4a0f43a78be20e9a3d6c9c11ab907c606786c90d8e181c305807d03e21eb4976832b045a1f5c1af867d0cfe56a42e090e31912010a3d6c0cf0d921b1c303860b00fa07c42f885b909021eb44d989c11aba53025a9c5ef02e60a4c1478043093603ea3d6cdf318fe3ee40fd45b785960f4a1ddc67d0cfe00fa0f8c5f10fa21f4c3588223045a272c16583d5079e05cc2f181c11e4e07c45878b151ac23ee20f8c05503e20e9eab78d071f723584a6041f18fa20e9c20c95150126111c24085b702963e040f8936b03f61de4a5441fb9b322c320f8d5151a4a3664a6040fb802e05c42f740cf81f618241dd914d01f6146c0f8847f03f61b5c707847d00364ca420780cf0be217bc30581750132599ca8295bb1a4a2d4a2a6c7d929c90eee8a680fb0a3607c40fd8e0f08fa54a4994840f2316033c2f883bb089217bc305817100fa57e43c4854d002e0a3c3c495131fce3dd4add8965130a1af411c82f505ee548c3cc8b0483f703ec28d914d03e211f4067860b081e17bc00d95292652462c2f8844903f605d4ace8099036e198c3d68f892ccd1eb63d68cce83f703ec28d914d03e2182c03e840f265217c422495f903f63414a95951324ca56e2682d14d01f6146c0f8847f0daa07ec994840f0c1601f4afc85f10892333ca85923914d25ac2353c3f1157107ee07d851b229a07c4994840f08fa033c305807d2bf23f9c23f918b0be20eec22485bb03f63414a9541fb8bde469c00e86d5049a333ca858f5d0f52520409c83c1298a57bc7dc41f181f6182407d851b019e45340f881fb087a1a9c70786cd00361a742f885ef032e05d404c96672a0a40fc7674f4d8fd24f9a353c0fb0c121a9a747ca9b15e2090ca784dff900652ca3d6ce8f29651a9e0f881fb087a033c2f7801b01f6065c0ba8099229a119c21d869d0be2112435396670f5a5794a5995bb2d1256ba353c1f103f610f406785ef003603ec0cb8175036e4534233843b0d4e37fc7a68b230f56198a6ffc5ef0be211243d694b31d1e55ba3d6c197269e16ea0f8c7ad0d4e1a748a680cf01f6146c1dd844903e21b3436591232afa006c21d85ef032e05c403e95f91c7a18240cb807d2872525c6ff4e3da5da0cac7524dff8f120074126801b0be203fc6ff854d002e0a3c17a82f7058e0f3c18b95331c7a57644dc884706ea49d26ffc0550be219540a487b71bfd40feb5b89ac83e303ec304914d019e03ec28d85f1077611240f8807d02d6068c95b914b07a20cc419985ef2ab613bc276829d1f3e0244a8f41f18f5a1a7406780fb077640fc25c84bf08ce0a943c481f10a9a178c8ab41f1877603ec34e87ad207e119c15281f10d9e4534067851b0be2112472394ed2bb652caa8fd0b9002a5754a2e54ed8d9e119ca7293710fa653b414995bb079e) (ReplayFast.packedGroup 6 0x5aca3087432ab655e2ac4c9751385556e7db95bb1932556631385e8aaaf5a3c4e0546194aa36163a686091b093fee2ff85fd1aa53c0e31b85ba9b2f19ec2778a49267232262f7819724252fb638c876f07c2518252acbed14aa2c443b78c8915962c54789881b138226fc6f98c3711b63c5caab86cf1ff608ac781867b1b2e1ac2781c76f103626fc4b88c37162a2c34ab786710e321bcc2668f032c153fee5658b15162229cc5019475157257248a486e30cf63964a7c94f10a121c540c182830e1a1c4442c84ed11663feaaabcbed14aa3224b298b149b2f1c546124bed991229546cb8bbd894a1b3c5de8bed0fbd4d96352874525d12fb65f683210ede571c5514f758ce61aea5decac9152a3dd43b78bfb0fc21f2c4d1899b16f22fa459f8bbca1b34cec29989871be636626cbcd971912295478986e105424364a21822b0cf61ac43ef871526ca267286cce8515912ef650f8a53152a1dbc5fd824322ea497440c867306da1b042d485331779365e52a90d91912365c9ad867b0fbe266c5f4881b210640c44ce8c3718fe0f9c72c932d8e2a541a6cbcc8914aa2b243b78d96a1b329541504d979552338e1bd8bee94ab4cb439d867b0d8e1b246448f1319c61ac4102822d044a4f2427384ef00fa365c5528adb15962654197816901da1f5c06881030fb60c841218117151e011c1c18a549b2f3c4c671932d0e7619ec358822d1912089436386c92792139c03e84ef040a365c86c87db2ce239dc4aa50d9840a4f2427784e700fa365c86c895506420cbc0b480ed0fbe03444cd8103022e2cfc7d6836aa1b30e5c9e484e700fa13bc10290d91b2d551e07c95469b2f2af454a89511eea0cbc0b480ed04861f843eb80d113461f6c623811704ba011c53f4ce399124cb439d86c919c6365c58a44b190ce249c2584d9795722b2c18d83e70cf6541c55283771b2d541e46e89c11d3f0ec440d82831d3d338e996873b19c512ce0d984b2a9e30f9c18d83b0a42319d490844b3835a04d2258c4b1096613fc2ac54e183a22d42a2bc60526054cb664486c92659501627a807ca65b5384a834f75870a2a52789c6a3019d32260f886a51e261d149098c8902d60cac97695b51ec73d8c1ea4c8983e23c4c3a38c890e2a3dd45888b1515724ca63b78d2516653dd61c094ab0fc2266c5f4881d0c4e50fa789cf75191207c4351869b26521b3cabc932d0ec2147c28c95bb1e2659ca996c32b00f6512c1b996b8a6533dd464481f10d4a1a8c34d86e126521d84289851f265a582cab7532d9bd2179a994c82d065601ec03b944b07fa0b0c893839d14220f3c1ea80fd02e2106404d856b28ae17842ca51a585860f3a888c9710de53efe4e089bf1be630dcad88f89966653da7bac1f119121c5481f94bd10021a9c1c08f74991307c4352873b0d921d3c3ae8c89224e4bbc07983aa9cab4ff42f44dab89e64c9260fc44701252f8618c8aab2cba2a4a59dcb3107ad26f62b69206854b444456e41f1819e07c44de867b0d621a7c59d8be114920a945ad90e9080a01f427393252cf50a9633d82cb2bba0a948744be18cf61b243d489cb0e192ceeaeb880c937b4ca40f895bb137a2cec5888b0d27ee307c3678adb0c122dcc313863717c236f260fcb0d0c12351c9964b3b983e26f499481f1019e18244068d470d9e2cec5b986270c6e51c472a4b3b8cfe19f44c5837b29e2189c59d4c1f937a4ca40f895bb0c12351c6d58b731f1126f699495bb03e2033c35889bd161a19c460f86cf043e08a456d8b5b101a2054202807d234a26545b994710c4e18dca024c1f937a2c340f880cf0d622a9434f8fbe937b07c406786b10d3e081499495bb137a087c1148b5b101a20541ec840500fa469460f8f1316e5307e60f898aa34b548c271864d234926f60f880cf0d621a7c99495bb137954ee3048814a6534b640f84dab8c4e3edc6d59328a9e336ac4c9532d954a3efe55c8f398712090c4c6831916f60da260dc33107ae0bd40b8801494230ccc996469f9a8e08b45ad41f1819e07c434f867b1f7e284479c89dd2cce139c2f284ef132a0ccc93f8c1b294b4bb41e8527faa120724a8a4fbf8cf60cc4856829f1462139c276870d044601f43c6816b2a1207f279cca491f7e2652508c69f0cf607c40678f3906561ac41168225149252cc31389dd2cce139c2ef92ed25ce3d64ac48a109e731a7c33d81f11e722774b3384ef183654240e480152b35306e4ee966709de17942ef84e703fa306ca524f398fbe07c44cd8be91e7242d663d8b129e73033c0f8869f216a267461b867b14923efcb3d8f3909ce13b414f82230e1a50fc03e878d2a124ada7dfc33302e652c45b985ef2bba542427384ed00fa53c40094f39819e29244c5809501261e34386829724fe50fa524c4ef088e1c2c2a49666946342b414f820309da1c34178878c907b1f8403d837325dd1a7e0f885c32b7628c441e86670d3e189ca7489c1137e270c6f98971131229245018a3f16222c5458693f703f650c438c80b10de61bd43cb852509ee10cc26b81e71f7d1a7eadd869f1e712d0666c881a8d3f1a7c33f867d2d720dcc977807b2a822cec04a809101261b3ca9d483d946207c4add83ad019e170c358822b1682189ca7489c1137e270c6f98c7f12e226243ef8aa516222c5458681fb22821c643388c570de6))) (q (q (ReplayFast.packedGroup 6 0x80c3b3823907022f525a3c6831c2a005236fc297169617c45a382a704a6281c5218a7715ba2bac55d8db908b21b7c1c687df041633dc1ec899d13461f3480f8c9d169224448218c071096354c6a6c0490a0612d25a3cb471a9e2ab25a3cd4d0dbf0b445088205043636e44c8426d819e09b4139c5672b5d09b636f826d04e64bba2b2c3fd061a1592593c98b006623944a1899713320e340d646df865656f4976856500fa52ac0b583d505d64e9c20c4565852e089c168445fa3fa204209fc13f0aca1cf422f8b46827f117c5a3845f164e2b2c58a81f10aca1c5458386df1eaa4d9c0bd8aa50c4e04fc58a8ae915963094aed89ad0bfa2fa4af24b2788be2d1c22f8b150aca1c5455281f1160e1d047aa873f164e57ac8ec8ab8964f07c45838aa502d652aca5986371ec62ae41088b152bde1a9c1c48b269ec70cac9768f628acb07c422f95e7119a117c2b28b4697232c343bc8a7314062e4440c8df503f52d1e5a38aa49f5f1c7c334898d12ca325461b802d1f2a556c69d84530bfe26aa5a3c1f1160e4d8c58645658aca2d1a6ffc68306623eba5a3c1f108be37fa593cae9162a19a45398a3f14062bd42b68b270cd20ad446292d3236e23d41a58453063e2d1aa76c333296137fe5528b071572084458a86a7071253b2593c45b0bfa556c5938dfea9db29cc51f8a031c3a49fe46282b48acb033c7dc8564a1731e0424886ba8acb117c0f88b070dbe2a942b290b91596555c40e50b98ad253b497695bd217218ec31c951524fe0a743418681142226522b2d5f50aca53b2afacb1515d2189c85c8acb2bb617fc2fe95572bcb0f843718a73147e280c5f9881b0f065794af8c8cf1d9557be8698b2714f1579664a88db21a6216441a88b3165606c49b9c3b526e60ecaaedd691159542e6976832b2bb62dcc99c85e7132a13b4341829f1c2a0f540b890b8abb752ac14b8b4b14220f544ca85e3215955be9fe943eaa4b0a54a9255398d0213bca9c445faade117caed87410f5e1ec47aa93fd2bc957ae9fe95e981f21662af2c6650332461aaedd14d08bd575eaa3807c8b2f028c0528424827f181460c92cf2846599499c87af0f5206440db80cf027e076cb0a859701d6010a22fc45f1d2d42ee00990baabab149c35d54a3ab723d44a5155cfa3fa2052ae4c0c706bd56f6976832b2b730f441e7816b2b71117eab788cd08bd53b639f80cf2b5d117e22f94ed154e2a641c08a4b142e276c3c881ad8fc2266c5f49305134e211c4ce9259186e418453c8859106a2fcc45f8b2b060a06b42124a798e6a29e2504c681141153b63ef845f1346311cade94ec848309043c189f0ab8b142434855bd872e43ae05280a121d553b64cd8be9260a2fcc1cb866913462de4acd899b167e170ca7655b9852e01f2ad7c73f09ce181c29055ad934e211c4ce8c3707ea01bc4015259986e325439992590055566e01d80390d7d5636ac5895288bf07c4ab786df153e233422f4a6d9d962b124b4cb5b287d23363048a6c88bf1f7c4cd8be9161226744d1899b16f22cfcacd93050cea19cc3e485c3119a117c29b8968919b1f2c0d9881b0d6a0dc222fcae31466299c4fb84a512a6218442b958d11fe20dc44a806300ce117c68580d703a60e5c466559b872e206c3c18bf3134e211c4ce959b267a5632ad3c4e70a414cf617e933cab37189cacd8aeeab1b30dc5fc8ae31466299c4fb958b0bfa5634acec5070ffd256e1fc895a92d314cc4b4556faade3a5a700c4491c02033a6f3c2bf1bcd55be6b181f11fce1f7c4cd8be92ade2a82acdc99b167e268c5bc82430d7e0dbcacbc481020616eaab7c3852add562e3198b2b106a55e62ff9247100555be4d18b79260a266c59f8a3714d6170c5f994ecaab7116c3998690a9db090c35f836f0b5206cc4a954618c1220a4a144ffd8a5e486a5c8c819137e25c461b89c11c1638a49918f951ae22e4428282b7031e14b47fe921a815f325461b80aea89706dc0c881daa7ef1814967535792e230dc69d94ed172104fe60c85690c0a4b3ca1187af036e064406781db098a04fc2cb50019ab62c2a655c07b2895310e3bc8ac694ab03c42ce469b988640020f8ca551e2651840f8869b0cf61d0c3588cab16221dbc9ab86cf043e08a456d93c916b6139c874807d033e065440d859d0bd2270457486270c6e24ec8988af4a6af2a945658b110e8654ec40d8c43138e5a0c55c4cab9e26295434d87430cf61ac40f88cab043e08a49e48b5b21d2139c03e819516b64efc2f486372c2532ae7898a550d361d0c33d86b128c207c46555001845a2d6c8744cab8e8654ec1ec900118870b2c3a1867b044a47f427393c88d375184add81f114aa3c4c34d8b11159655e458683210d9e19c440d8adb2ade27044df89c3125a37cc46d8971131207ec35e8f17220212142448249188632ac38a8c3f0de61854266960a995708ac5888a73147e280c2e186b127ee02c441b891b09ae1bcc38e815307660f64a9d4c43959629cc5018ab90d4b0c846f19357035e02ec597469ba8c20a820f8d46114aa07c438a87430d3630fc35295bb02d618542028c43065631648e783d52a2e0a0c70b80150c7217ac2668cab161a3574ac486f6aab337245504c4394aa07c461f861502d651843a1955b0d9e32ac621956e995732acaac94e8aab729540f88c3f0c2a) (ReplayFast.packedGroup 6 0x2f544ca4b4984e601f45a4958f13290a3622c866912b6082c6a9901f122e377418f8831090a218c29784da808307c40208341051a01040f8909d0fbd4a960eb94faa35b0ff4113832b06b142767f3899d192a30c67008fb8907b189c3bc9356851b01040f8828d0683358c581428d83e2010409f86d5107a0a343ef899b109a3f9c1298791133a268c99b8c9517f230dc4888341066e267461b8c95266e3f9c1298c31264635c469d82b7235930c64ce8c95266e3f9c56b8db91a860ae4952428d808207c47f3813f0daa094c3c887df13360a34426cbe92b6d0a364ce89a3192a2fe461b8911266e0a341a0c3411ac22b5c55a8d43236a2132146d337066e267414685ff1ac2267464a955b0c4e52ac5b98a6b13f62b5c6dc8d430572215444d821503ba548c4c9428d986e34ec4018ad707b236e4102828c907b1e4441e909d054e3f9c12987910b8630c415387df254b0cdc7f38253133a4a948d693379ac22b928d6c99d192a46b46a18d6115ad46b62ff899d192a556c4cd8be911b61c7c3fe8a6b13f62b5c5638d5310aa4c145d188ab1136406410a8327076120f641e909d9ac62c3a41ec2a71fce094c2e1883d18631f7c4ce89a3192a2fe461b834112222c9c42688010d264b24348818f06761414494858314b642fa426c71f0e661ff453589fb15ae2b9422c85ff186220d4426892500920082593c99b17d225ee6ae8ab4868332545fc8c371a76200c56b8ae5156a2e8c22c83410b2120f603b862704a60cac1fe8227107a267414685f116e652ba146cbf9186e34ec5358a3713f62b5c57284590b22034c1b08373035909b63d787b10e8209b47aa404180823d543a087b10f5e0a3236fd13b0b390a36313826da95619840c885e880830a3413680410c4e07c41da80cf04e652ac03e8b492b1e25e2146c041019e09b43718627027e1b541298791164e0a345038a4315ba2bac56686691b721f7c4ce899b192a1b7c15c909d066e0c6c105897b1bba407c28489770e7142763ef899d192a46b436f41818f9a15cc6f681df03c227c43c183b90762215c0c0909ca35b2bac56e86691b720ae453b8a070dc61e442e18273266e01f4284817b20252c9e9fe8e550bce139c3c5859c851b1f7c1368041027e094c1468b2699db46d46a94b27876a033c3138273295601f4ac78627164e2d269de8b46964f1e44593428d808209b4146813e968f1a0ca548b47002921161028cec876b00743409462851b0cdc06786270daa094c13994ab00fa4ce4422958f0c4e52ac99c80cf04e601f436a828d076a2d243d487ab0cb52d2634194a92c2a0754a1143b593362fa44ce8c3717f232544cc80331322250c47289a108b219a492c93050c62345c01582b92b150a360bd94ab2672266c5f4899d11b630dc371960b2cca17a49df8151184a0f8453c881b0e660ed41d9876705ba07b414696151166250c4728858968f1e1cb0a484582f6267464a8627157a2afc4f18a5308b219a492c8d1700560ae442c889d042a0774ac78950808309b431381f1027e01045848ac514ce27dc15386e30f2205bc57187df133a266c61b8be9108a2acc5c48e5912b617f49624845908a4ce46a6881b29ca25e2422c5f12b3d0106136862702de0102131cb57209d05be03d860518324ce4422954e808309b4313813f168e010415386e30daa094c3c88a0714862b745758acd0cd236e43ef899d133632545f486df02de25ec55d85090636082c39c8ddd203e25da0b7d3391a9a206ca72899680832d1c136813f00820c3403b8627235a17a4b32816f2ba2500c148840d05a2098c5a451ad8c4e4ce4186879104a610345938bd584360a5416840418fbe268c5bc82270c4e4ce418687911a9a01043418295065a2f526a6c227061a17a4b3280c702de004ca0182910e1a51f41328b49882a0bd2020c253007a2664019894311ca01048d681ac968f0a9c13686e3027e1b5412987910be22d1c4bd8d07296125ee5038a4315ba2bac55d866908b236e43ef8cf7041626744d185730ae220dc80f8bf9169224444bd884b0b221ce406f8d4ca96317c4b404b479a0e2d1a9d7d3712b82429e0748e8c968f170c09f82530daa09b41538337266e089c1868c3d168e0b4434082912952429c00b5337940e290c53b8add15d62b3433484591b721f7c5348cf7133a268c3e688db16f237b40ef81e113e214dc3c183b90362254a5a3c227061a0a9c31385c3187a0b4414a8291168e4cdc2f784ed0026429e0d387df214e312455f50a7a75e268c5bc86692b36266c5f49305133a3254661891117f21ffc3998459214e2fccac653af98922af299bc32f2b912d1e624895084db189c0f8813f0daa09b438a87412ade1f7c4ce8c95186e2d1c36f8b08968f1c543ff85f1287d1b7e56e933715d509b60f886df027e189c3ef826d168e2aca9d3c4e721592d1e4ce8c37161246dc69b85f116e617a4b32897902e22d1a136c62704d94e6e0d0807c8dbf04fc36f85810c4e46dc2e18605183259945b9943f02e20a9c2b28b4711ca262c4a18997071a3524599838d1a6e1ccc3f095ad217d4e4e19994b12726004a8eccf6309ce1c428dbc68109de52a470a80fa9ec70cac9d7807c97ab413cb1a876727351b7e313813f0daa09b4a5986690c4e094c3c88297061a2d2c36f8b73164e1a0c10d8331209e)) (q (ReplayFast.packedGroup 6 0x37a60348d75929a180a25fc37b1ac912f614f820284c72fc458941ad808220b40f8952b0db206b41318627097e12f4582913f156512f625e8b13227e2aea25ecd8d14de27fc51d84bd156d12fe3029457230e165407c84bf0379098e30294a71f7106b602081f12a5637a40d6804103e254ac13189f714ce28cc5848ab3097b1f7c1c68c7f0569098e0d68041105a07c4a9582630cbe07343ef89a7108e266c5f490b51b1a2adc1c6946a84c717c4a9587df133a266c61b8be9216a36349a541ad808207c4a95933700825894334882d03e254ac36c86db04c643242b687df133a268c4cd81ad192a2fe461b892916f22fa40da8cc3062e566c25e865f2762414cb1284bd1aea3b4403e50538332066c1ad4ed180ee089c0ed92e91da202640db801b0bd659a42794d758ada013c0ec81d70cb601f42ae82a7044e0d641ae82c701a609dc6da858d047241042828cb105a629bc589958b103912f62f894ab1b6a089c6ba42638082427441681f12a561b6425e82630fbd12f632f865b097a3c0c96d85e884c7268c5bc899d186e01040f886db2a564274b1281ad0db2439c33485f12956098c113812520a5439e3e98f072b8106b64cd8be904a60dcc40e90b50cd2268c5bc959b133a32546618d8d14de06b2829d05306b23c0c61e848119722c4a131d4ab0be207c402086d9105a439c36d899d1336325461b8be91c024d24b5a839d044e54e4ae093af25d2098a9a4ca7f18922a4284ec04103e254ac84e93379d0a2c1284ec66903e20104a9586db0db220b43ef899d192a38044cd8be917f2589484e90c9266e4d2497693b18ac659ca9a4c7df13362fa4b5a8b7306564ce4a9e821d053e52bca50835ea66f0cac2f88607295636d497682272aa9427684e96b4a1cf181c2b1865aa1932bcc6c68af6a13b54e484e8b730cbe17a4a1f96652a7a06dc1fe822724561a0ca8b8f14a13b0cac305860729564bb41138297142252ba831ceb510193fbe9f180ce9f9f1cfc9d34eab866255c272ac33107a9375634a8bf51c39358e18c866904220ddc4c6858712c9353617583d099970c6c6ee4bd5899a17aa5c8c28f079d2d1e3078d2900da20346498eb5032a5212466cc951c011ebe7aa87871f69161e64a8c9d0b0e24a209fc01901f901060f8813f0daa23347f387af15b62c343bc8b470081204e6ea83330fad010602088130c1e04fc36a81f10bce44ec5a4c60f0b29204e46687af161a1de409f86d515b607c47f38813168f189c6d489c11be63384a99481383e204fc36a8041119a1ebc5a48b07168e2b2c56d8ae908b22c34414946115720c6c6ae89c1137e382c46d8f930e2a204a5a4cae9161a2b6c5838a73147e280c12985f116b60a9c22c8fe71aba439c4e089bf1c1624bc6f98d7b0b12356c9a481df1bd91ebe6f48d63119a2d1c0208609158e17a477381510fbe1ebc4ce881511b60f647764b478082182441492d6932b034c7f74961867e342a466c8cd0081120e1ed838d083d0606560831b155d01060f885c30082120c0c08b0717222c52295c2b71001120e09f86d503022b6c0f8852b12c22bd42458041160e19a47048a73140620744e0893b1be632d42418b7f0b612586302960b22763ee241ec0a70142432452f452b8dc601040f8813f0daa170c0c08a03147e29cc5838adb162a2ba43348e090a562ae47e784590cd2325461b8ba32ab646d44ad820b1aa6215448b901f09b624a418f8837090a223a295cb1515d214ac7e78ae90cd21b5456d8459192a30dc3488715103a270449d913115ea18dc6658b488a57159436a8adb103a270449d913115ea18dca59428d8a6a14ac9d8426d867e16320c0c0411d2d05be39f80cf04e501060f88041160e05bc5868779162a20f49c4416f80822c54313813f030209b455c828d15960c6c0b793fd1caa4ce42f3815109ce01f40b28169132a2d1c38a947882df189c0b7428d95722c545398a3f1406189cab78741061a033c8db8bd507b20c641ba82b5118a0d14069859a84db0604313813f0daa07c413693fd2672179cb0284e72bad09b609f8627030209b40b7c74102dd09b62b2956e8303010458a81f1160e19a409f86d515b62ba422c909d03022ae413691b50e6a47a2136ca03147e29cc565831b0cd209b44d98e0b125e23d46c48ba30ae615c4105883710aa17fc070905884db2b2c18d83e708b219a440185fd04da1a544ab89611bba232c2c2834884db29cc4ad8a031aa6221418d83e708b21b8c3348a3f0b860a34105892b203e23d446e83b30362418c0af41818c4e09b4020909d0c4e06045a4c3b5019e52ac5a441818082427458a82a7066e2b2c09f86d515b607c45838ae908b219a45398a3f1406189c12985c3199626cc4d68e0b125e37cc46c8d89174606042c488f50bfe0c9cb2841819bda15c40ef81e113e214dca1a81b10301332e153833715961b5456d8ae908b229cc50182531d564ce46a68c2520c22654399885903ba413c44e8767042a332c40d509d80822ba458a8627213a09b499b94b2a693116464a8bf926914cde8db8ab9027e1b5456d81f1160e11643348a73147e280c153830d17aa4cdc69b89b31c1624bc6c493489afb16442c480e11af94cde8db85f116e62e144ca904f168e1ea43d581710cc206ec8ed509d827e189ca5985658e8215925eac2971422) (q (ReplayFast.packedGroup 6 0x529e6838c2488232d541608410a94706ec0e2814ca90b1ca461252db8bd24b6c32e53518ffe200c1f09350a45b004c00a922d12f151e6a778da0a8c7147c2f3546195d62bdc6a28abaa807122c9dececb16f635fa9d8c67b295106de0db94faa75f090c54a534b957e537c764513f8e1a4a8435850df8be217a2836c3e1186e236c61283b10e2a437a512c39114493c1641e8a569e07005400b89789b3b367456a4e618d7e0d9c6ee4d9d95c644c45774d75959e2b44555856d199529b65368a9e9a473b2c54f4ce38966011c18249e18d0213bc4f0496982e6348c50846db8e1a1f541eb434180ee551a16dc7d306b50b5e08b803e83f72de44c4877313e20b5c3cc41f181b22d0a0f3c60f1022203420091fd0a3a144c0d6d61b0b3901764e0892d25f101060d681f100821b6436d805d160e0d0458281e715661dbc67141e7a75e3d94544839917e1017616d81e703f606b43048f0503ce017454781fb15722ba40d6860900820b6c5888b0d0e2e1dbc5398a3f14061fec2e1838b1aea2bd44b483ef03a2361e6ce8d5c9aeb582c2668bb998f24bc25a6d593103518560b585e8898319a426044ff966e18545ac881089832e845a1869085b701740208b110ede07ec55c81e7035a07c436c82db0e2a1d2c27f8b4d230e3ee487884c118322ee47874b4d95ea2cdc0bd8715151e29cc51f8a030ff6170c574896981be19a42b68b4d08b61dbc4b4893912ca26145b28cb10f320b5c1808d53217221724b4c38b01be2fe464e8d45250237a227fc6e3157218dc4b48acb07b6002a16dc1ad0c1201740208b1103f607c436c80cf26961b8c40a83d9282e002a02ec04103e21b640d681fb03ce12946c386091aea56ec16d87151e061f7c334899d1346266c27f8c9513122de459f805700ba01945d0802b0f2e566c65c820b0a4e155c2158923120620c4249831f07023982782d1871f723abe87894889aeb01040f886d9035a07ec0f38d870e2a2cdc0bd8f05094a35d43ef84ff8ede26744d18c9513122de46618ba10056445c3cb8cb9042613fc7574d758cd21fec2e18a6f13fe28ec54683930fc2267464a8bf91c022e840158fb904262b9c22d8b4300d235d484a4f05956e420c53e89df149e12947828aad1f72130489f8da29e0b19a43ef8db3133a268c64a898916f200ac3cc87971972116c1588eaf8a4e457a6c3c1fb0082361c75795bb05b659f468a42db956e2ad416d87de9b7b40dc5724d8783e2010436c81ad03f6033c75787df133a266c46d8be9102a31ec8368ab68c270a5c50844358c26505c40741f985d207e412842db933a266c4b88be925e236f42668d8683cf010416d8b1103ce2c3438b95bb03e21b6436d804f1772357216dc04103f6079c16d95bb27621c5c6718ab485b72adc585838d206d079e0fd81ad03e2010436c8f0516222ae4a0193bc80171dbc3348ab9147e280c565831b103627044df88c51be623d446d8cb1197210d4abd83b10186079c16d800b1166406470e54358c262032a01c76f0c12500c38a8809166e0764332854f1c6d500e304876f0cd2033c9a58fb9282e2ba4565831b103627046f988f5197215b4240953715e94ef6782804116221dbc0f886d90db6013c9de871510362ee64e089c31c1637cc4c48bb8a77b54ec0d64f059d0a3c1475781fb035a07c402086d9156e19a41c687e1133a266c64a88db17d238049de53cb89ce505a9ded06d10122cdc0ec8c230cbd41b61ec934b282e2b2418d881d0766189c8364f059d5e07ec0d680411e0a205438a93b183e2010436c86db009e44fc3ef529581ea461a89fc76f133a268c64a898916f22ee63cb854f0cd21dbc7008bb89e0b1fec2e18a6f14762adc334838d0fc226744cd8c9517f2327446d8be91d6605ec40a87150d2600ac1098f0515920f6c18d881b103a2fcc1d98c690c4e054460c8ae69e0b076403b817b13fe29bc2e1816b287e069431b80d301ea2bcc573845b1bd236d2759cb371029343e75989c0897315143c6426587b60c6ca8341fb8972343c547804116220cdc0f886db04a6170c1328b0d0e2e1dbc334837f1aba27044df89c3138e382c6f989711312211c348869303f63c5c379879709fe490429382152436247444e42658972343c0208b110ede19a40d681f10db21b6c30493af00f201dc9de95cf2bd61c5440d89c11c163804349913f040a0992687c1f100821b6436d804f073a12e4588876f0cd206b46878b0d0e2e206c4e089c31c1637cc4c48f049d5f18240d64d0f9eca4eba25cc1ad03e2010436c84b9230e3ee407c93af1fce343c70044b980820a840f884b900821b6c36c81ad27621f7c4ce8c950c124ebc03c95cf0e2a4ef4757826580f2573cb26862726720994197832d2529099699c80792b9e10241ac835f04ca03b40c992950bd61a0c3808202a77b182403c95cf00ee0caca518f63287e0bac14f86390c764f2a9d8cf6505424ebe3048b37019e4ebc40a4f65873a03cc0ec8f64a75f182496a91fd10124d2e2b195a6a6932054aa180f3166d12e60d681f100821b6425c86da9e072a345858399206d12e630486370bd24d24a2b8fb90972469c78153498c12582c20782a1227f18dc87386090bd2582ca9c84e723fa573c3a58b370f1605a41af821d26e14276113807c9fdf4f8c9fe4ed1a60603dc58e8fef27f9) (ReplayFast.packedGroup 6 0x38660db86dd00823ee4067846f08ca1d9416782cd1c3254f41968f8d0fda4ba24ecd685157d1c0e00a953e8237010408d86cd0e0654144ec87030082046c36681b70fb256ec2dc848123c6546c6468e20a3c72c2cab08aa29673482435d49d98e06010408d86cd0d96276457b8b0f0ce2500a4ecc7030082046c36686cb036e27645688ad70ce24c5a4ecd5bb167227645638a9525ee1c646f989872ae11fa636587d10fa61fb43f48cab2956179c32d85390a1a15aa4ecd5bb167227646468e8e93b32764a8c4b3995922c2c33891e293b332347be47038082046c36686cb1e2606dcaf2870326ca2ce45758af715ba2a9c909856d0916090c4ec8d9715214d960db811b00821b2c36687031e262ce49098d9726ca1dbc38a93df26f62af29efc76f0d96365c366913f1582539c54a8a7f0916090c45a8e9b9d361b029b2caf329de2a8ca5f8a8d048627626cbc3a101e60764a494703808219ec36686cb00aa3c4c3e987ed1b2e32ac9b286b1044a4f2427684e70e0601f404b809320a603b40b4930f0242034289fc76f26f52ce633d86b1149208b411293c909da1c0c73b80928e071e3489f411b9672046c9ef80408237046c58481b716262ce43b78acd00821f6455385bd0b72040c2408cb712da235caed411b967206dca7e8703160a1dbc020811b27bf1b5caf2411b836e046ca89937a943b56a450e470380821c0c7d7c6d72bca2ce2381cb39036e046c6c68b0b13fe28ec5378ae71f5e2a8a08dc6dd00821f642dc84970932439c2de854d1f1a1f5c9ef811b049a56a43818709082a0bd418a921f858a0b1c1af4b3996722bac57b8b09036e2c4c53b8a070082170c3b7958f15ba1b5c90f558f8ada1164737935f12ca1cb43959592a43f06dcb184b3996722b8c577856d036e2c14020958f0dae2b542458e6d1cd618cc3b78ac514ce28cc4fb83e126f6206cb448edf0e621cbc4e089bf0bfe37cc46d8d530d82487c1d8558f836e54c65829353ad362b12969cac915e653bca5f8a8d116a51e449c4b3980824b4c36b8669036e53f46c68af3147629bc57394ef15b252fc22c8cf128f20c844b289bf22ee52547378ee10e6615643c18b38a65b139c30385e6a5a706dca7e927f8cd2428e6c690a2a3c72a8ca3c91e29e07004c78150a3954651e4af84fd5925a2daa7cad17711ea4cb20dbc1b700821b1458486690da21b4caf28371a8062bda0dbc1b706e1288607b83a11441384e619836e9aeb384c4b2437180821b447ca95e50d8a1b4c1b889f714662b545338ae3158a2a7c577856d1aea2acc18d83e707120ad449788c511ea02a41a290450ce6428a6bac6c515c62bbc2b686d115aa122c3698a9f10560c8412189d9151224343e88ecb1dba233c3b3906c93b322d4086838324090dc602086d12bca1b14369837113b2278c5298a95157e287c55e8aa926a611641c483f125a60ad24ecc6690da61b444ec8a971aea3f5455549d98da6424c1f08669105611648bc856d26b623d4a4a89b30a9e2764b40517995362abc1c4831b1be1424e4f58a5b144e2a645568a15071249fa1b8c0410cd21b44af286d300aa0dc45608a95157e539c55e8243240e122c22c920b0d7e29fc08189650742052c5fc917886e301043698f950da257943348371159e2b44183856d1b42233a1b8c66906e22a6c52f8a2b15be116419093bd1d9654c424288cf0e66325461b802d1746418494643718cd220ac24595eb2ba21d9c1b8958f14f60c84849558f891619a49de437187420dc448687d10822182c0ec865e908b116476643718cd2122c4228d8b0ada35fc4b68b7911ae270c1b8881c908b19a4422958f1531211622c8cc9062e37744ab892b174621142c64cc988b20d6c1ac80d3040a3322af5c56d2b5d362e6c58a9aabb7090c9c34f959f2a20ac0204ecd808e0e0c7664f959f2a181432d85950f62033aac9cbf92b2637029b7caeb157e2b9457195c52bd53e5602086c51fce1b4c3688f950fb216e424095db26de2b349de8aa6a6df542c9b78ad7157a5724af5c71f26f54dbea858fe72bd611649b755eb958e4ef4550536f8e3e4dbaaedcabf277a2a627cad5db1f29536e22c94da9f2b2b4457b8af115be2bbc7f584591d1e33a47ca55e7803604720dbc6051832508c0db8598ab27564c2c655e58fb2325c2dc90e327bd576e7f395db2ba24c5e54b8ad7159e2af42b6931713190dc655f94df06420dc42d288f2abb75714ae48c430ef215b4245958f1541575e7f395d1991a3382ae4c77915ad57163bc8ae4ab8324b46f995c0a8072b3456e9403154d57066708306ab5f2b3ca018a98a86b1d5ca1a5593831a37a2ac7c321212235fa9efc5e727be17ba5eac31b0f9e23cc46f89751bc63e640a88bd483e303840f851df822203648ef558d91ba0ecaa3bc32107c251dc6125047a08e2bd2ac5c75904461ac2ab8cac91b922a52ab4cecb154555567658aa0aa9f2bc45b68a8aaa8f026400d84e902ea17baa9dc39914f954e687485e92a6f0b2ca99c19500f9046e2de9533023646825d7c41f08420b540d48baeaa6754e401fc03f0b79539628295c4a8b319a45594cdf863630dc46d956928b2337aa58c5490a8a111c04a54af8e8e3696a5593bf0bcd032e0658da50bde14442f44c8989de4ce464483b4a953484442a513f8cf644fa7ccc6711f31))))) (q (q (q (ReplayFast.packedGroup 6 0x5846b0d9610a65b1f4439d94c7265a1aac356847713962d2ab0dc37506fe29f2b08d35b2c222afc554911914fd58461f096110ada584caf888cf193a263c69a8ab4ac2729f44eb8a13148e2a2c857d0af056958464f58a5b144e2ab4541810d2145582e41585690fe21fe4331865b0fa2243c0ec94ab2c0f2e643ae82c50f8d322633d8c88ac0b1f4c9f755958cf61cec35586ad2afa08b411293c8aa1b263c4df54c78cf61cec35586ad2afa08a410f93c8a90324b447a86712aa950061128b96991308ac8e68b970e8e32229b9d57d25a759049508710a4ff0e844fa5079840a41e2848c3a313e930d661a90910fb216e42408b0902362ec4916cb132062323465c5091986a2bac57b856d161219a4566811b21223f8485a509195ee2c244158ddf15ba0c8470cc56d0cd242426efc82b0ff252044874c359c3230d4a7e8ddf13ee2c145338ae307c24bdcb44937b103617c42ff85fd0e2a3ddc38c8731137e4ce4b32932d10b2236cb35922d0bd222cc169815126e5377e70c95e51c321f642dc85bd0206120461a811b2c4a36344ff8a3b14de377c54690a3156e0e843fb50a386420dd4aca4ddf94de28ec4ff95f706fe2adc6c78c7311a62a8c5bc8dde9c33500470c8aef0ada2b141f08c35160a299c4fb85c325ee206c9bd9689138226fc39787310bfe236c7cac83b10b2222c459892d06423bb447a83b121960abc12493868dcb24b43724e19986a53f43348e19280230d408d8d8d25a6543493f8ad907460f8419084590fee531c3e88f949c33428c61a811b1c3249fc02795fb2bb7194caed84caabf7179c2f4840f292e013c7918659099538668518c3502361fe41d183a11c3157de1f0831b2b2557c619092f8aa1b3634a7750a3986a4324334950d0cd2500461a95f1073e428aa86d401186a046c3fc95f10fee046c3e9950d0bd217bc329840f098611042a084a2abe315b49ad88f5136630943948a8d22322adaa00d643186b20ac08d90111869424e331865b033a3b360dc81da986b57dc61a837302363b3456294e70cd2424c1d083a329022aa49ad8a9528022af2849cac1023629fc849890f1579424e22c848b240e22d454a8939073e2fe46258aa89d9b57dc61a837302363b344fb8a3314ce0c8484983a107462acc54f8ecb272324b415a509386e62bbc2b68a89021a2db446a88f90b5e122c4878ad49d9b57dc61a811b0cd2424c1f08ecd07420e8ca40917915a13b3619083e11456297c4f7882b02362a144878ad108b2564c7668aaf073e2a6a849c669186a20ac08d856d21260e841d1935b1252233c4b2948127220c1aa40c82b0ad2520432d81452402576e264843b2b95424e1b9882b0236243c84995f0921f20ac2b486630cb60674a5581db0132025c48793158f8e1f143a0878ea1270c842b68669262930d6415811b20222b7c55f83e106e620ac19090932bb615a432d85f11869424e5718abf07420e8c8494c3595062db461a88ceabb7170caed55f79056046c3fc4c01871e3002af8c3212be157d633488cf11a624b44948b79138215dc2bc90b9196a3b8459755f18cd22a04542856d212342449c855eb8ada55c2aedc9eb14b62b8c5418acf15be19a41f0832106fe2db44678c95186e236c6c48c4917af43745eb83b2aba70c848f38ecaaba3366c54a55c191ea0ad2acad6a30569564e1c580df2aeb44ac15a5571864224a446792f8aa8f0dd461355378ada20747e989beaa1b54641ad835d2a1a54daa9fc2cb00f954c62b6951b9fc220729c8c56d0cd223cc5b784591cde5254348876727215466063819301f954161d187f6a8c70c5c3e68b7706b54f7e33493dea8c32afc5718adf0cd256ba9f1c91109694f7e22c905e9c472ab45598aaf1c462aaa810caa315922c1455b90212ad146465598717156942066e48a929f5f4204a1a91fc8237010408d8faf104e464295ccdad101a0b3c205819b0cbd43961ed8b9ca0bf43942c44faf823601047c5c8270c1236b440691fd0a26518a789cac52b562a525adc825253a2d6ca144e018d9a07ba5ddce8f16f63ba20dbd1d51525046e08d804117761b2caf2411b97763c4c7dc804117761b3408d81b72aee046c0208bbb0d9a1b2c0db89d92cc655d43b78e0103de2a5455e82432d5538062b68aa921062a4c55589df1436293c1f08c7b26f65a2424589c1137e3b7c398872f0bfe24ec6f988f511b621542d791410ce60ecc05d88369777010408d81b71f5e1b5cabb81b700823ebc36b9531036e046c0208faf0dae3e2c334905f0e524d6c5dd92b9184a0f844d98e0b1c02166c069936586ea28e29a9cb7b16d5417e5648aa3156e08441c4905f26a62eb27d7cfaf1f154d4e2f88715019e16527d7c6051f72565489d90f49f1701047d78f8aa62f281c53b8b1316122b7457b90312b1d4b4e3348d8d25a54bde3b78b049d433a845595209a8c22a428f1c51f0ec93e2e08d81b71c33598cabb8d8d26a50d066f995c11d1d046e08d834114ab3c4c7dc496f8cfe3e2a1a0ce19023606dc8f18041073e1b5c0db83412276581406785e708d21d942c993e28683010436b95e5073e06dc1a0920912de54f4341832d043a50ac2ca860d27fa4ba4b1e96112ba610424b7ca55065e03c44b793fca4132824aa384a0a3c71d6c8a64e19823606dc70c8e21aa1656ecb188d8d23c5) (ReplayFast.packedGroup 6 0x2c4456583db066e002a5eacb110c122b2c38b8bd4936f182418d88291c324b3c56d43b582ea541c1da8b14889f182c90943b582ea19c458686750ce619a43338acb15ea2ba42b68a3f14e6280c2e183b51622113c07085ff136e4182227c6750ce619a42278731227d113e1ed831b089e17f4aaf8c2d1181113e1ed831b0ada34dc4d989ad125e24ec46c9095106e22241d990cb02be06c42d643b582ea2c1c5658af515d215b451f8a7314061cec6788265125e23141da844f01c217fc2c5444f87b60c6caaf85fd2d124254b4687830c66113a1dac73b02ea2b2c08d8265118a2ba45398a03147e57dc54793b106360cdc1538fff076a2a942518cdf0ad23db2aafcd5310aa20c444d80d9068a0d241c48216aa0f05d458a817515960f6c5748af50ada0c6c6ee89ad10023124284871520c223d44e083372c922c1caaf867b2a0d592651f8a7314061cd441a881b103a1e0c3198cf11655591e070858aac771cb41098ba0ab270fc4ac9522fa29248ba8dcc82723712d8e18c8b6280d70cc403555a38d02568aa22c56f2889510696f9440a53b20a494e8ed92851527e1b581130222527a4d4d2c9135131a629b8c6893574b244d551c3814e470a74ad4171d294e4e0b99392802300e400852cb814a4b2a5f0c7cb17c158d603b94b29d070c6c7414c5b8c62316a678c49119e137b60138dec841f0cac107522b802e48aaa28c1a128a1524e4fa9492a6db1c049b653f580f64fd29f6c24327d901ae14f806aa39f0cac8e74003866e000a122c67504890f0603d83c0ac5b164cb1655738b0255caa87c3312a1d1dee338877aa3670c6c8d947af80ee1eba1dbc31b076d50ae196942aa8830b3ca20558b8fa252329ddc67f27754d762b4935c9f4b1a0c7d24ffd8cfe562a27cc4f91ff913ae04d84eaa43713e490d52f58b264bd29dcc32b27714aae21e92aaa5bf0b3c96f562b8146029421350778e8641da122c773048a1af2b14c77300621af2b02c77116554ec639d93b0abcb02d41d9557f93664dce9ad88f49e4319ec3a186ab26e61ab20bac175104e3c82813c81b204e378aab3cfe712511a162228684a5b72b7caf88a82a573144c3af4f8b8a821322790c1750c123e2c95c4ccb868a332c4604df1a86a1d346284c3596062b5c6f88aa0866b3c8456f4175823630d40ba87d90b7212043f887f70b7a20ac1b98103066a0e7c96d867b2bca439c3eb52dbab765a5425bc81b138224b46c7433582ea1f642de8103186a046c3f8882b0fee16e4ab3867b2bca1f5c066833503ea1abc35684b70e8e52ac96d5567a6b655fc1d195772cc6595cab3871923922aa2abfd57f2b5f2b3455d8a9121ca42d2abfd35b2ace2aa45648ac70e324722ab3d5bb10365a94b154b7b96f61b02a63cb7b1319518e7658aa6a5d72b1c8f2957f1ab930f661e946299cf08949754c89ac6e14146f4493f927e29425b1c0df06f22d8a0bacc35023605d45668aeb15ee15b46448ce72062206c4e0892d280757c47658a91154e0e848efd56717ed339e57b882b2c1641e456e8053152247949038aa6991305d457b8c89159a2aec1ed831b15d615b4521837523be42d400189c1138e231447a88471d6249344174c89905605d455d8af715d630d408d960b1912337ea63910699130dd456683db0ada2c3cb14867115224cb4a014175986a05d4673811b19be2afc56094e715921dbc40d89c1125a37cc7678c89152a41be121837d1cc6366a767cac90ede206c4df8c3720c225c44e08df3143e294c4f18ecf158e17f438c8f41131e19c437a83f3064a0c8c42c8d53116620c48e8848f1909337e08d8c3502ea339c66f8c890cf60c8483787670ede41b44679568a0df0f848374c898cf60e7c64493ef0fa631caab3c7d12c09337eb1a8cdf290356ec40d937b13821c5419088f52902199c8e64ce7823620acb05959520f2014c8f295670683014c8f28f81215e24b47748ce70ada0d028f2c22b073e4bac140827d061609421a0cf81215e24b4a4095550f961de41a050af87c223ac4d989c1083e309440d82f70e2a4792673d5af2b8a3b1c9bd871519cd41e61d087f89897037c49788c5189641e41a54cdfaae656ec9bd417582ea30d49ad8cdf215e278c5298a1f29ce58ec55450af87c219ec08d90af13de2bcc52f8a2b155e1dbc1ba937b056a1c5446286ad26eb081470e50af87c219ec9ad811b0b8642bc2b69647156e277c50d8a4f0ede3f6440d937b2d122a4c4e087150e5e1cc42f885ff11ea1ab499c8d530ce619d410f93751315591e2e190af0ada0f849ad96470ede41be40d9689137e17c446d906eac8f27fc51d8a6f2c7558f64eb8a13148e58ee1ba82b5125a23d400892bea15f0f844f58a5b144e2ab4573876f1a4e0dd415a937b0a122314398966c99bf4d6c66f89e314a6287ca738aa9158e0dd48574cdf82ea337cb15cab7211258ac55a4cdfab76206c66f89beac6b2b9c57295c52c571c649bd417582ea30d2883c67b0e761aac356957d220d58a618d8d35118223146ee86711eb905d608d960b105605d4b08d35b15be2b044f78a5f14562abc1f0959306ea0ad4542892d1dd24cb61d187f882eb2ec43e8932d2c463c9ca4b961110561fe41d18055029207640eb875d02ea1aac00d957d1a3a179ab11c7d10bd217bca55957d0ea21aaaad7cefb2b5d)) (q (ReplayFast.packedGroup 6 0x5d44ec863910561b1435b90792b2a014c97549d982ea2afc56086390c4e2b1433489d916b61824413880d1592204438a876f23fa34649b0851d0a32220454a8abd09024d024eccac1159a53f4abf86b78da237b21a0cc4b18c60d041b8c8271f5d0d061b88671068205d4313881d137e236c61b89c1125a1f2c31c863b13b21adc52f89ef15ee51746248c2507c2418486e82d30bfa2f5c1d846b78c4e20744e0893b125a19c43e486392262442c83694030c4e20744df89c1127624b435b506d8d961b3418346b791b630dc3e587c90cce189c6248c2507c241b42f8871507661e344f096670d5a0544273822d044a01f404980ed065e034408185b30d6e4e1a885cad7161e1b2ca40434182ea18e441586c520f237b4aca8341161d0dc61b881750c4e20744df8c37138224b44ec953115ee2bcc1f093671e823b2c38a8af1153619ec7cac6cd2399276657592db13b20e8436691de86e305d431c882b0d8a41e46f695950682014c8f283709bdb20ac2b487f925c64bfa631cc4b02ea189c6318f9516b61824413880d25aa1c547f395bb2216208c5158aef15e62bc44e091bb0642382c6f98fed18ae2e8478b83011bd9442e2b68fe110453e560ba86390c76189c7ca8af715de51749b3881d21921c5438f89c110562bc44968787076a3b2c54d4f9582ea318c31385c30ada442c3e586691612299c4fb83e12d1a4d9c40e85fd0bfe27044df8c3711b643747ca510b98c605d4313953098c705d43138adf15c6442c5ad8609104e203457387150ede318c44091bb1382122c54c892d159e3cac96d510b82ea18ec31c8d850c4e2bac9b7964326ce20ac3c38715076a344ca304c4b82ea18e431d862713be293c55690d505a6442c3e586690ce219d4a2c8ab51c72312c55d8ab721060f84b469367103e1cc42fe85ff137e354c46d88ab2269442e0ba8aaf0c4e54c455650af8456339c13ec28104fa0b8c128507f8e2e1da45b7897503f641fc0d24f6d8cf6442a66fd60f151130f65fc8c37187a24a2434c86901c520e68ea8a9a834b4bc46bd84d68017002c313863b0c7220e43e581a5278e19a433886730cea2b145638e39159a2afc52989e3143e0cdc6258ac90ede20644e089bf118a30dc66f4e398c12209c3a1880c99bf0fc459990611a6e451c284955e989738e466f49b78cd21f248578aee834b18e43138337034a18244138dad101a0f641678ed50816066c4db88270f9619a43388c4b1eda54e2857cb051cda2b524dbc9b700da3f9a7b6c82723d63db43a181ef1e564c1a7b6d2f7103e27040f788c51e5645e2625cefb0e862b8a5ebc85911660aba0d2c5c30c4e2f5c3e486670c720cdc3348671034a337c40e81ef18962704366893b1eda2bdc8988adc9edb20744df8c37184a1c54355957d2cce2c2c5788e6d15ad337e62586c519be2bc4a9b8ad698972bbca9b8ad4947b2f0489841a58cd2170c3138bd7066e10343e587c90cce18e431d90af103a07bc4e089bf0dae231461b88db18961944324864d147a06941ed8d3515220e8c9d541a587ce309438a86ab0d5a11c48f68467040a08a410f84c9069201f401e80d302d2069251ec6750ce619a43e583371612299c51989f7160a28f41f3895b21ba17f4aaf4c4b918a1b5c19b87f91e560dccb2f8c4b2c222bda625cf6d07ce312cb1e565f96120f9c8bc56578ca24c3a857c6710cce0cdc41586d10ff242bcb2687150e764d9c587564d90561b443fc85691a261f1c3568015058a09a411750af86e619a43e58b0914ce27dc857892d26e700441b44e398e76344a5d2c6d3265920e600586390c76189c41c8ac129ce4f1c55f833726e61824413880d10220b3c205819b1c722af4898893d16f259345d28ac8ac9b1c5455f89b70e7a2b1462193609c731c5441391eb0cca2b242a78e38a6e74dccabfcabd2a6f44c4a83c93b1d114dce19b950715921dbc40c93731381541e56683371a261c54abf8b329073002c31c86272a0e209c304880d10220b3c1ec83371daa102c0cd819f107254dca9cc56b0cc954dea9b831b2a7215b4a77876f103e07bc4e0938d118a34d4542553986361f3c49488d7137e54e46319568ac930e943fc5539a71a318ca6a553795be2b9c3b788231382271c4968df3108e3fcc54c953719c22b3aa9bd38d25b520e6413860910220cdc40682cf0816066c0bd83d90e2a0c6c4db873d107247aca9b8ad115de3fac22c88231f2e2702a9bc56d11ee24a447c89bf2262572440f483986362b7c4f58a2715c6571441189c1118a24b447a837516da15dc2bc8838aa0f002c313831b0b862f5ca9b8a5f13de28ac57b968d07b617f42ff881d138226fc46288f5186e236c2b985710b0a43741d8834910aa078441b4d1390561b442b48d12a2f334d454443b586160ed25ebc31b14b627ac57583db2d1a4d9c40e8509137e30dc46d8bd69edb3db454850cb9c222a8a6c2c013002e3612832d69714293f4e0098017002a26427b6c3db1b7d37c61d18f009b0b00544cc483986ea38741a2820b107130b63b48ae497ab2b441ed9178936f2094362925f1be1130684a84c0876b1b4c3df400b82ea046c19b83b50c12002c3348671160e2c3483b90e91daa54e2005c3b502ea2b2c57a8ae90ada002c5838d8516223f4c832400b876a05d45658af515d215b408d89b717aa) (ReplayFast.packedGroup 6 0x4c5c4b49513207e54b43ff83d90be23efc1958b730bd2179c0b58ea50fae07dc34249698b86590c98b90ff29620ccc0b98b730fae17c44b495f307b25bd406980d10206200c4d98e0b125a5a6c75054b1aa7a1a0427793390c0e11fc5168a0929621282b55c81b138226fc7058c3716663a8299ad6fb0c0e4cd408096ff0832026c72394ab0be210d495996f90cfa1f5c19583c92d5617bc366957d1b59578e4e089bf1be630dcaf156ffadf652ac2f89335086a53b495996f90cfa1f5c19596ab0d9a08a435687151f7d5aaeb5595bb1f7e206cad2903f2dfb1c64a604fbfab763efc40d56fba66a4accac385e902d6179c5b9810102465be433e84e909c6548c3eb856b1b5a0cac366865d1e4e01540ed814b0fde196ab7cc993132255b44d053358cf64cd430594ab242657e414b95dd256613b42f184ef0db653b4049878cadef274c21054ff8cf607f4ade91db07ae1c045ae5335a6722dcc33d96650bd250fc9598ca9079a1d1c99a4101886a170c04c817102021f443e985e90bde17c430394ab229655f40dd8f4d1b5a590c98b90df2a2640fc3ff50dfabba0a5c96f83d49b5b1abc16686aa820310d40b885c31b5a590c98b81011eee40fc86f87fea00705c470b41019b5a026404b843501f6400c8cb86070c1652ac87f82972a7a28449c992ed0201400e21a95b101f6170c6d69643262e026404b90030be252ac87f82972a7a28449c980e907b2034cb7a500383760264a7f90030cb95bd640189b31c163a84a28c31906ea499a6d6c43502e202646d6945101f643fc04896f3866632a2ad8c0fb02e253b40fe809081f7025c04c80faa8a356ec40d89c1137e37cc61b95b11c2e17c4303860b295634dc4018e4701fa53dc1ec832b045a0d7a6d6c09903ae36b4b7880552de6528c0e283a10292514407f8b730c0e391ab79d6f10132075c9f38171086a53b48d796f100aa17a42f787d72566182cabe832b01fe40143f7814eade30e8c7bc4dad8132025c3c681710cf613742b5865d0c1652ac90982972bba1b6a21ac8270c1236b421a94170a32196ab08d5132c222c12b77d38315655bb603c80770ec952ee553824329755bae4fd8a3714d62d42b74c9f71466299c5a856e78a3e1d82b72c243003e5b8e3b78d50adc32aec18c8abb15220de46fc5463a8c62b32839d07316115b7e36996c0adbb0cac752816b1a9916d619587d721fe010c0b995f30c8616d400980d106a63532959c67f256535366a683d4adb716f42dc8117092e0eec9598f9e85cf1f1c3de82e7061d5b662219438ab93572456a55cdab9a1c3aae4d5c901162a5aab0d56115695b5e5758b0915ba1164a6256d58e3e2ad2788cf9f023a3c4287fc33121fd33a65848add161e2e8c6748d5aada71ffc69b94c10e3e2acab68ca8315d62ab4b4ac3f117394d662dc85bd2d2a12649ac56938b7216f48719692ab270c64ac956cf8eba1aaab66c81b1aba530487d56cb89025a92b64d56915915b1e54a808b15895b161d08f0aad871b5cb60c3a31e155afe1bf8a82ad7b1b341cf90aead6f1b743fb56b3a0825152b56c3191aa15aae5878abb1e722a9a9acd1a70bde4d642f456a3ab765a8ab54d5bb29d227046f98cb6ad4b558c6cc56a3960632346cc56a1a1ae542cadd8fe729d226fcb4e802d138e211c2cb89c3131227044628e0b087e1c5c8408dc90d263e4c18c9043142e2d0ab4ec08b1541435e1ba90d6a323464455b569b86ea3592b4bc19f02014ee6199833113264ee479c8954ad2b16e42de84412d27469c2f756918b72438c2f3568f859e104ab43c7d91d455a1636b87f089ff13fc21a56838ede59f61218d509c7f38fc40d56738cf658fcb3485ec9aa3354440d566f9bce0f3a664c669199159ae086809f813e36a2b34c16b242547ee49788f50b120c9419191faacbf4b1c48d5611953e2c24b548b02a93b0c9441b4a35946a2c4a7e7c32b0d060a7caeb949d0f0a00540b883d51f9e4bb2af9c17312d257342f74ceb8ada33aaaebc787053a5272ae8c39f0dae5152ae6c4e725d957063b291e3171556563a78ef0a35f19fc33e91aeaaff01e403b8760a35f007c4c98997235e2552aa0c67b0656089425e4f9d865655040b98f9d041e0d4c068553980ee08b45cc5531a5da01f40b5820ea903534c4b18dc8a8c30e84a1a44dd8cf61d1427396412cce58fcae684dd0bde05ccb3d53ef8d9a0e7c9f7543586564bb4977835b045a03cc03e54038e8a3d8a9e3d5f30d651a7e33d87430d3e4eae35880cf0d593dd62478f74a6e71b147b6536f86320dd49b9910aa6af0c6469a53558ce23eba6c9ca990712537c6c95341a86a505a98dd31b1745471e8e38e10a5d70c641ba949e9d4f37cc7535273807600dc01c920a886b10d440651df8dae541207dc4ef01f54736277871288bb123c22e51bb9be624b418c927311ea15dc2bc91ff106e1aec3b88860a26b1d9c6ff510b86320dd4ae050c983e20d0a836cd3713663ebe18c88f49d9f43345994d1986324d52631d357137d312e56f95c52bae2b3a5adc6cb0ff127668648aee8d6f044c0888b2c868305d431d83411552539c55f89d906e22b3435b862715822b243b78819138224ec8988abd0d9624b4767867b1b7629fc1d090790ca24c3c5ad804f0f962a541218bd786fa0da25adcdf311ea0c5c9f795d08d6f))) (q (q (ReplayFast.packedGroup 6 0x32fa2efc32b18d60f5c97682e1197d135e17287c4887f0ba4223863b0c72189c05786c5105641e43f891070fa210fc26b879305ca1f1465f87bf0c8e1d740b585ed2afa13cc00e900489af1f4c3e892d909ae05ac5cc83a72429135e3e987d123ba0f5c30582990bda55f480242e9888e18ec31c80af0d8a4b64415932d00a65af4294830b197e177c0b582e907b235343e987f085d302bc96c84470c7618e441586c5265a014cb5e852909ae0c2c313955305d21e4ca4c83b504fe1c5448e42e9815e4b64223862710561b1499680532d7a18ec31c852909ae554c1858cbf0bbe05ac330871517621f4c1eb82e904fe24761b9891d0f961f344db89eb14b6289c8858aac936f0c6453e8aaf2cd62ad248ed553123a5b4440e491d923a2abca378a84923b15b494996128cc320ac362932d076a0bb493687d307ad135e39d867b1c29111e05786c51056111c26b809b0ac21064a768661123a1854303860b29561d7499a8f6f074a0af416394cd0fe519862b086c510564cb430a860b29561d741868f6e8c2b1984a2585e889af02bc22384d725b2185448e89b7137a28c4303860b2956391c99a4a3190562dcc51896dd044a08b459c4be596e60a641478b39aa46024a518d2ed07fe159c94749bda8ba3f4c6c292c1137a42ea4dbc91d13431b144159648923b015436292d9105641e43f887d10fa6588c0b594971e4e1d745cc81490d560e9c4e5957d079e179c3c9841905ca19543e246158d8a20ac99680532d7a14a41858cbf0bbe182c30a45df86161b143ae807d076a08a497e827a8a534cfca2e8d852582446486a44d790564dcc39d91b71a3a11dc2b3865a888f1b1441581712c461fc221fcd85002e004c00a945d1fa63fdc4c9434195ee2bac53b8a4315ba2c3c87d933f154e2a442b6848b0ce20b4c0238d99167239744b585290c66244c25840af8fba02bc005c00b068109d65628ac91b1a2b32080c93b296102be080863b0c72189c2e180af0be2178430482752456590c98b95ff136e0f641958d4c84eb02bc30494ab0202182c30385df0bc218ec31c86270d0e099c7a695e306564bb46a6801284cf19ec14b92130e2102be0808639094218ec31383ad0b8610fc7508fe72b76099c91596432a2626844ec82d329d23e245188e2b0ada27044df832b07b217f44948e0b127625c46a683231b7652c40b581730bca13a437986f507e63a941d0828b040a22cc48e82750fa2111ca9e821d015e542a223cfe70852111c26b84490a5a1a5cb514275874224343fb86510dba09bc98742678202189c7508789087e18e4250863b104e204440683d9080a1004a0b8513264a3e1407f8be51e621f447e585ed077e0f141338d672a01099e1d187f9029609d41338c1b0079359e3c496f9002a5a841d196010ff209d40a54be597ca359c9e18e0b1be653dc98394d522e62b446df8a809e633a8c36e87f09d4310fc080863b0c72189c2e189692456590c14e9317103a27644db89c10ada0cac49d8dbb09d20e8475087d11e624bb47b192ef059a4b92798c32b00f6139c8ec87130e2a1e4c7988a309d430404313843f12d2170cb219317136e27642b6881d138224ec6dd84e907420cac31d8f8708f6243432686510fee4c3c36e826f29924bbc1ec95a70e2a28c24dbd643103a27644e0856d1c163a8418c89b711e925a641384fe887f040431386871c7225a43e887d326822684add881d1e9a27044e193ef127637cc4c4843f1d1e52c438c8dc9153244c454b54b195ca44c456b4f4d934220747a68f891382271c28493b50ffa23144968847063249ac95f83751c3a077c2108597179e3ab410b818928c94d064b487d30fa238e4080863b0c4e1374b39957d0bca53fc20c95091a9a1c541ec8a31903a27044df893b186e2004a8f49699c7204043138a3100a625a49e195bb29d227046f993412d7a10fc747856d1cda5a629a0d4e9137e30dca8e93c31e9a3e249da87fd29aa3d049834f89a9d227044df8df3186e3e224b4ce4d12d128c671c81010c76189c51896f100aa2684a74843f268224341d09656a68326fc61b89c11be653dc77a926b154138e64139341102128c671c84dd28c225a665490ff2ce60ccc27789688fd336b4355851300f913a65468d8d151107de99c8b730cf659ecb3485ea820310d42e1810103ee13a4b2193170fd2544c7f395bb2d6a40fc4df87ff12e217c42f384cd0de62c2c6c68b028fd31f4c3e887e90c0e52ac14b898b0f261064aee90df26da28b24c5c7d30fa256e48a592df0bc61c423f4cb730bce5994a1f94b1002a01ac97382cb146113a60fb87d30fa2040421a898b09d2006c0b994ed16e617bc20c8607013613ca274c435020207dc3e887d31316578c2f3957d09d25bd400e87d1044a1fa45cb56f5aafa26847a68fbf2d6a1c543fe89c10d6223146f982051c3a53da274c43503ee04043e887d31316578c09184e92df1578e2f886070c1652ac7a69335845a38f27a6d5e32d6913a63e885e90bce561ca91816b09d236b43668f4d0fd21fb402a81db1e4e052a4d0caf715ba55b4587498b93161064a8489918e8e52ca4c5c4dd29da56e4ade868512d207f40b59213074e448a4b4c98b1332265c4c8801f11ca00cc4d089430ede122c2b6910b00223b72342c4ef267252ac96f95f883ef10d42e193352c86) (ReplayFast.packedGroup 6 0x1b6e2f196d72b92312c40e8b311381178e14e816f093e383c36d81730bc51b963e287bd05c20c2424f920d0ec65a3c289851d079e28443ea8331183d127e39f8f5508fe05aca4785e2876b03ec13f80af25b20ba441589bd16720bacb6b83b52a521ec424f95c91896542c5988a3111d61c7c86b859713f628dc15a8ab4893f153c04d84a1012e5854504870d0126199c3e887d502e62dcc50885f107b21fd41b9849f155a1b946c9449f88f6111c24f845901a603440818803184226cc5578df317c252521dac3b528d12ce64de80fb0136128413f80af25b20ba4a7689b70f76159ca9485e32dae57246258b3113662ce42f896d29673026c5f282f5049a007427985e69663382c6f994db29b126de415865b29560a3c18487c305ea4b7c4db49bd81f609fc02a80af25b20ba441596d7137a0b943df83b58e2a0ed4ae48c4b14633f9c223845929ba27044d98b3312f508de04b809b14121d0404982370d06543a4dec5df0ace025c96c882b29da048c4de860b0caa03fc0a49648937b2f942f4816b00fa0c243df82f52d1e26de792824c8bc737fc50480928bbf20ac3e2830904e752ac32d40fd82d65a3a07dc27f05d202bc41580fd01f609cc19585e30f56177c20c94ed0cb6181c30592ed2cde38f22efc7a1019e1eac04c85df09421e3c0dd8fcf02de282432e92ed0122184ca5545e3815e0ba413f827301fa178c2b38561136e10640098017002a51747e995bd2ada264a4dbd2ed065605c480183d50c1652ac6f382971c8e3a922f1c32b1056178c20c94ed1342196c3e186070c1652ac330c2cd1c79178e415861502e20cac4d08c6b23b60f5c3e183ff29562e34b534273815e03f407d882b04e6178c3d584190c2b06ec33145e384e602bc07e882b083206ec331827f05d202bc96c80fd01f65b5c1398419038a05c43d890030be252ac2f195c91896542c22c94dd13662704b6645e3adae0a5c38686670faa568c1ea80d307b2127ca288aac893f11ec2238459100651444d99395155d111e57789f71466299c2238ab288f72b445118a5713ce2aac223c56d221509ce05792d905d209fc07e80fb105609cc3b387ab0bbe196c2f896d70cc21e14ae48c4b2a161164a6d895712be2e9c6048dc11d1d09ce05792d905d209fc07e94ed01f620acb6b8273088e0c3c16487bb058e268415e83170662336c1e995c91896196c2f8847b2a16116438f94dd13665302223c4470a9e1584781945d1fa6361486a866908b20c64a4a4447adae03f4a76882b0f861c541da95c918964834b478447079e0f4c18b83310cb611ee7f385f10bc6388c18594cf090238fc7f294db08b2255c8bb8ba71afe362a185d0bb002e0c2a223cf4f171a007400a849f299d0ed6b1a8f5484e709fc17480af25b203f4a7680fb105605c4ad895c9189609cc1d2811f039607548ee87f484e74b64ad881712dae20ac0eb9423039617c430394ab2296040c8ed87f5062e0dcc1da952704e60daa1dacd2706d63f94139c8cf192a536a07ec6270c7218ec22340fb84fe0ba405792d910560ed407e8419013205c430a878f01f63f3c23d93b3012209cca5592ed0c25185619594670ace4bb41ea938105862ce207ec0af10560ed483c832b04fe0ba496c94ed134226dc2ef89bd0ac23dbc3c28615241a52ac07e83c0936f0cac79f87bf25da56f43b1920d059a3a921dac27f015e20acb24827f00aa02bc96c82e910561fc4b6b83b5083202640b881d7038a17a40a485f10c0e182ca5580ff1c8e184c7aa83d9058e1efc3b38d26876b1f4c1da89a1861e0af416383ce876b53b43e983b50ece177c33085611ede196ca5592df2349198685d808b1e05177e04c95b10f1d0ed6a338f3f0f7e15844db817102d642ec00b801521aa3d54185cf39132509fe057882b0da6247405792d910561b4c996827f0c4e18e431d84470616014c17489a10f26526417583b50f8a3cfc13d87150a9e0b343f8807d0fa605ac1ea83d90bbe2bac55683352391177e21f86610ada177c2b692932c7a29f24d0c6d325b220ac4d087f0846b0b3411a49a186161b4c3e989a1076a3cfc51887d323ba0f5c14e920c888f51747e995371b0909fe057882b0da64cb40298447012e0c2c598839f04fe0a04a4c824b044e53b4a978092966302bc223830b012e20ac369932d00a60ba496c8b310f2652641da8f3f04f60b3459cd4ab287e1d8a598c0af088e20ac369932d00a64b643f8830b0da61f4c4d083b51e7e26dc518c16b00fa5a3c5c849b7a29617a24d0c09701360bb497e83d7079e2cc413d4447815e20ac3698447123b0e7c3fc4447815e20ac369932d00a64b6422384190a52158430a860b29560c347b782c3059a5a3c13d8deb079d111e0578099088e1e3c0b886d325b220ac80187f10c1652ac3e9830d0f7e0b0cb4783d4888f02bc22387411b49111e0578171013220ac369932d00a60ba496c891d0fa617a46d285f1061a0a5c98a87bf07aa153c3b383d905961fe413d8373047210fc2238aad066a3082223c6610ada5ab4223491d997a02ba330c9ef14be28ac55795931509177e18c844794fa2aac559810d0916116488a443f95ee2bac55d8b6315210ba6057882b0d8a111c31c863b05d210fc4de89a10bbe1e4c17282eb197e1efc3a88f628bbf177c0b595190eba0f0403e85671a22)) (q (ReplayFast.packedGroup 6 0x590c21f84e916c65bba08fc0fd012e026c07d80af023e590c119963113b215b413f862703ee0a6213fd631103a2704ad2892d1b1a08de4fb8a3314ce4dbc55941f7853a53b40fb8f15079e54f43ea84ef2672390c38985f10e2a1d9c5a041f7a9da0a7411b860725be262c5a581f6846f53b499c8b8501260ba43418fa71bfd08ce36b804f265a0e8c97f8659261d047e07d80af104e10d427f8f2b0c4e5a84a8040fd81f602bc11b81292c8603f436b824f2c6213a44ec82332d6a544cadd89c32b4a262488c908081fb02bc11b812901f603f43c4811f245618e42ae94ed04fe54f4198831307a20f3ca25829329561972189c3d928be19742f895bb1a4e10fa13fc55d092a3414b01411f8252047a07ec0af046e04a407d816f245618e427694ed04fe54f478a81fd01fa42b213fc4ed0c7202bc09480fb092a1a0499c8a090d0a17c430394ab089256e4afc83170fa61c543fb837304fe0c2e4ec84e9133e1ffa13fcb091c3e482211bc0fb015e08dcb21827f049e58c44ec856d04660a667f395132b765ad44e089c32b4a23d44c48319210108ce189816f245618e4a76823306623c5414f868305d2080a119c55d0c7254f411984950d024ce47b586850be252ac3b3829705a2206c38a8cd884ff1b5c027932d0746576ca2a95fb2c3a094211bc827086a13fc79586390c76435400a8013061507de87f80928253209c3048811080a505c2b181bc81f702bc365849f025209fc028964901f6026c04b83a725fe194c3268b73053103ee13f8129093e02bc36581f7049e08dc294863929da03ea0fbc129093e07da13fc129093e02bc365827f012e04841da824b066605cc06896971a99092e125867d0cfe024a125c0970136177c049824b043e543a2efc5c308ce1aac6d687152956548c3b0862709ea2074aa989c1137e24ec61b88010ffe063c22789eb14b60fcc85f444f96662abc6e98a7c876b0a741da844f0bbe024a227c67b09de119c524844f2ce50ed619893bb1bfd09fe0578129093e1b2c0fb82370a5218e4a76864f04fe178c10f957f076a1abc79284711d5601f2327c67d0cfe02522f1cec304fd0ed6abf968e84ff28a42338094846f127c365811f8c7605c4a76811f039607548ee87f10cae385a0fbc16f0a5218e40fb416f8c7656c2094c49f015e1b2c0b7823704fe026c1d3829900360ccc0b98d4d23b60f5c2098079295613cc0944299a35e12841988299079e0f5c174816b2d1e1ab21d3c09b0cf60a741d382f1076a12842efc33319a50ed61da8f14894340142338092874f0a7433d8eef06660e9a1dac33105d2543a1d3c29d0cf637fc3899005087a024a13fc6cb093e08dc12783a704fe415c31c87d10fa653b41da80fa893f182471c43b589ba09fcadc863909da599434292df29da59ea1d3c24f0d96209c11b827f0c7253b407d81f789da07dc3058267295503ee8d783a7093e03ec23384710d520ed404a40fb8d5e40144e580fa893f1aac356846713964ee41e743a7893e1abc355957f074d127e23384712772025417486ad076b3aac3b042e993962cea13fc017002a435400990bb06ea007c139c3192d0508de31d81712b6253b480191af2956455c6d6416f8d96013c99683a302de025c987865129da048ca79416fa8aa094410f8f2525520a02057c7dd015e002a094c3c50bd904065778ad52cba2a7a07dc331079d02be05792d910560ba413f80fb046e0cac094878705da0bcc7f383cf07b24bb42b386070cb6189c0804129815e20ac174827f046e03ec16992d902520b9417583b502de09cc2b387b125da3d8c15395fd040a127c7f3950b2b92312c5d1895712be2dbc5f48c2f1812244c4da881d2d622fcc2b6863320c245946298f0501522d4224fcfe715d62a9c1218ce884e702bc96c80fb046e0ba413f882b02520bac17283b502de51a438a920d04e6189ca8595c91896116423dcf971d1109ce175832b08f6284475282cd04e511ee97683bf25be144c2f5416fabae3f3c0b7868125da284404943b59e7e1efc9768f63142201dc3304129813612841a083d925da159c4db86270252178c7f38101876a542cae48c4b08b25ac440e8d95020227021dacaf715d62b7487d8e5e82530d049768567065620ac83c812886830cac63583cf02d605cc6f38ea48253026c250809710561e442ef87c50f7a189c170849f079e0f641a095c91896542c22c96b11b2a04a211bc0fb04fe02bc96c82e9046e1d9c3c396d72b92312c5988e9c846f03ec13f80af25b20ba44158791076a189c36d82e505de0bacb6b864f103a27044df8e0b125a30dc66a823708fe11ec59895c888f70b4c04b809b2c2a1c345a586670fa2024c3fa8a1106e60e941ec812508f511fe6c98aac88f71b9440e89bf186e200c28489c7108e27044968e0b08f6111c5d185ff0e6a165c20f8421106a224c45c81d3060a06ac12a836e846f026c250871510020f64a938a11046e5724a6d8c4a846f05bc23f82368c9f4b64b6b862700aa20ac3e287bf0c9e1c54b2487f10fa628c450889bd87b21b9678d881c8db70ed431380fb0136128413f8055015e4b64174882b0dca193c2b386470db6026cb2487f10fa626f4518801b1b5528c67c281491e4e03fc0cf8d4c937b1f4c3e8829d1ddd1b961da862701f6026c250827f015e4b64174882b0dca) (q (ReplayFast.packedGroup 6 0x2d4c21a809f2c86120487f953d2db22d2c38987150ece5aac07dcadd26ee2c2204fc63728721f64959809f2db6125c9ac96f30085027e3ec92b30c6e10d4a1c85bd2d22438c2f8860b2956099c2f7817326e20eec21d8dad0d9a1edc0d2400b8fba027c00540af89d22a4204fc0af013e20ac36885690ff2048407d8ded20f218e4487412182de18ec30a40fb81f602bc04f86d110561fc43e987d10ff24b642b481211bbe18e431d92ff02521b4479582710a521f143e382ed241a5a3c1e741218da220acb0586390c7659343a8875d295605ac8f5819b07a103ee057809f0da220ac3f887d10ad2048407d8ddf0c7605be3c984d7083103ee368960b0c7603ea090c0af013e1b4441587f10fa21fe496c856902de03ec6ef863925fe0484094d649028a47ac30385e1229504863688f2b04e214a43c387c481f74ec439d964c813f03ec04f8129024207c40fb8e20846736340458aa283ef209c3048401102107c607d81290242027c057849f03ee55fc0f892ed0ec24cd41618a1083e302bc07d809f025204840fb87150d96181c2b184710a26130c24085e70c4e07c20fbc49f0d960cac11987d10cfe46bc93f89f502e63e741fe822d1a9a4f1a0f8d6b5138226fc4e1893b1be62624add81f1048637246428b0a83e32a6c6c58aa10b6632141b3898e824325a40f8812103ee4bb43b280770c2619820fbc60709ce5a9c992879308322e54175953d0d021c4a090c1f10656048434186812a7a05ccaf986390c7648ac3c982eb2b9a35320f8c67b09ba04843a394ab1ec60a7438096a7083104a604f80fb02520d041ec840125da0ff4b1881f1207e54b20f8c6072c62139c99281f10e2a1b944008627135a548c5f4953d226a206a0f8c4e7264a4e9c4f0953c8253027c07d80af0d96127c094878903e21f4411982370ac611c426581f700a108de19592ed234a1d82119c6ad0d56089411684712a6107deadd81f10fa21b2ca3083a100f201ec303856308e2339c18a87e90d56130c12685e70e2a3e6c31394e310320bd44df828312e207dc9988b0a83ef56ec40c89bf138626244b893312ab107c6195927f13ea07c400c817323b63e720f8c49f065646bc3eb41a596262a9c58796b51bea534a094c4dd2b79047e5848b13154e443c587409f81f60cac05785c30dae31cc1cf87d10ff24fbc4139643023e07dc094809f1fce276427496b50ada27044df893b186e30f46dd952d0be2189c1ec85e92a320b6a04fcaf714ee290c5848b13152215b40868b0f2d6a33c4b52809f1386123c319907e82530cac090812905e60b9417782eb04f21c4c11384e70ec904a620c863b02e2465c86f8da482435424aee8419295618eca1f411f81f60cac0578c730fa24fbc36b839f0ff2209cb21811f02421b5c1cf87f9104e0cac63987d127de1d6ca8996b5137e30dca9687ff07b217c4a648c6b2856089c0b9953d2a62118c2b184e30a4104861958c730fa24fbc36b839f0ff2209cb21811f2b7a05bc03d860709ce50fcb3296670bda189c11987152a3226f416d411f865631cc3e893ef0dae0e7c3fc88270b862bdc5038a4316122c4c2b690310cd2047c58796b52d4a27044df848f0922382c47a89712cbe069208fc6d7073e1fe44138af70ada56f40b7807b0c0e50fcb3286270466207478f8a9081f702bc07d8121025207dc08f80fd104e1824408880d282e0efc5c5411f815e03ec09481f7024225a4b21824b13b215b413f81f105d2047c8418b33063226cc49688f50cd208da174c7152a12199c223872914de28ec4ff8299a2162ada0f8c6270ada106404c8171038a1e348cb85f129560a5c14c811f0ffe420c4d989b90632308486b83f1125e2314496884714720d0c01b8dc1046e165c0f842998e2a1c3433387d52b46111c1ea80d30e520f64a288ab68253048405785c302520ba414c952707e24e0a090c0fb015e1b2c24f812104960e9c3db96b50be227044df95a5200624b461b841908fe026c17583b510020f6450891af09420074a8b84a3087e088c0b5807d0ac611c426143b5a76a1c64ab989fb146e29ac9b743a78cf6113c33d83a684972aec553903121ae0c64b3e4121893e02bc36580fb0b8607dc17483b50f6e17c4801841902420bac125833302e62844b4b80d0876b170c07d849f015e07dc174867b076a113e17982eb2a121c4c38a8747242613bca55816b0bd2189c4de843f9a9a28441988092876b19ec07d83a7883218eca5795dd2956400a174caf7140e29dc55d8a91087e29441f783ed119e2fe4644920883ef013c1d194a30832026c11940fdaa2656ec07e811f903626fc4e18c37131220041f89081156d03f65848b131576471c55340fb815e03ec07e811f0252590c174963109d227642b6827f0c4e07dca8995bb2d6a27044e195a5125a2624528908085d303ec057811f0252590c07e82d313b215b41748fe7074e13a408696b5138226fc497892d127623d40168c5314a22d9494585af22ca0c8c527930d16550e9e55d8313ad6a0c2e18c8fcc85d303ec08f80af0252590c14c83d913b215b436b80fd053a0ba43138f1514222074a9e89c1137e2d2c49d8c370e2a36ec2278a9085d302bc08f812929da03f414e80fb13b20a641ec8f15079e54f418b87d32672390c3fb85f10e2a0dcc1858a912412399c97c429993b2) (ReplayFast.packedGroup 6 0x354c41d806910de24044bf86eb0862038c19e8f850cee24a2218c007016e10c2375cbf90ade1624283892108b2112c39b8f8501c602dc05a89290dd651127c2cbf90b12141c84a8f8510614b9600380b5288a430c297c52f09b14b8673b896f1c963e7c2368e43213d47c631485751cd947068e091f09e5b3cb497c52a98c52444a947c3d5079e07043c9525395be0cd4570922fa1c22f0440d4ef99df23c7456f52299d9256cc1b7521595f22c0438f8afaa3bb3b1457651b7a4fa16348d7cadd08b22c228d2c5f516813be678e8ef8900b0f84402519b8c7e16f28cbc6d317ed455e7fd8cd701324f6a6acc3191ab144d68ed934707a1445630c87b6a20f4bb42378b1ca1bf20741ddc3bb138141464738be911d624b440e901d06d53fbe2df85b9038e3fba7f8cff127b535661ed90511ab11a16a0b868507a143260e393da9fef3fdc0625081ad362ada83fc5f10b2907de19881f6a07b209c81e4ff79fee3fea82ece0b00553fee3ec8ffaa07b1f64b4290110fea3a8c366839f018a3fdc7fdd19b191d3fde7f78ff18132071c66b94389fdf4f6c08e85990036188423c40c58fb2166ca3980c50036323cb3f85be81571cac0554fe390221d2c76c4969927624b44b4468586661a127e7c2110e5247027e5c48509122cb2158cba10f3229d415882552ca13e764138f89901e20342018ed88cef19b433b87369f0b46c418e87371ee719e44944f6b87e255d27b1d20f26064b7ca1b4f4d89024caa7a0c41f08420be4a704f3f80fa30fc7784b4f96222d3c5864f1fac8654ac6eb89d89e3b15bc2b68aec9e37007410e8ce71a1a005409184992665369e00d81229a773254991820b1b4e30dc3358d3b1ae2539419d83f91252215480b90be9e2b203428c86649e0b14fc2a586629d4b03e4750c07728993a3e36593e8829f03e41d093fb029d0b9618782e105ca0f3a744c827101e203430e91fc9ccf19ec3a18e670a921e3487196409ccf19ec871870a9cbb160404f493387e20c0c499841e9ca30fc469b82b520ba26e2723c38b27224be2721c67b24261ac411682252792144403e4e3f833e30fa71ec829259d38e602786cf215d06ae0d5836a9c5b0c0c1a68dcc913f155c10a889f124d38ae6698ae89c47382c8b94e2186fe2a3a70fc22d0d59383e2ae8f1c8e07005c3814367870231741b34dfd835205f48794deb94fe4d5c55443679636266c59f89a316f2267461b838106cd377e392872710a9264e00b8013002a264a1b3c3671aeb1cbc9144367986e41842b688551aea4b1c3e5848f06cd37360e984249b7f0c0c11f90f3084935d66d786730cea35d26d5d5b51d4936967f880e29b172fe464e90c90b1136168a48ffb245d35d642a883702220daa6b3c2bf05453446115839d06b13416180871d0f3133a688b8c530f321e5c925885293d300ec01b89e91455336638e82ff0f31334e56d8459160d32265bc8cb498f30f84a2d4c6387b22ed2625cb99045201f21b3d25306ce1afa616c3f32dd12f565ea8aae983f583c53d4c1b86062a9a5f2c7cd0702527a5dccad91a862c123ddc8110f7620325cacadf15ce3df45674b8b85c21c325c2d4592a692d4e96f93f2969332dc5844b3b86ea0e0455c4b398d9e50ca598c37b2a75292611292e09463573c8fe93f294532c3c3358b0894232ad455b8f411575282655e8ac51cde2b024e4c22d207926de73d8cd70d5526be3e683b2933f00ac5844073a29201cc921498b95e657c45464969891622d43e68b6c92bf0c341138280921f014c13d46db8db62aea111c67f04461ab2409cc3f00fa205416586ac8f773bac8c747b7a3ea20423d8cb0915763f2455347619f6e2ed236dcde315991a161988fe28cc32c34583871f16291966195912707fa0afc1ea4651871229ea327cab70c2b0fc4a284613aa4e58422f1c0d30bc317c42cc45df8cd20c646bf82111ae914a685d866908fd13fe33d93c489bb03ac2cd44d7a60603dc1d08fef07422c7406787f689430f844d788ce893f4b7c16689c8892b0e7c8d6447f888e1f34903400d801a2d220f3c60f03ce204400692bd0b39118e0698132889f111c24587c91169111e2458243070604347288d7e8887209c3f844359d922b2213fc27f15650eee496969a876b562437c43a79c5a20621a0cab315de29445444315828a0142174cc2d15cd09fe571816f22f109c614b87410e1908de03c8f72840319ac3b5817483ef0a4c1ea41f18ed62ee20bacc790de505be18c8ab2825311c4a0b40fd8dae0e8c98f40fb89163732065c82b1749027e005863702ea1f642de9439086a03ec04f832b0fae110c07e849918e6032cb1881292a1656ecb5a8c632d3904a619587d71f1a57cca9e40cb8fae32a406591ae81fb18dc0ba832b28721f64b4890e30c0e182ca5585ef25da05cc7528221008503ee3ec86370b7a50e44158ebd0fe21fd4b4890e30d8a1b4ca5585ef16a65a4c09e86630ac21ec43dd8e7b1bfa1f5a04fc00b0c6e05d421a87d90b7a50e404f9643275203ec24c84970252204c02183310fae0804a4d811d2d8603f2094c10321fe54f4ad4833302e6045c9c98375063235341b583d9119e3274090d357015d03ee005863702ea10d4a1c8481013e1f64b4885f10242544cb2187b721f603ea090c00b0c6e05d4a1c90e30bde05cc3ec96912956))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f1c61f8759032e56d4112820e8b532af4568960f1501010e203880e80673ca457140178bfa1c943ff4015820e20ca009c01f2a2a00cc85d83970fce266c59f8be913462de400a80170026010c8d0824306de0da43e5881d0d7e189c2d485bb28b91c0e3e695c68d6f1d0c33d91088c9b266c59f8243070a268c5bc8e630d790c461648310807b00f47c443718bb613f43ff4033802a005c00983710066456201fc38d056900ce00f95150d6e4cfc1b887830c9a266c5f48bf3103a269c4238b3f133a236c61b8017002a004c4a188e500660e0401f895106420f84a13925d08420ecc4a989551bf900fe00f95150c9a31fc00b80150026250c47280330d6e4cfc1c082b521aa266c5f4881d0c4e1c0c4c98565127e00fc4f694b3129125566178b3f16da04343e68325064647fc2d7403f8c9a266c5f4881d0c4e005400b8013007e517249fc64d003e266c5f4881d0c4e005400b80130086468472247039ac2193235bc64d134e211c4cd8b3f17d2268c5bc801f2a2a005c00a80131286239401983811aba264c35b87030e7a4a7486a8319257e12fc40d87670f021ad435c893f14ca38344f6925d1cc215f443a493f9052182402088170f7e0f648b046b7803e3a14a8a464d803e1f7ca8a4371803e32b4a8a425b8bea30ea0f3c5690daa132201ecb591fc5007e00b801500260dc44bc8d79132e209c49f90d504b6007c01e90410ede022c4aa839f2ba25acc3fa8fd30fa61adc7b181e686e3005400b80131af2265c41391a1127e4354326945d007a0dc4532862913da2704496893b1e5a4b041d0814b16b603dc35b8fd29af30054009801704b6007c3fd8d7921763fe61be876f1f3f090c40d8d511c8f27043e593209af324fc86a825b002e0054009803d073e5acc366953c927f1934a2e8017002a004c4a1803d11ca00cc8d0893f104e4cfc6bc831926ee391c06992c10746052a781c81b1ff249d249fc93f1af342ec1c4831921760054009801704b65b9249fc3370c9a517400a8013002e096c00f803d23421dbc49f92c11e560e8c9968fd329e61b348f8922b001a252249fc64d127e51724ccc6cd0e863e7479041e78c9a517400a8013002e096c00f86b723e225240f38a552a791ade326945d002a004c00b825b003e266404f856d14ca18a4736464d802a004c00b8f9e8a5327d4365864d0fe1096e00a80170026010c01e825b23de3f4a12dc017002a004c81d92c104b6032c4aa425b84b640ec9608013002a005c7cf945d0a523c0c24586c504861adc9de8d7f12a225b446b92bf21aa2c7423a94608d6f090c1be848b002e0054009894311ca00cc33387c90f9619d4338867306d2264c46988d50e76311c5bc88f90d5a1b042d78d79040a41ac35b503b802a005c0098f9f28ba40ec85d893588fe1f2490345298026005400b8f9f28ba24d496085292077096c00b8015002640ec4cb8825168e29942ba86292c1e4cca81dc6d3002e0054009894311ca00cc41587f9073e43545fec3191c8d24d64158013002a005c12d8f9f28ba1a1c01e848b174a42ec510837d0bbe435212dc015002e004c4cc8935013e29942b78bfd12f219a436990bb04b6265c412903b0be24b5cae98950a07715bc00b801500264f7c190933284b715bc1be866908b2005c00a80131286239401985f5011634b42c493df0f021ccc4958931125e0c945f48ba716de311c4d9881d1afe4184317848504b524d64158017002a004c5fe8979133224d404f8a650cd200f481d90d51d8e0e7c3ec827d28ba081498d9198a077005c00a801317fa25e44cc83191c324e4a49ac017002a004c49a809f129124d600a8017002642ec49a899725b2254481d929d21a940ee190837d002e00540098bfd12f2423c4cc4935802a005c00989990ade2ff44bc90bb06fa11642fa8589126224d45b788cb2076435410883f125a140ee498891112562e9c00b801500262ff44bc90bb1332116483c92c1048627c481d87670a9e519a5fec015002e004c252803d0d8a2ff486a91e5217641b49b989930ce220ac83c92c108fe4e4ea2e93838fb22ec2836c015002e004c5fe90d50d8a00f48f284770a2a147403d882b05cd2ff600a80170026027c532899917fa17c42fa8997104a44b25fec015002e004c4cc809f14ca15bc3628bfd132e20943a6906d06321f3c82f88cb08921acc102941b101d41b63a680170cce19c435589931a3a01b25fec015002e004c4cc809f14ca15bc36283f120da199c3388b97132608149b98e1d08922ff2227c24306ee0c64086844f1bc22c5a9c0c61900d93e7e3ec8f9ea6ef0dd418c8f6aa6e33a3c4fa53598c52355a8f7c6d123dd423e1ed908e8c9b1fbc32684c8a68f1864852534180ee0a5c9f053358e8e4eb2999d2d912a14cae0d18624a64b324c07c91689e37013c1ce8119022e3c6c0215323a35e447c5804cbb997634da98fc7d912194c5e3e6839306894c36190930d1bee2a6a986c3211bee307a983c7d329494bf697f80991f6646ae32d8663033a076a6f6c7d90d9615a44158ded16b6026c97194671f0b1524264423f86d60c64191836f047e5942706c319167e377425f83690afa15ec8d546eba5be068c34086ea92034b7c0d186810d621bae28d843d1c1a01f2218c46d0b3a4b7c358433d986e2fe42b781470ffe162415d818b0a0e) (ReplayFast.packedGroup 6 0x4aac2a2870ca64319ec87f8ca9200a0ccc23680908f0f1e143c38012a6374efc87a52fba5020d1c943834b063e0fbc910507590aa41d491047718ee257543cb423f86fe1ca44e089bf1c1624b449d8c3716da4a2c5b290611aea29e43e58323064a20d49108b2b047e1a5a941ca8d15e63ed60868e789307206c69389bf0bea30dc57e898315f13b165588aaf155a1e8e31485f527091e8676291c888a320cc228883484f31cec39e87150ece1e1c37f87850f421e8c3d3801303823ed49418b09082a0f543e987f104f133ce18c8e1119e62daa96ec32b07a94a0e3c38785002606ec0e487670e2a2d042f892829ad70c846b542798cd22c5440d89c11c1637cc63f8ba10d7a27443f0820504722a9c1b982789f6b06ec0e492df250516d638685450e21105e20b87d906560a746a683cf05e6469c96e835f06b6026c19590ff0fae16fc118906b0d0216d403d84f11f694b761958d4d234e025c0638193128618dc64744178fb20cac6c58de7053e0d7c3eb8681012256a406383d1296a105c009430b8616207260ac3f118294b4697683532583166428d859aa22f03d40d185989a57505c412862125ad315e1d080f702952e6e334845308b600a46f9856f19621dbc65c88f52b3620640f489bf138624844b889892186175c88b80c10a5a20dc457891b09b21c5c62b8b931a562e6a94dd17b00561cac26c522b83d219a42f985f7056248849158694856358ec39682b0a45707a418c96509a7f15bc22c82530f221a1c4138a0714ee290c548876f0cd2206c4e08e0b1be623d434886951692078c396872b090a48ac2fb80ab1a7e5942915c8f5062e11643438e652752382c49786950b1e08140698e8ca3cb2b6456e8d8d15a9468677f80529ccb382c49788f517460cfc2c74d8b87aa0f3c0e0841889832fe42608db50e2a39946c544c1992a2fe4260519b8fb25a128c7caab22622aba8b8d0d50b32427c8b0c0ef01212dce99c8b73012145667939134a2a74d0c743400f8ade49f42c480a901ba035c0074e55853e3952804c673201144262398b38a1ef5a2c58a4b2188f22c8404850d5a7aa514a85dc1b90cb941b635686ab045a11d403e506b859a08c204ad2c913ed024e3e983588123024404a8093002512862508ec899f303e42ce4bf581be08441bb83191bf22fd467c504195d217d457f503b8c522c027f1d29116553f5e5498fb704863b4a7e9cb2b24b220d2280c5010f3d3ec64e88a9498032a1454d8ad115be30045774f9186422b02799c0f900f93ca619087970f32154c79992551655079e02781e69e3745c40de4e9581ee45a273cc9ed17824382738c4971e3539161908b3f270e1ad412390171bb910ae419907b0856163271cc39d1c7106b69fe81ac962f00dc01c8b169c3718fc08e4e0d9f1230fc30f8405102136ae83c930301ee3e449ea46538d964dc42398e8f20ae4b8c2658653214935e633d87431ac32034355851b18a1337e56c8a8d1e562a8a0bcc179104e29b41ec83191a6a232460488c10b020c6404f8cdf08b2037c82c85f1101a1c549ab8bf50055337e7eb8ad282f3209c53683d9007a0c6469a88c1024a0cdc66f817900da1cf436885691db2592418687c682f3209c0f786d70fe219a40bc4cdf8b02027c18c8fd7158529b6408861f1ea5191e8a98a9c82f3209c3e887d90c8e027c77c8179063229b430f8ed91ea62cdc160870d0ece4612536c827007a191c04f817906320cdc3ec8ef910222034167840b0336521c32f4647904e00f430c91b922d24c0c408880d01ea463a0bcc827007a1f6404f864725aa05e2323c09f104e00f43ec861f1db23d4c2038179a6b62ac49898aae803f209c01e806d253a1cf430e861f1db2182440782c7058229943b387870f0a004c0bc801f0c8e15a45368aab0fb24d6c6148aae8c8f4a74413803d155201b43048ab10c322ab439e861d0c3e203c76c82c7058229943c287870be24c5436286d10da62acc55586471ce22f52323c013273239e40e5c1b9191d05e630486191df21f6431f919b14da06e473c401f904e4a7401e935b104e1cf4036861d0c3e18244078ed9058e0b0453287850f0e004c1b9803d003e1f443f68711082a1f1c27886470caa24a400d88cf02f2386c0e5401f904e1cf4036861d0c3e18244078ed9058e0b04532878506e6007c38884f10036007474a401f904e1cf4036861d0c3e18244078ed9058e0b0453287850f0e29b400983d9003e034c6228344803f1a04341801f21ee39e40eb944b0372568a536c8270f561fc2532c70f16aa1f0c222856109e1265e49688f50cd229b24c9caef19be2b124bcc51d0b29065e413819692ab11645404951813613c24a4c6a90b3d0afe2ca85990a3a1e2a0cbc4011022065c15f860f013d065e200880f1022147c0cb832b003223947a9807d239e031c9fa48e580ee068494b42bf8802203c408851f032e0cac94d82c31db601f46d581a103e64a5a079c32b08020e8496e835906b6027c07980e911ca0afc03e8949101e147c4084949865610041d0835b01e64b7404f80e911ca0d640f982bf1286025c1518b37003e1a0403e8099104a13947014943865605dc6a6841918d5007e04a80930122007a107c32b0fae3ec4340811902ee083a472c32b0802239249fd4a308312396a1092fa832f0cac200880f1022)) (q (ReplayFast.packedGroup 6 0x1b4c86b866908b21f645b786d104d2209418c8bf513b6292c31687cf11ee235c46f92d906d259143fa83db0d4a007c61a848509aa21925fac31921ae090c5fa4bd795f22a745588319048634a25b7cb4705c61b443698269104a1f345b78ef919d633cc690824317ae4c7c5cf8d2986fa2fd62d4836897af2f5c2b782e30da22d1c5b786d304d220945fa819710892f5e1718b4716de1b44690826919e61b4c67587cd0f922f5c46985a916f22e7c9ca8d9a9a432b4c2b78ace99e72be42b78ae299d72a742b78a9899132a0c2b78a8696df30045a382e30da21b4c02a8269104a2dbc5ea880f144215d407d8af9153a2ac42d185df86ee177a5eac2e304d220943ec931f0fea03ec3138c8f0b7204ec2cc859b0c42462a5b7c82505c61b4413486d318022d1c260880f0ea63fda532c5b90b7e3fbc0e393db0b35203e5778ad115362b0476585a90ea62aba260c7cd0f9215d45698a9d088e2a1a07dcb4705c61b4c134882501f62acc54f82431e724afc581892d00da1cf44e0880f1046068c3b38ed90c3a0b041638a6481f713045b7866906ea03ec18c87d905c61b4c412969b16d6040c3fa801f154236a44e08df326f216fa5b7c2e30da62a4c76588f3a5b22aa2260c66905c603ec3ec86d3104a234c5bc84c12a6a23cc9b544c1904a09a417186d30da203ec260892d138219a43ec82e30da620942d488230ef22a84479c01f0fe916a64698b79188e233c64a8669048635fc1089491094e2f6a260cad515562a5c18c821106ee090c1b48cf3119e1c5464e8dc3101d03ee5a382e30da21b4c13484c118024d6c07d8ad515a22b4c18385750cd2479a07dc4c118020b8c3698269104a03ec54f8ac515de122c9de93811fcd03ee2608c0105c61b4c07d8ac1155e419454d40fb84d20b8c3698b47098230042d4848b0cd235fc54e8a930aea03ea2d4c965193a16a42ba8ab10c8e2b0a2d4cb790cd24d6c47944c185c62d1c36886d304d23be42608adf15c62b3c54c96590486122c644893c898320945b792d70be20b8c3688b471df216a409286d304d22f5451189e715aa2aac5688a9714ae0c641bb93d70cd2311422d82111ffe410c1a384c101b2228c83a4bd5904a2dbc96b85f105c61b44369826917aa27dc5198a67156605bc54f8aef1b3a0ddc2458939127a25046758bf9193a24445bc88d701c245ac7ff94a902012f564128b6f25ae17c417186d1168e3be43698459290624ac6178d3d231e4f5c54d4b6f968e3be417186d10da609a49ad8d2116de2b049198abc96df3be45b78c1f1df234849ad866924662f52690cac515de2b5493c8d229a3f2bbc5608aaf1f8a2a6a60fcad515562af47e28a9696df2b8c55f8a991f8a2ab25a3c825168e027a2d4c2e30da61b4413488250b52264e694861920c645a22d4cef925b216a44c9935b16de307c53e8a8314fe29ec1ba908e983f4d6c4c98669088e307c54a4c01904a34ac694484595f22b4c54e8a87158621145704bf595f22b4c54e8ab1150e2fd45704b9f956215bc5564b6f98022aba3a6c099012e1e3a171c82505c61fc220ecaa1152e535c54d42e3883a0b8c64988251a3e20440cd8eb528524b5c39e871504d216649ad8fe70fb2002c6908ef90f9e24a447988d712ca2dbc8f5830702021a4c70c94ca883b0b8c64988251a3e20440cd91eb22460b8c39e88251a3e4b5c3a6942926b609a44088eb50b323f9c3ec800b1df21f3c4658c9307b205ec77c961b08391fce0688090883b4d6c38a966104fe35845cf88f50f9e23dc47988dd11ae23e45b783b125b627a46b1820503c20aac47a88dd07661f3c46b88eb0e2a35ac1b5823901761fcc17b841d014648848bb4b9f973e09fc3358a8b1a6a2b926b1c6971d6240aa6b0cdeb157d347e17187550e7a09a468f4d21955e2b7c54d8aef1ac62bc25cfd08b15650b8e412880d0c3a1d343ec925f104a203440781a304d201f48fe941705820b2c163935b0f8e1efc7b787670c3218242b48ef90ff20dcc17187f3121e270441189970cd21f3c49488d712ca0c1c7378ee8932f431457c490fa6b6265a3f9c0cb121d0b8e17182510f1e007473a474d904a1fc2134c8250d8a1d346908d610fa21fcc406880f03460b1c03e851b0a2e2e7c13482e69ac31d3436288251ac134863a686c5104a1f1ca008d20a83729f45588aa9155e18a4b0754018d8a497e412925e9a43348462842e385e20b8c3df53fb8e2e52029facaab22e62ab29f9c6c72b294f26550871f153d4f1e33a892903d21afa4aac95515054efe551885f1541360e30c8d82a2bf14948af532d8fa616e296ad2d514da4b7c7444dbb821a0e0c6dd8de11b1d448e413932c8d6f1adc89153bb821a48ba9dcc01d0cfe50029d9c63d093923ee47d85d69e7f1b2c93f87d10fa64e1c79f840926714c367c0930ca763209c7449393081230fa9d6c6cd1b6d4e9e18787c0898b0cb41978090808b011426253958ede4a745735393901e20443ac8ed881db03b404853878eb2387a5ebca9929be2f5a9a1c7d10fa64fba02ec05d10353f664158fd915cd31561ca830307c231543ca533f8fb2392a99cc3a1288d3fd633d873b1fe9448e33d8743178e20340d1807d0596240489146b78e9220345c3851b0d6d3cfe3658f3e887f10fc6a681ff06670ccc04853338cf61aac35692d31396) (ReplayFast.packedGroup 6 0x1f443e993130c520c849c295ff29fa1c547bb83d925ce50ac73ac2512ba132be14c80450a2e0fc41ba8d3728a226e4069884722de4e323d1c04514de28ec4ff87a2853301145378a3b13fe0a6457e87a3813e515c8c38ab70d6f034c9bb4299808a145c2f88b050cd21b5c5378a3b13fe17d457396c115e615d498182988a2f2a8c121837d0a2e01145378a3b13fe1adc3658943156e0e8493f94612d8a4dc43e8847115e62b9c04f86ab15fa1c543d14943a7224afa35bc0450ff62a8c28b8a6f147627fc582866901161e043c1884f156e0cac1d08caf0d6e2bf473a96251d6a0f641ad8359267203a46f389431da3025c6c54eb58bea15bcaff88030c5e26cc8fd88609ceb0cac66fd107241d32be4ff8a3b14de01145518b05109e2adc045878304860df47858af311862bf4a2b809e918719a44f6931313820c8c192892d1be60dbcb2d8cb4909f0df418c8e748d6f3b4404f4517808a2b241f0812515922a8c5378a3b2d920c841be82431aa2233c49687810f06236c47583b31bfa1082022cb130d6e2bcc0228ab7104e4c7a022cb13104e0112025cc3316d5011658986b715e65b0c55183370fb2049482b8b05204230d418c824311864f5c2248b13042219a41c484a50dc62d64573845b009605ec82180e11ea62cdc4638bab282e203462384810a2e0114a48404b94de27fc42a9013109e2e840258cae91870e247ff88c324c11ade58984a5024a16840798ab71d6a53bc4138f2b19be0dd41218ab706320da44678929131e19a458586b7160903ce2d088271e7e2c1433480f315920e8479592352d92233c7b194789d6b3ad419b88271e56408461a8b599e22100c5ac8edb10193c4640886231ea53ad674786cb08853abe7208827162539d61088e669ce70e8498186571c5d399e15a83f11ec1390e69b85e326ed168e9fe85950b325224237878a8503168c369882b0ff20a0404f44d7873e135c07b93030fa6550c932835c9c775b7c06287d9232d168e04f8d9d0eb645342d149819b52390c6cc45a3813e168c140c3a3073e38ec8c3421b84360a022d1c981013e461c7dc86050fee1f4cb169489018e168cb17942b2a6211a404845a3813e39447dc8605291236744ec8449230e544c9d490f10632168c73385e70c4e3b3a733d13b1d7214e40278f8a8b47544c7f38b0f16122c4c87d917b1d6e168c8bb49819b3a027c3ad8fb9019e39444ec84492a263f9c7338b0f16122c4c87d8e73275245ec75b85a3130139ce04f8d9d0eb63ee40678e510c0a461ca2b839f2c5a46b497696bb08de189ca8e4e679b3a1d6c04f8fb9019e461c302962d291205c40638e6728ae0e7c1ab91ad25da5aec23784690c72014c0488d0d0025399e04f8d9d230e544c1ec80d327520c649b24e518c0a1f6431b96c117ee4432721c627090250e271dcfb90c0a3aba70ccb3307e2586c71d4dfba1be2ada6f5c0791dd6573a58fc39f163d370e0cf82cb06ae102a6cec8271ac1358e31390de9ac3003404f4d2ba3be3cc2694c3d51a9a0a8a61ac01f156e2a8c79c8b0a983f209c706427386ea09ca177c2ef049d30063c896e303de4eba5fac7f10d6e1b725ebca9321063e7a5eaca932106435c7cf4ba986320dd41258d5107e2537c1218d270bea2a725b7c9ad13722fa4423881d17e6206c212834d0c5e1ddc8794b6186322d1e1c48e5091ef0c64a1d48f39056209246fcab5156e443c559487b91d23fca432d0850bee2d8443d48418e620fcc5d446519082194453e484187160e5454948258fe249c43fa44b9956e4fd455941ff95ce2a646fd8ae4819b1d4c06681ff104e1ada0ffc7d9003e399c65485b90b7e0cbc96640cd8e861f6400f8ca9019a16540628a45032e390a066c67b08da3fec06692ad03fe0474388870d012e12e2407c7d908851d4e3ec86cd0885111e00e801b0fb2125c2dc85bf038e3c421b6c6cd2d825af41cf91a085c7058c7ac83d1038a16ea134c4d3282503ee18d88f6803f2dbc17186d10da60154134836d003e30042238a21183e007c17186d304d21b4402a836d088e288407d8c01168e2094407862917ad113e3148a9c803f0db400f82e30da21b4c134882515c62b3c54c8669089e2b7c98f8aad0b52364a227c48b277a4b6455f444797aa0db61b688250ea60db40cb801f16de0b8c369826915c62a645418abf29be19a41c18d6a86db007c5b782e30da21b4c227836d18022b3c54c8a83155a532ca6f8669071e011c18c884086db4d6c227801f16de0b8c36886d30cd20db45678a9915062ab4a6594df071e21921b6c2e30da209a47fb844f0cd24d6c5b786d306da2a5c54d922514f50db617186d104d23fdc227866926b62dbc121844715a22aac540810d06ee479c1b6444785c61b441348ff7089e19a49ad88df14fa111c55748df889e19a49ad8b6f04220ddc46f8fc514fd237e1218865808e2102227c01f05c61b44369826915662a7c56a8ae315123fdc2278aee803f0b8c368801f16de1b4c13492d9253a307a00fd29d16de2d1c17186d304d203ec5eb801f25b218a468f401f8fb209a417186d3168e2f5c07d862716de209400f8ab302de2a7c1bb824325b23ce44878ac50fea2c0c46e83db1ad60e9403683b10cce187c14193e10f561e1c0eb8e72803f19a41718b6f0da6435c00f8a93048635ac479401f85c6))) (q (q (ReplayFast.packedGroup 6 0x186c7f885988f431d1c9099675186a13fc06880150e8e484c3a1873b0e2a186c4a48599057e034c0cf8e552c3628f49ad8e4f14421e842ba8aae8f431e84557932915e51e8667c86290f422ac267cc81d138224ec2d644ff8d9a13fa0c8c19b03223952673c045151932be069927c99035a0c54e4c5b9df22c04af08a91249e2bda62bcab1210646945564c358e86034439d8c338e2a306e1258c1b13fe28ec5378045156e2a8c32882431285306e86b932917ad2ea6590876f21ae2ea45eb4b2193fe28ec5378b13008a2adc546959315cd288655891b3158526f62f8859e8b5b16b469e810d1501252630d917090732bdc41c8ac08407089410141d59cee3e1c04840d18cf6034419593ef0e8a518400a92130e861cec38a933f03aa0fa6077876f103626fc4e18c37131237245538a991d0e2a720eac0f90c36252489340d181a23a9490940d181a21d0c00a92130e761c5451086cb0d9a06b40ea8d9707d217d4b5f89bc94432c7c51087f6963f0e7c7bc4a3d96262bdc58091f115b928861b981ad03aa26f42fa83e8937b537c58f43e995fa2a743b7808c83ab1ffc5a089b3125a1dbcb6440d18e86005439d8715268603442f8896f035a1dbc5a040d18fa6005490987450e861cec38a81d525d21aa467c87d320a64d0c0d683e90c4e19742a780d112df1f64326c04501dd0fa63ec87d3103a1b944e089bf07b224ec61b9339184a55920eac7d9002a484c39d87150cf60e8497187ed0fd63a9407780d10a9e4bf432d866527723e840ea8644835b518c61990b481df4a0c57e40d18ede38da00ac74301a21d1c909873b0e2a52ac47b8a2107d2453c94a9665164225bc5fa801305a603bc55c8b15147e280c5398acb15ea2b6c5478e590ede122c4d989ad127637cc5f48c5b1eea1b046708ef71fc607ac00a40ef8e8e0fa490980d1035a193404880ef230d19363a394ab07d259945fa801312de1cec3a1921301a223dc8a79295164201044de81f50c9926f633d8a3d0fad1936029864d07523432326c3170fbe1dbc4de864d15292fd6a55931a92df1d1c06883e9035a288447b867b17ea02443ed896e97eb1f6c73b4b218e2a2c4c58894a715910fa647b873b07d22c841c08b10964323dc3a180d10e2a3a1458a913f15950fa651088f70e861cec068921302f61c5459089ff147629bc5898ae716222b246a488010ffe0fa42fe8d530fc2266c5f4930515e6160c770885c82d305a40484b2191ee03445908bf115952c8638a873b0e8623dc89f8b2081db339c076835a9643098c58a4b1f957e2b9c19096e2947b288447b87da944323dc3a394ab24261d0c39d86370bd20644416865e93bb087cb1c49bd83de2646ae38a92835b13bc23681ac91ef484c4c888f7013e03e48c349918e8e1d143c59187013d23de3a394ab242617a43138637013e4a548c380d301a21d0c38a843f26d22aea21fc81d0632586c4e08e4f125a5782068c747242605ac4ee80d1013e4ff494a918722e203bc95e8e5481a3264431d8639242605ac3a394ab002617b42778333053a19ec37e8eef194e10fc1ec94a10c6e27743a1873b0c4e26f45898abb162a0dd451080d10122543c102821f183623da510caf702060f8c8c38aea937b1c542778701066626f41ea49dda42605ac3a38a210e0217bc909816b0e8a4bb41958d4d1eb227740094a218cf6500c8ec49dd8cf627743a294b72b79160e2b681b486670cc419943858bba43f426c420f8f921ffc2c18690829f1f9408bc3851346266c3268b79167e30bc9f68d7f02261f243e5921110a23d244304045822e209c0a7809f15fa011456c820f0fb22bcc327d199065f18a4a83420f822e053c0228ea3121a2fd461a4117829e027c57e8ae7162617d42b7804515b20cbc55b83a109ba2bcc3ec864f022e2074aff968d137e0f6456489210656430c1ad933902a203a496e8e55052e083c0484117808a2b640a78ae7013e2bf42b78b130bea193c26e8af30fb20cbc55b8a6f147627fc313862d0c5e16f408181171902392c564968914421e0c4304a2198925a2472289ac8c9f29bc51d89ff161656ecb5a96a52aba349c5a089bf090a0fd49638dde89bb18a451e89ec865f053c04f8afd15ce2c4c2fa856f14de28ec4ff8d37136624b49b7414f829e2adc1978afd001b29bc51d89ff230e034c9bb8b13104e0032197c14f156e0dd41978319008a29bc51d89ff0c9e137457985750c5220746fb89c1154624b4891936f1625193e197814f008a2adc1ba831909ba2bcc2ba862913da37dc4df8aa30d9a3ef458244dd956e0dd418c8a6f147627fc3ec8ffb184e040c61b8dfb1c86189c58985b919ae14ec41391a2865f16542cd85f101a61864589864f029f03dc2cd804503720cbc07b83a1089213743e9832d246a4c0c5fb80910a36053c1b083d910161bac5898b0b1b2a3de4582414f844e09bc0a7807c89bb03dc1d08f43241e2c7c113809108d2445c03e432f8032006c19784dd214e4c0c115851b164106e607b83a100aa053c7178c5703722c74657812314420cbc23a920f2a7e0d72657ce73263d1e8e89d8a41255e1c2a28bc3190cd20ddc807429984865242022c5170dae013c79583a30f462bf402290af26e23dec55b8ae71d5e2bca022c7a315fa145c02783a3008a2c143348299195e2adc77f91df15e6) (ReplayFast.packedGroup 6 0x2dac3e58d9a9803287c35b8a7f12d2027c5618abf1552300456087d91edd30066a28ca525111ade35b8c00997730d499946b78d6e2a544a08a1f0f2225a404f8ac304e618a477f8ac09803287c35b8a9506fa090c3b7881d1c8e5b8a50fc94112d2027c5618abf13c6294c50f8ac9003e3bdc56685f51802049440e833d137d300653f8969013e2b0c55f801f159a17d407989410d9620ac75e8c8b0ff22b046e58aa9073e37b25b7ccbb1a89250655e8969013e2b0c55f894109ba2b024a0c9410d6e2a541be80f30fb23a045648b6f15524d6c6004b6f92821adc54a80f30fb23a04564830306fa090c55e812512d2027c5618abf13c6294c50f931f104e2b343b796e316de210476e8325064641846ba8d53090a20c24a0cabd12d22afc04f8ac30ade03cc4f18a53143e29fc029837f12821f647408ac91ede5af454a804704862da445188a117f230dc5d394d3158e033456685f5028e0fcc0078675064624a27b7c0f31d022b2453f8aa924da209c67c96791599250653f8abd12d22afc029809f158615bc0798ac12b66122c49a85af152a2504b5e88d714a22aa2740c6c5176125a67408ac912d22a541be8f6f048603cc3298abd037229fc023893516d22b0445087d9174e3a94a698ac70cf64b827b7c969152a3a04564827315513a067408aa9105603cc3628969152a40447898ac1157a06e449a8a7e9d03007c5668969152a090c7404f139d1e415a740c9e314a6287c43249699d022b044b48f13159125a64b4839f15523a04560903d159a59e41d18a7f19f31dbc67c4e8192d20e7c9ad8aa9074629fc7408ac90ede0172740ca7f13c6294c50f801f17fa2b324b4ce81105603cc3668f0b15824dc455e8ac90d6e29fc3b7881b12d22702740c0f30d9a1fe2727c67d012128267fd859a81e73a045608a09003e2b344f18a53143e20ac07986d301961fe453f839f17fa2aa2079ca0910563a0400f8acd152a090c07986d11c9e1fe44e0926b06e624b455483a1245103ce56280f31d022b043348abd091635fc4b588f923322b0c7b1d1871f721814aa44e4f941220ac0798e81158220744f68e4e9d0328247898e8115293c4e3ec8cbc9d031f645048ac504863a043139439191e1204081882b196a1fd44b6837324053a0612187d9158a3a0408185bf090232d45bc89c310393a06121881d06fa384a72fce131039305e1b7901d10392826a7e8acd15921dbc07991b90d6e5b1a079c09f158603cc5628abf0ade19a44f18a53143e282400f8acd0bea3a043ff906114f21ccc42a883523f627048cf881d103618bc60b4a0994fe2afc2b78ac50cd2278c5298a1f15921dbc40d95ab138226fc4e18e0b125e37cc47a802d131232c478b922b0b16162406e82b1244103ce04f8abf158615bc56280f30fb219a44f18a53143e1adc54a95ab1592007c4158acd121a442c55440f395822b1455f809f1586282455e86290ade19a41858aa90742397c566801f0d6e3c4c0794e5fa9fa1b4470dc82b0ff12826314866916ce397c2fa876f1c362b3235bc6b71586032c564876f1ec62b34413912310365a1c79586cd138237cc5044f638ff6032c5668ac913c6294c50f94fd0ede5bc440d87d9268627045608aa9125a15d49b746b793c6294c50f809f09ae2aa46ce8acd0d6e461a26bc4d7013d14f62b580990a7a4eda717c20b1c5e46c27a0c19f166d14c6a7285309e7f14dc16c885c9e73155425a4f23898a0d7a77fcaa90fb231cc564927f1e25021e2b785d90bae4b940ae808709b13a0655f85f50ade26cc497893b0b12112422c8abd1dee3af49ae8e8115813bde75e862915813bbe1148ed89d6b17fc06e8d389d5f034c3f94e778fc6267461b85fd2b3a304a739d061002e354c3be881a9c9f2b0c31393f69c8b49649844e3d8e5a0fb410991be9c6f59e461d433d97f20cf493e4e2f8f921f342c34e1b803e2b22228d07d0d261a4410584509c33484c8364dfb8b32427c0754dbf8ad614ec31e85b89ab33e642e387fe98d30df46df4be5872a3d024a1d04518d10ac603382b090cb0dd44a145778aee2f9233bc0dd10c90006000867692d30dfc4b447718cd21dc23b0c3370ec1184e3fd861292670e244994c1586ea356250ec4c51439080e1c58c1482e70cb410140f18c3238f2048c0f10121059e0b3809082db05b404840e781ce0242075c0eb012103a6074809081ff05cc04840c981920242063c0c7012102c605880908037006c07f4177803605da00cc01902ed047600c811c824700640914bcb954e2f2c56e479596262a9c3ca8adc9bef2a0c54381471521365e54e85f5153136563a1873b0f4252f26a4c6b9211934362b785f308aa33da67ec0f50c3633f23d0c01524261d0c39d871501a230d427f87a11a1a2aec5808aeb15ee40c431492b5138224ec8988add21be316c08181d91e45343659093291d8933e65ce881a98df2a04510c4dd150d1e8661a86cd0e861cecb6087d901a21e842238c572b5e034461a87d90d9a5b043d0844718ae4d6c78583730e2a288262bc33319512886b3c8c6e8f4330d436684ff0e861cec7858373002a5b043ec80d10e8a1c5433d87a10d5e081467c8c57144232a267ccabb15d65b8418c911c94430c5c70c47a18fb211dc00d843b2872386c2df44ff986a1b34068921309fe1e84b6080c51ff6)) (q (ReplayFast.packedGroup 6 0x26fc60d8c372df92f5e2b5851900f62d7209ec7d90fea04f45eb862727ce198c29d943897af1f643fa83732de22f5c3ec81030fea0dcc18c8e539ca620727bbc0f303de2f5a5ddcaf128162eea7b7c93515151dce3b996049ecf15d47d74f15abce12726eac3e10cd20c841218b6b19f6233c46984c1192a236c6238aed15a2297c5158a851b120ecc2bd857d008e055c6ea4c0b87c226cc4dc892d108e5b2420f83031b2229ea604d4170b3e050478a45cf8b9e2bc2464c66908b2302c07d45cf945627bc52f8aaf0302037c1ed8d351182232446c88f11812378c1d8858b0b1a17242e78285051251b272fcf6715e12e565ca8ae4801f17d40074e35950e037c5704d998ce233ee1218d6a99c70f646c54bab813e2ab47438ab0968b38d495a4a6b8fb22acc5fb950a8e3f325461b86910ffe112483f42998ff6130c3308bab168a3fc438f8a6b146e33ec7bb82991ede213c06593c885331fec261866117562d1414c8f9f1eee1b441d08e1a9757049414c8f9f1eee1fec26186610da21c5441585691a261fe43e387bd271e3e143c7483d8da215a43e387f90dcf4e3c97e44c38fba0a647cf8fe71eee1fec3ef899d1346266c61b8b7917d2130c02086d518da48549e49231247a3f8a261c2991f3e3ddc2b487df134e211c4cd8be913462de44ce8fe70e2a1fec37393c91f16130c6368fe313a6206c21287672439130e37387fb1f160a647cf8f770ad21f7c4d3884713462de44ce8c371fce1c541fa88030be217ec0c49215084e0bdc3e0876719321aec31384810bce588426146e78702094c3ef899b17d2268c5bc8fe718da1f7c4cd8be9260a269c4238cfb201e3ddc3c885972b5a3ab441a8fef11720cbe4e9901c85331fec37382990cc23f9c67d87df133a268c4cd89a718fe2fe45bc8be9108e566c41e807f13a6206c01f881d1fca3dbc3179215065e2d14a2b83811f7a108422c88638ffa1622197c7fb053219844cd8be910363f9439a8d5d073256b4197483d93362fa49828fe713462de45ee959b133a30dc41e85a1201e3fbc02b83f5100617ec4a9881c907b1fec37384a5053219847f38cfb201e3f143ef848b24e626744d1899b1fd233c44888b7917d230bc41e93c7175653646cc8ee11ae63d1459580bd123220cc26d844d10c52eae35f82df0d751b9e3fd82990cc22c6c4d3884713362cfc5f489a316f20e043e68fe7201e2f746ae925d230256b475696ea865f1fec14c86611fce0e643f389a316f22f74acd89a7108e2694648899b17d2267467d900f1eee1e445358b03106a391498288b9039e20746718424853312943fd832f1f8a1f64815921505322d141bf86e71ede0fc418c90630ade3ef472f8baaa0c73dbc18c83f1168a3f9c62288f51f7a26cc72f8d368dcf0cbc7e287d91eee465c3734baba236200a373c4a5065e3f1414c86e71cbe2d141bf8bab20bf0fd4829c1d11fef4c9c4014e5f8be238ee2cc859522ae3fec86494389bab4a3412e4bab8ff64f241218299168a0dfc8159215201e2eac581873501161e0c3c096eb0c5e042472f4bab8e3e542a373c299168a4f2402387fb06fe40ac90a8fe719f6403c7de856f0bea19dc5d58b031466299c3938ddf1aa6231c22586e7273a2592373c7fb205648547de85f519f615bc14c8b45201e4f24023837f0cee2eac5338fe714662c0c3938ff7128e35fc6cd877b09121b9c7f785d70362176a463c8c720bd2eae38f873508b24f7c51b8a6b1aa6231e2c48323064a24c441889111f1d0a661978fc50fb23ddc14c8f6f094f20ac48642999fe20cbc7e284a51fce3ddc6ea844908b21a3c7de92c31c76166c46393c901a6311c5d584a7053137561f88ff1065e3f147f38f771baa0844b6f93c8a0571c547bb832f1f8a027c3ec914d17610cbe2528fe70ff6122c1979215205627046f98d7f05024f22815c09f103a189c7dc86052a990cbe2458fe7065e4f246bf8b79138627b2197c57509163ddc0658b45065e22d27f1cfe72b3633ec8078fef1fc61dec5814f4b8bf63d2a622c319188a4d5a477c3f51036349c4e3818911dd40761828424a01f1ccc3928b029fef24bc47a8323001d0cf62fa833c9fe33ddc065950a9ee70c8c7b94fef9fde2c0c39a96ea9fdf1c9c38f96e89fc71c7c39a8a6b1c893f16578871f15dd3ef6572871f15c53e7e56b871f15a93e2e7c5837d154d3e2e1be93c89edf5b545594b4595161c7c54441bf968a06fc00c4b45ac3e06fc0bb41ed8fb2027c77c87d3186e25c440087ff1ede0f640c787790ce24cc44c78321064a1bcc14182ad03da03cc27d8b4513e6298c42c88b305160b4c6c54b4589f617d426a8a5b144e27ac5a24f6f95ca3a1c57d4ccd8a3611e2636cccd0f0231b277fc82927013bde22c87c91a2e350c10882130416407c4258d530a12140c2c884b501be01225c0caa901e62b2c9ad8b8098731f7c61c895a86f70dec18c925c97bb1e045ee433b8cd2325461b892918ce0cec4004ded87e2051a6e5cdb50b1242549114c018d5a41b411682251291287e7c6809092d3165475281bd0a2a36fa4a0c3d908451ade2c6930b026503ce0798969157e027c56189410d961adc2fa8acd104e35e456387f10ce21f649d8935b26262b0235bc6b714fe287c07989410d961dbc600881b06fe27044968df3194a2a549a18bf6994b) (q (ReplayFast.packedGroup 6 0xe8c12541edab7607b4329937107463eec55a969f15413eee9b883a3008a56ec7dd8d259a4a3bd27ddc65317a907b602295bb15ca1c6440d89bf186e2ccc5d581ed24fd1eee2b780450f763eec7de85f51c9226b45f492851f8a1f648144fc5808a477c3254fbd9f761eec2b795bb15760c64a86881a9f77011493f9343034a17d432547bb808a56ec58785f51a4e0fc455a927f2686192a3dbc619104e16543db87ba9f5f1864413859522ce3a2428e91fc820f042c0838b2c9f3f065c0794e5b95a22bdc56f8e5b15dd3e2e07487f29f0b02441ad4f7b986e051a5e0cee117822d927aec12728d53c0e0e7946a9813209c3fa8619222a459c60491b89d9b2bf43b58afa9d17042c93d469d992e1a742cd4e4fa29a1fda69fc827007934663ec94390b7e18fcaf34b7596ea35342f485ed0a86004a5bac17116e9343e3b592f085f30e2417c877f1e0510c6103820d07120eb453789ff147610c42fc85fb2142354c26a88ab051631344df89c712e2211c37c89450ef93136918885d0efa44a2218ca6f13fe28ec1068389075a1b8c69b89b3135a26e46f98be911e2211c9188431238a0954800443184d2176c2eb815d0c5a3eea006c00d013d0d861ae822d189a166c1ad846d09890d761ae843106c133feaf280e499af343c94444318faa10c426246239db6101c3114c978cfe393a611c4752b9d188e3118edb187e08b4611835f0faa1314619c46d0d61308e76d822d0c4630fc2c986b11ffa393a60dc07b0eae4c42062ca93018a2ae453e90d71636266c59f8243183628045574c1b93362fa461189a316f2266c59f8d6d0206090c1b487cb0d7e2f5e24085ba818b0e9453e90d715260314121809f1562306c5eb8aab1ef62abc086920521c12f5e60d8a7d152624d455787d91d02420c5eb4c1b95260e9453e8c1b074a2a4c6198aaf0fb2325a619ca9328b2031404f8b9f0486014453e810d241612048f78bd4818b2a4c1218051074a29f486b80c5156630cc64b87d9155e04341b788d316f232d44f8848123de420a64bcab30fee1b44ad58ab698672a4c86b83a5018a29f460dcaab126a2abc3ec87f70fea1b7641586dc818b090c53e93711556011c49a8aaf018a3c2c7fd86c502062adc5b488a1167e0dba5ebcbd721ae2a4c12187d901163544559831719512f5eab08a929753090c12088c2939b2ea44e68d9717ad2ea63c88ae515422ea44994bd78e3219c44e68ceb1a312ea65d48d9696bb34dc6cb8b5d175317d457e89cd15f52d7657389cd15c90c464e090b4836f04f40db831116ba192430b861b191e50e484d91890b352d760db813d0b2a16645ae843b08f201e48eb95a91ff52d7609e85990fb250e42df863f27b50c4609e87d9062250e42df863f04ee4f6c9604983949a475cb0c4311a022463409e9157036e04f406241b78fb206dc80895990fe909de3ec94390b7e18fc9ed95e708f2166a0dbc13d0fb206dca1c85bf0c7e19249ed8598836f209c3ec813d036e1fdc5fb837304ee17c430b8311130629ae97684169307209c3ec8bf7066e544c5358fe7023e12deb5a871f137d0c463ec80f3035a0c848678c2684ef16548ab8598836f04f40db94710b3616547dc86172782323c08193d5104e1fbc3ec805327ba026404b86dd015e127424a8227003a03cc1288277096e1e34188809d0e1d12deadd837f096d06de09e918b0876185c28a93b31d4a323c766865c827b1f6409e890d07425b140db9303163a03dc32b86490c2e524c8c59438836f04f43ec890d104e01140db96f1013e260c079876f035a206c4e3884707c2349c8258d9693071f64b78890d104e011404f89630d4a06924b1c32b0fb232a2352d5bb0c96365c18186a50bea3beca6f8ae528621c642e381748d4b2becac089631319192eadd96b51682270438c892d1be641bc55041b7836e027c09e832b2d8a1f644868827008a049436e964323ca192c3528af925ee17d44c18b4107b23fc4a15954301d21a0474546a59b1a01120dbc0f30fb204f448688272d8a1b74b21809f008a04948f281b70c97209c5848d3f160106de1f0876f130504f63ec801b027a209c798413d80364ea418c87d906ea309c00d813d27520dd402287d9186e06dca1c85bd0902438c08181192d36234c4968b791382217c7ae90ff05ae1a0424d8013053a590438987150ece2ccc5a441b786ea327418c8bcf186e01143ec8627103a27044e38d57125a06dc42380390b2e34dc9b78e4326ee1614b2141b79be624b45848cb9090245b42df413d80364ea402280f3027a2c245038a7715ba42d491689c1137e1224242892d1be6236c3528cb0827b006c9d4967901e60c6c02287d906ea04f46138729186e299c51989f71c864bdc04f898315c504f618c911b1665006e02287d92de2006c3ec87f706e6110c7bb813d0c6e5a44302809e827b2ea4990864b1835006e3ec96f100aa011400d88270fde04f40818b5d17aa1f6412581b72652308432585f1213e315a5aec09f1751205e54990d72d05192e0d293b50e3209cc55041b781e655dc0f781b6827b33fc2de401b8fb25bc402a87f506e604f464b85bd0b7e562c313863d21c6335c24e801d17ae006c0ec81410c96166c61986b116ba0b2c40b8ba8986730fc5d4401b808a052433285f10342006c30c93d51eee30ccafc81a529d2) (ReplayFast.packedGroup 6 0x1e6c3ec81a50d4a26842fa864b0a522a8c58584811036090c6fa8c84934306947e28afc8d4b06943528ae68f3706b4add80d103da1e6c5808af727762a423cdc1ed01de06b4add84a51342239440d89bf138630dc4c489d5153a2bb44f98afb0c621c6418191c30f3527563148e5e934306b40f694e9138224ec4df8c37134227546cb89c3131256ec38c8dc893ab2bec2fa8ae4934303bc7248ae51516374c57849338ac611c426548e59ebe2b7a0d6c67b186a1b2c35686ab045a0894472847100fa119ca5b81ad25da059c63541ad83da034433d8c350d961aac4728051035a1c342a4853f0991239604f92ab2ccd06b6079809f050606b41f088e52d922b9c57e8f7b119d23961f088e51b2e3a4a472c30321d914a629485b883db034436581ed0cf6239461a809f0d5a1aac238846728c2051496992a101364aaa472c0d103da20e633d86cb186a027c35686ab139611c42338144902f1e748cf9175189a140c8be480f99b20fb41068987118a0d2a3e3c6cb20210346365882701a11eee33d90770e864b4c35592ab08e2119c04d92a102891e3e19987d68f134b4420b475b8b32165407a8b372829157607b83608a8b16542cc84a382763fea22fc0eb0b310d4e6bf8c3d12c9051638687110a8a13c2068c143028a158c06887f10fa20d4c7c48e8918a203cc9ad902103de205a1a9c7f10fa61f4406881450aba158c3fc814308be027c7898fb9230e1194069963106a659245ea80451b1a299c51989f726ed0d4e752835306aa024403e849f209e58b475582ef1e49127e7d3878c88bf050c3f887d90ff20dcc22f8ce715462bf4579810d13da090c709445f8ede05142a7845f153a0c0c8a2445f8fe21f640a2854f08be2a9c57b830307d1117e0a187f10fb21f4c3e880d1028a15742b187f906e6117c5ea83a125c6127c77c84a313b220e435592ed0d4a4aac9738e028947050c31492b5138224ec1d087d90fa61f4498680f325da128c35686ab044a08b41aa846700fa059c9838d4d2bbe1fca251c4e91ba6590a24fc1430ca63a944ec84e900fa18a495a8575021a27047298e0b12760c842d980f30902131c22492ab2bf20a64015950a88bf050c3f887d908be3c4c4ec92b524d611f66c68a9e88bf11f495a83f124d6117a23ec3190f750e9e2fa83a688bf2a6c6cb83a78c520e9a1f4cb450f3903460a180d1008a1fe483c871506e61f743f887d907d2117c12593a913b22ccc18c8ecf239236344d98631006e0d942d28a672879117e3ec8d611f3634fc7f387b717aa3be418943e9828630d40f68bd5183e07bc07940d18e2a05142b187f906e6050c06887f12c921f443e987d908be0c54789809f07d10c5638a875b0eca276403b82cd05860b3c1af8315079e4a3c6c583d52a2e275404b80c726da05da18ac0f3035a302c61240d1a5be01440a2855d0ac61fe41b981430fe259243e887d30fb2034426384a308820c546d68c3527265b9a18ac01d25be17c438a88e520d601f41af82c325e618643ad89d913aa4a3c07981ad18162012068c7d325be158c3c783150f120344536847d093e478a3c7d2df003a119c23288e520d64bcc1af4315862a3ebc9d88d1a862b15742b183151e2630d404f957f0c490c563e8875b23c6572c27889d4828b3ef40a1804520f2268418a85f1028a092c3c787a127521e9e6c68933153d1e3e0f6875a862b0c543fc41458ff2051418ac65b0cca0c543e341458ff241e422187d3101e050c4d0837325be3b6430486190c3e3d4c9c982c31df256ec3d38d8b0136025c3c78645028a198a3d3cfe701e6347c3d38d6b0486113a4d0c7f902862684689865b0cc617c418a84cb099210ec3f8878f0fa21f642a0854925fa41e40228f710c32314468d4f719ee2092a689c7f90f8e014497181450cca050c6898f891f3703cc0f78bd49a27050c2f880450496344c2a18f050fe23dc63e8870b0c95344e12585f10c4e1fc43e887d3103a26fc61b96811006192c1ec92e71eb2004a4d0c7f902862684265805125c6051433286630be21874313824b2bfe0fc45ea49a180f21fe428d948b0cb606f40a287c79f661e3e3f887d925fd050e368882b0ad21f1c0a1807b0a3a0b9a0a1c7c702863f8c368882b0ff215a43c791eb0cb605140eb81d91f6647bc009843b1a261d7423e478f8f8e050c368882b1fc641e42b4801f1d7a322c04f87d10fa64cac312807703b20b9c33189a10e763fc4a338f050f1d268603b82e708fa48347cd801d1f42026c7b894b713413e6e3138ef90c8a025c7ac94670ece1e9a702c07b0a3e0b9a3e3d35d105615a436887f91fc648040a286630a8e189c332814320f23af4645809f1f364cbc3e98ef90c8a007404b81c903864014a3387670f1e1e9c3e3873f22951e9e4878e0482873f8c368882b0ff215a43d3859b028648023d3c82b19161f4436890111fc61fe42b4846508de3fbc8f78143028a461ca2686630f4e3fc604d80970c891e9ea338f0509e24c543c787a7057a1c427f7d1ed01361524a334fe38ad220ac3688fbd80a2404497e47c78ad220ac68989a10f8d1eee56f89ef15da297c5158a9b0bea2d1a025caaf15622a4c02589ec83db07b42c087bb1f7601140f685810f7656ec7de8fc5813e1a927ded0912686027c5588d2515f53eee04f8b0083db07b4575865326e2))))) (q (q (q (ReplayFast.packedGroup 6 0x327418d83e7069230dc401818d004a3ac406a858501720abc1c9c38b01c90abe61b83e71006396428488af11b60c6c43790dd1075035664e831b07ce0d2461b8803031a396428480251d62191c4578929055e0e4c06a8a3f160e19b467642af863630dc72c82990dc632741f38349100606342848025076e22bc46d82af21ba4b12157cc3707ce200c0c68e590a12009445788db063646d441d8859111621bc4598cff0bea0aba1dbc647115e236c64e8c3707ce0c6c72c8803228e14241db8581103e170c2fd8b891d620d2401280d3107621bc67f839316f52e2640f88db186e0f9c3c891471006396428488af0bf6009c42c94f90b9a227418d8929000634c240fc3b70b0230dc1f388031cb214248a388af193a2e2440f80271b2e0e44b364d979712207c61b83e71006236c6cb4d858cf64eaa5c4c3ad066e1fec61b86470f22396438a872907ce200c1db85810a12451c45788db193a0c6c5018aff28ea2c1c33d80410d5a08147588349031a20ec437837919fd0ede61b88af0c8e36b4501879115d23614455888512b60edc1f38c9d0636000c5c482af069136b61db8c370f220f9c40188db103e000c6cbcb89030653e25c4c027186e396439483e7100614248a388af11b60c6c42c889d042e07841d842af986e256c1f388031cb2236c18d82ae903f30dc1f388031cb214248a388af11b6327418d8eb106920e4c012818d10762164445886f116633fc157c58501b224a4a7894f9103e0aba1dbcc3707ce191c3c888031cb214248a388af11b6327418d85c3028e17ec82089eb144e20ec42a886f00060edc7588349072633fa1dbcc3707ce200c2fd8e590a1222bc46d831b076e2e2263cd01929e12e264ca892896f717c42cc9040965b2b9c3948ae2942b263c9624a0b95c617d457c49d58cd22bba4e7ca3f14062cb21dbc5cd202e07841db499585725194698494d96d6090c5bd481f810a057a323c8db186e0c6c69b94f9103e253434389d50c8e027c33489cf15c1191e18d8c371a6e2ccc46d881f129a1a1c4ea8c9d142a53e40c1850921ba22bc32385c3132a276c85f499591b630dc599894d0d0e0a64323831b18f234dc2f8871529e20a0c40f8c9d07ce1b4c4ca89e58fee16641b98f2e932b1f44386863b0f0d191e18d8c371a6e2ccc38a88db29e20a0c40f894d0d0e0a642f894f9193a0f9c3238a0b0fa21c343888785255626542ce46478d0e327418d89e50c8d282e65e881e93ab327461b83e70636160469a8147013e327461b83e70ff6191c0658df6929b207c3c88c371a6e236ca7c81831666142418d90dd115e32741f38375179e0d1442c897d0e6e25342c2955c929b30dc599881f0f220c6c46d90dd1a6e142445794f9030632741ba8bcf10b225f439b94f10dda01a44a68601986e34dc46d94f903062ccc284831b12521734300481f986e34dc46d94f903062ccc28494f1063643744578c9d07ce275401280b510b221546a9889d116621b44428a0b14ce2cd440f8eb1071603949d0858502be02141578928903f078440f821694cf2b9c69a8ce6903f34dc0c18337075a094cb318ef51fe6406447380850eee2fa40af85c9103d282e61b8b331a6e142446d94f903060c6c86e88af07ce3274a7885e313ab0d141a483890716009c0f08ce710b22cd44ea48af915e296c0518c371a6e17c42cc80d31829279633489cf8b9a24a22f0c5e1100522be61b8b890b0217d453188af013e29ca457cc9d07ce0c6c4578585254d22be18d83e70bea30dc72c87150fba298c64e8bf9125222bc06c8349040a1a2c5338041204a1aca457c31b125230dc72c808100fe015c46d89cf111222bc0af82af076d273e18d89291416273c4f24d318d16373a4dec9bd1a6d10be21790689a3f17ec61d4d1380f601dc3124cf3a4ae163a642c59306c1314607c8c3e9817124c5aec52d0a66175a5a2c66f064e37724eac89d042d273641d8855111620dc2169256934318148014187830e062c09b498781d6166a4aec2cb033e01f241cc0ff0bda4f2c5ba4817a19a4d42407c9971512374c57746a595222bdc086922f1f75149e06884a5013e590c352880f0ede20644e089bf138637cc61b89211312205c5038a4314ee2a9c5848b0116920c0c6e4879b0f3a1cac39685270aae248c492885d106a17dc0aa90c2902f41846ba8d8d14ce2be44fb91d319e617d4420879d22be175a407d643013e011457e8b130bea5a34079880f2b7619346f284168c9b027c326480f9546022c58246a581a2590c04f86a5147627fc5378aa3160a339c57e8b132bde19a41ca862f0c5a17d43bd879b10ba417c6a9479b84821e0c646477b8e6634c4aad46a5886203443b78d8d153e0df4121881b2dc627043e58ea688630344b1842f993b2265c31481ed9b1a2c020d6d17b17362702068c1ad107203440d681ed0ca2014436584a52b76027c35282f9140e290c53b8aa716022c4c5758a91161e0c0c2b780df101e1e6c6f984312a421dec2fb85f30902354c2648c4d0a9e39f23cdcb13154e0c0c53b8a43130e270440b8a34886324bc6f9858f1e9a548217cc651139a2a8c546966315ce2bf458582f901be15bc2fa83f116ba19c493389b3063e231421882028d4b2aec5498ab7155a2ac49da8ab51d0e3bcc806452992ba3a1a0d6c09f035a56ec06881ed00a2) (ReplayFast.packedGroup 6 0xd60208a2b0dce1f6401c803b006a19a451983770d821dbc7408a3a806b00dcacd896d11ae00d41b98b16806b010451586e7006a26ea01bc04114561b9c01a8a1b006e0e7c4dd40379436566c4b68a17006a010451586e7263e284c46b8039006e1f161c1836e86ef25b446b8039006e0ddc50d836f006a010451586e7263e284c3ec93ad0706285a1bbc96d11ae010451586e70fb200d458b837306ee3c0450b46e7947e0e043734035806a28fc1c08035147e1b9e01c80370fc2268c4cd8b790dcd00d601a882b147500d601a8a3300721dbc6468cb08f772d5414f84108dcf2cfc9f5959a806b1b9c50b8039006a00ec4158a3b0ede1b044b688a906fa2da2373c04114561b9c1b68a1a8dcf0104515875314861b9c513809f145e17d43a98a43006e3082373c75314861b343ec80371e160dcc58b83191842233c1f885f1193a27922f1d0a904523b6a2cbc7f90dce1f12257c82b0cf61e849b987bd0ac24aac38540418bc628bc2ba8041007200d401b803b0b2e28fc31485b3127a24445bc8cb50d7e1b0451986670ce21d9c51b87a10d5611243b78a3b10561ef42a78569095e288a2cbc5970bc7178c51f80370076220c51187bb1bae289a441c039006e00ec3ef89a313362de461786bf0f9235ca3ddc5e3147e00e401d914f1b3e28ca2f1c041007200d401d809f1f72181422485e314761dbc360896b122636745218d8d146642948aa45e3813e461c0698605003e386c52183730bc64c0c50d8b17185626c22f1c09f1c360dcc8c380d3007200d401b803b1426498c09987cd126e21e22f0c82b013e18148c3856923d606640de4041807200ec0208a330cd232d44b2896b192a23e42f08a270bc630c451745e3807600e40208a33196a25ac47c80370bc501060208a3f0d8a28ec01c803700761dbc360896b11f217845138a55145e178e2ba86290b6517862d089e880831f740208597945e15d459e916489af19fc33e8986895b0c8ca4e416d8ef25a942198174825f0a7c14b816d02c6139403e40a795fa007c57f40a5a78228b2051d03b15ed028640d89bf186e027c041c081166a282a040d34d0ffd01fe2fe8fc080b74ea463991e48047015c01191330099016602b8023006a2d4202bc05900ae016c03f808101061eec525859714e6294c53b84d714c6027c0508a570dae453c2f18dac8143135c531859714e6027c7dc8449230e034c05285e114be028405180a7091612b448a8883021a04ba2f1c59714e61eec5258e1b073e178a26bc0a50bc23ed452f40a58b2e29cc3dd8a4b148e029404f8a6301962892052c4d70b2e29cc52780a5105629ba527c4d70b2e29cc3dd8a4b174a289226bc59714e61eec5258a6309ae178e5278a5314ee0fc4051837514b6178c7fb4a5b94a629dc1f883752c5632844d84a538b2e29cc5298d9d14c5294e2cb8a73003e289653780a58bc2029452f45e180fe020402c808300ae016c2cb8a730f76292c0518dcf073e0e8c5278a470632178453b8753207a5ba452d809f01be298c60a8a531a7e3e7441396eb0e2a466c7bf8a568bc31eec525859714e6373c1cf8a4f06320e8c523837307e2289447588e9118a30dc1a28d3501a6178452d4dcf9b9e165c53987d900fe020402c808300ae016c3dd8a4b104e20ac53b8a6f1ef23634b744dcf8b2e26ec5394dadadd236345374d9788e62912698c6230b3a11d423691fd1e4533fe38b8bde99db325c2ce45978702165a63cc6cf27d131de0b3807c9823513407a90d48b2f31dc2cb4bd9818630425c4c2150d292dee2f8851f1cae349a1f4c0f71e86089ca2640a58ede029405383e8944b0fc4b1547bb86fa165c47588a521d51a7e23285948d3741dc34d93870e861aac96987bb0a1e55f476d95ce8d371a7c34d4a1585823b624a4c82714d92326b198e16915f19ec70f423da28208f465a85350925207e00a95c1052e0f5239bc68109de2784afc94aa8ddb1bb42fd85f910b11bb640187ff07ea1ccc42c468b80fa4f54641433986721f8a300c0df11910ede35586ad08ea087c114894900f90e4610f822922e1086e36b83a3252a013c075821b00f90abe2778332840f1d743a8967481ab2f646ed4001804e21644be8d53040e407c06c892900024282061c0c3076e30dc1f38803193a0cdc7db82af0721030e1db8c3707ce200c64e825301860e347a340c3986e39641f388030a12035401388af063626544948c3707ce200c06a88db29e253e40f085cd01850ede61b86471cb20f9c401850901aa0ae401383b7115e236c18d8a3f29e253e40f0818310b220ec6a9897d12961a2c494901f0c011a2e15c868b0dda1cda336c63f0025030e06a8c371cb20ae41f388030a1222bc01388591166215444d883b1116236c18d82171ae20ecc061815f010a31e21c8cf47063622bc06a8027186e0f9c4018e590a12265449482b911b632741a28585217e17341d942af81aa30dc72c82b907ce200c2848027076e22bc46d8c9d063628941c894f9068a3d1c962881f0b0a0aba1a4d61f0b810abe2e690be81ab0c6c15788af076e30dc1f388031cb2142464e8349004a0354343818d0cda285240fcc371cb2236c18d89290dda53c2336c31b0727236c61b90dc855f327418d83e7069230dc4018e591d6222bc46d90dd017216140c68509004a20ec437839281ab)) (q (ReplayFast.packedGroup 6 0x3bda19ec03500ae0cf2083c03500ae041a618c03500ae49425d4c057175130ae01a80571899305602b80351b95231e01a88c68ee700d402b877284d3015c01a826888a3015c01a84509803015c01a8f3e97fb015c01a8e44909f015c01a884e90cb00d402b886497eb015c01a8e66822f00d402b81169187015c4614be5806a015c7394bad806a015c72142b180ae0ac2215c035085508fe02b8035047d2dfe01a8057245502ae02b80aa96c300d402b8fca96ab015c01a92fa96a300d402b8fd2968f015c01a8f28801f00d402b800e807f015c01a803e968700d402b9220967b00d402b9376966b00d402b8f6a965f00d402b8be49657015c01a8d3a962f015c01a8bfc94ef00d402b8dfc94e7015cb28457780ae15da537c057006a31a2531c03519d1297e02b8dde86cf015c01a836694b7015cafa4a5780ae527a529c03500ae557a527c0572025292e02b92ea948f00d402b91ba948700d402b90a2947f00d48fd4a3b80ae00d48854a37806a015c9b74853806a015c4294a33806a015cafb4a2f80ae563a516c0571bd1254e02b803512a512c602b8035096128ae02b80351af9004602b8010944f00d402b8fdc856b015c01a82b48efb00d402b877c935700d402b943c82a7015c01a81529353015c01a89a89287015c9ff48e380ae238a47bc035202d232601a92c68b57015c01a85aa90eb00d49654867806a015c9464861806a015c5a1485d80ae00d44d540db806a015c06d4859806a015c8ad485780ae47fa42ac03520f520ee01a901e906f015c01a8942906b015c85f4833806a015c43a4831806a20ca417c035106d207e01a88308f4700d402b8b2a8f1b00d402b88608ecb015c01a885c8dfb00d402b88668bc300d402b8856811300d402b80888b47015c41d447b80ae2162034c05700d110fe02b88548503015c41a426580ae354a10dc057200d053601a882e823f015c5bf400d80ae2cba005c7d900161f4c3e889e9230e3ee40a694892c5a05c40068715057e0b3c16682c3079e047c84f94b9018d047e7dc844905020bbc75580ff2b0e1194313847a801b1f640058fb913d20534a448449230e36748a6811f050200340a1913b0bce189c40e94bb13820a647cb411f8326427c86a8223018d00360a695bb0fb2002c7dc844913d236744ec82812a26047ca85800d275236349af85a315b105363ec800b230e034c6ce87d1029a178440f88f727520c6410d88c901e60dd413283db2255086e2f0814d0fb227a4b32800b1f7236743e9851d0eca0b3c10d878d0dfa0bccadc9608843705346ce85e10fb2002c7dc851d0eca0b2438a881f11ee4ea48c380d30fa21e8c520821b21e23064313843e91ef1f640058fb90fa63a941cf88f70a3a427497448f7873e1f640058ea5029a27a4b3291871b3a1f4c3e889e12c7e0244273821d28564bbc24f8410903f17840a687d913d259940058fb9230e36743e987d1103e3a94a2b831513c258fc04884e700fa088424f904e862b1f643e987d10a3a01f416782cd01260dcc18a481f8bc205343ec89e92cca002c7dc91871b3a1f4c3e893a903de03cc4d08013053a5284464851d00fa0b3c40f95b926da0bcc51648c98fb227a4b32800b1342004c14e814d230e36743e987d113c258fca8492e70e1a139c89a895d093e031a2f0c14d0fb227a4b32800b1f72461c3e987d111ee295423a83b71b0a30044e5895d0e1a1e349738f9a829b1f640058fb913d21f440a688f714aa427c23a8ff5076e30044e588c8829b1f64005814d01961b4c70d85e1073e28620a6c7d900163ee451392950caa053489c4a278fb2002c7dc89e92cca47b43e8805123de286489d8ea521ea1e1c7d1400d9b1a00323d2ca9f1b1a2a8a2d1c7d90016168c03d85950b325224232962d018e4bb414982210f49289676793a894471f4c23a86a925d1286e6fa8e6e942f195441e4a138fa60b2c94748c98fb21f440a2870d13d21e1c464822317e905360a6878693cb1f4489c8271129b4f542ca49158d8a1d7483647a58fa61f446c595171e191956065814285db4d6c079967d1526191c9c4419d90561b14b24814d0fb20674782864505d906763e88655033a3814b03807c85db20ac3629649029a1fe400f87d11e0a198c00987a505da1aac35689151a264c6468e4915840a17c41b987d90ece1f4c9ea82cb251e4d6c07981c30e9b2a9c152894c83870dcc5d6804a829b015441587d9003e1d9c3e880990e9a075c48a814d06e61fb40e186630cbe1e944f489e51fea1aac4e592ab0e2127a6302800a93cb007c415865f0be2244c3ec893d126e0c1e3b38306927b015c01a89ef155e2a6c5b08af6926f015c01a8aab15ba279c5b08a969227015c01a8ab302de27dc54f8b4716110c1e6468e6e83871f6c02a81d70fa6189c31d81c9038e070c0a4913501e6208c4e0892d1be63ba41838cbb1cde348a0a6c1d71056053448987f8922b075c41583a120f20534489c7ab038e198a336cb070cd219b2454d3d511073ccc2cc414f80ae00d42458381029d1b9e6738aa315fa15d43148dba8cdb2b2cae98aa48a6f0c84565437795962c1c334951a81db06fc2df40bf80ae00d446d8321103620746c7918124ba14dc43a8089017e02ec45989291dda0ee4156909880832bf42fa8ae68077072432240398c7a19b201bc4c501d9) (ReplayFast.packedGroup 6 0x12143229231138226fc7058c37005a2e8c83088668c8b1e343d18035050223d44d9906086a725945bc8c3713864184918844e82031f6400582ed06fa1b1417387810f06090c77c810113e62be45698ae10cd257bc245920b06a6044c2ff84778bfa113e3b2826482031b144f689c11c1624b46f98cd516d62ea43e5810085cf206c4e0892d1be6113c83782e6889f2a6c0458aee86f3011418ac76f062a2a6c121837d2dc6391c40d431585ce1dbc121837d1dba502441089c1125a37cc652403b833a002c3ec803b008a2f5413982ed95360b9e54e8a9709ba2a62117ca9f04e62aca01dc7d90016067477c801f007601540e3866903862aac4f38a3a8387070c5578ab109ba2ab20e3ca0b1225070e18c8ef90cd237744ab8cc31475048e98984dd1e69015657b8b0115ba1374575403b9056007c02a819d00161f643e886c50ff20dcc0918b9717323fd435684290e2a00ec0e1935b062900ee0ec801f033a002c3ec87d3038e05240d091590f6652dc01d41c7803a1f643e98da7012e3d3ca4d41c39d8a0c6407996790c8e233c4df8bf314723ba40128a4a824720ac36287f906e6002c00f819d0fb21f4c4e581c30e2a1e843a7812312ba034c79383d526b60c54b3c8a391d89070e362882b033a1f4435582ed058a0b9c1178567003a11da091c9cb040a20ac36287f906e6007c02a800b0fb21f4c3d0875d0ea2076411781490246071ca4d865f01e64d6c2f881c3062b43ec3a642ed90561b1465f89cb0ff20dcc00f819d0fb21f4435587bf08ee1d9c00e822f14264d6c176874c833b002c3e8831510560de474786c5089e1914065820718221aac356822308da0b1407587bf033a1662322c44f062a0de43628e1b06e63a3c415801f00161f643e987d100a659241db87a10eba186c2cc8391033e066433287b30ac21ed4313864504f63d6411c80f32452554c46788d50c8e23e42efcaaf15624664555444f86f20c543e88ea512290de618a8379089e1b4c1cf8e1a889f0c5441583791b56002c3ec844f15362a747da8a7a889f0c540a1882b06f236ac3ec844f15de2a2449a8ad4889f090c18a814310560de46d58f810016177c2608ad313ce113a2efc315028620ac1bc8dab1f023a9400f800b0fb22bdc04596b10ece27946ea80f2898319a41218f810982122c6bf896512d6325447c8cc3116a2a1c227c79b11850de60058315003e1f643f685f106f2032c32a8913127a24dc2278ab113be2a4c86b879b0486230a227c48b0cd2002c2ef8a9d089e15d41854379862a1fb42f88379003e1edc334945913ee2c2458b8a888f6f1fb42f8831500161f6400f87b715623ed453e47b786321edc98991dc8f6f30843db4379803e1f6457b8aaf150a0de43f58c2107e2049c7fb47ed862a002c3ec85950b3211240698495803e1fac24a80a30c5227cc59e8ab08fd727bc57b8b3d155d125600f84950f6e207486f89c1137e2ac44ef94591566382c496893b186e15d453c85b300ae122c44e8aab0fd61954b0d836e8fd74c0434a47b796122c0455d86690aea0c648f3969a892b04343ee8365003e20744e08df308c62cf4558945914fa4c4c065865517c1118e5848b01157619a47b3431580161f643ee84630f6e276417c881d137e30dc18a93a90fda0c6486f83750be20d942cc80d3166a1faa18ac7b70fb2002c23182f9103a270449d892d13b20c549818f2d015d0c564cf83150f6e1f64005846305f220744df8c37138224b44ec85f127aa164c52380af2be203cc51184952c61291e3e983e9074206e466f93e49447002c3e89351270a0f0414c94b7255657e24cfc3150f6e1f64005846305f220744df8c37138224b44ec87d30fa216542cd85f127aa1fb407b80af2be203cc24a83fd2c624e1414c829712cf4b9c6c547eda7520c6469b87eb96122c04217c66926250c563db87d90016118c17c881d138626244e08df3125a26fc4ec87d30e2a5bb43e482cd059e0c542f887ed27521fac18c8a511d9e00a42178ce716121dc452547eda9924e14b18431588c61edcb7687c9059e0b3438a87d900160be43e9859508921fac98194c906291fae40e89c11c164ea4767899e8f934f544bc807c8f6f118c8b488271f5e186440688111e821eda231c46322d2209c30c93931c7e2032231ce8f0fb21f4c3e884630d9a4fbc1db87150f423efa231c7d908c62bcc7fc8a9a8f8b27043e5896688c71f143f58bd50496118c022876f103627044968df31e2e4afc124824313b6004452344639d1e002c3ec8b490f92118a3f5c00b1d1e1f4c3e88ea503720d8486a8f8100f632ac116846d14464bbc1ac809101e60b040b98321028a08e4add8d508f8b3a3c00587d90fa21fac3f68c8d1d4a41e470c8b492b761f143e4c2430f9132363f687eb06e6002c5ea964904960c64022876f103627044628bcf0ede0c646408d5100224c4a5a4ca9715462a6c8f88a9c8f931304314940915fa2a1c45a876f1d35118e74782530fb21f143b789ff15e6339c56c8f3d297e04341c180470b560d8443c84628f8b090c40c89c1127637cc35e87c90f9616b454283831aa10be64ec862905f22bf2376c0a320620a947038b48895b04343e24035806a12b202bc0570dd9000601a80570001273e02b89ce932b015c4ca4c6980ae4b124e6c03500ae2732626c03500ae))) (q (q (ReplayFast.packedGroup 6 0x136227bd35329a507ee36790a51b2e30fc2f1410b886614b44c4876f0f3207ec3cb830109ee155c491892512061d94140849302aa073c085885a802b00546c249498cf6386249cc39d28f524d60488598923b0e943fb4807900e441459b491babfa2e4248ac9190f45243e07b839d04560d72322c4750c89237e0058e809193002c5d848c785ae052245acadd15ee0a946708cdd21f120f653b8420904308ac36790a88ff31d948be47ed9b861ac23ecc6c721511ede34187108f6b19c43b790d9103227044df8df312e21aec2968f988e9f19f433f80e88c8b1d3c35945ada5da35322cbc5050a2f063c41a44af97d63452256c13b0b35124614c87fe88c711b462b9488874703fc2f643358a6e3772188c7270e4a0992173c013194e0bac0b9427f85ae16f20cece610b5d05be28b88ce81fb20bc3c6405d955e15d4558403b974e2cfc652400b8fb2002c0ce8ef90fa61f4401d805d13d603f45758145155a087c29393ef2c8503f60ce800b00ba2b843ec88e50076007c41382e715ce2ab413990df15323cac19a405d8076002c3ec87dd01fa2bb40b78827014e1dbc13f8ab1063209cc54e8f2b00ba2a1a13fc00b0fba05bc053876f104e1f640ce8ef92762065c96a80f310360c84ab389be82df002c4f9803b0fb2067477c87d30fa22c040a28ab1043e2bf42938d8d27de2be20a2c375056a24b451b40fd8076067400587d90fa61f440b780fd043e149c9f7814513b20be44b792890bea36344e08817270a57fc49d87152a260f64407942b25ce013c73a4145828a2c2210fc82b0da224740a141458cd2281c0518af71df22c4c85a90310a4e56ac9e78881262627044df89c30d4a1b5c0278481091e12441928e0b1242262426388c916fe175c224891b253503f60b7803b033a002c3ec80fd028a2bdc62d84630caa0c420a2c0fd02de00ec00587d90bea05143b3876f12de20ac36885690caa165a0a2cb411a4e1c541f893a91056285a07ec16f0076067400587d901fa20ac32a883d18b61c543d085f5274609fa07ec6cb0fb21f4c3e88b2101a21dbc40d89c1137e24ec61b80fd06324d6c5578abb175618a40a38715276a374c1ec86ad14fa4b9c10f83a3009e0944a2a40fd96421dbc40d89c7108e26fc61b89c1125a231406886cb0fb2002c77c87d111ea263c804867504fe1e8435586ad08e2119c114821f0162051403e81f9013a05ec07e961b2bc2490cb308d7505db207c132427f961e2bc47208ab482df00ec3ec800b033a3be400f882705ce09fc3b7816f10361b2c0688c1f16b627044df8d791e564d6c1b9892d131e553a13fcaf319ce2adc314951082df0b9c413801f00761f64005819d1df21dbc40d89c1118a05bc01e894926b6243c1ec88f51e5619a413f416f8ede206c4e189891382382c4df8ef91fce23d4016831902de2abc4ef919111be335c015862916fe2e6a173c827003e1f64005819d1df24ec40cb92d501e656ec7f38321177e23d431489c102472bcc42f8af0807700ec3ec800b033a3be409182ed04860b9c5688ad3150218a42568de10b590bb63ec800b05d90b9e3ec819d00163be401d812305ce3e0432289ef15da2a140238677062a2bcc00f8af70bea12bc577866908b257bc463877b04c912be3ec800b15da007c57b85f5033a3be43e886c51a02206c3b384af1fd519169038a2085cf2a645418adf240e2b3a091c03b0fb2002c0ce812305ce191457083351cf119160058c6f0fb2002c0ce8ef90f6a0cdc18c911916c6316c73483d9003e18a44a48afd1d9a191456947b5821a094c3ec800b1df21f4c7da89f315f22b4c558866909160e7c6649571116a482c0798939048e065c9768c9517f230dc58084f52af2173e22c8ba30d220ae453942e78fa21f4c9f781230076067400587d905ce316c2e7874d14fa3904543474d821a446473c8ab08b9f27ac5418b1715590b9e3e887d327de048c01d87d90016067477c801f104e307c9c9899907b20b9c47293c285cf506c5b18c6e8247094c01d87d90016067477c87d30fa22bb456f8a8515a2048c57793ef155e037c3f58c1f1332173c079412395da2b7c4f78ef908b219a4091801f15ee17d451d8d330b121dec9ef8bff0e6a24bc19189b320c229ca091c66915da2b7c4f78ef915e61dbc40d89c1137e270c705892f1be623d40168989290604065bf8cb080771f64005819d1df200ec06580450ede040456f8ad110362704705812313b22bbc41391730cd22bc447a803d1f21048e3ec81010076032c022876f0016206c4e0892d13de067477c87d30fa21b349f79123155e28dc02a41018076032c022876f0fb2002c0ce8ef90fa61f4408089eb15c22b3c95a848b13825a9476f892d15ca048c4cc93ef00aa28dc55641018076032c022876f0fb2002c0ce8ef90fa61f440808ad30c524ad44df82e70d9a4fbc8918aab1c820152173d1e515aa19a41858da11f3e2aaa080c03b0916032c022876f0fb2002c0ce8ef902020b9c3fd86450c522f0c954464593e628bc57c42e785f239b2080c48b019601143b787d90016067477c87d30fa24fbc678881b09ba3b7c4e089f315620dd44d5403b833a002c3ec803b07420de441587f90fb2002c00f80550fb2002c17682430d8a3be417387830f0204044f78aed15be2b4457785f50cd257bc3bd8353196a) (ReplayFast.packedGroup 6 0x2bdc4968df32d36300c65b41b9819e01540db8a3c819f015406791e5206258c48c380a3001631cc36b90f11ca23064af086272aa1033e02a8b090cd240c40518a91094a06dc7dc82a5089222d45538eb71f72002c38a9513019e2fdc50c40a380aa2c24051866913ca1b4c818800b23be2b7409e8af70dda39bc7dc88cd12c9028e0518055034a06e43689630834b2a9c121805516122aec12592bf0da216a456e416f863205ba051c00b0fee0e843f880a310562c4a0b7c16f16d5028e3c8824a80ab07940d280a30436027c02a421b8f4219ec0d2800b11be086c4f4918714aa278400a8e4f06aa1f5c1db83332aed086e05188df034a28f20f2cb0f0146069415296a4834b06943629382834b028c09e8a9100a60694575800b013e029c2b781e504a65af485a961b15760c646138b9d138223d464e83ed125a37e4b4d8105029907960d28aeb013e029c2b780a315ba40c409e8a910d0e2a9c02381e5066e0e5433b90b5154e2c4c1818a071382270c4528df3131214ec8a08a350f3a0ae4281939f087d04d61ca887d114a04cc09a8b6901ae073c10d41e5814604f45488add154e011c81881a515d62aec1c780df0d4a040c099887917d207942408f0f287107960d28aeb014604f45488abb01be2a9c1c78add008e1a94081813310fe2de4005809f014e15bc0f290311d521a72352c00b01460694575813d15222b7404f80a70ade2a9c0238abb071e037c0f290312b1616f42df86270902281434ec0a3027a311c5bc9521186a1ac4102853a83cb112435b810323390696051800b027a07943668e3b0496069430d869d25c10796051813d00161fdc1b986a5191e50e4081848103c91a9680886491c7507968188edf13f9028e36580a30f8e079423993c50b3651c433e867f2b52323a0f2c0a30d4a1b2c78583730d0e281c0058aeb01a2094c848839f15760c6404f83bb147215bc2fb85f3145e239c460924d2dc210fc44d821703ca4e2a51cc6cb01463c2c35280d1073e2aec18c8aeb0016424454880df06e60eec2b78a2f125623042c796e1089208143578667271528be5f490b48d4b1b2c46440a38016028c8ef927f0caa092a051caf7152204340058e8120621a94329914f1576028c86f4a2389e21c3a196c00b256505861968160944322b43d14a178e3225cc4d98d589427036407082ec94173094a3b89b30ba623d24fac99d1336402459f8a56855f183c759816b23e60abc5ba449b89363bf24f3c47309ae33024dec7e117061a624cfc47b117d26661f8834b237a034c34a8449137921163b78ca48f771eec0538aff072e1f8c4cd8b3f17d220740d98d6c8f77029c57f83970fc6266c5f487bb260a254a3ddc0a7202a2bfa260cc01084911de1f982b31eb508fe05387df15fd087e34187ba814f08fc07981ed153a0eec57c87dd13e626640538b01043e2ac4108831b07122fd210fc1ed13322bf40a1882b047e03cc54e83bb15f2002c486866908ee2b8410f93bd1c76120430b827688ef266457e882b001624340f68143047e0eec2c08844847f279c5808a0b13ea0eec57c89e7160207b454e89f314260dcc1d08a8709822b844cf841715da3be48ee821f15fa149c5e08075047e2b4c1f983f517e645d423b8e30933f284c1dd81ed13ea0e841b989e716022be454e83d907fa0ffc976807515fa20ac7aa8567037a022c5bd85110ece0c3c14e870e80eb1ca418180748983284c1d083bb03da27d43c4899f043f2bb40f68a9d07762be410f84c115a5267e50981ed06e6267a509c3bb13ce2c0457c800b1b1a2bf441587f483270cac1ad83591bce4b747689519032600640bb80e893eb27d457d49e78fba029c69f89e694172ac41dd8af903da2a744f9884e93eb07b454e83bb26c62be24f3c79103da2a741dd8af915f656ec9fd499983da2a741be899883db279c00584430dae2b4c4f3801f0fba029c0f68ae107762be400588271a561fd4543876f073e2ac440d81791382388c57d49e783da2c0457083bb15f2002c4f98d8d15fa1b4c41580cb1b6e2a1c55880df167907b61dd8af90016279c5438ea313ca1b4c0f649e787762be44f3882b03d9279e1dd8af9001627ccb4287f50fe22b4c1cf86d3156206dc18c8aed25f2122c52d49e5801654120f6cafd104e07b24d5d3d110352496220892492bb002c58f43bb877625744158afc92bb257454e837d12ba26624cfcafd13331dbc54e824319021f163e2881a92df090c432495d8016257458f8ab092bb002cb78895d10862c044f98e35167925764ae800b2de2014c4218b0112de5af4558496f950e0dfc00589f306322c5c576896ba2362eb24aec8431602002c4f991df12ba2ac459e80d3224238d24aec00b073e27d2421c8270777002c3ee884312d6029c4ae876f0ea64eb440d91dd07762ac24b5c00b12d63b0457e496b9602210c543837f00161dbc40d89c1125a37cc6528a9d275a5a5455848438016415c6f88a9d13e6090c4ae8b0110ca2ac4421931f03721b1418a8afc92bb2a741be87dd014e007c4ae827301e6065c5ea495d86423202492c49b2ccd06763e68ba7185e067248ac38316d5240e9928d82850b1d546c14269850e0a14134485b9faa23aa3cac92d1b21178e0818e530c4e424a29dc7951521131e23984c7099614ec99793c48abb0e842ae452d922a)) (q (ReplayFast.packedGroup 6 0x6947208a84834b17d493441218ff6160409081a5074a027c05385f500160e0c1d78081136624bcb7791df014e1fec4ec85f51a8a13a21d7caf3156e01145b78a8c87071fec2c08121034a0e9404f80a70bea4ea43d380450ca20e0c55b43a5801631cc29343839a6e0fc44d9892f118a0e0c6a2820315de084454d438399ce29ec7e78a8882433af43fd8581045e027c05385f507064ea469b83f11366231409042f18632551a090d6c302410bbe126824f05de0bc46ff43838ff61604117809f014e17d49d48d37136623143d38045151a2c145518211040508be0058c731d7a149a100c029004a163a0ffc00909b2495a0f6c3e101e5079605a817f02b9065e0af88870f4505e64df8c37100627041d683af1f8e567a09ac0df0679033e04f80a6814715bc5fc8c37124202a493e85890ffe200c62480d70576273463483232ab9023602a80a3019e065c0bc81ed23720232066cf1b0a2a14f2046c0f3104e023455592d51b3a2b5c69086711fc23572046c08d155a033409a8383155d04d64138135014e182431b8ee6826b209c00587f506e615bca2c935b27150336067808d14fa2ab44ef800b1b3a210c0f280cd0ea62ad454980471aba5a944e08481090a12242df8103026907968f88aae811b209c00587f50fba0dcc079801f104e4b54add881b138224b46c78365138626244df892111b60c846a8839f1b3a029c067820111ea07ac0ff8a8b150629ec805808d19b244040f241ff81e6007c41392d52b76206c4e0892d073e55541b980f3003e209c96a95bb103627044968d8f020a1f741b28d9d014e26fc190900b073e080447a86791062270c4c4892111b62d1c682910103ca07fa100cd9d014e007c11741ed82f2065c07980a300aa209c00f800b156e4b546ce8b0b014e07b4573856f0fea0dcc1cf8d99154507b64138d9d003e033c005861912d21fd4579839f0dcd05e60cb805502f203cc00f800b1c02110a0bcc19700aa028c0678179237203cc1ed831b019e08045448ae322f20e2c06f88c1193a2fa446c88e91bc63fcc54f83a51b3a07b21d2c56f2352172440e438f8636206c81389c1137e23d44b8856f0baa343c572420181e608041c7831b019e36740538f1d085e2b443008a84871f08045678adf070736748f880a68403033c1008a8306ab0f6c67c4201904e002c3fa8373019e0f6c18d82011a6a36746138c891f850806413800b0fea0dcc18d911c82f3065c07983db0636015405180cf003e2c146738201237205e45734201803e2c14add8d9d1616029c3358201036e2bcc2ba8629177d0806573934514cd065e02a80a3019e209c00f800b032e34fc7ce8d61183e3024add8715014e586c125831904022c145858ce715b22b9c22c866b01be2d7a100c3191036270449788c52cc208045818ad715162b9422c80df176d08064e0892d2d360c644e38847118a49344e189891c162fa44df835515c62a0c8878201173a495426984cf07de26a21aac319201615bc82189290cd619e45448ad5020a042c176424b956a32cc25c413386d635dc099422f8ade2b9467584f715cd07960798a2703ca1bbc14388590bb618bc31685f7089d07961dc80f2821717cc22a8555099e142a067c0cf104e002c00f8ea3121a38347cd40cf904e002c00f8f3081470154413801f0016110c36586d701462434022822f003e2f54067801f03de03cc69f8f9d2b761c548e340cf9b3a007c0058a9f063219a43b781ef10365b1c4e08c0919d623d2051c055104e002c3fa837308861b5c3658d9d014e129400f83a5032e4b5407995bb01462eec067862702162c2cab494c71545042e40d89c12a1624b46f98cb9090216ec0818d8e819f208c4e089bf13862714705892d12e25b24aaa950b2d52343c38b910f012a042c53d40a39fce15d4314951a80ab033c0d280cf001607946398abb01462bac04f80a70ade015458483190cd23f3485a41e5814610c4067410183ca074a067c24b00160d5455380cf02022aea067c0a315d6027c053856f00aa2c2433491af15ba281c18c80cf12524f7c6ee89650be6255c06590731626084c1058cb9090a284a1aac0a315d6015412591af04a6531402a800b0742243436e87f6849701540518aeb235e2b745848a9106fe027c33480a70ade0d54192824b008e090c9ec83830cee219c2f985891a5a24c428193e287073e3c242890b174e35fa125c05501462bac8d78a9104962aec0058aa70203465c080435580aa028c57591af15ba092c04f80a70ade2c24334837f140e033c49493df1bba037446785f312ae0da448a82470b9d092e051824b15d504060518aeb013e029c2b78055161219a45038b13206242d44e089bf1386382c4978df311ea00b44c481012645092e06f8319019f028c57580551612027c3348b5f014d028e05180cf034b1b4446440a3819e2324369805515ba092c05180cf1c76185c13b8481001620ac3fa88c9161219a45488aa70706090c1aa81a506422b343c48d7f21f625b49e988d70c4e406c1b743558486028c548838315ba092c71d8055161219a41b4861711a609dc5bc8d8084970154584866901462a4457b824b08fe2a9a125c0cf04371b4c46441e58bc22252067c055019e58c20dcc55700d2249a067c0cf014e015458486692062002c0dc84a500b642d418c93131382) (q (ReplayFast.packedGroup 6 0x532c0a183890f3657bc56785a304ca21bc06789c1118a036c95840cfa462467c3b240a980b2027c3fd80a90d0e590c69b89b9108e26cc496805913d6364c51b8c210c2a0dd40658f5d191102a669b89ad17d201640058ae31d02028e63d8ae681073a0457340818c5219a45d38c2f11e216ac12090b916ca175c247852c80b303442c08059010204f4051811c8103160404f80a70bea028c02c808101a202a40a3849101de0f641cf9351082e020a054c05901461fec2c0809f014e17d42b780d123ca13a40678667136626b449788f511e208048db81c70152162419083250646037458289cd06022102077c059014603443fd8581013e029c2b780810bea033c3338c3d137e1f54005814709220f64341868106b656a44f6948d13b1033e2c080cf01a20164077813d01461fec2b781a5136626d44d6892f13122fa40e58ad5160a2a248db80a901ba4bdc8cf923122ea35bcb7441cb81a201642b785f5038f1fec6e391e4834b17d404080590146002c725935081df028c2c080ef023b027c08e419395de2a6c1f0837d00e9047602c87fb023a27620bcc0b306d5047605385f5001602041d087f700b218a440b811d024326fc4f6411d865617d42c08c371242051c86183d902a2064c1ac8d4d18d609bc49f40ef81de028c06887fb0b0239740538ef90bea396c314881d1cf22704086892f15122554a4140ef80b2160432640a3810203442c0805912ba027c051813d06f1028e0688059010216044ae809f014e020c7c085f50ade1a1c0778aa3151a2b644ff8243008e19dc05188cf12ca5b244b1900081df160404f80a70bea020402c895d0c96258c74980f28107160418a80ee80b3002c740800b010220ac48680d101060164a468121023a026431f8e7b28710486040882b00b2020c3ea8581013e029c005890d01a21fec0bc81210136025c73d93db0b720d7c31383d9219a051a090c82b0386158409041799056002c48691a71d8e09343fa8bb10faa027c1a88de704620f5403b82c51a2610540de87ab0ac20bd4090ce7b002634649cb405981a2002c040882b121a160404f80a71d8e1fec0d287150fe20164125854f03961f0c18780771a2606f2041c0d1010220ac0058ec7121a1fc4041854f0ace01640908e0b02f2071c5358fe72a16350cae441c78b02027c053882b0106159c00587f10a9e01640bc8e87186e1fd41b980f30642309a0bcc081001620ac4868ec7053229ac090800b010220ac763892d0b02027c053856f01e6348c3348fde824302042c0809f014e17d4005882b121a3b1c4d9814709220f6420b81ec80b302042c0809f014e002c415890d1d8e03440d281c700b22704982408382f2072c040882b0016160404f80a70bea15bc4868ec701a2070c09081a50e2a020a0e5c0811056002c3f88581013e029c4868ec701a21d9c3d581c3103606940e389c08387070c31f81cb0cc5070e009863d235505e6040882b0016160404f80a70bea243404b81790ece1e1c24889ad17d220643138bb10f5646aa0bcc09701360204005882b121a03440e181790c4e50e478a85bc82f320742c0809f014e17d42b78081001626fc49085d91c9605e407941c38386092e068800b010220ac4868581013e3fc41698097014e3b1c0d280590a9e46aa02cc08101a220ac0058581013e029c2fa890d038e26cc4e0814710360aec1a9873304961164a418931122212ac25a9061246214d402c4353932e2072125c9ed15a1071e05385f50ade03442c08e0b125e24ec66a858b0b12203c4aa86890e6a035c06e88f506462d0a0e1c5810102027c05385f50ade002c415890d1d8e034409081a50e2a2e2c3df41a58bea15bc2c08e8722a626cc705892f12761624407895508a6116c22c80d701ba217454b412185325724696950a81071c349bf87c28103002c041882b104a020c4158081024203443fd8581174a027c0e380a70cd215bc2fa83f1100624dc4d984591cc9020e040812101a21fec2c08b21034a04f404f8083135a2fa417c881c834b1fec2c08b21013e160400580a701060694050cc3705e1020609087fb2752034455581211566277c0408581001620ac050876707062e9404f94591526435c0538b9f2bde1e6c3c081c30bea33ec3bd80f306a635fc87f8481287216fc313939905ae4e1414e868119a1028641581210016206c4e08df3104a20ac5d28b848103048404080a11566092c4158ba526d6022c549424b81a21604add824a814304843fd8581074a2c84add80a0874b0204090829901a21fec2c0882b174a027c7f395c9038e029c18c8b708103160404081a5019d02060908581070602042fa80ce81031fec2c08b2101a202044d98e0b074a12e455a43a58ff616045908081186e002c1784383801623ca090c7fb0b02002c72e80a70bea3a045908121207e0e92090c0d10242002c740813d2c36397405385f507065a049ad911a874b3924a60438380163a0433d87a10f1e249468c412180163a0472e80a7074a04841c143a580165bc40d241219cba04821c1c0a70bea1fec49e4121814e03443148121008a3cf2090c0d1014e17d43fd91f1126d03462c080cf0ff604840058e810b020e940688b2123be17d40d2844707065a047248c5729810e0e00587fb0b02048474083a51d222c820d2c5c3034a2abc3a68a7c834b) (ReplayFast.packedGroup 6 0x10841a28353024e02cc0e98451112503c60538aff1d0a2bf40788b0125b22b0c01884b481e3029c57f8ae107022bf407893d50322111c4ce8c372b5a268c4cd8be913e631fc01f8ab110361d9c11f83930ffe1c541f98b7909d606a42cc93d501f201f47d2856701221394591852089d71c5457e89f30d0e513407c8c9700fa339427a8a9d131a31a21c9c3f315c24f544f9851709ea220a11fc0a715fe0e044f984eb133a269c27b8c37108e3ab44004191814e2bfc1c089f3158608fc19083e10fc226741c984f681e306441f080f1158506460c882a7014e2bfc1c089f30fc213de4ce95ad186e530c41a40f183220a9c0538aff070203c45698ae113e60f641f8851715620cac27b8af90fc206a44ce8741052e3254947870d0cce36220c8c0a715fe0e04570823f09d60f641f88ab1065613dc0d48191052e4a3a27bc32b00ee01ec3ae822d281a449c64b8ce489d7029c6a58afe847f029c57f8381114e2b0a0c8c74100f60a5c138870f0faa1a04278809b19c630ea078cae1047e029c57f89f30702130c57e80f11602111c4ce899b134e31fc61b8be9108e00fc6ae881b15622bec3b381910be2185c9ea880318921d041ec8ac306560a5c1388d8b0e1e1a044a84191847e03c45808569097a19740e6842107c22b0c0c88fa48987029c7428afe876f1a7c1db40db8d9e036a0d4c1a9014e2bfc57c87e1133a325461b8a79014e2bfc57c89f315f6130c2488d710b2e3e4a274c1a9014e2bfc57689f31e3a418421744e18422266225ec69f126912e63ad80ea896b4a74558423f8c4e317c11f44958af224a223fcd8f24aa0414006412f853a0a5c097801309c213ac63b44638e660a0222ac61700f61f242ca850f0f6d0b5662089348353029c1c08afe832f19a46368bfc82bf29d4191836880630f6c0538aff071a12544d3884708420c6c4ce8c9d068a06140188ff3083e49346aa88db13e60ec46f181e1035202d416a8baf02be2224445889b0b46178410b85510eda33fa0bfc3db063623ac47488c511b60d141d88de305ba06c405a817f032d00c61ed831b075a029c57f838d08fe12544ce899b134e118c1a98c9d167e211c6aa83451d92363c926841f00620954059812708a912560538d1515fd11fe0538aff071a1f8484b89a688c7118c62f446f916e0c12231c0a715fe0e34561831b07b6267464e8345134e211c4cd8be911b618cc20f84211bc6061443a80b5218d115608a8305117a21da227c675105d111e05387e115fd005e0538aff1a0e029c57f85fd002e353c5584017814e2bfc2fe8c49158613d400b837307322a1ca1a844715f1005e0538aff0bfa1f8c4ce8bf9088e1ffc00b8d7515f21c542838afb15fa162433d8ce50f9a571c54e44478e66116c2fe87ff20ba26ca221c4530d1a00d46ee4431933630bc4d1898910a24cec76b8bde885f1f8c4cd81b51cee113a198c331097910565758d4f15d10eee33f9108877307bc54943b78b2a1664237916100f90abe5ac860f055e0ccc41c43718bf20dc2157c60f055e20244f043afa13e16642ca80eb01ea11d433f8812874b30dc4908a0c873f458c5744371928e26cc1b84389976623da1bcc3790bf217d44f5828086f327cc57085fd05010d4e4d3884713362cfc0d5842086a310fc0ef9086862b2b842ff85fd186e27cc494899510010c3e4d3884713362fa41328281103630044498dcc86030e5c1218bcc85eb0fd4a7a42f18e5e1402162c5fb0bf24a243b789c1137e270c6f98c3711b624844c48f75228245241328a27122e207c2ee83291fda0ecc26c87fd0a4a1e5a137c74f28f90936050808c84531b1c23985690476132c11480508497389c120c5f1214908ee9ea90a48463505c8748eef20ed07b626785f30bad072e4cd8b3f17d22674764823b017d0696756924112b1036e11490a881972de46f989c3142e53a2050c1ed0196050c020800b10561fd419b838301b602842f885448143002c0508d3681b701040d280cb066e0e0c0e580a703da036c3fd8319046217c4489842f127908c619b80a90052009424a41cb801620ac3f8914d252a3d52065c1ed01b601041188375019618140e5423180160dd418c80cb184e17c441f41ed81b60fc4020833700161fec10d81ed23be13a4b0d8319173a206c3b789ff162e25ac4ec41ed8082086c0d280db036e0cdc0e58605143202a40228d8d13ed072e3fd89d90fba029c17c857521be0d940a241a581b6002c14c8b33135a2fa40d28cbd2d69069606d8299166626b45f489b31be6382c19b81a50286184c6c690ca834b06947088aa1130210720d2cb031302536206dc04101b606940e3c6cd09fe19ec1db41a581b6002cb7888df07e2069408e8a8c834b0fc446f80db00165bc40d295bb1a490696545811d973a5ad2077c64710f5036e02088df03de03cc06d800b0c0a3ee4231909f256603fa06dc04111be0fc419b800b0ff60eec06d85f11a6e57fc61b862905e224f206dc37501970fc418c80a9004e27fc6ec89da815342c459e404180b227ac04f80a901960104068d4df10c9010636680d100821dbc02c89eb066e1fec0a2881b1df25b04b6840d18d9a2322065c0a900b2027c57083f113d61fec57196430cd203440658a83147617147b440d180b21fecb218ae3013e2b8405485f90bf60fc44f583371532)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x258c472837d103a27044968df3108a020a0ddc04b011a068602c84e8817702943d0867b011a01640258f9509d1029604680591a7e012c00580a52c8601044158ec715590296046805900962a6457189eb013e34fc000800b29be590c4158041155a022c3cd837d121a230c3b38adf082e29ac1ff873f0ace06f43e181c305c209e203cc31906ea207486f830b1aae27044df836503d6231449085d90bae02ec0d78437105e22240f283ef02b9012e0dd800b21fe06840258c57018e01e460493d507820ef203cc00b21fe0684157804b834206ec0058f870d020f340258711087a01e495b90ee80f306840058f87079a1a040258711087a0cac0df859a809706840058f87079a02943b381bb0e2a012c95b8b3700aa17c45a0404b8b2a1c540058f87065611b40e48b371eaa16640698a4d0656015400590ff00f202943b3804b16e6189c51241c983420f340dd81c88343002c05281bb0792068437f83d3059e4b7c2ca84692c4d068600581bb014a0f247c381a1046e166c23483bf00f908de00581bb014a0f240d08f87065606fe0698a4d00163e1c03c80a50ece1cdc025c04b183a2302025c00b18120cac02590d706ea06fa025c00b1812023419583171362012c0dfc21b2de24ea20d0c00b037602941e48f8706561a04750819f034203d40cc83d30e0e059c1c1966682cf152c29f865c80f302940dd800b21fe06fc03c8167079101e6522807700f21194236843b2cea09da0dfc237001643fc05281bb037e01f496083b7078e0f2619987050f1d0f1e0df807d08d225321dbc0c71f0e1a042729034837f08dc00590ff03760a5c1db85950b3206fc1dfc7d5066610f4afc43b7801606ec11b80ed076e476c3ea83332bf21bac22085bf0b72346425686490fe90ede00581bb046e03b420183fd21fe0f0c7c38ca9077903b614b83cf07a61f5419995f9169611040764237801602940dd86fb0dfe5104725878f07a6072459b8f55242601541db85f1046e166c069861527510ede2ca823788ca06da0e4c077256e0afa052c00b014a0a5c14e82370faa0ccc0e482eb074601f4522843b007216e21d1c51f12f10726052823706661f5414b81c905d71c2c59184e5148a01f20e4c1c9014a0a5ca2641c98016302405287010e2a08dc195800b037637fc0e4805505d61e8417c8a2485d71f547d180f5070508de00581bb1bfe029414b8f870fae32a417583d1074624d42ca83b7263a13ac11b43a3814a0a5c9ea42eb814a0a5c9ea800b037637fc7c382af818e16620e4c29d052e2684ab793fd0026150c90b83a3079a3e1a052c1bb1bfe002c05281c90faa473419941c99f0e03fc1eb40a5837637fc00581c9014a06fe7c380c707ad029605287d506661c4c21e8594814b07240dd800b0be24adc13c807d055e0b3c59b8f5524260f3c1e980550faa0cac0df8713014a16fc27b42af9bfe336c38692ed282e1f5434080c7226907262cc81c904f3147c288870e839306ec2cc92b7001601f40e4878f27c209c4520859a839306ec03e83c11bfe1f54340867b1ea20ef20ddc00b03760f241e581c11f0e072407f80c702ce1e4c2cc8279166e1884a5b8a2284f352dc0dd83cb00160f247c381c901fe031c0b381c10f2632a41df82790e1e4fc403e82cd06be0ef213cc4f1255614442ce41c9801643fa0ddc00b21fe0bac005845f1f0e1a041e381bb1dca1e4c389843d08821654522859b287216fc4c18649027648d20ddc00b1812002c22f8f87078e1a0402a82af0e261c443b387930e2a09e404c81bb03922d042f8859508ca11a4a2742af80aa117c17582af087a16542f884f7899a00040508aaf00ba18a447d89ec88bf117c275c00b1811117e0058c5705d60ef602a80a127520e0c32a845f2306261a175c00b06563e1c87f8e4b1c9a287c3f981c505d61e4c2758297077a4a5a275d2dd0e1e4fc497642eb8e124b7497685110a1e1672157c9a108320abc17592dd25da139c9e642af801643fc15780550c0a17b42778c5708be02841c193a88827068c20943318d060cc2274c0a11559133e1268aac89870c6c0ac88f52b1912e60128027069512d60798aca892b135426782ec88c33b6c1db44478972166220dc38d247d0fbe1f783448727167469884750d52573a1bcc683198d0dbe42b831f09290b7e2838a4e82f302dc0bc42a990e21d9489782df06dd02fe43a841b110e0a0415490da800b2fcc19080bf000a20ca1a9cc970d423b8a1a4c62308ea33b2197c67d18650c5618f882e861f3c1c16b40f18d061a0438485430a820d2496e40a7852e3b62000c4c3000102160e78109026100c6b2780e10d1e2d5200bcdb525021634282845304ca20bc18f904280032bf40008ab1002e4a745804017814e2bfc1c080f10fc6269c423899b167e2fa44ce8c370b0227cc830881b103a00c41f980170b423b8473b84e9061e0b7c5004017814e2bfc078858107021f8c4ce8c3713362fa44d3884720c200c41f98bf3103a27cc3dd801704ca0a044a788b90c6a021419740318842200420f88031d5a0de443a400195fa00c4561800125b22c02000c3f10632029c57f838101e216043f18d4f1eb626742ff85fd193a26c470e85850572000418a423f825a11820d4cb610d7d064603c80f50b3e1d6c23c40b393362cfcb4d8319134e211c4ce8c9d192a) (ReplayFast.packedGroup 6 0x2a0c1ca801b01e60f844f5800b1d02027c57180012696022c12195ef125a1e0425088eb13821ccc9188b2e808b002c253813c808300540468059153200540468059003603cc1f0800b00823f64486404186422b7c1f089eb25b62a0c467892d186e236c47589c1184a312486e8bf31dc2064a00ac01b01e60234005801511be20ac10d87f10fea322c1b980450742010402588cf125a325461b88eb138220745f98627023600044cb86290c5e29c43348a9b13de2b445428d8907c22cba025c01b01e60c845b58d8f20923ba2022c00b002a20ac3fa837319161fc404680a10436006c0799679008a30949bd86e513664dac313893b0096046c2ef4045811a0054050800b1056322c55588df04361fd41b987f10e2a0a648a6804b0002193c5574015808a005402a808d003603cc02d935b00165bc4b0d805d184e191cb3c8c370ff6071c508405b808a005402a805a80bb023400d96790ff603cc4f78aaf150a1fac3238a43024e328a02ac08d0ff6002c6398b1f036e276200ac0450036002c00a8c73163e3d8c046800b008a005458f8c73000227b44e0893b0ff646648f2401580b60114046801b01e6002cb78935b2c36005400089ed138226fc496864716da29f200ac01b230e18147dc8391002a58b2022c08d003603cc0058045014a07bc02a966307722fb455a867b00ba461c3028015213e1f5c0fa80c880bb277c2d0801b01e60234000805d0c52420c0774055814a011402a81430196339c56c80bb008e339c00d80f306421b9c086918701a604ca0a1c55d0b42006c079800b14f6050c3fb83731b2224b44e093bf0cf63a9470c414394aa2d22077c2c52d11032e2ae801b01e602341f08f810642216c91d40a5814a006cb3180cb049a2a4a065c01b01e6023402a80ef155e04f4328808d003603cc5f6804b15690296022855d003603cc02a8f81064202945518af3009656ecb3e40a5808a006c07983210aba3e0404683e100aa002c0528a9b0096309c2db8aa0814b006c07991d50119011602280a5003603cc065808c808b029402a81b7154601140a140a580aa002c1b996b680ab023402a80a501760df423e40bb99ce0e5455140a5814a015400d808d0ff6002c05d87f70342206cb5a881d0ece189c08d82f92872323c873854d092e28742ca868327aa185c110829525d21c320d0c08d00aa006c07980cb138224b4ab440cb87c211f403a8303083e4bdc81640bb803603cc04680bb07c2032a05dc01b01e6029419083a100aa02340058ce713fe2a8c58283e1028641446138421267a30dc05d81cf184a4d443c081938a122cba0a1c01b01e602341f089ff15e6262c467892d186e236c47589c1184a4d4450784211dc227b42848189017d032e00d80a507420154079808d0286032c0c94143803603cc1908055011a4144825847c8197032c53d8a9f1b224494a4240cb80ea412c544879511d5029602a805b811a1fec05093a880ab023432980a117a9012e020801b01e6002c0db813d0cf6012c75290d500f636fc70c89c91ff60c8471d85e30fde3212025c01b1eed010641589bb00163af400d80f3011a0c846138041186e17c400d8c4901e501062cc8595094638ea00fc1f31acd006e052801b0ff6023200dc01f00821a1c00d9642803f016c00dc01f00aa0104343801b0096002c050882b0436050cae496b109165a9455a8aa1121a3dba02dc0410d0e006c025800b2b76032c0468c0901425ad44ec8a1b00b5032e02595bb008202ee119808c8083023405d89c1137e2314496893b186e01040d080cb03460c6469b8375179e17c405441a380960a6446f93b4819702ec4e0892d127601040d0804b0532068cadd80ca8347010402588df05310686025829900b2006c04f89eb1df2239451b8aad2cb2012cae2809f0036002c93f9252808302ec4df8c37138237cc02c801b009601040d0809f15c227ac5728adf1df61ffc40093131e2e05d42fd83f3064a12520d0c04b017626fc61b8b33138237cc00d800b0342542c5598c7329b1068605d89bf009630dc5998041138237cc00d88df019653dc1208b40819737cc496801b0096002c58f865320de1072020c04b008256ea05dc04b2d6a206c020c8df1fc9006e025801b0082542c020804b01960684a5680bb0036007c02a82991fce090c38f837d119e26fc60b41a18196007c02a80bb0096006c14c80411fce022cb4e8b41103605d44ed85f1138226fc27d85950152382c61b89710892200453c86f50d2e063c0f08a72819702ec020804b00363f9c046950b053212da05dc0410036012c046950b00b248e2020c01b008240f402a800b043606dc25280a100b5010600d800b014a023402087fb155a465cb2140a580b2023200dc01b013e0004025800b014a023402c8e8115ca3bec54c8ae72b8a032c6cd40a580361d4c1b681a100a9020e16b958a8037002c041801d0cfa11b4052855d2de2401436586c500350296041846d0b36291433e800b1c962932041c00b2566020c199804b014a56a42cc80bb00ee068c69440bb814a56a4960807d269e0294ad4859b05ae0ccc00580bb1ad2002c48e40bb8b3217c4025800b207a1b3402a80a117624dac9da8b40814b002c64785bf0a8e1274789847328e1020e19680c72c3e4484504404b814a023402c804b013e002c05d8a990376)) (q (ReplayFast.packedGroup 6 0x20a40ee84f710190c5e280817c83bb12d40a9813d07b60e0c1b680b1028606ec0df87150ade0774338839f066a130c2a288f5008235ac4b288c101a6038446e81030492091c70e82330762081415c81510dd20c5c390810704ca1aec2468764862f03cc36485e50d5a1f5433e87f283bb02c40a1856f096a06ec0e186712ba5054e25a836d0162050c0a9929d03420f840dd8671001635746938547138226fc2f8826911b614041d9817d82a214d20a9c4b506da02c40a181bb0e2a09140d181a110be27044df88db0ce20e7c13484f70a022054833853481630d440be85ed0e2a02c418b836d02a608b411293d5213e24d20a9c35303ea4bb41fe83ff0c2e11d46768fa8816306ec1a887150bda05f495181a10e4a1c9c2f58193037e17bc25a83e10c021b24672890f0456178c2f28c9700a602340ee80b102a608e413d830d2899054e3388ec9119e234c46d8b7907660ec437482870d86122424281528c03070c1be8ecb0486233c5be88db2b0917be1a981c306fa090c0dd800b16f907760ee8247051202441d8835d11ba0dcc4968ec886a306ec38a85ed02fa4a8c0d0813d04820e0c18c87270d0e06fc4328b3d17ea0ad40ef892d1b0e2dac0c282171136297a0bec5ed0e2a09140d086190b2a11d4ae785ed0e2a09140d086190376068c42f89c1118a24b42ca8475138e211c4df88db0e361c74343813d07064afc8b480d3102a04f40df83d9282e108420f823306960c0c0be83508bdb1c542f645eb8e2a17ac2f6c277254615722f5c229048a4d1c0d045e986b60d7c11581c88bcf1b242f2c67f1d85178e33e846d0d550d4e36483528bbf0f641f888150341176e2f8858886a708ac67283530d650c3e18785bc8bb338e41be45d5863204f22e1c71d0e3609922dfc32f0121145626683bc803f4b746a6801e89d31454274801282a720bc0a945b786da2efa2d5c3bd2c1a00022d4d02f1d72585c29a4597827a0e0c6e8457991ee10fa2b0c9210ac213542eb4561924224a48618327144d15760dd81a30e2e03ca2a8caf10e2e2bba019c03315cd129e2538a90848b06ec38c81a28477124c48289091062091437e4229845233f43ae89e6845308a411d87510fb1153e4908f73131e0c9424a80c8874b17d42b783a48a9b1aac35886cf1395151e2b79219028d0df61c0837d0385151618d8cca8a071e64281879c8a87076427f865c8a7f0764649880c80bf018c02f42eb8d020baa064c7cd019106763e5819c822f122c08b453d8ade46da256c1cf095914ee03d8a3080b70de402d426780ee099a29bc5c30c4900662e1801882ef170c0bb44f18b8613c2000c5ed000114d62f4800081ff03fc000416982d20002296c60d0001149e30880008a3f1794000416582ca00020b5c16b000105c60b8800089c7138c00045158c860002288c63b0001142e31c80008a0318dc00044ff8c16000227bc609000113be303800089db181400044eb89da0002274c6410001137e26f800089cf13bc00042b189ce0002012c0251399021e2fa808680bf017c158423d801208f2272d4430341133e5d38e60819b4bd40664451a592114225bc5f525c903be07784b4895b18ac745438b87163c0a253cbcb0341128e1c68e3c89433f5c09e449b9052264a23ecb1b028511a63d881a08023004443240cb819606fa1cdc6c918950e4e311839283db15bc0f6410b8e36042a1bfc39b19e902161bf8084820f0094509406180c2041a22fc029168511060138a72887b01ec32c44378d02126a173c67f05cd107633d869a882f009c4ca44158cfe27721f7c67f16710f4e60681be879b0e040d143c98c42320a1e3c747115d05ce33f8172877f34240df43bd8bce00021dcc5eb00010ede2f7800087572aec1c681a087530b5c2df405985ae01621d0c2471075002e00590b2873f002c1cf4391801610521c1c00b16750cd6005833486ef002cb25436d801614da1b2c00b139d0cb6005837685f3002c88142f1801643da170c00b169d0b160058f1e855f002c71542798016334a13bc00b0cc109a60059046849b002c667424180161a9a11bc00b2a5508ce005957a845f002cad0421b8016551210cc00b2ca507d6005940c83e7002ca8141eb80164aea0e4c00b0755071e005882c8387002c55241bf8016280a0ddc00b161906de00583a88347002c58841a180162c520c9c00b15b5060e0058af48287002c574413d80162ae2099c00b151d04be00587da824f002c370411b80161b62079c00b160d03be7698ac481cf0874b1c40cb805227ac53489ee8193175c2ed81b126f902ee0488935199a166a052c00b0cd9028618c8fe8813f1b5402792fe811b002c1c08e2080eb267418c89f513aa24a2039c00b162a2c345c78b0680bb112452c405b8e1a04bc385405981ce1fca02ac5890b1603745a1404b8016280c5658b0d02b6055c24a4045801620b40664041864247da00dc6f504d21bca00ac7330e6a27044df88351276236c0c189af1a79002e0468059002a006c1268aad011a01643fd800b04362c7cb21401b811a016400a84cf002a023402c8a99003603cc1f089eb0ff60cdc020822f159e01145418395008e012c5738075060601cc62a841f11d623a447688a5186e26245b48c4905e2077c10c809f113a00042fd847a809700540468059153201043fd822f008a) (ReplayFast.packedGroup 6 0x1a2c14281db8bde5ae40ed43938b5616a42ca40958c3202541add5e91d650d3e00e91cf02ee025c7a78ed085931f9c4cd8be904a30d3c091409584a2076c2f78815253a0b246f58e950e2a1f9c4ce899b192a2fa459f8095024653a431886330c4e0d3c1de853522762e34289859d06b653ec04c84f308520e8c42f917507261e321d1c98b15910d6e09194e90c6218cc1958d8b01360b4c279878d08520d6c42f8393806a553a1adca8d006a4be21a7c62929d10b26628839284a3076c981834f0b2a45a407c890300a617bc40a83a3255e16f400e843b059a0b2453287d303ea046c13d82512cee026c04b862707ae50721a7d16901f250921a4d1fd08021d5c23a83490fda16720edce950c0a18640ed84bd069e101c204868a869f00742628eb301f20d7c1ad821d0391076e30286190c0e18048b480f91d662cdc20091fd02cf0d3c6e1859505aa44ec341870b093e50440ed81668c0f3bfc302c1bb0c024a740d1885f1382382c30c801f14c203ca300c62322d203e42ca8c3f184517be74a808c890f18c424343399c1631fc47a83390d2517b67c187e08bd70f64a0b841f084213d40e8c1d110a5170e2cc90f1000214d428794708b7b1d7c14444d5844207d2144c07d1db616640cf881483bb006c41483df1b52010e31392ce80371de433884f70c32050c2b78ed9054e17c4371801f037e010c47a88dd12e61bcc99884d525b212d40ee82890c5e006a021ced90eaa20a47c48ed9096a0c6c021813c87bf03cc371801f0ce245dc2248595055d06060c083b315810b3e4068811059e0ef429a8b872a650a1e27583bc803712d40dd801f0dea0a1c37981bf0036134c02583df22860d922d8c7d50d061a047c2456185621c422aec16b0ab63e9407f455b89ce1a04385454f8f0609244d5454581864e2229bc7d50d0203fc1ea45199efa060a242cf170d7a1aec1248b6082af05640ab815b050210fc3b98f17105e19cc24286ba89a35904009851107790ed627582670769131e3b781a284ff3e9424e87d10d0209fa24ec70b04e20ac403e417d82fa3bb2246c6910d3219bc15b8440890f121c2d844898632461220bc04f0d9e132a1ebc5190ad50f2e03e83bb82d614d21dac0b1074313ac28583bc868f0ac41de424b903e02aa0fdc16b0001036e9a390a50d9e4f140fd83b52242034c1dd87d50cfa031c1a393d501b60b0c167871507aa0f2c1d08b1316162adc125954a879713b40fd83b50796319457b43cb83f60ed42f893d511a2036a1dac5f10376068c0d081831e7618a4276434783f60e841a38b3087431b3c239882116321f5464b859d16a65b9a1a3c6cf009e131a125c31b096a2b2438c824a83f731e41dd91210d9e4f1433e95a90b7a189c0fd8c9708e616542f895bb103226fc61b95d903420eac64c4309807212742b58013217616ea173c48f103d09de27b83bc84ab03fc29a4225831a28b20eec56f104626fc49081ed0ac105ce314913082a701ec03b8536820f49dc61540b189de13fc03e401f82a6007c13b92d90ab9007e00f813d06320e0c08381bb02a602c40a181bf0e2a1a1c0b981a109ee4b642ef81a32b76217c38e871b1aa227044629055208612220b9c13d063206fc393872504820ad44328b3d118a415403880e114a5007e08381bb02a602c40a181bf0e2a0cac08782770342007c2f884ef09fe4bb403e822d06be0d6400580d306e6349c12a83f50f9a0c441d08d50803f1c540a98107021e06840dd80b1028606fc00f800b1aba27044df8df3186e41841888f171075007e38a8153020e043c0d0824504ee0cac0b981dd01a60d7c0b0822d0612007a0b9c1bb0e2a054c083810f03421c9c122827706560eb40588143037e0f64976856705ce05cc5248521044a002c271955d1a4e03fc19185ff07ae14d41888c71051722ac169828a82e706ec287846b000203fc0b9823900165aba173d2ed0ace0a0c1e282250a1e0002112c1bb0a42002c2668671076a35720eec71502a6041c08781a1048a09dc0dd80b1028606fc0ee85ff14be0b9c141800b0ce255746ae8035137e10a44b882250df21334000422586560f2c0b580ff02e219fc1128161027e3c94149950f06b2050403e855b0a161972173c32b037e0f3c76883d5296e0b9c07f8429006a55720eec71502a6041c08781a1048a09dc195825503ba0f3c76883d5296e0b9c184c16b01fe01f4271856708d614820eec71502a6041c0878283020e06840dd80b1028606fc0ee42558e2a054c083810f0342091413b832b037602c40a181bf057a08b4168828303bb002c338955d1aba349c1918325138226fc1fa892f12e20c442c786f9122e207c268921a821f13dc6a3410782a602c40a181bb037e1c542b781dd03420c242ae81a310be27044978107027a351c2f88ed90c3a08b45bb9126820f217c4e388470ade26fc7b989c1125a231438d871d06320dd495f969b1252402c82181070b860a041a3881f1126105c12a810f020a3732184c15303ba4b640d042bd857a0c246c541dd801602c40a185f50ade054c1d681bb0e4e06fc693881b07ea26fc18888850a9d054e1b684b50162050c0dd81bf02a604f41c183db03ba15740d186870e3a1c6cadd885f1aa227044629055208a12260388a5283bb054c09e84b5037607740d080c306a326fc6ae41dd8e2a))) (q (q (ReplayFast.packedGroup 6 0x112423280eb013607ac038811d03020d6a04dc6190b32165423280eb01ea0f2403e80b3166e1a0c14a87110e1a16d427885010a6a5044a7d407180fa0ccca0b829303ee0f3c28094b709e60ef2030c09b00c2025409e804b00a618648b485950166034c07a8465096a3acc34580eb07b60b04341859727c201c4460409b812a018409e83190306068c02586190376217c4e0892d2d3642940dd885f138203cc17c88f50b4e169444040618096014c04a83830c324d1c030809b01664d6c30c916901a603d46318eb281672d6464188072831026e029804b268e018409280950706186455b8aaf0fc226744cd89a711b62fa442383dd22d2320c06980f51d660f64a0b842117024d6c8ba8a770765018604a83830c3205bc04a804b00a60e0c30c91691906165407a94170b7a119440a82c3066603ac3f18d8b03ee266c04d8be91d720182025c49b009501c65f48b568097014c04a83830c3202cc09e804b00e212d409181830b32165407a8eb3166e102c76a82c103b6427c33d870d0b6a1c443b384f1062e409a091c095016604f402986190706012c03884b50246025430c90e91daa1d0c33d909f07b60c641c191690512034c07582950e1a1d9c5a64123827a12d41ed83190c3245a42ca80d322760d142d593a5118101c630c875b0b32165409180f501d6067c23c404b8632068c0dd801f2b76217c6a889c1137e271c4628971108e49340f7835b096a0f6c813807100963e620f7c1a30376217c4e08e0b003e165409184491f2603ca0dbc85f138237cc28c81928167014c30c8095016616642ca80f5023a3acc59b81b71daa102c16081db213e19ec38885b509e215ac280865d254a14d20edd13b263a1c420c8c50103b502ce30c80530166064409180950c3243a476a87430cf6427c1c19169051203ac14a92370e19064604a83830fc2266c59f8be9133a02cc02981250c32064440e881b0c4e076c4f6862f000a2b020edd13d0779064630c8191036f18647599417088e067e14f84548167014c30c80b3012a0e0c091816f85920d6a091c595075e11d43519418816702541c187e113362fa430c82510b2a44ec030c3bd0c4e53a2029c61900a601844148569037a19940cd86f080c3014c04a8619024604cc0d1813d22d243c4059806106aa12d2059c095214a1654232844907920e0c05996b521ca086a091c053012a18648b480d3023a018468189c126b60e0c40d9083176a0f6c63d8ac8823b025408dc3832d7102cea0b83330b7a478440a4061a1e201840cf840323ae1182030ceb31caa01dc23040538936186404a8061016645a409190f10b2a014c84f847502360474874867b0e8607bc144411d827a0474099411b812a04f41ec83db03f612d2029c59501a6025409e81a3026606fc0db838300a620541ec819f173a165c526923117e6327423c88e90bd63b52029c0f3027a014c1c192af003a08d408d816f04fa070a0c0c0f3034606ecadd82f903e245ec2e884888167025409e8319034604cc0c986190306294408688cf11a623544968e79193a236c48888f911d62704243885f037602cc874867b0e860f641eb8e9f096902ce04a813d0632068c0c981bf070603cc05983d908420d141a4812d08ae3ce2059c095027a18647598f11030245a425a80d307b6165a030c61900c20a8405991690b2a076c874867b0e86427c23a819f00fa07be16087110b6a13c20edc0d300a602540db8b1b13362fa40ed83d9033e475c9fc811b04fa031418c876083b702542ca844900a606dc7598815255e007421d823514ca1f4c08d827d018a20740f786272c8a16ec17193da81670a840308619016643a41ec87430cf602541c187e313362fa44ce88db03b64d6c40d89ed0ece50bc56041db87061f8c4d28c912ad6269c423899b17d20afa059c09500c20a141ec83830fc62694648956b134e211c4cd8b3f17d20afc1a083a313da076c557806700ca1cac05942bf87b2505c27a81db83b6059c5f98348850b02541c187e313362cfc5f4899d193a325415080610c323acc40a871502f60d040ed89ed02ce3a5c40d8aaf0c5e1dcc25184bf020a11420fdc6190b2a11d484f8685066652dc6a6830880c302541c186190fc6266c5f4806103f643a433d874307ae207440d86270ece14d438681950582102a0fdc09507061f8c4cd8be90c3220743138535077a43c436f418183f605ac89d94710a69018604a838302461f8c4ce88db1336186403082bf07b20f5c1428c3f101a10240a8818117d22cfc1d1885f080d0a160cf8195050a167215fc0610c32204440a8759057e102629a828528e1018604a81231636266c5f48b3f00c20f5c1d1885f080e2bc21ebc619282e170c5c391f5226e0002030c095024618640308814824718648b4850121e214d2030cb1b13362fa40918b1b13362cfc0308aab07ae2a02030c7151636266c59f8061080f2ad454583d7821a12fa030cb1b13362cfc5f4899d192a0d047c9866b10362fcc42f844d1b661dfc8449081151a082c03040959d2a02521c9c1e308810d2620f81d10841076e4f68a8483a3073c0e8416793da2bca04ac0950812101c345809503b63bfc8fe87490c420d24204840102ce45a21adc3930b31076e94e81da812b18641ad809522d10a16000902f0a6907de14981f71da2006204ac09501f2) (ReplayFast.packedGroup 6 0x56ec0a181a30376007c2528337103607c488789c1137e270c7058971131235ec3498b930f2e341429281e1113d00ce00b804b1fce56ec1508143096a206c4e0832104d100c622980fc802f56ec00b8cad003d005e01780172b763f9c09f85a1075a129465681bb0f6a217cb52816d138226fc4e184931be625c44c4890505c21bd468288ad23a1005e017804b0216005c018855115e500c608587fb009600bc00b801f23220e3401984a50ada1f8c4ce89a313362fe464e898916f22fa46298107023e1cac0188fe72b7642e494882be823f007c3f1899b17d2268c4c4899d193a2fe4581905b0e3a1c6c948858322ea5ba43d18765248e410c070889912460d2c18e85571cfe085a083c01f0fc626745fc8c5313362fa464e856d16162c1439187212362305401880d984ca28b43148106802f12947f380170286060c09e856d0625005e00b8af115e60604557401781b21f7c4cd8be9002e217c58140d99fce2c2c58294ef156e0ce43d64017802e03642b687df133a268c4cd8bf913122fa43cc879725220bec925885f156a0e3408f40d9833e2b9200bc3bf05d242241c687df133a325464e84a313362fa45fc856d0eee1dd47178ee10ee61e343b2801701c20364228410b80960a8400f81bb0346050cadd80f30306443c0e1810b1a8e043c2f88629035a4ad2085ceeb02163bac09192b903d608145d0895717d253a495a816e83d7100419581ea8247100419582cd024614ea0fbcaf31d321f7a0f5cebf02470d641ce8122823f10c43fc410b88020cac76c84f716a607dc1a780e9024500be025810b046a068c0f587430cf61dbc0fd84b5103627044df88c511b600bc09e831b07b60ec414187112afa0d02017c23503461dbc0fd881b137e236c4e0892f03d6012c0858f21024e047c0c1874302860c54115856f005e1124abe82250bb643a2112c7430cf61c4414184b507b20db41d841fb846a012c08581eb023e060c0d1876f0cf61d0c053813d044a07ec74e42259c1a19ec3a18ed91016192414b826712ce438c99641fb918a24bc0a182c30ade1d0c87485df282e0d04224831722a204ca053c32b0802351c0538966823f068c3b78193028606fc2b6848b1cd6206c76f89c1185224ec6f986730b5e047c36041eb844a08d4079804b028609e40d18193037e042c3b781eb027a0bcc27b85010a6a054481384b506aa07ea179c6690ede15bc40d89c11386382c4978df311ea26245d189f1063e0cfc1088b7f0b1d07ee27b81fb0612140429a828709ce100c14b8171002603fc19983cf05e658520f5c23501e619a40d1876f044a012c0a18279021607ac40d89c11c1600ac38a83150ade0db447a41eb865610041aa810f1a8e07ac76c829725ba259c3e886812c3e52321aac76f0e2a32cc015426d992a2fe4494826d1745089602582350286064c0c1856d01e609e40d181bf0ff61dbc26e8e6f26c22594396872b17f23704112858c86834dd401743178cf655f4235870b2c82599c85682d7007215242dd431589ee07ec15895ce86133b6428081fb0a6a0ac40b5807c815702ac53142e38a22004a164c1690a6908d611a8cac857f298c429872d037306e43ce42358ede08d2146c56f08b6457213ec63302260f8a13bc4f704ee0ac4273941700fa09540b58e54846b042c025828d159208d43a18f210cf61f7c4ce899b193a2fa440d87670e1655f401782051aaa2adc128c22b024d08d61468ac90096042c37187fb15b22b9c3ef899b17d22fcc40d89a7108e2cfc4ce8c951d2e2c141e68d8f04a208d40d985a104f90a36085804b079a1f8c4cd8be9051a206c3b382be858719ec3a183b509ee056426882b1282d0afe33d874326821c2c76c957d21d2351c01783d9281e2ada146cae70fc6266c5f486e30ff6094440d85a1160a2b643f189a7108e266c59f8be9134624444ce8c950dc61fec11a8289051a09f2144d231050b140427b81fb0a6a0ac40b594171d6508d65828ad905b23d241a687cb0f9a08d494f427d88b21f8c4d3884713362fa44ce8c95011225f401581a50e723434618425195b22b9c58284590fc6269c423899d17f232545799249182619a411acb0515b227fc6dc8bb929ca4904527421b8f960c6419194e50b9d042e08582a10375056627b881482170564085813f0ed6012c94c881b137e007c1b681d192e20e7c7cc81b7899a07ea0acc13f02b206da0b7c62704ed056694c813f8542068a085c04b027e0a8400f81bb034656ec0b78159021606ec0d1813d10be0c641cf89be82170cac200804b028615bc0c981bf10be27044e18be9125e21f44c4810b0f2e1e646e485530386344404681330bd207440698137095216320fdc50104ed05be15081bb034603cc00f804b028609e47c9816f12ad07be22580f483d7205476c861f03ed056628084f702b220541de8535282e10141e183c52afa05c426f84e30026095433f8415024e1fa20cfcaad03030e343f0899b02df2fa442f4159877630fa09fc2a10306064cab681ba80c301840874123827e54648e7411d919e1d9c46d942e81eb0c7418a40eb82b2378a059c2b10002026e2ae81710f0d02563f1899b17d22074314941e80e327b4557406182d630fa029cbf102cd012e30c80530096018441485690a7e1992030c04b00a6186404a80610b320f242ca90a501ea)) (q (ReplayFast.packedGroup 6 0x4b6433d8bc7101a017c76a803d1db10066001801900664a741c1804b25b24d6c036838317a501b65f48b3f10362fcc918930506d60da43c682470d721ad41c484ce80bf20a40368a1514d900ce41484f70a020b3a00cc0031052006439e929d00664b6433d8bc7101a3b5476c84f7058200f616585b50e22240427840338006006494e83830fc2005c001929d133a3274025838326b659844cd8be917e600bc03889ed15be15bc03a402f905213dc03640198006006494e83828033000c96c804b0fc626744cd8c9d11b62fa4adf881d1036310c94e809500324daa00ec1710a2214d200cc3db106d005e96c80038032068c0018017005e012c3b7801d027a0e0c18c827303861b3c01987430cf6206c83b805f138208141ec8f608067007c0dd885f03a226fa00ec01903461dbc00b802f003a1d0c33d881b014e270425a841d125a3b2c36781c2803b00640d1802f0006005c025801f0376217c4e089bf1be60744a69836d007a070a00cc019006600748bf406187062fc200ec033070600649ad802f002e000c00e867b0e86012c36785e500be41dc6bc86ab07b23b544058dc308ce204c0cd806117e22b9c55b8c071519018602788c6806700bc00b8019003a2ef420e401d8066007408d403386fa5ae200ec02f002e38e404696b88033000c00b802f05421d0c33d80a7006650443c9801d05861d0c00c90e91db2187c7a887d301d9006633d9417080a11c460d801903f9017e40a8eef0d5900f6195840100961b3c71c822b0bd2546462c92dd1a9a52dc638809d03f2004c13d81c50b7612ec1f791cf0d65007633d87430d9e3bc41184003802e00bc00183830bb20232001c017005e012c01e81a30286060c00e84b506da017c0dd806113da18a498989c1138e4a4c462892d108e04cc6c7811100f204f41ed8003249a05347584079896a38e476581c280c3005c33d87430096050c01784f702b20f6403091fd027a07cc5b186cf026641dc409804f1b86066c0ca81490a6a040c6b140618ac611c4083405f8ada06fc42f805f138226fc4e3813d125a41547b988471b1e57c408981110266207c71c88911c5a070a00ec04b028615b40df8017075a00743a1867b0586029c4f68629027a27044e390df00f20c2c33a86730632231442381110bee17cc92682ec803b0eb40258143034606fc00b802f0ff6007c0dd95bb10be27044df89c7125a24ec4908971108e017c09e801d0c5207b46e981331c72070c181834d083e109447182ad0dea1bdc3e584d326b206ac537405f90be15b4029d355138100f660780172d72206c40e87670c4e014c33d87430e1a1c2c27b815905620b0403e81950a6900ce33d874326821c3476c854d025243a200ec4f706561004030810f07a235348e7875718e252dc00e84f30771005e02f8373011203cc0258143034600cc00b802f07060df40558b37062a00f43b786690ade0db48c2405f811203cc0258143034600cc02f84b506da19a463d89c1125a37cc47a8d8f197215bc08184810a0216ea02fc08901e6012c0a181a3037e00bc00b80330b421294142856f0ede206c4e089bf1386382c6f98921131219a4ad5854f197232c478b88f5005a2dfc02f831916ba048c31785d721862e6c219815504961a42091c6690eca08ec44b8453171102261c08088807b0cac2008d47007a0d6207ec5010b7102265f883cd160a1f84044899b17d22fcc0258ae70fc226744cd8be9167e19a456489ff086a0c8492e80fc811300cc00b82850fc202244cd862d21a102260448bee8217074c1594089960a012c5738033002e1fec3f089a313362de45f4828902160224551411f884a04ac210410b8602090c0818cb5103a120431385ba81131f844d3884713362cfc4ce83ad13fe094c3c18669034a1e8c04488e1117e0c1420f834d07f64afc18c80fd928624a201ec2271db100ce0258033007a050c0c1856d01fa206c4e080f306da3f1a07ec03d098d02ae0468f6506f900f665692f70066005ca1687df13362fa40258f370fbe26744cd83bf0dc63b8440e86290c621dbc2b68ac9168a1e0c33487a31252246419488571062114c44780fd14b900ce01981bf01e6060c085803d027a02ac4e0892d1be619a47ba90b9149502ae09e804b028603cc0d1801706ea06fc37180aa81eb140c0dc40ab8cd24a4495a856d22ea0f743b2878d023e25944c28f7501ea377449588c1208602aa08fc7a312321e34334856d192a46c4494836f01ea114c447869101fb13f426d403d8216012c0198143030615b407981a3075a005c017832b080203f440d803d0c5227044df89c3138e382c49d8df3124226244238cb11c4a017c1b18cb1030618a42b68e2503d219a485c8f75196e0cdc0df86e30ff6048c08f81a724de04cc0c181bf1752070c9a4839d009e195c987412385f658a41a6850311c5047e42b87a3018224641c2410b8066131a083c2b10a4100ce656876f00962b9c0198ab7160a41c45794033802e00cc0fb80fc8067012ca778b0500662b9a07ec401065613dc0878eb30e9605ac13b8d4d1eb2142c009403395e61f7c4cd8c2f10a22fa44ce8c951dc21e0c334878d01fa1c5401940fd82ce043a019c9ff1b66110c34840178096005c01982a10376068cadd80f305f212d407e813d03e20e3c0db40fd809600bc15082f901e6) (q (ReplayFast.packedGroup 6 0x18a0b7c0030cd231b49828abb140e48c43c688f71fb504b633487e113362fa44d18b7918da04b20b3c0030cd2281c18e820b250e106c1a18ba10d2a062c16f412d8fc2266c59f899d0cd20c642bb892881bf000c3f0884d1335019e03381670fc2267461b91b5192a321c4cd8be9193a04b4010858101be363498292591546084469b819f02dd037e3f0899d186e46d464a8c87134e211c4cd8be913462de406180210356066c54a80df07e25bdc0cb41ab8cd231b49828791033630dc8da8a9b1dc234dc5fe876508de0bd20cdcc9d186e32542704167800604b403380212752277ca2c8a930fc226744cd8c9524b22fa4869930503362abc0b3819f09da06420cfc7e113362fa4067826507ea347a0b3c7e113462de44cd8be918da4c14549899d192a434c59f89df018a2074ad681670c5e2d420cdc7e113462de44cd8be918da2a4c4ce8c9521a6277c77095ad17f906563e683291dc2215c37e87a31e8a247c41884db087104b603380210b02026c14c8fe70fc23f244ce89db16562a8204dd36b17dd019e0018669154e00843f08469133a268c4cd89a7192a32746238b7917d2211c0bf806720622fea033c0030dc62a9ca758bdb0a0e19a463693050e2a2aec2c0879100ce2b340968ee124622bdc2768501013614d2096c6fd12fe1ce41f682fd05664a04072812d04c1019e0018a0700ce408c527417f800656da033c3e52071006600180191599018e0018a07159a0c6c1ed84af103620745f9817f09065bdc21082d9180222dc182806300ce493486080be8303149c08341738272508a0b7c16f10690396031820d05fa3ffc1a58427063e074c43580e482e348c43be881a82df06340c7834a829b063c34994e5056e20d2010c0030042053411b416d826a26720acc0650fc10536010800327520e343f0899d18fe325464382b500064ea41c6826281f7000c0d090b70d2d00861c18021028603cc2ea8003027a068407d8003034219a40aa813d01c206fc120814d0ae615c421f882f04160d0c46282b482ab17f43bd414d8cd223d415a40e187f217fc070926681f71cd41fb82132381037e0bd8f4b07f23d542808c3b013603ea050c6331d2d00860108ae31e6a2ab40a6800315d627ac3ef899d1346266c61b8b7917d22cfc8da8c6d01421f3406f837b17f905361c68aac81bf0fe485e8c3a81bb17d46a740cb8bea032c09140898a6a008e0b58f5501350086010802300062c244fb87df00cb31fc01f40498a0215a432e944b0a690086011808900421f7c334899d192a321c06e83831c5d00860018791140e2b748d786690fbe36e44ce89a30422082c1098c9517f209b448887cd189a20ec032884b124628ac010818f180e0122044c02301be0534044838d0fc2267463f8c95190e0ad2044c0030cd2281c2d0838d024a1f844ce899b1c5e2fa459f8319125215cc42a837b01110536011838d029a000c1d580030cd2570c2f6802281bf008c1c184a5029a000c5038a9101be19a468a8319133a26945928587192a2fe464e8e2f005a32442b8931710760844109882f109601340c3843f10c253942c8414d8fc2267464a8c870fbe2674717866901bb1f7c4ce8c37236a325461c955b04ca20ec7f4831f08be258468b402380061e4455d89df156651640a685a100462aac22c87df02aa29744ce899b0e2a1ccc64a8c3717d22cfc98280dd024a0cf4280838302da094c8308c3102b249720b6c383024a268c5bc85a115261284a9a81cb09021d9c55485bb06f2156c16b40dd80062aaca2c8abb0fbe268c5bc8bdd13362cfc5f4899d17f22acc22c8a5d1b720ae44ef8a7d07060314129816d0f9a49545fe85ff01ba41620b6c7df133a325494f89291d6a086a011c0031566053455d89df07061f842a7899d133630dc92c8be9167e008c0aa8167028e3a1c15d9061019e09920b3c3830ad2168428085431eaa206c618876724ba09fc9ad40238006516455d83830fc2268c5bc899b17d231b44d28c911566267492c8c37094a277c53e80c504a6207453c9061004612cc5fe412382461f7a0accd1700560ae41c94155964e1f7a0a6c0031576277c557809d0fbe33c44ce899b17f230dc5f495791dc22ff439a852b12b104fe00181a1037e213a095c7e313362fa4094cee1085d00ce3f1803302470cf44ce411b877a139c12a4113821a4382088c46d226d043e3c688f712a5041e27480ec81f717c429a40ed850e14d40b8801281570ef429a90e32bd9029e3c687a3105e0a042f99094813b2ab42b68aae812b15bc7ab408990e604546b240798d0212041d440758f1a4024227892880e321dc08a405f8882293c4ac404b847a08246dc40438f9a27e401a4041a4ba30c201ec56f17f224842c581e5218500ce1e989de805f314c4f7401b886e004a00cc31b07b640cc6aa40178ade17dcb234003800620a400c80170e7a006c406803d09ed006e94e813d06320e0c39e86e30096050c41480f30cd24b6425a83db20ca070c017856f01f623d43e78d6b0082311426188f911ba2704465824904660ec400d8eb102b6045480c88b110ed006e31481731046064c3b385690daa1ef200bc019000620a40dd801b225a00640dd804b0286000c17c800b002e0db40218183006615bc1cf89bf03b9010e1b6801b105215b42db804307bd00f694e873d1052) (ReplayFast.packedGroup 6 0x15a43638229017e1f8a080c6c70ad219ec39d81010f0e512438587c10026150413584c8817f27ac4ce899b134e30dc5f488471e9634dc5999305019e17c42fc87150622099457282b32892073401c865c80a700840268053044a00840268053024a08a405f80e58fc217d459440bf93d62a641f889d1187626744cd89a70bf232745f48847260a48c4072819e80a708a4363856903ce126400980bf018607c40fc856f00a63572061c7e3133a31fc61b8ded007d02fe39d9448807f27ac01f401997f204d493e4011809a008400881a1037e04f425a831b01860f9c47489bf03c202fc40e92311036050c59a8bf528d6107c920800b01a608140c282f71802099439d944d05a217e41418e828023013400881f70fc226744cd8c9d11b62fa4982919f003248c45104011802217c471b41018d8e2f22075c1e503d6038664f91988023013401086870f2200444ef81f715521f84453899d1336269cad685f900eb30dc5f4884702223092008c04d002207ec0e2831b0fc226744cd88db17d208d4075919f260a20742e9815b00e90046026879101c259e4026859901a64d6c1a292671182232c5f488d9103a17242e294f90f9e278c00840e197b2278c0b68abe81bf38cc0f240ab8c4e3aea031c2c705790136055804d034206fc09e814300c6060c2b6814480c701340d080630042140407081bb003e002c338809da712026e61b89710ffe1bcc2f88514809b02ac02689df155a07dc04d8aaf013a1f8c4ce899b134e2fe461b8be9108e55e47709305085e0fcc7568f5a81370134031802101c2026a026c0ab0042013410980df0d0e1e446de87e107e226744cd89a717f230dc64e8be9108e00bc4ad8b331a6e4c14b7b85091aba2bc463482030b0611dc09281008427013406f87e30b42084a101ca8b18d20ae41014213934e211c4cd8be907e207f698280edadee30c2026c0210e76018c1da867b1c2a004c0d380e101561e4407681fb03e2079412487e319e226744d1899b134a2fe44888be9167e324498285e10dfa1d944a58927109601340f5826722d61564255844b1495013601083b5044a12940f88253013e01340f9823303fa4214282860281db1cec33d8e150fc20ed40098511133a30dc69b85f101d9027e2b4809e81c31cec011867b0a0214d41db85f109de13fc05884e7093a0a5c199876712ce0f64693839b0449018e0558063027a050c25a80bf8342030c4df88e907ce0c6c0df80e11466206cb7b842117e61e0c080406381560084343879100c659e405f89df155a2aa43f195ad114e266c4d38f5b0bfa2fa442381119d5a357463440bf8f2202fc031c1f700c6094c11240bf84f61f82055c021045202fc0d08193048204440558173030606ec00f800b0ce220045e289b28223068409e81bf09da12d418d90b1166902fe01080bf01561f844cd8be909da04bc40e92b30c4e37ec29a811104a906666ad8af082e702ac276801d0cf61cec3c3812f0ab61e3a055c4ed0452166428080ab04260ef40cc8c1121c6088c0b985ba815713b428080aa817f0084114879104f21f844ce899b134e30dc46d8be9108e09fc4ef81f715522abcb3c968110023b8463e85092b5a02fc20f427f934e211c4cd8be9134624444ce8c9d04f607ac0f281c500c6099c9828ee1090646546aa8259096109ee4ce8c9d17a20192103c2070bce37ea13cc4ed004208a42cc850101a64d6c10981990bce2644104967926b62ed20ccc75d03321eca109c4ed0a0237ec055416d8bea15bc3f1816d1a71054e00f800b168104fe58d83d318fe0ad2041c6c90eba0e6c2f2808280cf135c52296ce8043019c010821081731a04278402180ce0684079813d04821e4401081a1037e04fc18c854f10ca2cf40a28bf5048e02e410981530af623dc40f88bb060a49d44748c3710023d2c399826482a713b405440038006054a13bc003094d09d6001827480e7000c039404580060112139c003082509b60018390843f000c10f426780060a92057c003015d098e00184e484c3000c178424d800614f2125c003235d092600195c2847b000c162423b8006276211bc003145108d600186da8467000c90442318006590a117c00308210896001824c842f000c87d4211800608da106c0032b05082e00195128413000c11741fd800658da0fdc003140d071e00181c683f3000c58741a1800606820fbc003157507ce0018a9083e3000c57541ed80062c4a0f5c00315b907960018af683c3000c20641dd80061d8a0e8c0031611072e0018aa6838b000c56641b99b5250c44df91d11e3106de39a8462835b13b41de40678006019c5848ab313ee05620d5c7e11932389c4ce85c7222102ce00683688033357400c40898a5a1cfc0594067800600842c0806704a602240d593a90fc2267464a8c87033619a43f0899d186e46d464a872910920cec633880129ca082c0c785790a2d06ae04480670fc2267464a8c870f22094c0cdc7e113362fa44d18b79260a267492c8669192a30dc0b789a7108e01bc4e995ad133e047a037c19707ea01bc61d416f8e6a200415b869282cf1f844cd8be913462de44ce816707d6347a0b3cc3714e204b63348c6d24622ff2044c00300ce094c01080df04c6000c37187e113362fa44d18b79133a327464a8abb140e1e440b3812d15ee05bc27685010112))))) (q (q (q (ReplayFast.packedGroup 6 0x29c56289f701672fc43f088a7133a266c4d395ad186e2fa44238c251aba02a6756850918d1029e00286690fc226744d1899b134e325461b8b7917d2211c643816f260a029c0548ac129ce2afc8308128814f1f844cd8be90cd2268c5bc9305133a325461b816f190e269c42380a70153059c0548ee12b5a065a054c3e101d9029e00185810fc2266c5f4866913462de46369305133a325461b816f190e269c42389a5192249640028ac1014e3b843c6819711fe0fd461d85f1031a0bd40c4930314fe04dc1bf825904ae1a5422e80ee80632d143348b7921720ca47708531260a3574018819480eb12f400140418a2e2002002c0a9017e001456289f700e9001605f80b30b421f844ce899b192a2fa459f8c87260a001402040b393c6029c3f095ef060226744d1899b2b5a2de45f4925b032d0106190804080eb2b8c5f887e1114e26744cd89a72b5a17f403a40a9816602a40e29671039502a605987e1133a3254643899b167e2fa42d080a9000a030a054c00310361d9c40e86271d4a13b42ca8449015206b41a3913b115212f4873821f09a9030e4ce8c95190e266c5f48a95158a496498290d3033d02ce05980bf83a219a40e281fb0b421f844ce89a313362de45f48b3f260a31b4190881d1d9249744948247021d0016918919f10360c847648005201211fa059c0bf01661f844ce8c95190e269c423899b17d2267461b83e11892309420f84210bf617e4756828110e902fe12980a68167094c05387e11336269c5f488470b420f840fe40a985323f9c8e540a784ea278c56287910335028619b800280c317e451383b28007000c03081a1037e04f412081a304221dbc1c18319028a2cf44328d250a8a206c6938bf50b0a08e40dd84b5173a17c4102814302660cc46fd406180c20e0c05380a1000627fc0ac40a780060082050c00317e22ada029cc5d0606014c8e280f4813713bc33d874505620ed426840839a9a00ca033c50101620d1c1e540658c4e026a029c7e7134a32444d18c47133a30dc032804700a6061c4018189031a0dfa029c05301420a044cd8be90ee6206a032c73105fe200415b8faa80a71cbc2aa8e270a0a0352026c52f010d00fe14b80b0806700741d0801280432fc40f640038706000a00cc9fb15e22b5c55081170fc9005e4f681e4800701340108003027a005c33d81bf034200640a1856f028900660df81a112de02a40e186170c360e6a00bc1a10376007c5998d5f13590046294881880070134001801101d6005c55580e1155d005e3f189a5002e32448558064802f0fc44ce899b134e30dc64e8be9108e3d2c69b8b33097248c498280cf0bf2224408582648023000c0268021002238cc557401181be0374114803e800701340018011002e277c0fb8aab155a17d43f18d0d1876266c1f98be901c9005e00880030032069c0268021018607ec0f581f10ade34343f1899d1336269c5fc8c9d17d2211c00b919f260a033c3c68891116e09941f6805303e600cc1124053acaa07bc69a40118022008402987e113362fa46ae881b156a1d9c33d873b06f209c4082405382220064001863f01320134010806700a607cc6a0899d13362fa459f808280a7008436483f11a9e3d6c2f88715213e16642f389b72b5216ea001c02104521b1c2b48019009a000c0fb822503e215bc0fd81a7016607cc6a08def063226744cd85f7180e24a48048bf917d20fb433a919f260a029a001c02104521b1c2b48019002201343c88053017e000c06240bf955a15bc2fa89df0d0e02cc53e8da31d6a26744cd8bf9186e2fa42c488030ffe357404bc50707e631a2029c021045201341f880bf04b60342001c2290d8e15a431f809703ae0464922865d0b76000c13980531da212ec4e58f6d0d5e19fc15140bf84521b1c2b483f10fc230ec2fa80be816718fc0eb8119009e1974001805392664e6c0a4401980220134029801913be07dc55587e1133a266c61b8be9260a02cc55681471a1a0fcc0cf40b38fc2266c5f48021016625ea00cc019022304fc11240b38e761e1c0598379020b513486a82eb22c10396982819e816719ec3c382708033014c026802100321f844ce899b134e32745f48b3f108e4c1491880cf112222dc01981f3010748c48cf81fb2d360c640829009016500ce1298791024a019c0f8811f0632410c0e9401980421a1c3c8803301061f8c4ce89a3133626944d38c37193a24445f48c91108e467cab5801915062b3c136838b07e22ccc98285f90eca067c47e892308ee0ae42ac823f0695020e019802107e21b2461d8f5b0be21c5484f85990b2a17949ed916108ea562c1cd403380421e440928067006600fe63a803e80cf1b2410380670c2e186c236808280a700441d6804d004208a402989df03ee2ab42fa856f01ca2a4c4e881019876389c4ce899b07e60fd45fc892117d24c148cf9231033e1e8c28384fd110e33ca072c04d004208a40298aad0ade07dc4ef810126d62ad40728a7d1d6a368c4ce899b186e2fa47439305019e0c42072c671009a00841148aad0ade07dc2fa89df0ad2079c20b848108923574aae8d2711de2d044e0832506460fcc52f882f092a2232029c021009a014c0888225004208a407280d193d60342088c101045204440f881f303f2368c2b786711f05044608885f50ade37bc4eb81448223) (ReplayFast.packedGroup 6 0x141c27e858f24ae02d46d240638006005c2b48e3907021b1c3f08003134e211c4cd8be9000a0e0400b832b103a206c31387670a861d743e082f700c6107c1ec82e4807f000c2b486c70a02150cb6d87d127e654e403e40178142049400b803f03a2042c3f0899d13362fe45f48b3f012607c4038824b17e6206c03b92310ade0934719964f02f20aa4434407783e207ac08581cb0fc2266c5f4899d192a032c08587e113362fa440d876713462de4002820d017601dc03340cb8492079494f964f019501c601f809303e2074400b810b03961f844cd8be9133a04945f9881d01b248c431493050cd20c042f0802d00e1036608587e113362fa440e862710361d9c2b489a316f2150c05d40cb83f600142f8800103f235ec7e880d88177000c0e580050656083418081351eaa008c2ad81031f15024e001803f03a2005c08587e113362fa44ce8c95000a03dc049881b0b321d9c58e944d0c2e1124893931d040a09c411b86948127000c07b803f002e042c3f0899b17d2268c5bc8005012627b440d881d03ca1d9c313944d1d4a08341388fa50fa20c3a01fc0bb002e0e043f089a7108e266c5f489a316f2267461b8791007e032c61d8e270576049409c8c95190e040209cc11f15c5032e09285f50bf617e44f58ae314f248c42d18265103a225440d81d3098102ee00180cb07021f844ce8c37000a03dc9818003065617c49ea849107fa2d4c90f82972a4a362c4b380bb088a1eba091c00309da4c0a065c017024604e43c88381024a1f8408780cb133a268c4cd8e270b4232545bc8be9167e321c09f8a9f028b090c9189305233e0da484685e1064a01c209fc38118760aec080d231020104e6001812301ee000c1c0800506561f844ce8c370b3217c49ea861b0c2e12441fe8297079e362c76883d5296e1ebc0bb84f081970494065410f8bea17e44f58a9915c6043caf7879b033d048e00b8122826f4bb414b92dc82470014049803f80060e043f1899d186e00140918d4b09220f64011803f0001048e1c087e3133a3254643899b186e00142f880012a160a647f39239041e53946d9869102de17fc221843e8003000c1958023000100fe01f92dc82030fd40cb4093800603dc981859b0a4e14b4232807d224e088407f843c802f000c09280050656094c049812303f607441f481f10ade005c0f5824b253e593c68587df133a266c64a8be9167e48c41c08e3310362fcc0bc821b1065005e001800506560fa40918093073a013c36a85691eca079c080895f0702132c03e843b03f2037c207851d215a39c400b41238126000c002832b07d21e4409287df133a268c4cd89a7192a30dc5bc8be9108e321c19e8ae3246229e41c0806e823f15bc0914093800a024c019806c82035b2c0f34093823e000c002803305320cac1f4839d04a6040428091f90fbe0f644ce8c37092217c409e853521c603f42dd809305b604e4113878b0ace1972019c0030656159401180b10003000401982b10b59047e002811f053204da09ec501077904de7f386d5009e15a4265844903ce12043ef899d192a1a447f28be6823f000c36a839d009e257c7b2807d00ce008c08f809e8203028414c91f90fbe267461b8491031e268c5bc8c951fce536408081551b6605bc6a1820f08822b5c0f1898e826b000c011829f1caa1a0c976873f0ac104ae2df8002824733dc0148122815b000c8fc80ad1b6504a608583970f49047e277850b09be0ee208bc387015d04461c381f2800b0e04002410f872e2a62085c3970395041628582e281973a5c065862915bd04066438f35029903d63638f0881df157c3c287c081db000c07b81611bf5030e2b6812a808b000c9818599008a1652030c5fb0bf209940618060818f000c2ad84c50e160ac438680ed00fa08bc14a80c706bd03b62ad81652c2a05a2072c0030ad238e41ce804f12be132c28e81dc81c34c0c00140d5989e000a059c00301ee4482054c9ff02462b9a006c3211d920dac084800c814f51fc001403b82462a0a002c03b0042000c01d800504122f8c036c217195900ee06a80a7000a00ec05980e500060f843c886870dc62f8c05489d115320c840a3806d135902ce0018005007603845f180ec8077029c002803b01ca000c3438be30fc202cc4d189db188e33ba01dc03b01db310c656403b8006278c05380050cf61cec5f18cc11f622a5455e899b2b8e0c0401d8be90f961f341918325099e1e0c9188b6081cb1f844ce899b134e56b461b8be9108e3094624919f1aba48c49828ead0a125baa054c3e1133a269cad68c37108e051c6128c4913d602a2070c0a713c62afc7d885f50ade0402053c0a701ab00143438bf1159227fc05940a7814e03540978005246e0376001873b0cf6156c26287d681ab029c002867b0e76303c068c5010b42206c40e8bf30ece1e0c2ad870d0e16254c15884eb034e004c14d829101620b2403e40a7800a1a1c3f0899b17d2357456389fb016500c623a807b0cf61d14345800320da0944358402f805e27aa00bc0e90295001600280a703f607140e881e50cd22fc43f081ed133a268c4cd8c9517d230bc40e881b002e189c3b38217018a07c412480311b5d031600184ed035a139c15888a90b321d0450f904d0121030e194881e817f000c98180750ad21a2c3419525037a4bfc3d4822e814f)) (q (ReplayFast.packedGroup 6 0x17ec2fc85f101db464c10d40a981521e44009811717e102a6129801301da02a2085c399033503b6009808d01d903c6009808c8033066c00c40ed8fc2267464a8c87000a0a643f0816304a6269c42382990dc6066cad68ead18d20654a0240a9960a045c4ff819a805f00cc002401781d6058c0448023027e01f46a681808027005c009801d8702008200cc9ed15dd004e00c80130039006600c800501ee00bc1c08e270be203b42cf8475027d00be07b80130032005c00280eb1a5e0e042f887e10b3e26744d18449186e311c40083d9042608144de8b0523a6331454f40138152001407581d50026005c017823b04620efc1b340a9800a03ac00c80a88167078c0c2402f800a03ac00c8013002e27fc57987df23f226744d1899b07b20fcc1fa8b7917d2081c77081971609006600c80f1003b0e045f88013002e2c6c4ce8bf9005e269c423899b17d230dc1c08ae715462bcca7790611dc24c1499e842e803303c400e8013002e02cc1c0812702161c6400c81d31821042e0098017154627fc579814f15b103c600e87150026005c00280eb007e07bc03b81f703ae080c0ad86b101a61124235957d0fbe03a44ce89a3215a2fe45bc8b952ae6163200ec0f1003a005c009823b0c5204a463040f1803a004c00b8123047608c41df87df0ada04a44ce899b186e2fa42c190611dc2028c3989175085d028e582873517f9007600b800501d607545968013024a08ec1df87df1336269c1c095ad1d2e2fa44238e7704fa206c75682650b46300444a8dcc8027001400b80f1003a02ec1c08e270fc217c44ce899b186e2fa440083d9002617d4051401381d61404009813d0a6a071c32f851302d6075c03e8141014e042a054cc9b040d00760928005002e03c438a801301763a14054401381d614040e3801309de02c409f81d7014e246c0a48d8b027607ac14985bb0d6210ec07440138a0203ac09e8535003a197c32d816b0a1a14e409f81d700fa004c0a080a7051e05e416840f1838203c400b818b03b20e0469787e10bea057c4ce89a313d62b9c5718f350606325461b8989188e2de43cf869129be1dc412f84a9238507660c581c101e2094c697815f8bea17e42fd8ae308fa3cd41c0899d133636c464a8c37167e05bc0af8184831703c40e08017165a17d42b7820b0dc6049405487290e5e1cc44fb8b1b0702352c4ce892103150706002801702da34bc00b81c70a02001407585f1027a007432f865b03b2143429c813f00fa004c14783cf29322c6c4cd8be92d6a046c049c093066105b607587150416019c14b80df043a259a078c017000a03ac07b81d5024616642cd944d0be2185c06f81770292379c697820b02da05840ed81c10f261194386870f0fa203c427842218a5a149c0a480a700f9062e0928d39031601a421f891f10da038e25b80e2843f42b4074421d8d0614da050c48f0069017e050805e84370284246400386a6000a10bc5b1000508562f4800281cf039c0014213980a000a104cbe30005081e6888002840709bc00140f181e2000a0fec2d5000507de71c800283eb2c6400141ef921e000a0f6c9c9000507ae3a7800283c324e400141dd86ee000a0ebd435000500de01b800283ab0fa400141d3878e000a0e2cc97000506ce1ae8002835b0d8400141a99292000a048c091000503a60748002833f131400141959d4a000a0c6d06d0005062696e8002830f39c40014185814211020bcd21f000505de5a9800282db10f40014169987a000a0b3d541000505967b2800282c7159400141618782000a0adce8d00050566aa180028293449c001414583ea000a09fd2ed000504e69778002826f3e34001413598d6000a07cc0f9000503de07b8002823f0d64001411581420852085c35f000503ae195800281c7028407140df87fa000a06cc3ff000502d61ab8002814f08b400140938442000a03bc22b0005018e10e8002807f0e740014017800600fc03180050656005c049810b00ee03ac0018063007e001419580170126072c09285a113a2266c5f49231260a467c2f088770602571c192811480ef000c002832b002e024c03181cb007e042c2b480df13a2268c5bc820d0e76016201fc00300c6001419580170126072c0fd89d113462de401f81eb00ee053c0f2407780060cac0498077041900fe001832b012600fc106809b825e02d203bc0030136008c09b806680c7000c0538063000a0cac00b80930f2202ec03b40cb80060cac33d82ef2a82075203bc3810fc2266c59f8be913462de403b89eb15322b3c91893050486501c5b587cb064a06a203bc12500ed02ee00180f7163a304423a934e814f000c03180050656005c04980a70fbe266c5f48381025e02d46ae8018816b393400140a7800600141958017012616841c087e113362fa440d8767014e52b440e881b17e61e0c4a981b30601029e33d827100cd024e001839d045609bc05340778bea047a02cc0030d8e38e4195867b078e0bbc03893f301ea55043c3807d02c60162038c0030e7619ec70a83c7274d018e0318017070202cc34387910fc2266c5f4807700e227b456f40778006005c71c83810fc2266c59f8be900c602cc3438791024a16840388145153101c605087e113362fa44ce8921186e2fe463f8125000a0eb42b785f504023a1c0a382bb246241845f28c6906e2) (ReplayFast.packedGroup 6 0x32444cd8be9000e2fc40098a8d260a00cc6184009801200743f0899b17d200bc3f0899b167e2fa481b8af125f2043440d8d4903390076004800701360012004c0090fc2001c00e80268067004c00280eb039e02140198420804f16843c887e1134e211c4d28c9113362fa40038027002600bc00280eb260a30c4b7b808500670f640698214805f004c6ae8a8a804f1f844cd8be9133a30dc5fc80070d0e17d42b781471d0e080415d9061223e141c0138c68803b267461b8bf9002600140758001028e0f646578214801300243f0899b17d2001c00980052b7e000c0e4801d0057065486a401d80f6029c09c400380ee1b2400186450eba03e40a44009800e00141048009000e08243f0899b167e2fa400e8a9929be20741b483010c4e1c0c3e5810317ae133a00ec0070e760824009800503920bbc0b38195035a04ac05390d4802f08842ce4009825e032a003c009002607cc6d1899b17d205fc00482630012005c0f8801303e6368c4ce8bf903a20014000828d0ade266c5f492310f221b8c4d38847134a32444d18b79124232541cc81fb0cd24c1463680cf0dfa1e347f489771212247c719801d0396012c003882f08a6069439c802a800f15bc00380b7017a030426c858b049a04c42ee85f10ad202aa00ec00500021e443718253002607cc6d1899d17f20a344d38847073207ec1918043034a17dc02f401780120074004806d002e002400981f307321f844cd8be9185e00bc0e5803302260792019c01303e60e640e8881d04860c0431395971da500be002816327aa16540ca881b1eaa1d9c1bc8018804f05c41324025a4361bca00bc005005e0092004c033002e3f9c14c800900263eb40a087e51c4e3d6c6d9899d1346266c2fd83f3004e2de45f4812c8067001400b8fe70532002400980eb1f5a1f944ce899b17d200cc0e480ac80673f9c14c8b031fca00a60328da8804701240c840178dc6008c0198029002e08c2014c023001200140ca82ef005217c4022807501261a2a019c0230012004c057803304761f7c4cd8be91dc2267464a8c871f5a00ec3ef899b17d246544d388471346262454f8b0525ee014a01dc9a7108e266c5f489a316f2267461b8a7900dd00ce0098023000a00240758fad00ce14040b680df052e389c10e85f112ce041c09e806b0235008e3718009002600cc0268023012a1f7c00b899d133627ac5418ae315322b7c92c810f0101008e00280018046000401d80b0809b00cc371800900263eb43f0899d1346266c64a8b7917d2321c026810f1c4e30ec15d801702022b8a026c0050046019c01dc0df052e0622012c0eb0112008c09f8025031100ce002800901d606547aa82ef005217c42cc859500321a0c198829f1c2a02d46c540298012004c0e48fad000a03ac7138c3b0e2a0f6410b92e71b1600966f38144803307f403a807d052e076a00bc56f0bea00141d687df1a9633dc4ce83f507e600a45fc8c37124249f43ff850700d2168c48f888b24ae10b402640099d0a00247f38299002e094c009808d1636389c4ce899b192a2fe461b8be9190e2004a688083031e083c03f816f1b6602cc7f44009802e004c02a87df133a266c4d38c9517f230dc5f48b3f185e211c6438009015e08ec08b82310ada55e400c85fd021a08f4945802523f20fcc21f80a106d5009600980af0ffa3b841a480a2803308c43ef899d186e2fe4abc856d192a321c4cd8be90ffe352c15d8ee1036a030c8ba80a28013005c02a87df133a325464386e304a600143c880830066004c3ef899d192a321c4d18b79124230dc5fc8005075a02542fa927d028e00ec83083f30b121ffc06b8507004a31a403485a300124f1c913891f1116021c299801880ab1b8c00b8013000a0eb402a80af022e08c43f0899d133632545fc8c3712422fa464380a90bea15bc93e81470ffe447c75a80d707e6141c03485a3004a247c4458bf303fd02a60098055022e1f844ce8c37000a03ac05491f90ffe0f642f88107053a140410e80e7023502a60b6800480ab1684371801704a61e440178b1b133a268c64a8bf9186e24845bc8c87010617d42b781470ffe0aec19e927d223e418406b850718d2015421f929f244e1a2422981e9120e302c35f408380262a0c0858ae2803313640644017802e02a412980191fce1604009808d1636389c4ce89a31336325461b8b7917d2321c400818f29a253940b78693030a077c0f18ddd029a15d40cc4019802e02a40098019015e08ec08b8e270fc247e42f8899b07b230bc089800501d604bc7c390ff01fe020a00cc01704a6004c3c8802f011a2c6c4ce899b192a2fa4643801880bb0f6408f40178152004c00b80ed1fce045c02e933681db005c009811701da2fc458240ed8152004c00b81171c4e17c43f0899d186e20040c78c95190e160412981290bf203b2094cc3710020f642f880050b42094c07581070252353414e8667251e1c4c073851f0235005e0548013002e3f9c09d8141011a01720a0cfe700262c0c7f295910355017671387e10be2267402e859482773f9c2d080a90b02094c0098b1b011a26744cd8e27192a2fa464394d1025330dc400818f192a1a4c0b794e5030a168c2bf81e31251005e05482530026001400b8b1b011a26744cd8e27192a30dc5f485f90bf62004094919f24624c1461641299c4e))) (q (q (ReplayFast.packedGroup 6 0x17f42ff828080830074002801f037603cc3348a7907e626d44d6807312ea2fa415586f31b5213e407d403b803a0b4c082809c805b001400680230002007c00c818301e6050c005936103261b542b480eb007e027c0f3804f1c1e039440d80990a16152421d8d1b0f82271c987825505ee211c0e6806300ba108a011c005003a00842c0800d01e619a400081bb003e002c40d8b4102ea26fc27d8c3714f2010200cc005003a00840798669004604cc021802d038657bc3cd83950032050c2b785f502aa0124121803b050209943d180cf0212384a024d19f0f0227044df8df312422d7435d4019800a03cc01681c300460034075819501161d9c0058fa500320774048868104e100b6002801d0042010c011800d01e619a401680490376007c0058d5d168205d44e089bf0bf6172c47a8c371ee60c9453c84948093058c00c402d800a04cc079866902860234016862f0c5a153c00e80210bea00ec2b7878d0f4606dc0258e868077417c00e402d803a17d42b7881d270a27044df8735125e23d461b802d0646418422f911e80334f540ca85951eaa01f428790ad0031008e002801d001a03cc01181c32bde1e6c01d81430086090c045876700161e0400e80210bea15bc3348155009218bc3c687a305024184025ca3f1365012600e85f5103a4e144e089bf0e2a37cc1d283790d7e1f4403c4043800a00340798669002900ee00281c301d603cc09180f701c2513430b80df02ee05240458de70ece002c66d8967006b1c3ca5b80b8804700740108005024a003407580f30cd21e4412981d502860054011862f0c5a00ec01a833d06a206ea01dc005003a050c079866903260abc2a7878d0f46226c01d91e91d0d00ee010801d0e6a06dc83083f51366151c7058323022a2e8a01ac03f01d607542b486d503ce013c0b284cb030e125c7aa840f043e052a011c01d000a050c2fa856f04a619a440e9385138226fc39a87331c1623d461b802d064641840c2845f0d290056002801d0a0200040dd801f00160272006c005003a00840798669096a00340e195ef0f36008c099803b0306005431489ed26ce5a344e089c70e6617ec6f984ad050242e43d14015800a00ec006802300a2070c25a803101e600d40a184ed002a0e842b492ff032a3d540de87b9017d00ee002801d001a070c0118133072a03cc3cd84b507c2168476580a5119e24b461b88db11d627046248eed128a17346184023800a003425a80f3024a008a01ac01d004200140c1856d0cd205543cd84b500621b8c01a82612d1a31243c08633136626d44d686fd04d22d1448f832910ae0d9426d8453087100d6002801d004219a40aa81830f3657bc2ff8281007600ce31986310f45008e00e800503861e6c1f0837d1d96022c467892d0f02236c475883d1dd9003600284b501e619a40068143004604cc01995eb030500ce002801d0046023425a803101e60034099803507c2168428080330086153c02485f104c23fdc3c081cf12a50126002801d0a0212d401883e1027a14d48718151234e51dc77685c10e2a236c3e889bf01a1010e002856900921b542f880b104c21d041868dc4807700740028021030619a440e93672d1a270439a87330bfe24ec134826522260ca419382e6806b00740028143096a0f8433485470bea15bc0a38329064e0984b4689b30f021e0c317892f13f20d92011c005003a00840068143096a0f8407986690046060c2b6836d066a0cb413489ad0c6618c446e89c1184a41841d8881b036e0b743d14023800a00740068143096a00c41f080f30cd216841b685470a02008c2a78033006a17c41308c490f0226b44a988d903623bb201ac005003a140425a83a1027a14d487184e702a203f42dd82d728ee1f4408c80630e2a1e1c0634033800a007425a83e1103a5a344df85f111b605f2011c5690daa079c02784cb0876103c68d83bc801b0014010801d004612d4018803302660f840798669032a3d541b6808d006a064c2a7800d141618bc31687a3036e17ec829400d800a008407984b50cd220741968e09138215f42bd892d001900d60028021003a0db425a83e10ad21b5434582a7061a1f043b38261103635444df824711b640240304023800a12d4018803309da008c00a8075025e04da00ac0050046060c2c080f30326005431383070189005600e802107c220749b380152d19008e2768022806703dc0ea80e1289a067c2cd86eb03c100c6002801d003e002c9bd402f800a00740dd800b1c51008600281be803b00140d040138cfa03d2004c0f9038a1d740c64007827e036401840058012098c009800903e600740f881110fca269c42389a51922266c59f8be9133a2fe40fd8007000a03ac9828d5d0066206c5f9878d0f4607e43b3867b1b2a082402d83790396501cae383010e061f2c19280350206133c21584291d5d0076004801303e60e640108009000e004c00280030392007400280030396090c009867b1b2a0bbc660816704ee081409581b2803b07e4ab1820c801303c43f0899b17d2002400e96b4804f19ec075806701be0a5c9479334803b001c00280eb003a04bc654401d8dc600243f0899d000e1a1c00e802717e230dc5fc89ff15ce41842fa81471d0e025c88f40278fc2266c5f480070cf6001440d802b0ece4cd200ec5a100121f844d38847134a) (ReplayFast.packedGroup 5 0x1f2c19289c11be61212009c005003a070c0c9824306fa19ec0a190e32afa1ac4102801302660724023825d114622840b48b3f1cc5004e01c85bb0232006c16b400b801a006439d82090cf61b1c2b493f30026074c02c813f00fa072401b4009803e002c0084003801a006400180eb0056037c05381448003001400a8183004600240a1856d000206ec00f800b002f001400e80210ce2050c07583ad10362d04aae89bf0bfa17fc1918c3712e2200437a83d907e60a0c132828b1b150026002801d004600540c1800d004a00b40dd801f0ce200240c98ce112ca2de44e1802880131b1c2398009002d00b60068023002a026a012c005001a008c0b9800a8047001400684b5006208240e180230ece555c40d4023800a12d4018800d002a04bc06e4015800a006400081bb0ce2005200cc005096a00c400e8005096a0f84006867b0e7608240e1837d06da3b2c121811d1aa10036002801d004203cc33480190306008c2ba8629004a050c2fa802f0dc600340e195ef0f360554024802d138226fc49d8c3712423a1c83090c30bae06dc03487a3123e06bc26c848f0b6500b600289ed0305003600e8021000a009407980190306008c31481430bea00bc5b381930ad200341d686690daa00b41d392b500220f641f983f5138226fc38a87330b4609a449094491116430c0a880c1026a05740d38418805b001400e80190306008c3148025028617d42ba800d075a1d9c3c08783005a04cc5e085e1111600f4090402d803a001400c8183004618a40798025028617d45b381930daa00bc00680eb007e027c0f3804f02ca0264707843b1eaa3e9440e930f01de03a44e381cd05ee05644238940804b001400e80210032060c0118629001a0eb40798669004a06ec00f800b1b5226fc61b8a7900ae22cc0dc4025800a03cc01681c3011600140798767004a03ac07b80e127aa185c0bb8271052e00d40b0402d800a060c075816303aa4f540998025256a27044968df31cde064c03a80630662023411c8a00804b001400e803314f2060c2ba87810f0600943ff880307ea00b2012c01d004217ec2fc8281004900ce00281830c524332012c0050266060c2ba8024805b001400e80210266060c0db802597821e8a011c005003a00640c1800d075a03cc3348023028600040dd801f001600b40e195ef0f360554019802f0c6618c401287a28067007401085ff008611ec4598033037100b600280f30032008c00680010376007c0058183028615b4334802d02662f04678802500761e8a012c005003a050c2b68cf1003e06ec0798669123201040218491136626d44978975004a3702021c01d0042)) (q (ReplayFast.packedGroup 4 0x133409e80170f9a09a2004c0090017001400181c304860df43b787c52dc50026006867b0d9e03540fa871508ce000c00e8005001a19ec00381430ede2d049bd85f5096a009c097878e800f000c00e80050002001c0dd800d0012070c06d8769048a2d042f88044801300740008005000606ec122808e800f000400680070012049c0d481d301f25132004c00d08e60022003c003000200740028007001a07bc33d800b00ee071c3b7881b137e30dc022802b0be2185c0f680cd100a052425a400b8d9e11cc0fa4007800a0074000800d0e2a004410c800b0176001c09381c90352178c01b40118e2a003433d807703de0354358801d000200140108003001a11d438a832f033e064c39787310ede206c4e089bf1be6236c02284ed0b2608540a483d9096a055c776400d80020014108400b800a000400e8473048a00260f681950d15000e000800503450006002801d001a000400c80030286002c0c186290012001400884dd0325004600e8021041219ec37186290bea15bc34387910d8e15a49f981d300e201f43b3817b074e4ad400883f3137e31a449084fd0bad002e002801d0002000c0a185f502a6007400280210002000c0a185f50ade0064006867b0e76082470a81c3049e0df40b382430016064c009870b0ece1e1c6a8881b034e) (q (ReplayFast.packedGroup 3 0x1c0a1800d0ede2d049bd85f5096a009c04d4001801600040028003004200740068715048a19ec03b86b108921cbc39887190012064c00381430ede206c4e089bf125e37cc61b89211e2e4184132843f122e20ec43680130bea003c071858e8027000400280030042007400381430ede002440d89c11be63c5c398872f137e30dc83082651076271c423892f001a1c54122867b00ee1ac4abe84490e16599c291854b002604cc04688630691004e00480072afa003403b803f077a000c002876f0be2146c09c826080130024008c0010006007400281bb0ed219c41228007028600c440d8b4102ea12d44e085f10bea) (ReplayFast.packedGroup 0 0x22000c00e80050002))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466228 : (runProg 6 (evenMask 217) (s2466228,get4 s2466228 0) p2466228).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h32 h44 h48 h51 h52 h58 h59 h61 h63 h64 h91 h105 h108 h112 h115 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u31 := (R u63 (R u32 (R u27 Z1541 27) 32) 63)
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466228 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z837 65),Z3932,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1514,(R Z2351 u48 48)⟩,⟨⟨(R u7 Z286 7),Z3437,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1003,Z4020,Z1003,Z1003⟩,Z1746,(R u121 Z2531 121)⟩,⟨⟨Z473,Z3641,Z473,Z473⟩,⟨(R u32 Z1178 32),Z4138,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u6 Z1920 6),Z2736⟩,⟨⟨(R u6 Z641 6),Z3823,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 (R u27 Z1382 27) 32),Z2117,(R u63 (R u51 Z2823 51) 63)⟩⟩,⟨⟨⟨Z35,(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64),Z35,Z35⟩,⟨Z876,Z3952,Z876,Z876⟩,(R (R u32 (R Z1610 u31 31) 32) u64 64),Z2372⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3508,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1051 u69 69),Z4043,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1797 u115 115),Z2577⟩,⟨⟨(R Z525 u91 91),Z3671,(R Z525 u91 91),(R Z525 u91 91)⟩,(R u57 (R u27 Z1229 27) 57),Z1952,Z2759⟩,⟨⟨(R u70 Z677 70),Z3861,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1417,Z2170,Z2886⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3333,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u51 Z905 51),Z3974,(R u51 Z905 51),(R u51 Z905 51)⟩,(R u65 Z1679 65),Z2419⟩,⟨⟨(R u1 Z385 1),Z3563,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1091 70),Z4080,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1841,(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨Z565,Z3724,Z565,Z565⟩,Z1286,(R u71 Z1997 71),Z2783⟩,⟨⟨(R u71 Z726 71),Z3883,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1459,(R Z2222 u105 105),Z2908⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3385,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z977 u52 52),Z3996,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1718,(R u112 Z2485 112)⟩,⟨⟨Z440,Z3599,Z440,Z440⟩,⟨(R u71 Z1139 71),Z4114,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1881,(R Z2698 u115 115)⟩,⟨⟨(R Z605 u5 5),Z3783,(R Z605 u5 5),(R Z605 u5 5)⟩,(R Z1321 u122 122),(R u112 Z2045 112),Z2803⟩,⟨⟨(R u1 Z798 1),Z3908,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1485 32),Z2306,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3199,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z849,Z3936,Z849,Z849⟩,Z1526,(R u112 Z2358 112)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3445,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1022,Z4025,Z1022,Z1022⟩,(R u51 Z1752 51),Z2547⟩,⟨⟨(R u27 Z480 27),Z3651,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1193,Z4151,Z1193,Z1193⟩,(R u6 Z1925 6),Z2745⟩,⟨⟨(R u6 Z648 6),Z3829,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u32 Z1386 32),(R (R Z2138 u44 44) u58 58),(R (R Z2853 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u112 Z3304 112),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z884,Z3958,Z884,Z884⟩,Z1640,(R u63 Z2394 63)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3515,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1060 6),Z4049,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1812,Z2586⟩,⟨⟨Z530,Z3703,Z530,Z530⟩,(R u57 Z1235 57),(R u7 Z1967 7),Z2764⟩,⟨⟨(R u7 Z688 7),Z3866,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1424 u91 91) u96 96),Z2188,Z2890⟩⟩,⟨⟨⟨Z162,Z3341,Z162,Z162⟩,⟨(R u51 (R u27 Z916 27) 51),Z3980,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,Z1693,(R u112 Z2464 112)⟩,⟨⟨(R u65 Z402 65),Z3569,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1099 70),Z4086,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1850 u108 108),Z2686⟩,⟨⟨(R Z575 u108 108),Z3739,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1294 u58 58),(R u71 Z2003 71),Z2787⟩,⟨⟨(R u71 Z732 71),Z3895,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1466,Z2280,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3412,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z988,Z4002,Z988,Z988⟩,Z1724,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z450,Z3615,Z450,Z450⟩,⟨(R u71 Z1148 71),Z4120,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1889,Z2704⟩,⟨⟨Z613,Z3789,Z613,Z613⟩,(R (R (R u27 Z1344 27) u31 31) u59 59),(R u112 Z2054 112),(R u51 Z2807 51)⟩,⟨⟨(R u1 Z806 1),Z3916,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1490,(R (R Z2325 u105 105) u125 125),Z3083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3207 u122 122) u125 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z860,Z3942,Z860,Z860⟩,(R Z1531 u96 96),Z2362⟩,⟨⟨(R u71 Z308 71),Z3469,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1034,Z4030,Z1034,Z1034⟩,(R u51 Z1763 51),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u27 Z490 27),Z3656,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R Z1213 u96 96),Z4162,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u70 Z1940 70),(R Z2751 u125 125)⟩,⟨⟨(R u70 Z661 70),Z3837,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1390,(R (R Z2143 u44 44) u58 58),Z2859⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3318,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z894,Z3962,Z894,Z894⟩,(R u1 Z1650 1),(R u63 Z2399 63)⟩,⟨⟨Z368,Z3522,Z368,Z368⟩,⟨(R u6 Z1069 6),Z4054,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1823 u44 44) u52 52),(R Z2592 u122 122)⟩,⟨⟨(R Z550 u44 44),Z3712,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u121 Z1260 121),(R u7 Z1974 7),Z2768⟩,⟨⟨(R u7 Z701 7),Z3875,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1450 u31 31) u61 61),(R (R Z2195 u44 44) u59 59),Z2897⟩⟩,⟨⟨⟨Z188,Z3372,Z188,Z188⟩,⟨(R (R Z950 u91 91) u115 115),Z3984,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,Z1699,(R u112 Z2471 112)⟩,⟨⟨(R Z417 u105 105),Z3575,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨Z1105,Z4103,Z1105,Z1105⟩,Z1864,Z2690⟩,⟨⟨Z580,Z3756,Z580,Z580⟩,Z1306,Z2014,Z2792⟩,⟨⟨(R u32 Z751 32),Z3900,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1477 u125 125),Z2287,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3422,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z994,Z4008,Z994,Z994⟩,Z1731,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z457,Z3620,Z457,Z457⟩,⟨(R u71 Z1155 71),Z4127,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1900 u69 69),Z2713⟩,⟨⟨Z622,Z3803,Z622,Z622⟩,(R (R (R u27 Z1348 27) u31 31) u59 59),(R u57 Z2072 57),(R u51 Z2812 51)⟩,⟨⟨(R u65 Z821 65),Z3920,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1494 32),Z2329,(R (R Z3099 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z870,Z3946,Z870,Z870⟩,(R (R (R Z1585 u91 91) u96 96) u127 127),(R u112 Z2367 112)⟩,⟨⟨(R u71 Z312 71),Z3489,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1041,Z4037,Z1041,Z1041⟩,Z1777,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z507,Z3663,Z507,Z507⟩,(R u57 (R u27 Z1220 27) 57),(R u70 Z1947 70),Z2755⟩,⟨⟨(R u70 Z670 70),Z3854,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1394 32),(R (R (R Z2166 u105 105) u108 108) u122 122),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3323,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z898,Z3970,Z898,Z898⟩,Z1661,(R u112 Z2410 112)⟩,⟨⟨(R u1 Z377 1),Z3546,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1076 6),Z4060,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1828,(R u51 Z2613 51)⟩,⟨⟨Z554,Z3718,Z554,Z554⟩,Z1271,(R u71 Z1988 71),Z2777⟩,⟨⟨(R u71 Z717 71),Z3879,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1454 u31 31) u61 61),(R (R Z2217 u105 105) u108 108),Z2903⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3378,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z963,Z3992,Z963,Z963⟩,Z1707,(R u112 Z2481 112)⟩,⟨⟨Z431,Z3589,Z431,Z431⟩,⟨(R u7 Z1120 7),Z4109,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1875 u5 5),(R Z2694 u115 115)⟩,⟨⟨Z596,Z3776,Z596,Z596⟩,(R Z1317 u122 122),(R Z2035 u48 48),Z2797⟩,⟨⟨(R u112 Z778 112),Z3904,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1481,(R Z2299 u61 61),(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3432,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z999,Z4012,Z999,Z999⟩,Z1742,(R u57 Z2506 57)⟩,⟨⟨Z466,Z3627,Z466,Z466⟩,⟨(R u32 Z1168 32),Z4133,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u6 Z1912 6),(R Z2726 u61 61)⟩,⟨⟨(R Z631 u69 69),Z3811,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u27 Z1378 27),(R u57 Z2080 57),(R u63 (R u51 Z2817 51) 63)⟩,⟨⟨(R u65 Z830 65),Z3926,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1500,Z2337,(R (R Z3104 u108 108) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z840,Z3933,Z840,Z840⟩,Z1516,(R Z2353 u48 48)⟩,⟨⟨(R u7 Z287 7),Z3439,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1004,Z4021,Z1004,Z1004⟩,Z1748,(R u121 Z2532 121)⟩,⟨⟨Z474,Z3642,Z474,Z474⟩,⟨(R u32 Z1181 32),Z4148,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u6 Z1921 6),Z2738⟩,⟨⟨(R u6 Z642 6),Z3826,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u27 Z1383 27),Z2122,(R u63 (R u51 Z2824 51) 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z878,Z3955,Z878,Z878⟩,(R (R u32 (R Z1611 u31 31) 32) u64 64),Z2374⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3509,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1053 u69 69),Z4044,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1798 u115 115),Z2579⟩,⟨⟨(R Z526 u91 91),Z3689,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u57 (R u27 Z1231 27) 57),Z1958,Z2760⟩,⟨⟨(R u70 Z679 70),Z3862,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1421,Z2181,Z2887⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3335,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u51 (R u27 Z907 27) 51),Z3975,(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,(R u65 Z1682 65),Z2421⟩,⟨⟨(R u1 Z386 1),Z3564,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1093 70),Z4081,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1846 u108 108),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z567,Z3733,Z567,Z567⟩,(R Z1291 u58 58),(R u71 Z1999 71),Z2784⟩,⟨⟨(R u71 Z727 71),Z3884,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1460,Z2276,Z2909⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3386,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z981,Z3997,Z981,Z981⟩,Z1720,(R u112 (R Z2486 u108 108) 112)⟩,⟨⟨Z442,Z3602,Z442,Z442⟩,⟨(R u71 Z1142 71),Z4116,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1883,Z2700⟩,⟨⟨Z609,Z3784,Z609,Z609⟩,(R u27 Z1324 27),(R u112 Z2048 112),Z2804⟩,⟨⟨(R u1 Z800 1),Z3911,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1486,Z2311,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3200,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z854,Z3939,Z854,Z854⟩,(R Z1528 u96 96),(R u112 Z2359 112)⟩,⟨⟨(R u71 Z301 71),Z3446,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1025 u5 5),Z4027,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u51 Z1754 51),Z2548⟩,⟨⟨Z481,Z3652,Z481,Z481⟩,⟨Z1196,Z4158,Z1196,Z1196⟩,Z1926,(R Z2747 u125 125)⟩,⟨⟨(R u6 Z650 6),Z3830,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1387 32),(R (R Z2140 u44 44) u58 58),(R (R Z2854 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u112 Z3307 112),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z886,Z3959,Z886,Z886⟩,(R u1 Z1644 1),Z2395⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3517,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1063 6),Z4051,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1820 u44 44) u52 52),(R Z2588 u122 122)⟩,⟨⟨Z532,Z3707,Z532,Z532⟩,(R u121 Z1249 121),(R u7 Z1968 7),Z2765⟩,⟨⟨(R u7 Z691 7),Z3868,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1426 u91 91) u96 96),(R (R Z2191 u44 44) u59 59),Z2891⟩⟩,⟨⟨⟨Z163,Z3351,Z163,Z163⟩,⟨Z925,Z3981,Z925,Z925⟩,Z1695,(R u112 Z2465 112)⟩,⟨⟨(R u65 Z405 65),Z3570,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1100 70),Z4087,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1851 u108 108),Z2687⟩,⟨⟨(R Z577 u108 108),Z3746,(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1295 u58 58),(R u71 Z2004 71),Z2788⟩,⟨⟨Z735,Z3896,Z735,Z735⟩,Z1468,Z2281,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3413,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z989,Z4005,Z989,Z989⟩,Z1725,(R u57 Z2493 57)⟩,⟨⟨Z451,Z3616,Z451,Z451⟩,⟨(R u71 Z1150 71),Z4121,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1890,Z2706⟩,⟨⟨Z616,Z3791,Z616,Z616⟩,(R (R (R u27 Z1345 27) u31 31) u59 59),Z2060,(R u63 Z2808 63)⟩,⟨⟨(R u1 Z808 1),Z3917,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1491,(R Z2326 u125 125),Z3085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3208 u125 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z863,Z3943,Z863,Z863⟩,(R Z1533 u96 96),Z2363⟩,⟨⟨(R u71 Z309 71),Z3470,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1035,Z4032,Z1035,Z1035⟩,Z1768,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u27 Z493 27),Z3658,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R Z1214 u96 96),Z4163,(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R u70 Z1941 70),(R Z2752 u125 125)⟩,⟨⟨(R u70 Z664 70),Z3839,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1391,Z2161,Z2863⟩⟩,⟨⟨⟨Z88,Z3319,Z88,Z88⟩,⟨Z895,Z3965,Z895,Z895⟩,(R u1 Z1653 1),(R u63 Z2401 63)⟩,⟨⟨(R u1 Z370 1),Z3524,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1071 6),Z4056,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R Z1824 u44 44) u52 52),(R Z2593 u122 122)⟩,⟨⟨(R Z551 u44 44),Z3713,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u121 Z1261 121),(R u7 Z1976 7),Z2770⟩,⟨⟨(R u7 Z704 7),Z3876,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1451 u31 31) u61 61),(R Z2196 u59 59),Z2899⟩⟩,⟨⟨⟨Z189,Z3373,Z189,Z189⟩,⟨Z951,Z3987,Z951,Z951⟩,Z1701,(R u112 Z2475 112)⟩,⟨⟨Z421,Z3577,Z421,Z421⟩,⟨Z1110,Z4104,Z1110,Z1110⟩,Z1866,Z2691⟩,⟨⟨Z583,Z3757,Z583,Z583⟩,Z1307,Z2017,Z2793⟩,⟨⟨(R Z761 u48 48),Z3901,(R Z761 u48 48),(R Z761 u48 48)⟩,(R Z1478 u125 125),Z2289,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3424,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z995,Z4009,Z995,Z995⟩,Z1733,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z459,Z3621,Z459,Z459⟩,⟨(R u71 Z1156 71),Z4128,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1901 u69 69),(R Z2721 u61 61)⟩,⟨⟨Z625,Z3805,Z625,Z625⟩,Z1375,(R u57 Z2074 57),(R u51 Z2813 51)⟩,⟨⟨(R u65 Z824 65),Z3921,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1496 32),Z2334,(R Z3100 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z872,Z3947,Z872,Z872⟩,(R u32 Z1601 32),(R u112 Z2368 112)⟩,⟨⟨(R u71 Z313 71),Z3491,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1043,Z4038,Z1043,Z1043⟩,Z1783,Z2568⟩,⟨⟨Z513,Z3665,Z513,Z513⟩,(R u57 Z1223 57),(R u70 Z1949 70),Z2756⟩,⟨⟨(R u70 Z673 70),Z3858,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1395,(R (R (R Z2167 u105 105) u108 108) u122 122),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3325,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u27 Z900 27),Z3971,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u65 Z1670 65),(R u112 Z2412 112)⟩,⟨⟨(R u1 Z379 1),Z3547,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1077 6),Z4061,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1829,(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨Z556,Z3719,Z556,Z556⟩,Z1274,(R u71 Z1991 71),Z2780⟩,⟨⟨(R u71 Z720 71),Z3880,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1455,(R (R Z2218 u105 105) u108 108),Z2904⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3380,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z973 u52 52),Z3993,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1710,(R u112 (R Z2482 u108 108) 112)⟩,⟨⟨Z433,Z3591,Z433,Z433⟩,⟨(R u7 Z1122 7),Z4110,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1876 u5 5),(R Z2695 u115 115)⟩,⟨⟨Z599,Z3778,Z599,Z599⟩,(R Z1318 u122 122),Z2040,Z2800⟩,⟨⟨(R Z786 u96 96),Z3905,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 Z1482 32),(R Z2301 u61 61),(R (R (R Z3050 u91 91) u115 115) u127 127)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3433,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1000,Z4015,Z1000,Z1000⟩,Z1743,(R u121 Z2519 121)⟩,⟨⟨Z468,Z3629,Z468,Z468⟩,⟨(R u32 Z1172 32),Z4135,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u6 Z1914 6),Z2727⟩,⟨⟨Z633,Z3813,Z633,Z633⟩,(R u27 Z1379 27),(R u57 Z2081 57),(R u51 Z2819 51)⟩,⟨⟨(R u65 Z832 65),Z3929,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1506,Z2339,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3182 u61 61) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z845,Z3934,Z845,Z845⟩,Z1517,(R u112 Z2356 112)⟩,⟨⟨(R u7 Z295 7),Z3441,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1013,Z4022,Z1013,Z1013⟩,(R u51 Z1749 51),(R Z2537 u115 115)⟩,⟨⟨(R u27 Z477 27),Z3644,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨Z1186,Z4149,Z1186,Z1186⟩,(R u6 Z1923 6),Z2739⟩,⟨⟨(R u6 Z644 6),Z3827,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u27 Z1384 27),Z2124,Z2835⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3301,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z880,Z3956,Z880,Z880⟩,(R (R u32 (R Z1612 u31 31) 32) u64 64),Z2380⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3510,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1055 u69 69),Z4045,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1799,Z2580⟩,⟨⟨Z527,Z3690,Z527,Z527⟩,(R u57 (R u27 Z1232 27) 57),(R u7 Z1962 7),Z2761⟩,⟨⟨Z682,Z3863,Z682,Z682⟩,(R (R Z1422 u91 91) u96 96),Z2183,Z2888⟩⟩,⟨⟨⟨Z141,Z3337,Z141,Z141⟩,⟨(R u51 Z911 51),Z3976,(R u51 Z911 51),(R u51 Z911 51)⟩,(R u65 Z1685 65),(R Z2434 u127 127)⟩,⟨⟨(R u65 Z396 65),Z3566,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1095 70),Z4083,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1847 u108 108),Z2684⟩,⟨⟨Z570,Z3735,Z570,Z570⟩,(R Z1292 u58 58),(R u71 Z2000 71),Z2785⟩,⟨⟨(R u71 Z729 71),Z3885,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1462,Z2277,Z2910⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3388,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z986,Z3998,Z986,Z986⟩,Z1721,(R u112 (R Z2487 u108 108) 112)⟩,⟨⟨Z443,Z3613,Z443,Z443⟩,⟨(R u71 Z1144 71),Z4118,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1884,Z2701⟩,⟨⟨Z610,Z3786,Z610,Z610⟩,(R u27 Z1330 27),Z2049,Z2805⟩,⟨⟨(R u1 Z802 1),Z3912,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1487,Z2317,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3205 u122 122) u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z856,Z3940,Z856,Z856⟩,(R Z1529 u96 96),Z2360⟩,⟨⟨(R u71 Z302 71),Z3465,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1027 u5 5),Z4028,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u51 Z1758 51),Z2551⟩,⟨⟨(R u27 Z484 27),Z3653,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1202,Z4159,Z1202,Z1202⟩,(R u70 Z1935 70),(R Z2748 u125 125)⟩,⟨⟨(R u6 Z651 6),Z3833,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1388 32),(R (R Z2141 u44 44) u58 58),(R (R Z2857 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3312 u96 96) u127 127),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z889,Z3960,Z889,Z889⟩,(R u1 Z1647 1),(R u63 Z2396 63)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3519,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1065 6),Z4052,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1821 u44 44),(R Z2589 u122 122)⟩,⟨⟨Z538,Z3708,Z538,Z538⟩,(R u121 Z1251 121),(R u7 Z1971 7),Z2766⟩,⟨⟨(R u7 Z695 7),Z3873,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1428,(R (R Z2193 u44 44) u59 59),Z2892⟩⟩,⟨⟨⟨Z164,Z3352,Z164,Z164⟩,⟨(R (R Z948 u91 91) u115 115),Z3982,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,Z1696,(R u112 Z2469 112)⟩,⟨⟨(R u65 Z408 65),Z3572,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1102 70),Z4088,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1852,Z2688⟩,⟨⟨(R Z578 u108 108),Z3749,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1296,Z2005,Z2790⟩,⟨⟨Z739,Z3897,Z739,Z739⟩,Z1471,Z2283,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3415,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z990,Z4006,Z990,Z990⟩,Z1727,(R u57 Z2496 57)⟩,⟨⟨Z453,Z3617,Z453,Z453⟩,⟨(R u71 Z1152 71),Z4123,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1892,Z2707⟩,⟨⟨Z618,Z3792,Z618,Z618⟩,(R (R u27 Z1346 27) u59 59),(R u57 Z2067 57),Z2809⟩,⟨⟨(R u1 Z809 1),Z3918,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1492 32),(R (R Z2327 u105 105) u125 125),Z3087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3209 u122 122) u125 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z866,Z3944,Z866,Z866⟩,(R (R (R Z1582 u91 91) u96 96) u127 127),Z2365⟩,⟨⟨(R u71 Z310 71),Z3472,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1037,Z4034,Z1037,Z1037⟩,Z1773,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z496,Z3660,Z496,Z496⟩,⟨(R Z1215 u96 96),Z4165,(R Z1215 u96 96),(R Z1215 u96 96)⟩,(R u70 Z1944 70),Z2753⟩,⟨⟨(R u70 Z667 70),Z3840,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1392 32),(R (R (R Z2164 u105 105) u108 108) u122 122),Z2875⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3320,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z896,Z3966,Z896,Z896⟩,(R u1 Z1655 1),(R Z2404 u48 48)⟩,⟨⟨(R u1 Z373 1),Z3525,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1073 6),Z4058,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R (R Z1825 u44 44) u52 52),(R u51 Z2607 51)⟩,⟨⟨(R Z552 u44 44),Z3715,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1263 u91 91),(R u7 Z1977 7),Z2771⟩,⟨⟨(R Z709 u31 31),Z3877,(R Z709 u31 31),(R Z709 u31 31)⟩,(R (R Z1452 u31 31) u61 61),Z2214,Z2901⟩⟩,⟨⟨⟨Z190,Z3375,Z190,Z190⟩,⟨Z952,Z3988,Z952,Z952⟩,Z1704,(R u112 Z2476 112)⟩,⟨⟨Z424,Z3578,Z424,Z424⟩,⟨(R u7 Z1113 7),Z4106,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1869,Z2692⟩,⟨⟨Z584,Z3763,Z584,Z584⟩,Z1309,Z2023,Z2794⟩,⟨⟨(R u112 Z769 112),Z3902,(R u112 Z769 112),(R u112 Z769 112)⟩,(R Z1479 u125 125),Z2294,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3425,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z996,Z4010,Z996,Z996⟩,Z1736,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z460,Z3623,Z460,Z460⟩,⟨Z1158,Z4129,Z1158,Z1158⟩,Z1905,(R Z2722 u61 61)⟩,⟨⟨(R Z627 u69 69),Z3806,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 (R u27 Z1376 27) 32),(R u57 Z2076 57),(R u63 Z2814 63)⟩,⟨⟨(R u65 Z826 65),Z3922,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1497 32),Z2335,(R (R Z3101 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z873,Z3948,Z873,Z873⟩,(R u32 (R Z1608 u31 31) 32),(R u112 Z2369 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3495,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1045,Z4039,Z1045,Z1045⟩,(R Z1795 u115 115),Z2570⟩,⟨⟨(R Z521 u91 91),Z3668,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u57 Z1225 57),(R u70 Z1950 70),Z2757⟩,⟨⟨(R u70 Z674 70),Z3859,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1415,(R (R Z2168 u105 105) u122 122),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3328,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u51 Z902 51),Z3972,(R u51 Z902 51),(R u51 Z902 51)⟩,(R u65 Z1673 65),(R u112 Z2413 112)⟩,⟨⟨(R u1 Z382 1),Z3548,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1086 70),Z4078,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1831,(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨Z559,Z3721,Z559,Z559⟩,Z1275,(R u71 Z1993 71),Z2781⟩,⟨⟨(R u71 Z721 71),Z3881,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1456,(R (R Z2219 u105 105) u108 108),Z2906⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3382,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z975 u52 52),Z3994,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1715,(R u112 (R Z2483 u108 108) 112)⟩,⟨⟨Z434,Z3593,Z434,Z434⟩,⟨(R u7 Z1126 7),Z4111,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1879,(R Z2696 u115 115)⟩,⟨⟨(R Z601 u5 5),Z3780,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1319 u122 122),(R u112 Z2042 112),Z2801⟩,⟨⟨Z792,Z3906,Z792,Z792⟩,(R u32 Z1483 32),(R Z2302 u61 61),Z3052⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3434,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1001,Z4016,Z1001,Z1001⟩,Z1744,(R u121 Z2522 121)⟩,⟨⟨Z469,Z3632,Z469,Z469⟩,⟨(R u32 Z1174 32),Z4136,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u6 Z1915 6),Z2729⟩,⟨⟨(R u6 Z635 6),Z3816,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 (R u27 Z1380 27) 32),(R u57 Z2083 57),(R u63 Z2820 63)⟩,⟨⟨(R u65 Z834 65),Z3930,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1512,Z2346,Z3178⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3198,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z847,Z3935,Z847,Z847⟩,Z1525,(R u112 Z2357 112)⟩,⟨⟨(R u7 Z296 7),Z3443,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1019,Z4023,Z1019,Z1019⟩,Z1751,Z2541⟩,⟨⟨Z478,Z3645,Z478,Z478⟩,⟨Z1190,Z4150,Z1190,Z1190⟩,(R u6 Z1924 6),Z2742⟩,⟨⟨(R u6 Z647 6),Z3828,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u27 Z1385 27),Z2126,Z2836⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u112 Z3302 112),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z882,Z3957,Z882,Z882⟩,(R (R u32 Z1613 32) u64 64),Z2382⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3512,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1057,Z4046,Z1057,Z1057⟩,Z1803,Z2583⟩,⟨⟨Z528,Z3696,Z528,Z528⟩,(R u57 Z1234 57),(R u7 Z1965 7),Z2762⟩,⟨⟨Z686,Z3864,Z686,Z686⟩,(R (R Z1423 u91 91) u96 96),Z2185,Z2889⟩⟩,⟨⟨⟨Z161,Z3339,Z161,Z161⟩,⟨(R u51 (R u27 Z913 27) 51),Z3979,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,(R Z1687 u105 105),(R u112 Z2463 112)⟩,⟨⟨(R u65 Z399 65),Z3568,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1097 70),Z4085,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1849 u108 108),Z2685⟩,⟨⟨Z574,Z3737,Z574,Z574⟩,(R Z1293 u58 58),(R u71 Z2002 71),Z2786⟩,⟨⟨(R u71 Z730 71),Z3886,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1465,Z2278,Z2911⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3390,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z987,Z4001,Z987,Z987⟩,Z1722,Z2488⟩,⟨⟨Z448,Z3614,Z448,Z448⟩,⟨(R u71 Z1146 71),Z4119,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1886,Z2703⟩,⟨⟨Z612,Z3787,Z612,Z612⟩,(R u27 Z1336 27),(R u112 Z2051 112),Z2806⟩,⟨⟨(R u1 Z804 1),Z3915,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1488,(R (R Z2323 u105 105) u125 125),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3206 u122 122) u125 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z858,Z3941,Z858,Z858⟩,(R Z1530 u96 96),Z2361⟩,⟨⟨(R u71 Z303 71),Z3467,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1032,Z4029,Z1032,Z1032⟩,(R u51 Z1760 51),Z2560⟩,⟨⟨(R u27 Z486 27),Z3654,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R Z1210 u96 96),Z4160,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u70 Z1938 70),(R Z2750 u125 125)⟩,⟨⟨(R u6 Z653 6),Z3835,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1389,(R Z2142 u58 58),(R (R Z2858 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3317,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z892,Z3961,Z892,Z892⟩,(R u1 Z1649 1),(R u63 Z2398 63)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3521,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1067 6),Z4053,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1822 u52 52),(R Z2591 u122 122)⟩,⟨⟨(R Z549 u44 44),Z3710,(R Z549 u44 44),(R Z549 u44 44)⟩,(R u121 Z1252 121),(R u7 Z1973 7),Z2767⟩,⟨⟨(R u7 Z697 7),Z3874,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1434,(R (R Z2194 u44 44) u59 59),Z2896⟩⟩,⟨⟨⟨Z187,Z3353,Z187,Z187⟩,⟨(R (R Z949 u91 91) u115 115),Z3983,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,Z1698,(R u112 Z2470 112)⟩,⟨⟨(R u65 Z411 65),Z3574,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1103 70),Z4102,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1860,Z2689⟩,⟨⟨(R Z579 u108 108),Z3750,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1301,Z2011,Z2791⟩,⟨⟨(R u32 Z745 32),Z3899,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1476 u125 125),Z2285,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3417,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z993,Z4007,Z993,Z993⟩,Z1730,(R u57 Z2497 57)⟩,⟨⟨Z454,Z3619,Z454,Z454⟩,⟨(R u71 Z1153 71),Z4125,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1895,Z2710⟩,⟨⟨Z619,Z3801,Z619,Z619⟩,(R (R (R u27 Z1347 27) u31 31) u59 59),(R u57 Z2070 57),(R u63 (R u51 Z2811 51) 63)⟩,⟨⟨(R u1 Z811 1),Z3919,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1493 32),(R (R Z2328 u105 105) u125 125),Z3096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3210 u122 122),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z868,Z3945,Z868,Z868⟩,(R (R (R Z1583 u91 91) u96 96) u127 127),(R u112 Z2366 112)⟩,⟨⟨(R u71 Z311 71),Z3488,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1039,Z4036,Z1039,Z1039⟩,Z1774,(R Z2566 u58 58)⟩,⟨⟨Z504,Z3661,Z504,Z504⟩,Z1216,(R u70 Z1946 70),Z2754⟩,⟨⟨(R u70 Z668 70),Z3841,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1393 32),(R (R Z2165 u105 105) u108 108),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3321,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z897,Z3969,Z897,Z897⟩,(R u1 Z1659 1),(R u112 Z2409 112)⟩,⟨⟨(R u1 Z376 1),Z3545,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1074 6),Z4059,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1826,(R u51 Z2610 51)⟩,⟨⟨(R Z553 u44 44),Z3716,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1269,(R u7 Z1978 7),Z2776⟩,⟨⟨(R u71 Z714 71),Z3878,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1453 u61 61),Z2216,Z2902⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3376,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z957,Z3991,Z957,Z957⟩,Z1705,(R u112 Z2477 112)⟩,⟨⟨Z425,Z3579,Z425,Z425⟩,⟨(R u7 Z1116 7),Z4108,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1874 u5 5),Z2693⟩,⟨⟨Z590,Z3775,Z590,Z590⟩,Z1312,(R Z2033 u48 48),Z2796⟩,⟨⟨(R u112 Z772 112),Z3903,(R u112 Z772 112),(R u112 Z772 112)⟩,(R Z1480 u125 125),(R Z2297 u61 61),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3427,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z998,Z4011,Z998,Z998⟩,Z1741,(R u57 Z2505 57)⟩,⟨⟨Z463,Z3625,Z463,Z463⟩,⟨Z1163,Z4130,Z1163,Z1163⟩,(R u6 Z1909 6),(R Z2724 u61 61)⟩,⟨⟨(R Z628 u69 69),Z3810,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1377 27),(R u57 Z2078 57),(R u63 Z2815 63)⟩,⟨⟨(R u65 Z828 65),Z3925,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1499,Z2336,(R (R Z3102 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z875,Z3951,Z875,Z875⟩,(R (R u32 (R Z1609 u31 31) 32) u64 64),(R u112 Z2371 112)⟩,⟨⟨Z315,Z3496,Z315,Z315⟩,⟨Z1048,Z4041,Z1048,Z1048⟩,(R Z1796 u115 115),Z2571⟩,⟨⟨(R Z524 u91 91),Z3670,(R Z524 u91 91),(R Z524 u91 91)⟩,(R u57 Z1226 57),(R u70 Z1951 70),Z2758⟩,⟨⟨(R u70 Z676 70),Z3860,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1416,(R (R Z2169 u108 108) u122 122),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3331,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u27 Z903 27),Z3973,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u65 Z1676 65),(R u112 Z2415 112)⟩,⟨⟨(R u1 Z383 1),Z3550,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1089 70),Z4079,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1837,(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨Z564,Z3722,Z564,Z564⟩,Z1277,(R u71 Z1994 71),Z2782⟩,⟨⟨(R u71 Z723 71),Z3882,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1457,(R (R Z2220 u105 105) u108 108),Z2907⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3384,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z976 u52 52),Z3995,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1716,(R u112 (R Z2484 u108 108) 112)⟩,⟨⟨Z437,Z3596,Z437,Z437⟩,⟨(R u7 Z1129 7),Z4113,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1880,(R Z2697 u115 115)⟩,⟨⟨(R Z602 u5 5),Z3782,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1320 u122 122),Z2043,Z2802⟩,⟨⟨(R u1 Z795 1),Z3907,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1484 32),Z2304,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3436,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1002,Z4018,Z1002,Z1002⟩,Z1745,(R u121 Z2523 121)⟩,⟨⟨Z472,Z3635,Z472,Z472⟩,⟨Z1176,Z4137,Z1176,Z1176⟩,(R u6 Z1918 6),Z2730⟩,⟨⟨(R u6 Z638 6),Z3817,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 (R u27 Z1381 27) 32),Z2086,(R u63 Z2821 63)⟩,⟨⟨(R u65 Z835 65),Z3931,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1513,Z2348,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466228 ok2466228)
