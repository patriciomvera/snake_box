import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s2465319 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3522869) (lf 548869) (lf 548869)) (node (lf 3154452519) (lf 136355146301546) (lf 3154452519) (lf 3154452519)) (lf 15235342531) (lf 16712081641)) (node (node (lf 1433735) (lf 3285391) (lf 1433735) (lf 1433735)) (lf 12684992683) (lf 1053962173398221003) (lf 69826572574799)) (node (node (lf 84023517438318590189256710) (lf 16912523388) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 33538661720085) (lf 118761551593620) (lf 141303956300009)) (node (node (lf 4228112411) (lf 119856968712216) (lf 4228112411) (lf 4228112411)) (lf 68723570860077) (lf 8523604055) (lf 3383707))) (node (node (node (lf 1089541) (lf 3440961) (lf 1089541) (lf 1089541)) (lf 101716168335525) (lf 1630279) (lf 130307900334251)) (node (node (lf 1543675923) (lf 3473785) (lf 1543675923) (lf 1543675923)) (lf 7449468971) (lf 15906480325) (lf 1144046262788374734)) (node (node (lf 101715094462601) (lf 14228185172) (lf 101715094462601) (lf 101715094462601)) (lf 846776247694688404) (lf 135804116066455) (lf 141304224653501)) (node (node (lf 2214846489) (lf 138549740404776) (lf 2214846489) (lf 2214846489)) (lf 851282596235411612) (lf 1144036915530023070) (lf 3326223))) (node (node (node (lf 1368199) (lf 3227987) (lf 1368199) (lf 1368199)) (lf 58826892337187) (lf 14564253833) (lf 68726792478765)) (node (node (lf 29138736029715) (lf 3506559) (lf 29138736029715) (lf 29138736029715)) (lf 3288719401) (lf 13893198023) (lf 132507192107185)) (node (node (lf 120407194837147) (lf 17046757502) (lf 120407194837147) (lf 120407194837147)) (lf 136351858458776) (lf 1117012018962530456) (lf 141304358887647)) (node (node (lf 11208532131) (lf 128655343566906) (lf 11208532131) (lf 11208532131)) (lf 4228341791) (lf 15772442787) (lf 3490073))) (node (node (node (lf 1679493) (lf 3473761) (lf 1679493) (lf 1679493)) (lf 1053937981860438178) (lf 58829979623499) (lf 132507057823917)) (node (node (lf 117110136316053) (lf 12483338298) (lf 117110136316053) (lf 117110136316053)) (lf 434227) (lf 5704933443) (lf 679987)) (node (node (lf 270365) (lf 1867921) (lf 270365) (lf 270365)) (lf 105015911276699) (lf 8389353557) (lf 141304291885296)) (node (node (lf 99517145063587) (lf 131955757547606) (lf 99517145063587) (lf 99517145063587)) (lf 4094042145) (lf 1062977070777794724) (lf 3457321)))) (node (node (node (node (lf 548883) (lf 3473719) (lf 548883) (lf 548883)) (node (lf 385063) (lf 138554572243056) (lf 385063) (lf 385063)) (lf 1459208065340948484) (lf 1117024664621449384)) (node (node (lf 1695919) (lf 3457393) (lf 1695919) (lf 1695919)) (lf 15906250925) (lf 630859) (lf 7449960495)) (node (node (lf 118208171532435) (lf 1187847) (lf 118208171532435) (lf 118208171532435)) (lf 11363464594523139899412) (lf 52232641470535) (lf 136905775325369)) (node (node (lf 6375858207) (lf 136349643374616) (lf 6375858207) (lf 6375858207)) (lf 8389107757) (lf 52232909938767) (lf 3326217))) (node (node (node (lf 565253) (lf 3178821) (lf 565253) (lf 565253)) (lf 101716168335497) (lf 12027664488512300269574) (lf 131407411765419)) (node (node (lf 1812127763) (lf 3219847) (lf 1812127763) (lf 1812127763)) (lf 11879702699) (lf 5436465223) (lf 1144045712696787118)) (node (node (lf 6789122479188201341064) (lf 14630838362) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4228177943) (lf 1108004270018969750) (lf 16980476092)) (node (node (lf 270365) (lf 117659824472116) (lf 270365) (lf 270365)) (lf 1135011022027194524) (lf 663585) (lf 3178773))) (node (node (node (lf 9740061023700435124228) (lf 3490133) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 10994736874783114616866) (lf 15638143173) (lf 13429788193594314162220)) (node (node (lf 46732801155093) (lf 1106053) (lf 46732801155093) (lf 46732801155093)) (lf 7583703085) (lf 16040714439) (lf 141303419347121)) (node (node (lf 102815008776339) (lf 11275477032) (lf 102815008776339) (lf 102815008776339)) (lf 11584834534455804051498) (lf 6107586587) (lf 140204310257855)) (node (node (lf 11476983971) (lf 139650460008506) (lf 11476983971) (lf 11476983971)) (lf 8523341871) (lf 128108474425509) (lf 3244315))) (node (node (node (lf 918828892453732484) (lf 3408231) (lf 918828892453732484) (lf 918828892453732484)) (lf 3288703019) (lf 113813212455107) (lf 139104127590573)) (node (node (lf 7822230218758660702340) (lf 14362386518) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 483379) (lf 5839151123) (lf 1859763)) (node (node (lf 10537361557) (lf 16107315312) (lf 10537361557) (lf 10537361557)) (lf 855787295844221082) (lf 696349) (lf 3187075)) (node (node (lf 125906229436579) (lf 15302606938) (lf 125906229436579) (lf 125906229436579)) (lf 175926021586976) (lf 7449665575) (lf 3244331)))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 1597573) (lf 1597573)) (node (lf 95668720124038) (lf 139654889193596) (lf 95668720124038) (lf 95668720124038)) (lf 117111747289283) (lf 13355938164705535475786)) (node (node (lf 270353) (lf 3424627) (lf 270353) (lf 270353)) (lf 8707709976289488486564) (lf 630853) (lf 8523735087)) (node (node (lf 1253401) (lf 10201653272) (lf 1253401) (lf 1253401)) (lf 103915996995733) (lf 1540282755446358038) (lf 1153058410315186392)) (node (node (lf 14966595743) (lf 102265856147496) (lf 14966595743) (lf 14966595743)) (lf 95509714816837451367415836) (lf 122610245099727) (lf 3260685))) (node (node (node (lf 1613957) (lf 3227975) (lf 1613957) (lf 1613957)) (lf 128105521160329) (lf 118211393151171) (lf 1071986469458493610)) (node (node (lf 10134659219) (lf 3441021) (lf 10134659219) (lf 10134659219)) (lf 11745452199) (lf 6375989319) (lf 62129722499121)) (node (node (lf 7969822190145161576584) (lf 15704580202) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 170428463366166) (lf 119311441764505) (lf 210015244632158)) (node (node (lf 1335331) (lf 131953475846196) (lf 1335331) (lf 1335331)) (lf 4228341791) (lf 811075) (lf 3326229))) (node (node (node (lf 368657) (lf 3424599) (lf 368657) (lf 368657)) (lf 102815948431523) (lf 15638143113) (lf 132507057873069)) (node (node (lf 83418980840616371454885892) (lf 1187973) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 132503030849709) (lf 7583965263) (lf 9445818464107210014928)) (node (node (lf 837756402579759250) (lf 12483436602) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584834533905444192282) (lf 14899962010) (lf 1153061708849987774)) (node (node (lf 15235113123) (lf 128657088397396) (lf 15235113123) (lf 15235113123)) (lf 105015844126878) (lf 130307766132933) (lf 3178789))) (node (node (node (lf 385055) (lf 3539303) (lf 385055) (lf 385055)) (lf 3288703013) (lf 129206375243971) (lf 9298240007368015970476)) (node (node (lf 1677910035) (lf 1867909) (lf 1677910035) (lf 1677910035)) (lf 3959840787) (lf 1744981) (lf 17114783959)) (node (node (lf 12684861589) (lf 16912621692) (lf 12684861589) (lf 12684861589)) (lf 1548349) (lf 8389304349) (lf 3260675)) (node (node (lf 125906229502117) (lf 138553095848026) (lf 125906229502117) (lf 125906229502117)) (lf 6644342851) (lf 196819963920422) (lf 3178801)))) (node (node (node (node (lf 1335443) (lf 3277117) (lf 1335443) (lf 1335443)) (lf 1333091880732508196) (lf 15369609413) (lf 13355938164155175485482)) (node (node (lf 1319057) (lf 3375481) (lf 1319057) (lf 1319057)) (lf 4228259887) (lf 13758980293) (lf 140203907735759)) (node (node (lf 1261025489527685128) (lf 12080701492) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 103915996881045) (lf 122610110881991) (lf 1153058409375531192)) (node (node (lf 12819095703) (lf 15302197288) (lf 12819095703) (lf 12819095703)) (lf 139100906021037) (lf 140202699612319) (lf 3211535))) (node (node (node (lf 319495) (lf 3342667) (lf 319495) (lf 319495)) (lf 8560118005452542083208) (lf 13356277897) (lf 68727060930667)) (node (node (lf 12013723795) (lf 3383707) (lf 12013723795) (lf 12013723795)) (lf 16040452263) (lf 14027448523) (lf 1657386792661942320)) (node (node (lf 50031738707987) (lf 16644104312) (lf 50031738707987) (lf 50031738707987)) (lf 136901614280857) (lf 16711885013) (lf 1720444884026638398)) (node (node (lf 2886000675) (lf 116560715481146) (lf 2886000675) (lf 2886000675)) (lf 1040447) (lf 15772459235) (lf 3375385))) (node (node (node (lf 1417361) (lf 3342685) (lf 1417361) (lf 1417361)) (lf 129204361715875) (lf 1044953874094915720) (lf 139104127639757)) (node (node (lf 117108525670547) (lf 11275378728) (lf 117108525670547) (lf 117108525670547)) (lf 1080961229026328720) (lf 16174948557) (lf 9445818464106941382832)) (node (node (lf 1946378261) (lf 14362484822) (lf 1946378261) (lf 1946378261)) (lf 103916399648939) (lf 745557) (lf 141304359002353)) (node (node (lf 29140078338083) (lf 139652204838996) (lf 29140078338083) (lf 29140078338083)) (lf 139650795946142) (lf 1062977070778040516) (lf 3326245))) (node (node (node (lf 1302673) (lf 3457387) (lf 1302673) (lf 1302673)) (lf 7315234853) (lf 129207314800843) (lf 69826572574827)) (node (node (lf 5838675991) (lf 16107217008) (lf 5838675991) (lf 5838675991)) (lf 12550824099) (lf 119311307415701) (lf 3080313)) (node (node (lf 2214846487) (lf 98966247473176) (lf 2214846487) (lf 2214846487)) (lf 8389107771) (lf 6376087631) (lf 3449251)) (node (node (lf 8412526040113556504708) (lf 16644866168) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 13356277955) (lf 132506789388457) (lf 3391797))))) (node (node (node (node (node (lf 155655) (lf 3359031) (lf 155655) (lf 155655)) (node (lf 335911) (lf 138554169589866) (lf 335911) (lf 335911)) (lf 15235375299) (lf 136905372803241)) (node (node (lf 1695879) (lf 3375473) (lf 1695879) (lf 1695879)) (lf 15906218155) (lf 1053962173263995074) (lf 69826572574767)) (node (node (lf 87421443301523) (lf 17046683653) (lf 87421443301523) (lf 87421443301523)) (lf 1387141674136125476) (lf 14295793812) (lf 141303956299993)) (node (node (lf 6375596059) (lf 15302066200) (lf 6375596059) (lf 6375596059)) (lf 4094074925) (lf 6376054815) (lf 3178761))) (node (node (node (lf 73733) (lf 3473729) (lf 73733) (lf 73733)) (lf 128104447402149) (lf 5302181955) (lf 130307900137643)) (node (node (lf 1812111379) (lf 3506553) (lf 1812111379) (lf 1812111379)) (lf 4228243495) (lf 1062963875027697860) (lf 1144046262788374702)) (node (node (lf 119309428007063) (lf 14362001415) (lf 119309428007063) (lf 119309428007063)) (lf 846777897163456660) (lf 1108007568621101254) (lf 17181941996)) (node (node (lf 2214846489) (lf 139649252048936) (lf 2214846489) (lf 2214846489)) (lf 1135011022429913260) (lf 1144036915261587614) (lf 3424531))) (node (node (node (lf 1630343) (lf 3375445) (lf 1630343) (lf 1630343)) (lf 58827831877675) (lf 14564335813) (lf 68727060930605)) (node (node (lf 46732801122323) (lf 3539327) (lf 46732801122323) (lf 46732801122323)) (lf 7583703087) (lf 14966972619) (lf 141303419363561)) (node (node (lf 102814874558611) (lf 10200743953) (lf 102814874558611) (lf 102814874558611)) (lf 136351858360472) (lf 1794139) (lf 141304358756543)) (node (node (lf 11476967587) (lf 131953878499386) (lf 11476967587) (lf 11476967587)) (lf 8523341883) (lf 1053967672365564066) (lf 3522841))) (node (node (node (lf 1417373) (lf 3490145) (lf 1417373) (lf 1417373)) (lf 1053944579064430763) (lf 58829979639883) (lf 139104396091597)) (node (node (lf 117110136348821) (lf 14227767301) (lf 117110136348821) (lf 117110136348821)) (lf 3959857203) (lf 5704933395) (lf 203416228479026)) (node (node (lf 237589) (lf 15704342545) (lf 237589) (lf 237589)) (lf 105015911211163) (lf 8389353501) (lf 141304291852528)) (node (node (lf 125905424130211) (lf 136353804124246) (lf 125905424130211) (lf 125905424130211)) (lf 175926021685296) (lf 7449894983) (lf 3522857)))) (node (node (node (node (lf 9518817198302440767492) (lf 3506487) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 96218610196643) (lf 139654083887216) (lf 96218610196643) (lf 96218610196643)) (lf 13758931139) (lf 1925227)) (node (node (lf 927837191354318982) (lf 3482023) (lf 927837191354318982) (lf 927837191354318982)) (lf 12684992677) (lf 7315497035) (lf 69826438324303)) (node (node (lf 711652314142883974) (lf 1105937) (lf 711652314142883974) (lf 711652314142883974)) (lf 1387141674136010772) (lf 47834326425623) (lf 141303956185305)) (node (node (lf 10805829787) (lf 138548666662936) (lf 10805829787) (lf 10805829787)) (lf 8389107741) (lf 69825364451415) (lf 3178765))) (node (node (node (lf 1122437) (lf 3195205) (lf 1122437) (lf 1122437)) (lf 128105521160359) (lf 13893165251) (lf 129207851638955)) (node (node (lf 5570224147) (lf 3375485) (lf 5570224147) (lf 5570224147)) (lf 11879702695) (lf 6376005711) (lf 1974385)) (node (node (lf 7969714099905612644488) (lf 1867783) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 170428463464486) (lf 1108007568553853078) (lf 140754468831420)) (node (node (lf 270361) (lf 119858847760436) (lf 270361) (lf 270361)) (lf 1564735) (lf 193520355377184) (lf 3195157))) (node (node (node (lf 11342651529) (lf 3539285) (lf 11342651529) (lf 11342651529)) (lf 96218878664867) (lf 14564237449) (lf 132507057873125)) (node (node (lf 46732801187861) (lf 139269) (lf 46732801187861) (lf 46732801187861)) (lf 7583703081) (lf 16040845519) (lf 141303419314385)) (node (node (lf 120407194820755) (lf 12080021521) (lf 120407194820755) (lf 120407194820755)) (lf 11584834534455804051482) (lf 50033349713947) (lf 140203773386943)) (node (node (lf 12013854883) (lf 117661971955796) (lf 12013854883) (lf 12013854883)) (lf 8523341855) (lf 130307497681093) (lf 3277083))) (node (node (node (lf 253969) (lf 3424615) (lf 253969) (lf 253969)) (lf 3020251173) (lf 120410416455883) (lf 9298240007368016167116)) (node (node (lf 7822230220957683957892) (lf 14630469637) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 417827) (lf 6107586627) (lf 16510632114)) (node (node (lf 12684861595) (lf 16643981329) (lf 12684861595) (lf 12684861595)) (lf 855787295844155546) (lf 1024077) (lf 3195139)) (node (node (lf 99517413531813) (lf 128657491050586) (lf 99517413531813) (lf 99517413531813)) (lf 175925887369248) (lf 196819964149830) (lf 3260715)))) (node (node (node (node (lf 1204359) (lf 3440955) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 125907840311491) (lf 13355938164705535475754)) (node (node (lf 401425) (lf 3473779) (lf 401425) (lf 401425)) (lf 1433647) (lf 7315497029) (lf 140203907735787)) (node (node (lf 18143619768341) (lf 11274616839) (lf 18143619768341) (lf 18143619768341)) (lf 99517816152213) (lf 1540278906820018198) (lf 1153058410315186360)) (node (node (lf 10671579287) (lf 116559507521576) (lf 10671579287) (lf 10671579287)) (lf 103916399665325) (lf 140202699612375) (lf 3293453))) (node (node (node (lf 1105927) (lf 3342663) (lf 1105927) (lf 1105927)) (lf 6789194545579406164104) (lf 963883583311200390) (lf 1062978719843958954)) (node (node (lf 10403094675) (lf 3473789) (lf 10403094675) (lf 10403094675)) (lf 12819226795) (lf 7449731143) (lf 1657386792662171728)) (node (node (lf 7969822190145161560200) (lf 16107044871) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1396149972701069334) (lf 16711885015) (lf 210015244632126)) (node (node (lf 2617548835) (lf 136351522422836) (lf 2617548835) (lf 2617548835)) (lf 8523341883) (lf 811043) (lf 3211543))) (node (node (node (lf 630801) (lf 3473751) (lf 630801) (lf 630801)) (lf 129204227498147) (lf 1044953874766020804) (lf 139104127639781)) (node (node (lf 86321931657363) (lf 10200743941) (lf 86321931657363) (lf 86321931657363)) (lf 132503030849705) (lf 7583965261) (lf 9445818464107210014896)) (node (node (lf 981871590655615122) (lf 14227767313) (lf 981871590655615122) (lf 981871590655615122)) (lf 105016045559987) (lf 122060489179290) (lf 1153061708313116862)) (node (node (lf 8338730055520019054755) (lf 131955623329876) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139650796044462) (lf 130307766132901) (lf 3195173))) (node (node (node (lf 647199) (lf 3359083) (lf 647199) (lf 647199)) (lf 4094042157) (lf 129207314784459) (lf 9298240007367613317292)) (node (node (lf 47830433718291) (lf 15704342533) (lf 47830433718291) (lf 47830433718291)) (lf 12550840499) (lf 5704933397) (lf 139654621749462)) (node (node (lf 846764701413228692) (lf 17046683665) (lf 846764701413228692) (lf 846764701413228692)) (lf 4094124085) (lf 12839492371139302883356) (lf 3326211)) (node (node (lf 6641602578041397330052) (lf 139652607492186) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 5033746499) (lf 1612349146315407398) (lf 3211569)))) (node (node (node (node (lf 1597587) (lf 3350935) (lf 1597587) (lf 1597587)) (lf 1333088032240467976) (lf 15369674949) (lf 131407546245323)) (node (node (lf 1450129) (lf 3408249) (lf 1450129) (lf 1450129)) (lf 7449485359) (lf 15906480331) (lf 140203907735727)) (node (node (lf 1261025489527668744) (lf 12482723847) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 846777897163571364) (lf 135804653084887) (lf 2072701)) (node (node (lf 14966579351) (lf 128654135607336) (lf 14966579351) (lf 14966579351)) (lf 139100906021021) (lf 140202699579599) (lf 3244303))) (node (node (node (lf 581639) (lf 3490127) (lf 581639) (lf 581639)) (lf 8560118009301034123400) (lf 14564335815) (lf 62129722712141)) (node (node (lf 12013756563) (lf 3408255) (lf 12013756563) (lf 12013756563)) (lf 16040583343) (lf 14027448519) (lf 1657386792527724592)) (node (node (lf 10404368998033204142098) (lf 16912449543) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614182553) (lf 14564368537) (lf 141304358953199)) (node (node (lf 3422871587) (lf 117660227125306) (lf 3422871587) (lf 3422871587)) (lf 8523341871) (lf 15369789635) (lf 3408153))) (node (node (node (lf 1679505) (lf 3318163) (lf 1679505) (lf 1679505)) (lf 129205167055019) (lf 1044953874766020744) (lf 139104127639725)) (node (node (lf 117110136283283) (lf 12080021509) (lf 117110136283283) (lf 117110136283283)) (lf 1080961229026295952) (lf 1080978823360118928) (lf 9445818463007429755056)) (node (node (lf 237595) (lf 14630469649) (lf 237595) (lf 237595)) (lf 103916399648923) (lf 745549) (lf 141304358969585)) (node (node (lf 29140078370853) (lf 119861129461846) (lf 29140078370853) (lf 29140078370853)) (lf 4228358193) (lf 1062977070778040484) (lf 3375401))) (node (node (node (lf 1433745) (lf 3195245) (lf 1433745) (lf 1433745)) (lf 7315365933) (lf 129207314768067) (lf 8523751535)) (node (node (lf 2080563219) (lf 16643981317) (lf 2080563219) (lf 2080563219)) (lf 12550824083) (lf 14497259716) (lf 3080313)) (node (node (lf 4228128799) (lf 102264782405656) (lf 4228128799) (lf 4228128799)) (lf 33539064504365) (lf 8523604059) (lf 3482023)) (node (node (lf 1368103) (lf 16913301628) (lf 1368103) (lf 1368103)) (lf 13624713411) (lf 16712016101) (lf 3424565))))) (node (node (node (node (node (lf 548871) (lf 3408183) (lf 548871) (lf 548871)) (node (lf 3154436131) (lf 139653681234026) (lf 3154436131) (lf 3154436131)) (lf 1017924579749298371) (lf 16175145129)) (node (node (lf 1433759) (lf 3408241) (lf 1433759) (lf 1433759)) (lf 11879686309) (lf 1679437) (lf 8523735147)) (node (node (lf 118207768879251) (lf 17046741118) (lf 118207768879251) (lf 118207768879251)) (lf 1387141674136125460) (lf 118761551593620) (lf 141303956299961)) (node (node (lf 4228112407) (lf 128653061865496) (lf 4228112407) (lf 4228112407)) (lf 4094074909) (lf 8523604047) (lf 3211529))) (node (node (node (lf 172037) (lf 3522881) (lf 172037) (lf 172037)) (lf 101716705222823) (lf 5839052867) (lf 131407411962059)) (node (node (lf 3422724115) (lf 3539321) (lf 3422724115) (lf 3422724115)) (lf 7449468967) (lf 1695823) (lf 1080995317913600174)) (node (node (lf 101715094446217) (lf 14362402902) (lf 101715094446217) (lf 101715094446217)) (lf 4228276263) (lf 999917878962077846) (lf 140754468831420)) (node (node (lf 270367) (lf 102266661453876) (lf 270367) (lf 270367)) (lf 1135011022429913244) (lf 778321) (lf 3490067))) (node (node (node (lf 1122313) (lf 3391829) (lf 1122313) (lf 1122313)) (lf 58827831861283) (lf 15638077637) (lf 13429734148749316948012)) (node (node (lf 29139004497941) (lf 1105925) (lf 29139004497941) (lf 29139004497941)) (lf 3288703017) (lf 16040714443) (lf 132507192074417)) (node (node (lf 120407060603027) (lf 10201735192) (lf 120407060603027) (lf 120407060603027)) (lf 1531963) (lf 6376087627) (lf 140204310388959)) (node (node (lf 12013838499) (lf 136351925076026) (lf 12013838499) (lf 12013838499)) (lf 69823216705583) (lf 130307766132963) (lf 3162395))) (node (node (node (lf 1679517) (lf 3514795) (lf 1679517) (lf 1679517)) (lf 1053944578930204834) (lf 58829979607107) (lf 139104396091565)) (node (node (lf 6641530511650192507012) (lf 14228168788) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3557187619) (lf 6107619411) (lf 2023651)) (node (node (lf 499741) (lf 15704662122) (lf 499741) (lf 499741)) (lf 102816351084699) (lf 696397) (lf 141304157634800)) (node (node (lf 99517413499043) (lf 138552827412566) (lf 99517413499043) (lf 99517413499043)) (lf 175926021685280) (lf 7449894951) (lf 3162411)))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 1204357) (lf 1204357)) (node (lf 92370185240710) (lf 138555109113976) (lf 92370185240710) (lf 92370185240710)) (lf 14295802051) (lf 59930565173291)) (node (node (lf 1187857) (lf 3359091) (lf 1187857) (lf 1187857)) (lf 15906218149) (lf 663629) (lf 69826438324271)) (node (node (lf 963857191877664902) (lf 1187975) (lf 963857191877664902) (lf 963857191877664902)) (lf 103916265447603) (lf 52232641372183) (lf 141303956185273)) (node (node (lf 10805829783) (lf 139648178307096) (lf 10805829783) (lf 10805829783)) (lf 68723570810925) (lf 52232909938719) (lf 3195149))) (node (node (node (lf 1220741) (lf 3342661) (lf 1220741) (lf 1220741)) (lf 101716705222821) (lf 14430036163) (lf 1071986469458690250)) (node (node (lf 5570256915) (lf 3391869) (lf 5570256915) (lf 5570256915)) (lf 12819243183) (lf 7449747535) (lf 62129856946225)) (node (node (lf 7969822190145161576596) (lf 1867911) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 170428463464470) (lf 14564384981) (lf 2089087)) (node (node (lf 88521290514576) (lf 15302295604) (lf 88521290514576) (lf 88521290514576)) (lf 516155) (lf 1859683) (lf 3227925))) (node (node (node (lf 6198790635083801870468) (lf 3359063) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 102816082665643) (lf 15637979273) (lf 139104396091627)) (node (node (lf 83417800140907063963435012) (lf 1187845) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 91882494582086001678942224) (lf 8781650092566125297862) (lf 141303419314353)) (node (node (lf 120409073901723) (lf 12080783412) (lf 120409073901723) (lf 120409073901723)) (lf 11584834534455803985946) (lf 122610245001371) (lf 1153061708850118878)) (node (node (lf 15235080355) (lf 119860995244116) (lf 15235080355) (lf 15235080355)) (lf 140200551866543) (lf 130307497681061) (lf 3391779))) (node (node (node (lf 385041) (lf 3457383) (lf 385041) (lf 385041)) (lf 4094009387) (lf 129206509478091) (lf 9298240007368016167084)) (node (node (lf 7822230220957885309060) (lf 14630821978) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 417811) (lf 6107586579) (lf 17114800375)) (node (node (lf 10805813397) (lf 16644186232) (lf 10805813397) (lf 10805813397)) (lf 846779546229620890) (lf 1024029) (lf 3219847)) (node (node (lf 125905692598437) (lf 131956025983066) (lf 125905692598437) (lf 125905692598437)) (lf 1597507) (lf 196819964149798) (lf 3309867)))) (node (node (node (node (lf 1335431) (lf 3522875) (lf 1335431) (lf 1335431)) (lf 26940786663461) (lf 125908377182403) (lf 109411845445267746617638954)) (node (node (lf 663569) (lf 3539315) (lf 663569) (lf 663569)) (lf 3288719403) (lf 893005) (lf 132507192090831)) (node (node (lf 1261025489527685140) (lf 11275395112) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 103916265447589) (lf 1540282755446259734) (lf 1153058410315055288)) (node (node (lf 12819095707) (lf 117659019165736) (lf 12819095707) (lf 12819095707)) (lf 103916399665309) (lf 122610245099679) (lf 3326221))) (node (node (node (lf 73735) (lf 3162443) (lf 73735) (lf 73735)) (lf 8560118009301034123428) (lf 14564253893) (lf 1071985919098699946)) (node (node (lf 12013707411) (lf 3539325) (lf 12013707411) (lf 12013707411)) (lf 16040452267) (lf 7449862223) (lf 1657386792662171696)) (node (node (lf 1269787) (lf 16107233392) (lf 1269787) (lf 1269787)) (lf 101716973658265) (lf 14564384921) (lf 210015244501054)) (node (node (lf 2885984291) (lf 138550545711156) (lf 2885984291) (lf 2885984291)) (lf 516143) (lf 7181459523) (lf 3227927))) (node (node (node (lf 9887797121271134814212) (lf 3490135) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 129205167038635) (lf 972891882010476680) (lf 130307900350669)) (node (node (lf 99516071190675) (lf 10201636888) (lf 99516071190675) (lf 99516071190675)) (lf 132503030833321) (lf 12396716465226540220432) (lf 8892402629997261095088)) (node (node (lf 1286173) (lf 14228267092) (lf 1286173) (lf 1286173)) (lf 105016045559979) (lf 14698496154) (lf 1148553160883421374)) (node (node (lf 1351717) (lf 136353669906516) (lf 1351717) (lf 1351717)) (lf 139650796044446) (lf 128108474179749) (lf 3227941))) (node (node (node (lf 647215) (lf 3391851) (lf 647215) (lf 647215)) (lf 7315267629) (lf 120410416439491) (lf 1957999)) (node (node (lf 2080579607) (lf 15704563818) (lf 2080579607) (lf 2080579607)) (lf 12148170915) (lf 5704818709) (lf 2039929)) (node (node (lf 1302559) (lf 17046839422) (lf 1302559) (lf 1302559)) (lf 4094124077) (lf 1826911) (lf 3350935)) (node (node (lf 8412490009117514285188) (lf 15705342058) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 5570617411) (lf 136905372803301) (lf 3309873)))) (node (node (node (node (lf 1597603) (lf 3375425) (lf 1597603) (lf 1597603)) (lf 1333091880732508168) (lf 125908377247941) (lf 131407546245291)) (node (node (lf 1712273) (lf 3424633) (lf 1712273) (lf 1712273)) (lf 3154468903) (lf 14027432133) (lf 140203773485263)) (node (node (lf 84122774184073) (lf 12483354682) (lf 84122774184073) (lf 84122774184073)) (lf 846777897163571348) (lf 135804250415303) (lf 8389500989)) (node (node (lf 14966841503) (lf 131952670539816) (lf 14966841503) (lf 14966841503)) (lf 139100905971885) (lf 140202699579551) (lf 3260687))) (node (node (node (lf 1122439) (lf 3178833) (lf 1122439) (lf 1122439)) (lf 8560118009301034107016) (lf 14027382921) (lf 62129722712109)) (node (node (lf 801725406134829203) (lf 3441023) (lf 801725406134829203) (lf 801725406134829203)) (lf 8781505959783715651750) (lf 14966989007) (lf 132507192107241)) (node (node (lf 10404369013426501156891) (lf 16912539772) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 101716906541208) (lf 136903762026649) (lf 141304358953183)) (node (node (lf 6644129827) (lf 119859250413626) (lf 6644129827) (lf 6644129827)) (lf 8523341855) (lf 15369789603) (lf 3424537))) (node (node (node (lf 1286277) (lf 3375457) (lf 1286277) (lf 1286277)) (lf 129205167022243) (lf 1044953874766004360) (lf 139104396091621)) (node (node (lf 99516339658901) (lf 12080685108) (lf 99516339658901) (lf 99516339658901)) (lf 1080961228892078224) (lf 5839167571) (lf 811091)) (node (node (lf 2214830101) (lf 14630920282) (lf 2214830101) (lf 2214830101)) (lf 103916399583387) (lf 1024091) (lf 141304224751857)) (node (node (lf 10773096719422698307588) (lf 15302574166) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 4228358177) (lf 1044961022799544484) (lf 3408169))) (node (node (node (lf 1695889) (lf 3309933) (lf 1695889) (lf 1695889)) (lf 11879686315) (lf 981897982156300482) (lf 7584211023)) (node (node (lf 5838659603) (lf 16644087928) (lf 5838659603) (lf 5838659603)) (lf 837768498751226002) (lf 118761551593620) (lf 3080313)) (node (node (lf 6375612447) (lf 116558433779736) (lf 6375612447) (lf 6375612447)) (lf 33539064504349) (lf 6376087583) (lf 3514795)) (node (node (lf 2751782947) (lf 17047519358) (lf 2751782947) (lf 2751782947)) (lf 15235326147) (lf 136904835899561) (lf 3473717))))) (node (node (node (node (node (lf 286739) (lf 3424567) (lf 286739) (lf 286739)) (node (lf 319523) (lf 136355548954736) (lf 319523) (lf 319523)) (lf 1613893) (lf 16712016041)) (node (node (lf 1695903) (lf 3441009) (lf 1695903) (lf 1695903)) (lf 12685025453) (lf 5436448843) (lf 7449960527)) (node (node (lf 118208171548823) (lf 139271) (lf 118208171548823) (lf 118208171548823)) (lf 1387137825643986964) (lf 1761367) (lf 136905775456441)) (node (node (lf 6375596055) (lf 131951596797976) (lf 6375596055) (lf 6375596055)) (lf 8389107765) (lf 8523603999) (lf 3227913))) (node (node (node (lf 303109) (lf 3547567) (lf 303109) (lf 303109)) (lf 128104984289447) (lf 5839118407) (lf 131407411962027)) (node (node (lf 5570207763) (lf 3187075) (lf 5570207763) (lf 5570207763)) (lf 7449600047) (lf 5436465227) (lf 1144046262788145326)) (node (node (lf 119309428007061) (lf 14630469639) (lf 119309428007061) (lf 119309428007061)) (lf 3422871575) (lf 1108007568621101206) (lf 17181941948)) (node (node (lf 2214830105) (lf 116560312827956) (lf 2214830105) (lf 2214830105)) (lf 1135011022429847708) (lf 778273) (lf 3522835))) (node (node (node (lf 9739988966106397196292) (lf 3424597) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 10994520702001000833058) (lf 14027366537) (lf 13429788191944845393964)) (node (node (lf 46731190542357) (lf 1089543) (lf 46731190542357) (lf 46731190542357)) (lf 62125695672361) (lf 14966972615) (lf 141303419347177)) (node (node (lf 120409073885339) (lf 11274616849) (lf 120409073885339) (lf 120409073885339)) (lf 94902964506261946789871642) (lf 6107586635) (lf 140204310388927)) (node (node (lf 15235063971) (lf 138550948364346) (lf 15235063971) (lf 15235063971)) (lf 69823216705567) (lf 128108474425541) (lf 3195163))) (node (node (node (lf 1679533) (lf 3359079) (lf 1679533) (lf 1679533)) (lf 1417261) (lf 12175256455500821782594) (lf 139104127590605)) (node (node (lf 7822122132367603810436) (lf 14362001413) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3557187603) (lf 5839151171) (lf 2023603)) (node (node (lf 10805813403) (lf 16107044881) (lf 10805813403) (lf 10805813403)) (lf 855787295844221098) (lf 1024085) (lf 3162371)) (node (node (lf 125905692565667) (lf 139652339056726) (lf 125905692565667) (lf 125905692565667)) (lf 1441185969645944864) (lf 6644359207) (lf 3195179)))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 1335429) (lf 1335429)) (node (lf 95668787273862) (lf 139654620758136) (lf 95668787273862) (lf 95668787273862)) (lf 15369543875) (lf 61030076801067)) (node (node (lf 139273) (lf 3391859) (lf 139273) (lf 139273)) (lf 15906349229) (lf 7315529805) (lf 8523735119)) (node (node (lf 963857191810515078) (lf 10200743943) (lf 963857191810515078) (lf 963857191810515078)) (lf 101716973740197) (lf 1540282755446358086) (lf 141303956054201)) (node (node (lf 12819112095) (lf 98967321215016) (lf 12819112095) (lf 12819112095)) (lf 68723570810909) (lf 69825364418639) (lf 3244301))) (node (node (node (lf 1351813) (lf 3211591) (lf 1351813) (lf 1351813)) (lf 101716168319113) (lf 14430101703) (lf 1071986469458690218)) (node (node (lf 82814444134824463330082835) (lf 3416479) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16040468655) (lf 5302214727) (lf 62129856716849)) (node (node (lf 7969822186296669536392) (lf 15704342535) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 170427658059798) (lf 136903762043093) (lf 69826438225983)) (node (node (lf 88521290481808) (lf 128654940913716) (lf 88521290481808) (lf 88521290481808)) (lf 4228341807) (lf 876643) (lf 3277077))) (node (node (node (lf 237585) (lf 3408215) (lf 237585) (lf 237585)) (lf 129204361732267) (lf 15638143185) (lf 132507057873101)) (node (node (lf 83418980732527781374738436) (lf 1089553) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 97318524526761) (lf 1712209) (lf 141303419117745)) (node (node (lf 120409073868947) (lf 12482723857) (lf 120409073868947) (lf 120409073868947)) (lf 11584825526706189451290) (lf 14899962058) (lf 1153061708850118846)) (node (node (lf 12013887651) (lf 15302557780) (lf 12013887651) (lf 12013887651)) (lf 140200551866527) (lf 125909316706469) (lf 3457315))) (node (node (node (lf 647185) (lf 3506535) (lf 647185) (lf 647185)) (lf 7315234859) (lf 120410282221763) (lf 8855504637150434525356)) (node (node (lf 1237015) (lf 1867781) (lf 1237015) (lf 1237015)) (lf 3959840803) (lf 102157552558725185994768402) (lf 16712130775)) (node (node (lf 12684894365) (lf 16912449553) (lf 12684894365) (lf 12684894365)) (lf 855786745484361882) (lf 8389304397) (lf 3227907)) (node (node (lf 125906229469349) (lf 136354072559706) (lf 125906229469349) (lf 125906229469349)) (lf 4765294659) (lf 196819158614054) (lf 3326251)))) (node (node (node (node (lf 1597575) (lf 3178813) (lf 1597575) (lf 1597575)) (lf 10920688686960707141640) (lf 14295867589) (lf 13355938164705535279146)) (node (node (lf 1187977) (lf 3252619) (lf 1187977) (lf 1187977)) (lf 3288719399) (lf 14027432139) (lf 132507192090799)) (node (node (lf 1261021641035644936) (lf 12080021511) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 103916265447573) (lf 12617996332616565440534) (lf 1121531562716496056)) (node (node (lf 14966579355) (lf 119858042454056) (lf 14966579355) (lf 14966579355)) (lf 139100906021045) (lf 140202699612367) (lf 3162383))) (node (node (node (lf 188423) (lf 3244363) (lf 188423) (lf 188423)) (lf 8560081976655523119240) (lf 15637995717) (lf 1941613)) (node (node (lf 10403111059) (lf 3359103) (lf 10403111059) (lf 10403111059)) (lf 12819226791) (lf 100949364644900102929465414) (lf 13577312605488510795824)) (node (node (lf 50031738724379) (lf 16643981319) (lf 50031738724379) (lf 50031738724379)) (lf 136901614280873) (lf 136903762043033) (lf 1720444884026638398)) (node (node (lf 6644080675) (lf 139650057355316) (lf 6644080675) (lf 6644080675)) (lf 516127) (lf 7181459491) (lf 3277079))) (node (node (node (lf 1286289) (lf 3539287) (lf 1286289) (lf 1286289)) (lf 102816082649251) (lf 1044949476048404616) (lf 130307900350637)) (node (node (lf 117108257235091) (lf 11274616837) (lf 117108257235091) (lf 117108257235091)) (lf 797232803100295312) (lf 16174948559) (lf 9445818464107209818288)) (node (node (lf 2214830107) (lf 14362001425) (lf 2214830107) (lf 2214830107)) (lf 105016045559963) (lf 122060489179290) (lf 141304359002361)) (node (node (lf 29139809902627) (lf 138552693194836) (lf 29139809902627) (lf 29139809902627)) (lf 1144019321196232862) (lf 130307497435301) (lf 3309861))) (node (node (node (lf 9961593105864873607174) (lf 3441003) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4094009381) (lf 129206509461699) (lf 7584211051)) (node (node (lf 47830836387863) (lf 16107044869) (lf 47830836387863) (lf 47830836387863)) (lf 12148170899) (lf 1531270608053633044) (lf 3080313)) (node (node (lf 2214846491) (lf 92369177608216) (lf 2214846491) (lf 2214846491)) (lf 4094124061) (lf 6376087639) (lf 3416479)) (node (node (lf 8412526037914533249156) (lf 16107995248) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 6644359235) (lf 16175145189) (lf 3375413)))) (node (node (node (node (lf 873787397950718084) (lf 3408193) (lf 873787397950718084) (lf 873787397950718084)) (lf 1333091880732491784) (lf 8412670172895966150788) (lf 130307900334283)) (node (node (lf 1204243) (lf 3449251) (lf 1204243) (lf 1204243)) (lf 4228243499) (lf 15906513101) (lf 140203773485231)) (node (node (lf 101715094462613) (lf 14227767303) (lf 101715094462613) (lf 101715094462613)) (lf 828761849185206420) (lf 135804653068439) (lf 208915598770236)) (node (node (lf 1318945) (lf 136350717116456) (lf 1318945) (lf 1318945)) (lf 139100905971869) (lf 1004422578034032798) (lf 3293455))) (node (node (node (lf 1237127) (lf 3211601) (lf 1237127) (lf 1237127)) (lf 1400875) (lf 15638143175) (lf 68726792478797)) (node (node (lf 1220629) (lf 3473791) (lf 1220629) (lf 1220629)) (lf 1450033) (lf 16040730831) (lf 141303419363565)) (node (node (lf 102815008792731) (lf 17046683655) (lf 102815008792731) (lf 102815008792731)) (lf 136351858458792) (lf 16711884953) (lf 141304358953151)) (node (node (lf 87650737709102135901454371) (lf 15302344762) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4228341807) (lf 15772442819) (lf 3473689))) (node (node (node (lf 1417349) (lf 3440993) (lf 1417349) (lf 1417349)) (lf 837765199746654370) (lf 1663051) (lf 132507057823949)) (node (node (lf 117108525703317) (lf 12482723845) (lf 117108525703317) (lf 117108525703317)) (lf 1466419) (lf 6107603027) (lf 811059)) (node (node (lf 4093911069) (lf 1867793) (lf 4093911069) (lf 4093911069)) (lf 105015911276715) (lf 745501) (lf 141304291885304)) (node (node (lf 95119098552483) (lf 128657222615126) (lf 95119098552483) (lf 95119098552483)) (lf 4228259873) (lf 1062975421309026468) (lf 3424553))) (node (node (node (lf 1302663) (lf 3342701) (lf 1302663) (lf 1302663)) (lf 11611234469) (lf 1053955576194228418) (lf 7584210991)) (node (node (lf 5838725143) (lf 16912449541) (lf 5838725143) (lf 5838725143)) (lf 1482805) (lf 14497259668) (lf 3080313)) (node (node (lf 2080595991) (lf 117657945423896) (lf 2080595991) (lf 2080595991)) (lf 68723570860085) (lf 6376054863) (lf 3547567)) (node (node (lf 2751782947) (lf 131957099724906) (lf 2751782947) (lf 2751782947)) (lf 13624729795) (lf 15638241449) (lf 3506485))))))
set_option maxRecDepth 524288 in
private def p2465319 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c6447785fd0436235a5a0c53d16812d563498a7c95c31dec46985370dde1c543bd88d30fbe236c35bc027004a0cec46b82e1060e1fe43bb87dd04350ca631b86b6842f23ec5aa877b11a614fc19487df11b6009c01282e1060e1fdc3fc87810eee22dc3ee881f16e2240c37682170e2e2d9446b43298fbe236c3bd88d3004e009419d88d705c20c1c3fc87770fba207c10b89030772080c5704217804e008c3ad88f70596085c194875716ae0f8a5b8c58116d92d5647d88e70ef6234c29b87df11b603bc013802505c20c1c3fb8781116e2d525b7c3b907c52d5637785270aea2db448187570b262d5447f4b6d87721cd210dc0270046086a5b5ca9d0a1d2d6644f8850949722e442647df8fbe1dec469833916b2292c4818b638dda14fc38a4b598fbe2dac3bd88d30672292c48187570dda23fc38b853d16b1292e3bd88d307722d8c5b38a4a96d31e0445b8b3e96c714f4525c8e315ea292c59f421b8406086a3efc8e70dde1dec46983390a6e1c543ef89030eae2da45ac88fe8fbf239c377877b11a60ce429b87150e2e009c0118b6307721d7447b8b6511ae0b2c10f87db0fbe1e043bc88b710421cd42d383e896d717ec4774b698a6e2d9e07084fe96cb17f44774b638e5a1d842fa88ee96c3180c3b04b5f8dca2d760f785f90bb51f061cf839d0f812d6e2dc86ea96af0e1c47f4b53804e0094562c2e115892d3e0f785f9162f16e432585da8f83198c034477b8ef61f0258ac3b9162d1f0647d802500461bec451877d0f822d3a3d0c0770eea1e8257cc73707d21abe35785aa8ef703e43bd47e186fe0d2a3dfc6e90c5d1dee47386ef16a61dec29788e30f7e0eac1dc87e0959b1b8427b47bf8a5e1efa3f0c9030ab22b34475477b91ce2d4c3bd47bf91c6009401181ab02361ef43bc882107ca159c1b8872711fd1dee01280230fc21dec3df8b4e8fc31bbc38887e1162a2be25a9c8e70dde03bc5a989030eae23fc5ab8a8916b3159c4714b578b262d562ae88ea96a70ee4473853311ce1bbc012802316a6240c3ab875b11fe23dc0d5811b0f7a1de441083e907ca0b2c1c388d7161e236a5a9c8e701de1bbc01280230356046c3dc8781116e149c5a8c5750e692d3e0d5811a969b053c1b74b4b8cbe01a23f1c77f0fc52d2644f87de968f1a3c3984b458b0a1cda5a1c41b0bb12cae3318b2a9437286c3fd4b4195ea238a59fc5810e692cf63988b3b956a217259ccb2f0f752cde15b808a9497292c45b4b35965e207a599c7c10efa2cc645186fa895b16142d584ad0e612be601380230c0e2be2597c8af0ff12cb65638730962b1bbc2998b14965719940344b2990ca1f02593c6ef15112c9630087108be71a142f94b23882e13ea590c803163f22e440e4b15962a1c4258ec77911391f1645387c496370dc41f24b19913a227c4104b178cf61cca58ac6070406235a589c82116231de444e86f8961f181c55f4b0d86e21c9a585c2f306d12c2603b813b0f321f1e45487c6960f16045804b0588f61552581c67b0e612c0637d8ab70e692bfe3c088b70e692bf61cb836895f70c642ef4af98436235a57bc8b70f02220c35a4af580520094579c4dd09ed2bc63bd87e095df164423c855695db19a40344aeb8f0222dc3984ae9915e22b2573c52f0e2d2b96297871495c714cc3884ae1804e0094170830706562b7e51b87f695bb1ddc4344adb8af61cd256cc5750a4d2b5e2ca852a946728cc4014ad595220c0a569c78115a322dc3994acf8f321a4403b48018efe2002566c5930ea12b2e3bb8ac991361bea563cab70df52b1637e889b115e1fe41834ac390ca1ffa560c8af10892afe19b8716957b1a3c3994abb8cf62ae637f8733156f226455ac8b9116d2ace2f58ab195162262557c89d113e221a556c5930a552aae1a4880f8f02203a554c027004a0c1a551c7e10ef62a8a553c42115252a9620d845c9547228437e4aa18a721c4254fc4270a1e12d42f54a9d90a22a6e44f88bc90631e6c44b8830953316bc371458989ca162454bc4270a1d2a5621085ea952714b42944a918dfa29ae53587f8951f1f2c3f5c8810fd52a36171837f06052a2e45c8866951314bc293411385c222dc45e87810ef21fdc40e8807060a0f94089832c950f0a541234a858bba176c250866100d129fe2648a7e9507097431a4a81915621ce45c887294ff0aec0454a7d8dda1d6c3a64a7b89360a0c0344a798936155253bc21914eb219c45c87da94e7126c3914a7186b61542537c5bd0dd529b634c87590e9929ae457889a94d303fc07e8a2294cf0cac2f68a659012298e445886c94c30c0c52fc1d50bbd297637883cf0b3a1d5252dc0bf060d29661b48a57833a154252ac14f0aa1294e07c832c94a3080c1954a4f86d21b9c3a74a4d8eee1fe41824a4b8f02210a524c39b145d291e3178635051e126c0344a458f321db602a876d0f19290e33b85ec94831d9c0054a3f8b7e11ec3194a3d801601543b388a70f1528ee37e832b1473226451bc8b9100528d64268a338f0228c644c86f6945f196c32c8068945b11e4515c5970a9d28a61e18732944f0e1c38f4a25885611d42024a23840e0824510c00b00ee1dac4548798943f1e6403b4a1d817e02f250dc7791161286637186f9111a22e444c4a1787fa0fec3164a1583de1772509c02d016605a40a8807900d1) (q (ReplayFast.packedGroup 6 0x2732444c889111621823b5c76b00151efe3df83669a130a6414b832a9a0f02fc1824d058dc22f8a415c8a91055340e3038d018a7e1c6267fc6070e2533f6059816901d533ee0e181f899f3072c0e4836699ef012c29f813099eb03e44be4cf3953a2f8a678c21b0e3d22b645788ad0e3d33be10385b30bd933b612e836699d715d45964ce9885a14a2673c2f306cd30563778c1499cb1bbc38b4ce3881e1762636c2fb18d93386216852299bf164c3aa4cdb8dde336a66ec5fd0e2530a61b8871e90cf30a44334cdb8c0e305266cc6070e2d335e2d789d099ab13944e64cd38d6a1c7c574888499a310642ec4ccf86de0d9c0b58a46969701dc3cb87828cdb19845a5466b8cd6019c3364ccd85d20f0c1a54ccb80ca018c3374b1f8e4e2a262a8854f051e05ac539806887ab06640ce8a8887a70f5404283d2909b06ac5f183e5163e2132254c57f0b5612a42874cc980ca019c1d04cc786f22702662c2e919870eb41954cc18c062f7265fc39f0e4d32f644786e294cf080c2d78a669977078c2ed4cb9935632de2ac89a6996b080c64985ea996706542a84cb18eb62c92657c65d0e452cde0208b36995b1a6c1e6874e99570b4c34d86d8995300b40188500964b1bbc2998b24994f17d42f04ca58a5e13fa651c93901152ff637686f113c52e665cc8bfd17c51e5e453879699430fec23f4c9f8a7227ba64ec02d02e22caa64dc6e317fa143a3e0c8f10f8226b264cc02d0062140a64bc7650e9932561718302992729941954c8b8eae322a45cc6ed0eb61c4245bc8b9116e2dc2648c2cb0d75323e10185f0991b1bb44ba4c8b8dda1d325cfc8d1121a2e7a62dc53918b5211e44f88468f7b227c3de4c8987ca2c841964c878c56155a642c5af0d0a2f12641ca33066132064588c7f900e0cb2406c827101931f6315836e98f70ee44ba4c7980f2015c63bc0bb02a131d61c3830498e719d43174c7191a224345cf86ea98df1bdc44ec89d113e22f43ef4c6d816e0da2635c67712c931a6531885298cf2adc3984c6585fa1baa631c57b1805208e62b882298c31a144b24a9b8dc61cc454d889098bf0ee45c74c5d85e62d6a428c89f10a2143a62dc5fb15492c5637b889d113e22f458a4aa5813a025c5524c5985961ae262bc88b11113156378852298a70bdc3754c518bee2d0a627c65d013a026c3ae85f50db52b0e2bd8b2c90db1bfc450888b10da2f12424c84915860c12626c6f10e99312e1d58aba989301dc3cc88a905921e3402a4c4781f22f8c1dc81270659311636f832a98870cb4534832a8f371e6c03b4ab395661bda620c2cb129130fe2878853111621b42f54c3d8cba2f42431c86510c52a065408612987707bc1a14c3981de0cb261bc62908fd30d631b85da98671d143164c3194962172617c07d00f2168a572c6ef15c930b660485f098571b7c2f64c299172220a613c67b1659309633b85af0bd52a0e2e08a8298470b841814c2187561d3a60fc0db0641307619f80e10685306e5ff86ea90d70ee439b46278c4e0dba3bcc86b0ef2306645e8730982f1a9c3164831885220c403b4c158a661c5a609c0c9060d2b7610186e30bda2b744474c118406303e1dc8b6d181b0cac605c8bd100f227c4034c09917a301e44f886a980b15d4601c6fb0f0322643c088b716d930061b9834a824f2154432880a8247049c09180bc911b1e0444686e297ff006400d85c297fb213c457888e97f7080c5fcc2cb04392fde525889897df2fbc44c4bf589ba2f8a5f9c2e106092fc651a851097df03e43c0884d0a212f9e5f3830497db0e5c1e84beb85961ad25f4cadf06592f9e52587f697cb19e43984be381f214425f0c58117a92f7e1b8872897bb0cdc389478b80aa119c41a878a97b7137450c4bd98eae1c9a5ebc6fb11321e0445b8bd58d0a1cc25e9c3b315b52f463ac8724955b1bc45564bcf87662f360d583e497971d643914bc995220c2a5e3c5c30dd5209646183e50eff1dfc4124bc5840617b25e1c6850bd52f061b880bf062e0c2c4a64bbf8cf22ef62c0873097771e044468b9897730eb45dbc2e914a12ed634285ec97670cac10a83e2976303e45d64baf89ce1da25d6c1ab02292eae07c8ba9875a0cb25d3c6370e512e962b38954974713842718a3c94731bf451c832c97431bfc44e8779075a20841f24ad18f021a141dc8ad0973f0bd417b801e9007200c45c87b8973b1bb43754b9b8eba1c8a5ccc2e90dc52e5e3ab8722948b1c841b340c5834e031408a476b91521daa3f7ca4500ed1dd63f784670eea20e25cac27704e20faa5c9c0f9065d2e461db80ff171f0b841964b8d8c32184c245846697171a143ef4b89834a0edc1f44b87866e08f25c2c0c506092bce0648af2970706ac2d54b8186e60f925bfc3970e4d2df6171837306052dee3c58054948315d42bd8a4096f3007423f4b778dee25b2520c54f12b91da63b48a4096eb03241824acb959622b241ac8a710690e961fd8499083d0e8e1d2806307452dce05c810a96cb127c24e85d88877149c21d852a96af103c2ee47f98ff2238a5a0c20b0471211627b8acb10892b861e18b3e8ff31bec57a8ac111351f7e1dc87328efb0ce438a477786721c4a35bc7210bb5086e55a88aa842f23ec10b87df11b61dec4698027004a2b8447386b705c20c1c3fc87ff0eee1df43ee88491682) (ReplayFast.packedGroup 6 0x2f34182834b069232541f18137027206d40ed82c1019e1ea43f287690b6a09226e7c63d16f5373620a84049b9718f43b64dc98e621b7437d88991496178c2874dc785c6365c40884e51b0227ba6e2cd7d133226b44fe8dc385c637066a588bd11861e64403877f07660dcc5d98c949b7f16bc4fa4dbd8d0a27d26ddc6f907662da65b488989b73033c3b887ae9b6f0ba43d24db58f5a1e3a6d9c49516f536c604a80910b5536be17088109b5b27742bb89e892bb257400b8013002a21026d5c3731b530b2c4644d9b9b36273a6d3c029001620b26d2c55913b5368e17188109b431bb43a84d9f8ede1f226cec5591355366e2ac89e89b331ed43cd4d979176352a6cac8111175364e2b28b7a9b231dbc41b4d8f935615dc4d44d8d939a15dc4e54d8b937215644de4d8993b2361e2ac89f29b0b1f1c50f4d8389ca14426c0c6fb113235fe55a8d4a9afb35f42bd858113b535f64f3857713e535ee174832a9af3093c3184d778aba27ba6bac59b0b3a005a25ec4bd098e116a6b9c25d199d35c626984d10fdd35be22184490da935b607c85149ad7065c0a94d698aba27ca6b3c66d00d210742ef4d65856a0ae40e94d6384ba346c3174d619a3618b26afc089098618d4485825e9abb131c26184049ab701fc041859e9ab3010c01f85289aaf066c0864d55898e10ca5dac5af1769354e2ae89ea9aa328145058d4f8cee18426a6c19702a134ae69589f69a970f0c39a4d49810a1a9a6a3c4cb0d4e351604285a29a8717046a0c2f50dd534fe041807f0b4534f636186c70c5934ee2df86ea9a73049c1974d37881a115269ac19b021d34ce17a86eb038e0c6a698c31d06460bd40fa4d2b8c7227d2694c1510aa933ee006800f05f932f62ae89e8943703e44c0494184fa18ba492c3fb08222492490c01905ee248249eca1b0e3d24e60328150926b00bc01683229263080c496c8110bde24a6285832e924b18b4485867291db070c476492181b6247618f831d051607d248cc3ad07c524562dc8415122311ec202490d8bf61c5a485c62d050618d2480c1ab07d523b613f81f291930ba41d682030656231659083e2915f080c10e8be3008d007e47c801e913f23a444f489791ca225a44ac9011129224e47e889291232414448488b91ea222a440c8dd110121ee46a887a90cb23c4432485b91b2216a42ac8e110a92106476884081172344045483b91a220ea413c8cf104d00f6015803c8067231c019481b8042206a454c02f19f5229e1548d28809b00ac0264047811e011a024c08f0091011e01a8046809300d4024408b9192022a00bc0170115005600a808a8027004c045401f926a007a44fc925003d225e490801e912b24f400f48939272007a448c941003d222e498801e9103246400f487b9222007a432c92d003d216e48a801e90ab247400f48419252007a41dc90d003d209e485801e8103020400f407f80fe007a021c043003d0106020801e807b00f400f40338066007a40dc8c5003d020e041801e807f00fc00f405590360152005c81b00151f6640d87d88f13206c3c447b190361ec203bc85b00ed1e4644087908ee722043b9477191021dc2277c89709dd1dbe44b876e8fab225c3ea47b5912e1ed23d6c8970f591e1e44b8786902b22a443d47e791521f9a3e9c8a90fa51eae45487aa8fcb229c3f247a5913e1e92057c89f015d20464578cbc8f3f22bc3cf47cf915e20423cec8270f391f3641388148f87209c3e144b790ca12da3cac8650f291e9e4328854837f222c0df46e3912a1b8a3d2c8910dc51e8e44986e289df210427744b7907612da0dfc7cf037d1e7e3e681be815f1e8c057479d8f4e02ba3cac7a5015d01de3cf80768f231e7403b40558f2a01523c7c78f00a91dce3c8805480171dcc00547718ee2002a3b7c76f001529a601b8a68944700e45114c1b8176306a68fc0271a55340e2dc8d1e8f8319743e045f38b5e17ca67bc33b1a052bf619d8cf688530bcc57e4101806e0402166c0930599033e01280ce81a3009406841dd804e0772204c03b085100a60148408808f008c02344d5812a1352024c0230091033601280cc982b17ec60a4cfb84fe33ea1eac6ef07a934a604d8d2896e700fc5b94433808610ca26dc09d09b5039601680e481d300b407440e7805a039a075c02d01d50b5e04d82d685b7026c16d42dd81360b720d7c099035d013601e804c950f09a45434a7f808629fa085c03f0215043601f810c841f0104107410f807e043a076c02d01d90b6604d82d8835b02640d6420d80820832108c0410421107e018841e83f300bc0fc41f5805e07d20fbc02f03ed07ce01781f299fb00b467e4ca1893232821d2c031074934be2fe87169a5b07840f582609a5716c42d98767801607743b388a70fa134a613e82d89a4f019c1d44d258af62c0254cc4790a9d223e457888f1531348e23c862c915b11e42664879911621e243ac8ad0df51fee31185548f33227c3fd478d915e21d2345c6ed0e9d0e3e2b6868b00ee1e64454878d071e190431f80549a4310642f04d1f8caa18b424c85d8915b22b444d4d1d832e0da268dc64f0ca201a268cc25506cd1e5e3cb80769a2f19ec35c4d15850609821c7c71f071e0e342b58054854b0a9c152832a9a270f2c688c5870e69343e0b183048f27015442d87929a1b18e438f4d0b8aba))) (q (ReplayFast.packedGroup 6 0x22f43cc8df31bb20b8c55488c30efe22ec3e78b1d07660dcc72883e306960d2464a8305058206d406186f7027624dc72fc7c90f961dbc3f585b50491396e06184f691eb397c72d8e09068a352c2ba8e6111ea1c8a730c05700b20e8439348f591ea2a22547c13b151e092247ac8f10ca6197447a867911f1397e72f8a29117a1e645be4e5f9452396c72f85850b0e0ecc45e87991bb2150c73088c30efe0dcc1f283e301220b2c6c2892b0cba24ca730c8bd0f32376445d87cf03b6075c17185430e4a0dc4182834b0692030c09d87cb0fd6230c3bf88bd180e0f8c1608215176a092272fce5b1c121cc272ec53308b916d627085b50f49396e4a488d91c760dea72cc0c9179a395e59a83049cab28bc725c5c104a618ba1bdc3b30e6a230c3bf88bb0f9e22f43cc83730766235c4a38543192a39441bd8e4a9ca713742884e5186e6393e0d283e486f70dec171826b07660d22726c0f912ed392e45e87991bb222ec3e782e307660dcc1a583050146392609d8e478f9615943b94e3389ba1e926ecc2e306fa032e06583049b0b230c3bf88bb0f9e22f43cc82e307660dcc1a58349060a0f8c051813b052a361258fc1bf1c662c7c6ec8a109c8b005c00980409c8716cc408448b8c26122c30c4dd9941a26842a18dd88fcf1f1c3f38249069e028c09d4e378b72195c2ef4dd992de24ec1d98dd70e661cd425a85871c812c7e1a28b1f120a25d44ec87270e462a2414789fd0ca638dc1d04b1f963e27544c9891f12a637642c385851c831be444d88a5165e1f3c3bf8e3985c60ecc1b98e38963f1c9c391828f19320d1471f8d4b0aea2c7c2a8854f00b601f4509850312c2194c6504e3f8a86375a71ec5751a9538ce0df85431c66275c5088e3d0b0227947038dd713f617d47128a089c7b352c6ebc8c30efe22ec3e788bd0f320b8c1d983731bad38ce1a28e3312ea38bc4ec4e339c6625544728dd91c7715d45444b0985422c2271cc30506960f8c5e683e50146055c16080cf0f5a1e6a544c72715121c8a6ecc2e30a860ecc1b98dd90e6937560518dd49c670d147198e2e9c6f05ac0b885550a0638d62618ca09c671c9c391828f068a015c1d04e319c3a0d2a717c7270e460a3c64c8b1f07ee05c40348a730aaa02cc6a643f78a7213fa0dfc1bf07ee32e2716c68d0e6538ae2d7888c9c3b1f344614e17880e13da1fbc1bf07ee3622708c6ef0a6e1c442fa8dab14150fde0df83f71c2238746c0857b0b0e16144e688eb124e256c4f889e90df6226c44c8b2f156a385c50f8df31c5315a42b2876c9be70b8c6f94e278dde14dc38885f513da389633d8a289c2f0f14399868d1c2d2e8e0eb81db1745388e3778e218bf61c4270ece1d13aa387e2ac89ee9c3b370c2bd89e91c3717ec70cc6ef15c5385e6ef89ea9c2b138427187689c2715644cb4e11932e15644c94e0f8aea03bc5934dd38d0a1cca0dfcdd3037e263c4d5857b1c1b0ecc6eecddd0e69382e1e18bb69c1322f44618799100e1dfc1d9837307c6325410a8d7a9c0b09243f587ae837f06fc4cc8dd3037e38146e14e078a5e1bbc3884e058af627a26e9c1bf13f9371633b8bea837f374c6e281bf0af627c44f78ddf13d6380e37d8899156a38063428a28837f374c6e28a0f120624fc4b989a3142227cc4db8ddf0af215f450286f9113606fc4504dff8b6a37f62758810837f298c17185af102213b42758dfb0bda1a243cd876f048a075c0df4dfb840207fc5104dd39b8a0fdc6e98a0f136e0b8c37c889b165e106c2968501017e37e61b983049ba737146e98d811419374e6e98d4b117a230c3cc8c07163a1dfc37d83730766267c6ef8a0107c6325410a8bb49bef07542f04df58bba176414681f29be70dec6f8c1db060537161fb8dc513e226d44d08a110af6370a6f7c2cb1201379e53188bf1451371629786ef0e2213ec2e8872287ef37141fb8de71bdb275c6f5c55913e1374e4d989ab1ba6377c4d74de79b12379c6d2cda51395379e65c8ddf1afa379c17189cd13d637a626e8a9a9bcf0b8c6ef8d7d09ca2a6c6e1899a9b2f2a7439843f79b8a35f46cb83f7136a26846e18a109bcb044c59f4de38efe230a1fbc3f713ce27cc4db82e309ca0dcc6ef8a050b5e22343fb83050a72106c05f85009bc328146efc6530e450fde1fb898f13520ecc59f8ddd917a201c5db4ddb8bea176a6e0c2cb07c50fde1718d7d07ee37044ca43f785c613c41fb83b306e62cfc6ecc8bd1176230c3cc87cf0efe375e182834b179a0f940ab80a302ee375609d80cf0f5a1f226dcc3c306590fde17184f109ca36e446b891307660dcc59f88bd1176230c3cc8b590f4a1f3c3bf850f06920d2c5e683f7037a04dc09c87690f52033c1824a9b8b5e1a1454d4db989ca0b8c27883b306e62cfc45e88bb11861e645ac87a50f9e1dfc64a83050a1e14441a58bcd004e075c050803b07ee04dc6dc4dc98f52033a6cbcdc51afa365c4f889b5141a279450884e505c61bec44d889910222ad46e44d979b2e26dc4d98dbb1351374e3428ac29b2f0b8c6cb8a0f13ce27cc27286fb11362cbc40885ad16fa07542d78a050ca6106c2ef4d979afa365c6c089e29b8f1a144ef4d979afa365c6c0899e9b2f35f46e38d4b117a2c746cb8dd18df227ba6cbc8bd163a1be4461877f1b2e1f3c59782e309e223ec49b83b306e6) (q (ReplayFast.packedGroup 6 0x60c584415782ae352c2bd892712b6265c4e68acf13dd055e0ab8d4a9a1f194c394437d86fa343a0abc2e30aea055c4cf89930aa204d448988d7128e16142c383b30e660a84588881285430d441a5826d054239a20abc5850b0e3acc0ab48f5892a1db20abc5850b0e055c2a188f51d4e25aa47ac5810b0a161c47a4e658df2226451b8bb691eb23d41e18a2906e6399247ac2e30df2226451b83b311ea00dc01c833291eb1be444d8b2f11e93ad632985de9d6739040ab4b8585c60df45c24eaf885a14aa720c3b31c230b8c7084e0b847e18ba0abc953123e39044ea4005800a26dc4c78157117a201c705460f87021c7c137834882af00140ab89b70ace269c7578d4b0aea160430789a89b730ba46dc4eb187663a7a757c0051d533aa44db4ead81b205ca1a6c349069a0bc409d4eab8a763a22754c9b3131e3a9e17483c31477080c51d4e9f86f22f32713c94d0026005c00a8880800b055c0028e271ad135fe6bf88aa9c4f00140ab8e270aba265a713c00502ae0ecc2ae88eb12b63a7c37c89ef0aba256c49388eb0ada3a8c4f48e2713023a9c39a88bb15d2000a713c55d1d5222ac55a8b3f1c4e276a754c55d00053a8e2ae8e7f8ace2732731c21b0e69001673f800512e6240c2a182e302ae0dfc1d6856d1cc61fdc4008a37101e22d41a583490e3e09bc2b58ea18ee61f2c1968e9382fe02a409d4e8f85460a6410e4e85831215fc50f4e6d9522398e1bf89d913fa2fa61718e8e9557058c039ca910609001673f854302ae0ecc0028073132520fe00a885a80e7235c4a382e306fe15b40398735117a22ec3cc87cf192a0d2413581b50ad61fae3c787d58faa0772039c56d1226251c171837f0b0e161403988b111561e644078ab5060a0d2c1a4873301462c22039c581132a16142c385750ada244c46b894706fe1c7c2b580730df6267c307c6ef0a5e381c27d84ef886e148a039c2e31136226459787cf156a32541a4873304f239b2038c01511250016750854305c60dfc2b68005000622c44558799101e2ad464a8df3060a0d2c1a487330e6a075c05182a10b0e398c09d40038ada0b8c1bf871f0ad62aac0018735117a22ec46087990f9e218c5548c9506960d240eb8db10eda1e4c03840038dea0b8c1bf858100e6000c4ab86ef0a5e329472480bf149901ce10b8be91551000e2c3837f0e3e2aac2b5856d05c63a8c3b98003006e1f2c196813b100a1f3c1a540058a860b8c1bf8073116222ac3cc8b1d101e2ad45548c951be60c141a58349167e1ccc39a81d701460a842c3813b0f921f2c3d687eb019e092430787a509de001475386fb12d501ce2a182e306fe1c7c2b58aab1d263aa403940719d0a20fc3f680709d533aa45a988fa80e71cd445e88bb11821e643e78863155232541a583490eda2dec0eb8e85107e1f94038c07100e605dc124863909ab13542d54ea99d3e3a8c37d89369d433a8473bc56d12a6238c2a182e306fe39dc39a88bd11761e6440387cf065a0d2c0bf856b1d0939de48f895311c6150c17185811d463a9c4e58ae91cee25f2753c5850b0e0b8c1bf8ea3116222ac3cc880f156a0c141a583490e663a960608b089d4716142c382e306fe1c7c2b58aab0eda1e4c50f887d1d461ccc45e88bb0f321f3c742834a9d471a34341864495570b8c5554db59b6a033a750c95311c6150c4ea86f91d3f0b8c1bf889b11322cbc3e78ab50ada0d2c39a856b0b0e3a1274ec0a109d2144274dc5b90bbd3a663428a009d2f14bc29e897e8c1b1834124477b804a008c3bd81169d2b106c2f04e9385c60dfc4b5895312be3a4637d889b165e3a3e18280bf1d1b106c2814e8b8ffe2ca408b4e89883613ea743c4e901521442742c2e31be60c143b980a31d071f2c09d4e819a0e13fa3fec7fd15e2086273fc56702ad2aae6f9826f15561fda71dc60f049137761718dd9060a030c09d4b6b94c61e8a2c7c4b30a1d06fe2c78b6b168d055e0df8157136e26d44c783b31bba253446e8e3a818f031c08d4e098cf626c258fc5811ca5055e1718b1f02ae2844704898b0766384273ec4e109c61daa73dc5b90bb5391e3b7817f0f9204ea704c9a11c8e28341d9837313f639ec4f28e09167d39ee37785370e2217d46d48a089cf31fdc5978ab5167e279473bc6ef0a6e392640288bb065a1cd456cc0ef15b1391e4b7893b159f1bec44d8b2f076623d65678b7c82af2c7c0df88f505c60eb40ab898d1c230dcc72c4157875a268c7238a0f12e6240c171854306e638444f384dd02ae37646f98c95060a07540618e4913fa16b473b85db0ca616bc5024e778bea36a45054e218a7e3882724c37305c61e94409882106963944724415786e60b8c3fb8b2f146e203c40f832d069639441f283e301fa055c1628e489c2338444fe4e758fee28dc5284e7389ba279a723c97312060b8c2a186fb1136229459787cf0efe37646f98373060a030c72383ad1ca204ec1a54e71811e024c10f4e6f869604d42a84e6d85421fba567c6fb11322ad439a85850b0e1ccc0ed80271c522b3a735c135069539a67148a1e9ccf2c744094e6585c624dc4b58e650fee28dc407832d1b3202a41a54e6585c6376418280c31cc92ece44c88a5146e1dfc5d94e65926e25ac6cc8e651009366619682a51b320402732c7cf06962c241a44e638f961fac34282489cc3) (ReplayFast.packedGroup 6 0x29ac1824bf189ba2fc2569cad3115530d60ea8c349d17030c3b74025804a008c10b8aa91d16234a754c7c310ad22d63e688b484d702541354e978d061cca576c66715d939e601d80370a2539de33c87329cbf1e5c5f4c783008d2ece6f18734800b2ecc0028e5f17d139b62f586dd0a1d397e2b389a71cab39844d64e4f9c9e287a71fc3810ada15ac5bd4381870238ae321871e991f190438f4005976626dc4c78005136a2fa43ae89b1076638ac2ba858113521bbc2998523084219ec39988bd180e323a715c3b30e6a230c3bf898f05960fa40d283e306ea0ddc70988bf18ae22f45a4894b122e236c33d86b909a635c43b68785008e080410e4e1383560fa2150c2e9065a366405482a083ff16cc0ff85ec9be71544584850297d33aa45d9c003176627f45f48a0f0ace39844ec4ddd8ace27626ebc0bf09fd375629c88d697d3159c7364bb3800600145088be917652466165891897d32fa44fe47878f0e1e3a5f4c9a30eba282c16583731baa0dcc64a81d517d227643ae8a0b1bae281432985b9101d375e4d1837305c60c1427982cb1c56207448c4be993461d7450582cb06e62fa46eacb2f103e24625f4c37317d1124e26984930d652ece00189a3141e0b8c1b986f911362cbc5be83ad1765370e20d8d858a5a13ea5c2c0a10201296e0ea8a5a942714c427f460d8a5a13fa0dec1bd0c19055e3cc8304826f14fc4864003826e000c0ab85671325055e001813706fe055c17183b30aba284c39a8b3f0aea265459380ef065a28dc2d3881d07c9284e2788dd6800704dc0ab80030766159c2ae8e771399203e2fd85da800704dc1bf815705c613c4509857b0b0e0ecc5c2856d000622c44558799101e0c146ea834a970b15ec00188b50efe3a7a509c4f1076615746eb873491af106c280437b89ce143a163c2c70c861ad2135c0930d7105665ac8516827302546b8413782ae0b8c0ac894712260ecc1b98137132604e42ba857b0b0a16044ca86ef1c2225dc29b852701de39241968b2f0f9e20346ec8acf11861cca09cc37b1c2504de0ab8159068a04dc2ba857b0b02265c4ca852f164e154427f8193016e2c2406f8150826f13c40ac83b31226235c39a88bd1176230c3cc877f1d9a38fc4cb82e306e60ecc3e7834b027204dc1a48c0f192a0c1414e81b904d639520acc15705c600145098159127625bc4eb83b306e638444c58dc30af6161c2c2858113ca39e437785371bb236145148e490f9e2b3a3f3c53719c9060e26e850e82b30b8c3ae8b851bba0ecc1b982cb07c6208440f881d0f321f3c55a8305192a37cc1a587350e662af40ac81d7030615ec3418679124e256c3f38a1e9bbb274c61cc55913d92e162a18b85187222f445d88c30f9e1dfc75c8ddc9c4b20bc2044ddd8f320b8c4e9893311ee0ecc1b98e5107c60c1464a834b069237cc16080a303ae397c6ee4c398a860b8c61c8b030b0e0ecc1b982cb0e660f8c34186791042207c3cc87cf1be60c1464a834b0692028c0ac81d7151d30e62a182e313a624cc4b3898707660dcc39a8b3f0e662af44f086ef0a6e392459787cf1bb22b3a5c2cb851d9e38925c2ce4113a5284e17184f114262e1449d88ff13e215ec1d983730e6a22f445d88c30f321f3c3bf8c95060a37cc1a4834b1d9a0f8c0eb813702720b0472a4b8589e2055c002875d170a30e445e88bb11861e643bf8e971d730ecc752c3731b813a5e3e782e313da24cc47b83b306e60f941f18305192a0d2c1a48df303520b0405181d71cab033c3d487e50ed237fc1244c39800a055c3ae82e31caa0ecc1b982cb0e6a0f8c2ba8d7d10422c9c4038c389cab2f4c4f64b85800a055c7678b849c7312ec26d4b858eba0ecc17187350e662af42bd8587124e256c4f683731d9a3ae434188210f221e643e58b85060a030409d4a1382ae13c42a183b31426375c4b7893b09e20b8c39a8b3f157a15d42c389e50dde14bc59380ef1caa262c1968e491cf228dc3e7881d1c71395639a8587157a1ccc4b7893b0a860b8c1b98ecd1d72208440f87990f9e2e141828ea50691284e1d9854309e2284c6eb87329427055c2a184f1068a19d47638dd719321cd459f85751d2e153c2a884ff09f612641fd8b0901be035c509815100b2021c03f8e5519413b4e6a685549d932c246524ec78a8613c46eb8eb90e6a04d475ec5750aa1398629c8e889c3f3af42a74157800a055c38d875e9c0b192c2ec41579c0a055c56389d51c3e055c7028ac7133e27542a18e609c0b055c7638ec9133e27bc767896b126e13c4461877f11761f3c45e8c070f320b8c6f983b306e6394471c834b06920f8c64a830500ea04dc09c81d7042a033c5da8e049da31f941244ecf91861dfc766c3b31d970dcc5e64ec9958e055a763c1571c7f13c471f4ec58b821baa761c371174d055e0ab8d4a9d831a145014ebf9612155275ec1970aa939d624685aa961305a405980e482af055c17183450aea15ec584899f141a27bc2a8813507663ae473a4ebb82d2140a75cc2e306e62f341a58eb38f9e207a73ac57b13de16044f18575131214c473a8eb29d6f080c10e4eb3993213ec27f85510a9e02fc0b480b302a20fec24c8305010e01e41b8847f145e1ca21bec2e306f92c262bd8b091d4e265a584c5750aa204d437d889b0f9e0dcc6664acf85c60c141a583490186)))) (q (q (ReplayFast.packedGroup 6 0x23844498f4f1932239446780211ed238a416f8899146e3dc419688a50efe3d947a8801f118e061c2d38a1f07ca12d41b88ba71dfd3da67b88011001e00347a788a50efe3d4400f82c91ed20f8a7b8c00f001a00441dc89051e8e1b9c1d587550cea3d3c4508c571ea2007c3748031005e23c42ee85df0bfe18dc5f5885a9ecf1a042c287309e8f3d9c48285751e8d3d9e3748031005e3d9c31b85df11e13dbe1ac825e9ecf0044007800d1ece15a47ab4f678022003c0068f51003e3d3c4508c57114a1dfc7b382c90d763da47b6c5a907d53da6008800f001a0dd41c18c889ecf0044007800d1ed2326442088e50b263d9c26e88e89ed7227c2c988409ed30044007800d0ab23d5a7b3c011001e003447088931e9e226452585751ea2007c46788c7004216642cb8593011623a414985110a1e03fc6b88eff0966287c64c8e2911c93d960068011001e3d727b1c3790e3d1e561bf8874861b0044007800d0f2a03f4078889f11aa0c347b0c8971eb314c4654430d8f2a03c446a80a101de3d64008800f001a3d3c44d8b2f05be0174016802b0ab2159c42088950e4e0dc41828f3111ba0c340944f598022003c006879501e2235407e889f01de1b9c7ac89050ab221042c98f3d8a6a149a3cac2df0f2a3d3c44c8a37065a0044007800d1e9e228462b889b165e32644728567112a1c8c31b8011001e00341d58f51003e1b9c16f83b9075a241442a874f05e619d444086b501860f6c18247959932239427182df0022003c0068f4f113228dc1968a4b11463d644828f610a22227c2ac88410b26154409a83ad0f2a21540618f3c9ec30b7c7a78899146e0cb464c88e51eb2241437383ab0aea1d5433a8011001e003447088931ea2007c2ac85670b4a210444a8eff0c6e1ca41d68a7110a93d663968f5111c21d8a7a8c8f1001a003c0088f59112a1ba4018802f1ea13d7e1e482a50e653d767ac88949eb7096c3174f598022003c00685671eaf326444b4f4d806200b4008800f001a13747a64f55835621ea7a9c3b906553d4632e85de9e9f0044007800d11c23d2a7a6c503112d3d2e37b889295a31be456888989e9306740cb836a9e533c9c79481ac9e8f0044007800d11c2300c4494f43835638e658983e495c70174016802b026604bc08381ac91c32384299800d001e00447a1889515c61d747a38e3895c723843738ae31e8f17ec4784f45840608627a1c8e11e8324d479fc56711c924f649e830497cf13740648be717c538e6018802b00c2116471c845c9e7b0bcc46e4f3b8406216a79cc08907a1238664c88e5001a003c00888e11e6f159c44a4f358596216a792c55910812386470890511d2326447284dd0b020b7c62388d500ba0044007800d0ab221047988f251a6a043c799c1930aa13cc60d6818b1e4e1542796c4c30aa923863ab872711d2326447284dd0dce0174008800f001a3cc447083530ea234d47938f2510f603e40d58be31e5a215a792c02d005633ee29f812a91c31b9c02e8011001e003467d830d1e4a238443d4f318eae1c9c3738011001e00342ba857719161d44420835305763cbe2a8819507a13cb616f8011001e00343e1880d022a0cb406483ad191323741798854926b14bc65448e199f624d447083ad06e21b9c3ab871505be0044007800d19123cae299889e991306ac07c8c889e53063c3a84f258eae1c54016802b001a3c9429b8d3502523c9e0c881ac9e4b322c3a882bb07a206640c781289e37195c32a80689e07080c2d8832f01fa1dba772c0e1063931a62898c690bdd2886212842714412dae1ce839f00d1212637789e70e0a0b847818f1b1092263419d89a304063c8c4ec84dd13fa377c50285af0e4619745058b6b1dc93c8e20d89fc90933c6c78186ef13ce1c1442489fc9e433c1c1964f1f9c5e1c9c3918399073612840344849880e3c7c1708b0d10913c461b7836705163c4278fc41b13b13c760a385549d030e1c5978e809e373c0c4fe8f1988363c5e4ec8f158ace2842424c4dd0192212427b4f1387f210ca787c57f1ad93c1e40888049e070b8417f87070dce1b947818a111e1e0cec4d182031e0e0e1c18187f7146e0cac1d583ad139227f42ee8df503ce23b41b3836f1e2305ac1d44f038e0e1c143728f0313463c1c78889c90e4e080c170837106061fdc51b8cc29e231c143918975120a3c441cd8aed13f93c4638287269e071bbc4f387070e0a1c2419d8f029e0f07547884f0385c2263407c8f031e261eec402832d09f62764783811507ba0c12789c98d1e062cbc5868304949b0cb452688049e2317744fe4f0f8e12263478186ef13ce03e43838a111e123c1c27d89d89e1b0eb44e44f0b8dce0da41b7828107513c261708c749e0f13743fb87ff14962ca428981170842011422c4f0586d20a041b74f03817e032428089d89e030de46d44eff8d662abe55786f8853b0a740dc82469dfb2c2c1b682b31a293bee0f785da9df30ee41708c81144d3bde1968ee9076e1e5a77ac6df06053bc601d8ef09de71bbc29785229de31db47754eef90ce1ad2776c19302153bae2588189143d3ba619682a3065d3b9e2ff804b08b13b965028a438b5e290a771c4171b093b8600a8017007d3b7e273876a9dbb162c4ee4edb89be3b664478ac89daf02c40724ed58cea2cb2763c0bf00e53ae6064807294d7) (q (ReplayFast.packedGroup 6 0x2354170805d005a00ac19680ef054204aa64cc3831be12396008800f001a224c37d8899146e0b847ab82e1006223a4008800f001a224c37d889b165e32644728899146e2e44452877f1ae20cb419580fd1c86081c7924f41879a0d9a792c4dd0df6226452588cf118e0084734857f1442143a721c383060609c613883e29ae300c464c82e111d20044007800d11261bec44d88e509ba226451b8b911496233c46380211e4a03f46b88e430a1d35c637d88a50efe226c59788cf118e35c2792c2e1006223a437d889b165e2264452877f1496233c4638e531ae33a1446780210b4e38a41c18b9506051e76061879c8543067c0d6818f03160a826b5c385035238e254bc06111aa0044007800d152e225c29d800d0022003c54b8ca9112d34266d4801e952f0bfc02f805d068a0e84008800f001a2a5c37d88fd0ace2f6444a4a9786e6226c5978c95006223a41d68899146e2e4417088a50efe292c26e88cf118e00841f182711a1239a42bf8a9696771a4c3b2403180c2235429a803096370c3402f805d0022003c006836907521d5c7a542a1861a0044007800d07ca2e041b88b3a8063018446a8031020e0174015802d02563c9c293806111aa00c4083802b005a04ac0c5818f033e3d64472830d0022003c00686f10dde241444983b905421bec42a88a506d21dfc58d408b8a621402018c06111aa0044007800d1ec200c448283b900c2235417088cf118e00440078021001a022c29b88930df622644528ab5146e1dfc68987350e662af42d382a507ca28e650f83831c51022e006800f002200c448283b900ba06b403088d505c200b4015812b01de0cb4403880d117a22943998f4b120a0c34008800f001a1bbc342888b16b623c2018c06111aa022c0068011001e1bc4170830d0dd616b401885370a62224c47286fb1e8e3d32018c031005a140451c88e499630da4571c757075128e60068011001e022c2c98f24811728e4378805d035a2b8c1b8808b19622f6447e4cb180c22354170802d00561bec44c8a37065a03bc29a812a95c728e4378805d035a018446a82e105fe231c008800f0042003465883ab076a0edc6b587510eaa224c3ac8675003e1be444d88a1165e315c18183050a6a2b8c654833f11ca084c06580c31ae21ad435c8279027135c637c88a310c6228453188cf118e00841ef82c91ae239a468f85ab1e6b12c42f54cb18a0e018446a82e1119e00b40158011001e00840068cb1065a03bc09585370a62224c47286fb11362294597877f06060c141f283e304e202840d28e290f660402658c011001e0034403880d104222941f18f4b0022003c006853719622b8c00f833b1e6928e6378805d035a018446a82ff00be0044007800d112a0ea40458a390a623cfa51cc06111aa0b84016802b0022003c006812b01de3d0451c889281170c3402f8011001e00341d583ad10aa0d9c04587549eff096c31a4f7d85760f627bdc25b079a0dba7bcc38707720b8445e88c30f32201c3bf8303065608547b24f758d221ce27b2c38707c53d5e1da82090655032e1c280ca97030eb45c0408b856a022c34e8260986f141c170830d0022003c00680ef021e064c1968199075a2cee1b48854831b063408744c787520da2030c011001e0034263889305fe04441a082e1005600bc0d586fb1132229451b877f00c20cac1f481fb057e3d92030c00d001e00441d68855077224141db83b50756131c44982e1061a233c463802100c232644728f751d7215642b28569113e0dc41c188410eda1bc42c98367143e153c3aa84a5186d24d62bb8be2898f003400780111eba0034008800f1eae227c299800d0022003c7ab889f126a23946b582e11ef639641c283830eae24143ae801f0dde06ac7bc80ef01ea233c4638011001e008400685591c5221042948527098e15d42ca808b052635c450f85ab16761a027bdc00d0022003c7ab889f1ad624d447282e1161a39626b5c6ef061a0174008800f001a0eac1d683b910aa24143ab874f0ea2164c2cd859d1ad6022c15a836e9ef30034008800f1eae227c49a88e5019206ac17081150f761ee45978a37060a0cb41b883b917b224127abc011001e00347ba8f569eef098430e87229eeb03e40d582e1119e008406484dd022a1eec3dc8b2f146e292c182832d1dd2394c28985650ad20e0c7784f738e2a1c442fe833c87970f2c19681870e6938ae1c68e2a9ee30f2c07a832c97ef1bec5fb85129ed700c401785f90bc120663b9881885430f0c46788c700421bec44d88990f9e2ad451b8b3f078e1ccc55e82a09ed3202c3d38be29ecb08cc79d4e439c8628827a8c0ff0a213d3e2cc854e9e9b223444c4f478022003c00684df09ba3daa761c37110e9394633b85af15b934461d585750ea92d161d88e50878f0f1c68846818d022d120afc3e902be0f8a644c16511c305841f2430d9ed20b7c008800f001a3d3c44c8a371ee20cb4077832b1e8e3d4400f86e7118e0084186820911c204e407f80f5113e3cf446a48e19ee20044007800d1e9e22943bf81a907ca0ddc1c28c88861b3dc4008800f001a3d3c452877f1142315c7b28f51003e0c3435d8ec307c50c367a788a310c6326447288cf00423da471487b3113228dc16f8f71065a292c18688c71a1223842d581a50356287c0808f4d152d2386008800f001a) (ReplayFast.packedGroup 6 0x2dbc73089549f5b16842934b6f96de25827d0c3fd083d2dbe7d08b6f12d21d747d14fab92a23ea60a7855496df2dbc7d14fa7842208da5b7c6e51f4217ec38b85b912ca16b404e80970eae25d47d389490596117422d85cb08421ca45e1837110e21dfc5b74fa78b7a026c04b807b00f201f419b833b0422389c4a283b905c208dc72c85cd17bd3e966038bc49f47159c4b84fa18dca1c447d0897112c2171c27d8ba49f431b9439187110b8a25827cfc4e51b2a23627cec3c90d061cda7cdc133026202c40874f998ab23e5e2a7895c854f0a9c5104f9588b63c4c22e4f938caa104c31684c908093e461cb8ce692531b844944f8f939232144e04f8d9d660d227c5c25d0c653e0e18f831b02e23e0a7c4c2f306363e1e1c9839500d13e1617a85bd063e0c6c2ed85dd02e212847c1c28f00d13e061e6825b0d3e1d54372862e9d2f0a6474b4e6d9516292c7364f77866e0ce40264f6f828e05ca7b5c04d08ad3d862de85de9ebb052c2a84f598a5e13ea772c2f31dc93d56393872307362caa65fccbf145d3d3628185d7064138e62d38e389e971ccc55e817d0536287a7a3ccc3138d3cfe46a82eb0edd3cee02a887f0c893cb679685509e57251400a8017002621ea794c2e106553c960b880e49e3f19dc4d74f1b931e26c46d489a4976f2edc4dd437b87de0dea006c00d1e3d2dae0068b6a9dc300347704aed801a2bb2722c00d1e352a260068a889ae700347224d67801a359a6b1c00d1ac535860068d72810300340404d3f801a34fa6adc00d1ac101fe006807e807f003401f4083801a020a020c00d008135660068d5880870034021466d801a19b2667c00d199d346e0068d1a965700345954a7b801a29ea542c00d150901a60068068948f00345234a2f801a28ba524c00d14910c4643283111cc2224a188c00d01060c44329866708fe20ec57686e7007e010c7928a930836140c0b485551ab53c9600683110cce020c329847f11161b9c01f80430a56153c44f884109ca0b7c76c4eb58b161cc26f8c49b08fd36ce29d80e4996314ec09543118e461ca46588757001a224403f803f107614e427f84fb02e20c4420b8069035a2204072839915fa000c42a4cb18e52224c6588503083621926b8c49908f934d61408f6e99f70a1c16c4cb195220dc416f80bf06220c144404ca982d6054261bc8bd163a3d2a58dc27f04bd2b561708ad495c7137c2bd8a9a955f045407a8e68952f0c74190833703e928f626d8454920b194c43248fd8b162c0a47cc0f9022923c63ac874e91d313942bb850e91bb139446e48e5857e0f8a46ec58b0a2123662c5873491a31d643a848cf89ca15dc28848c789ba204245bc4dd0a251f062d885b30edd12ce2a7830d899618b2150c69d0b2e1d520bec17b02fa1cd20ddc2ad05b101763aa86c30ea100c633b802f85960e1c669402d8e3e2ba440f402b955e1ad2008c2a3002100860dd81b30605004614b83e2801f16e475a400d861a23440168011001e0034017803111ba0174449802b11f223c41908371004223647b586370f8221d444a402180220034007803111ba0c34016802f06420dc445b805d1126233c46380210dfe228444c88a514c628dc3bf83e307ca0b14160820306561b7c19885ef0bda05e415084b302c21e5c6d948d585da138c40842a18022003c006805d11261bec44c8a37116e00c446e8d7b10aa21d415088948d17028451e402b8022003c006805d112622dc01888dd005a00ac01786fb1132229451b877f0d160dc41f183e5057e0b2c0cf81ab11b2235419a8129046603bc0fd8330916f0034008800f075a215401888b711b91ac635883ea80bb00c446e8011001e003402e83ad11c90176008800f001a01747958011001a003c01888dd061a00b4017831f066e216c101833910f603e4198880710420c841b88bcc91cb215445bc2a11eb90176006800f002200c446e805d05d22154150889519523cfa345c03111ba0c34016802f06410a86186802d005e01861cb832080bb00c446e830d005a0044007800d005e01741d6885506420e5c7ae405d80622374186802d0022003c006802f00ba201c4068821114a1be447e831f06420ce41b88bcd10f50176008800f001a01844108b1d1e9601741954061865a03bc01888dd061a00b40158011001e0034017832106e20f940cf812b1ea9017e37886ea80bb00c446e830d005a0044007800d005e0c7c19b8f3a8063017448283b900be00c403088c30efe0a82018c03111d201744828807098f22f45b84061806223a402e8b711209017e01888e900ba2414008800f001a017c44986fb116e226202fc0610a7e235202ec03100c2235417f802d00560044007800d152e21544728cb100ba0f3c67d405d9ae20bfc0068011001e2a5c42a88e51962018446a802d0056017c095805d0251017e6b88ae3101a229447286ed001a00440078a9710aa00c417f8d3503262c6c3a8405d8dda0c3402f805d0e1e1a2c3a88c37032e131a6b8c2ff001a00440078a9710aa2394658803100c22354016802b19f7043c67d4ae385fe0034008800f152e21544728cb1005a018446a802b15c633ea61bc30d00be003c04281971eee0dba571c8e50dda003401888e905fe017c02e810f1a6a066461b8ae30ea132c6376830d00be01740d6818f031632c479442a180c2))) (q (ReplayFast.packedGroup 6 0x258437d88a50efe40542ff85f7129225a47d5895105e63fea80ac0590c6e258402d90138bb23e8e2b3841b12a92e964b08c5b12aa404c4ac9015174a04dc7d18944a02b25644b085fb013a025c03e90150e123e5280ac339128a258462d89551f473e8c5f6c96118b6255426e807b00f2313c4b48af912ea1d5c3938371072e2fb44a88751075a15d44264af981f206ac2c08af9163d404e4b085fb013a025c299845d081e2e7c3778ffa98d718dc7ec8c6b0d692f7e5ef8302a0230be4375500f8ec61c8a806c3030616402e17380cea01319dc77f4fbd80f601e403e85750aee3ef44ae4fd992c218dc3298fd89ffb1b7c7a94ff9872e343a52dca5b0a053fb64b086370cba3f6602c89709f332284578808d119a0b2c648821f091a3f625d2c6ed0dde3e6202cc05917493eae1bc89189f3325d45b889589dd7258404d809703c6072c11b4ec38772044c5b6405992c2016462d896c80b32b2c03e807b00f201647fe4c79866a0c7a02ccfab1dd62e7c4b0805903de31e427c8ec3064131e64b0805903de016c63c4eeb92c2105402c805b1ff207bc63cc5ff0bb92e1e0f78b86929b0dfc38f43c9994a02c459342a787723ca202cc94912120234466900912da080c37c889b114222645748af114c628dc02c82a70bde17c438f86df0b6611542b5856d065e0cac3b6878f030a3c0c4a689590de225d2153c6f91132292c51b8ab51142298c578889b15d2080c484808d119a0a9c4ac86f112ea344c38f856b0ada11543b6894d0e621ccc1e48eea929b242404686910d1e287a22ac27704e60862153c42112c2242404e8097011a2334494841b08aa14ec4a28be301f2160c19783310dbe0bac17682a70bd90166804896d12921be444c8a371142298c44d8ae90406016c03d807900fa1c7c375855d05be257419583ab00b225942d78bb5111e17b42f78975125219d47cc875480b3016c375894d12c2016c02c82fb05f20bcc41d81f3082a24542ee843f09f525364a88c7906fe15547f6894ca013316c4b0500795d2289a802c1c303e9400e1cb8728903320641c8500181c2140a7ffc25d0c5d3ff65138e269ff7016c3754ff980f601e403e8ff79c4e3fd61c388749fe714ec27f4ff1875a3a7a7f7c797084e3c3a7f6c05b08f631c214cc3e507d60a641664feb8c0222e27f4c09b012e01ec3038fa699ff0cdc67f4f9792b213747cb4fe7885a31c27cbc42100f601e403e89590866143c1ff8f969fcb0b841974fe38b0a2d1a7f0c2e114a53f7e00d80e49fbb09d413d83ea9fb709cc1664fd98eda1e140234fd78e0a1baa7eac6ef0dd53f4e11d82110136025c11e81c104753f462bd8b6c9f9f19343914af98772215c5ac877f10be22f457c4aff96b2131a42ec1ab15fe21742d54a5f8c6e297a492c41512493f367bc8b6c9f97026404b8057026604c405880ea9f93242404688cd18930b0c6244fc78c863f1616486b48d071a0c1e487329f87190c38f82730d69163e25a858e9f8307a41904fbf87761a443994fbd80b6154437582f318f112ae25584b50d653eee1dc8a529f7311ec2a74c61958e2f925f7cbef0df93166353862e978316bc3094b6f81922512581c1ab0d631ac42d54acd85d22ea2520ceb901922b32356c61f0a9d1aa605b85508803100421945cb84ea0f8a28cc6370d5a1ca41b883e280b725842dc89650a3225c463086a912d219dc03c807b00fa016c2dd847f1482153c4ae8b6f12da16b404e80970ab2255437c88a11782298c39485eb0b96108422b4a419f7222f452085bb00fa2c0c21989590aea2dbc4b685b912ca14644b885ad013a025c04688cd0d5225a433b84570836255437b84dd1142226461f8a631496109421385ed188329a47294b038aea3ee445e888716de25b42dc89650a3225c42d6809b012e01ec03c807d18c21aa44b48677160625d42c9895d0ab2255437c88a114c617b40fd8bc10e5218dc2e686b5046e31025e0c5ad16de25b42dc89650a3225c435489690cee1be44508a630bda07ec44d8b2f1f72221c41083711782252462c82cb1ed92f0604d8097047608dc0ea85cf1782140a630cfb9117a29062e28a4112d23eec2ff89488d53027404d807b00fa197436a86db0eb21aa2520c05b00fa16e42dd847f0a3225c45e58975148231843984fbb8b5a2dbc4b685b912ca19dc4364fb7829e0db27d5ce8912c1146603c807b00fa146402d89610b7216ec23f854f1f6530be1bf83048a3314644ba85750f0230ba630c5b918c130be5b78b768a3330bc38d8fab12c2027404b85bb0bee172c22b845d0a3235527d5c05900b619c42dc86729f333edc4ac4c2f9f5630bc4b48f990bee25827dbc07b00f201f47db4fb996de2c444b64c2f80fa016c7dc89610b7216ec2de847f185e20ea7dccd8517493eae03d807900fa3eac7dbc5931f653eae4b083fd00fa16e42de85c7194220ec7cc8969185f027c2dc896512b215d403c807d0b3e30bc7d54f99813a026c36a87410db530be5b7896d0b5a242404688cd0cee18e437b889b11322ba43c68e6d1c7e184c21282450ed12dbe04e809700fa2dbc4b085bb1cc214cc2fd89550866115c2e58f99185e2e5c7d14f9992c216e42dd807d1cc2255402d847f00f601e47cc4fb58ab225727cbc5750aee3e5a7d9c55d12b93ec606d85029f5f0dc41854b6f92c2) (q (ReplayFast.packedGroup 6 0x226451b889b0f9e2ba41bc82e91ec60e046bd834b069212540ad863916f600440dc8ed0989f012c2a04bed8d321d325f3c0f912f12f0e081807e975b00144d24ba584fa0b5a10dca2904363d8a5d1c42102512e7e145836696ef26dc5b7c685135d2cde6bf8f6296372ba47b14af985d22692552c9a506f23c6a53fc0b702a1242602b875112121d3252dc9791fe22692510c05700263b824bacf1f136125c612b836692db153c25cc4b9092e136a4b4c3a50a9d067e0cf8afc92cb03245d64961835a06bc0b6804b025d25660b883a892ab137464d86e3084e10944068c4292a3166c34e874c92930aec352494585c203e406481ab14a6200c08a492580ae005400b801311292466708898a9213066453f48cd809608ea424c2b900b7015c02d4469842611a2001c2ff00050c4e2df831290770b845f346a380ae05a403446a18d42022435145218dbe3cfa234c72d00090f7e01d8a2080071cb400143dd807237ea189c4691f250c061fe8924837b132c6af41298b5e2f0a04ec5c11f15026e3768848813309bc0de40978b763732046c1cf1a6901f60e18b1a80f702dc776407980ae2cda02dc0151ae501664eb8a11163e279202bc96100b6015c2fd85ff0bee25b44a4896905961be44508c5715e231ac101821903aa177c203841b0892259202bd01512e201f403d807900b2389c4b0805b0136026404b82e112a225b402b86fb1136228444c88a3114a2b045978c57146e292c431877f0a4225540658313022214d44ac84dd1722027420384f7017e159441d85db0c6e3fb44b4808d06020f742d385a91ca603bc094833f046e07ec79483df0d750f762548fc907d5023603e807b00f2016471386fb113228dc5c884dd05c2226c59780cb1146218c52588a118ae242404d8097011a233418183831f3238a44a4823703f63ca41da83dd0952287a41dc07d00f601e402c8e2712c207542eb8bde813b01f403d807900b2389c4a8896d00ae1bec44c8a370a422554189853512b22e4426e82e111362cbc06588a50efe292c4b0805b1212027404b808d119a17742ec845703aa3fb4210830312d2143c1c185651c5215fc2d38fc9143e0ed41f4452180fa01ec03c80591c4e25444b686fb11362cbc170896100b6106c52d85dc862701644a88341128a01f403d80791c4e25b437d889b165e0b844b0805b0136025c0648c1303aa177411e84070626252202bc95112c22a9404e809708ba101c4b2807d00f601e402c8e2712da1bec44d8b2f081e116c170809b0132015c78989190682148409580bf01d60c1c00c81d51f4d148602d81050a4220ec77586ea92cb01f403d807900b2389c4b689550df6226c4a4833f06263f2c5b74951a02a25c402c896100b6027404b8c5b189e25a457c81d50bb63f644b28951128a14fc7e5845b067610844a482cb18d6219c612495180b6258457c81d50bba101c03e807b00f201647138c5b12aa03240d589510a66256426e80f909ee04543e1884a92a3016c4b08af903aa177403e809d012e116c789811100b6258457c81d50bb640544b8807d00f601e402c8e2718b6255404d80970dde30547b9833d1fd21d5c39082371dd607244ba83d906ce0ee4708895095f3258480a897100fa01ec03c80591c4e316c4aa82e100b6027404b8b7710422be44a280c90356304c5c087ff12a22ca408a80f912b21bbc29986eb08ba0bec17c840f10752be65bb888712c2316c02c8af896ef01f403d807900b2389c4b08c5b12aa0b8404c80970f32201c611830718260dc405f89450a7e04ac39380ef0eae31ec1964af98a7e3f2c19d894912c2313c4b482cb00fa01ec03c80591c4e0b841018c6b04322e5c3ed8975146e3d4a48cc9610bfe026c04b807b1fa514765978c9486272cbc560807d00f601e402c8e271212023446684f70dc215942b48ba3060d016602c88bd163a0c4c5ac896100b614744b68919081e2e7c7ea851d12da258462d895500b222f458e831316b2027404b89591f2e405422d89710a7e313c4a2896917da2be4646491992c2316c4aa809d012e117422b85331f2d14765638058862725842fd8b7680b325845d2896d00b225c480b831312b2016c04e80971232117422b851d1fcd24665d2896d062625644b0805b081e2e7c37d8899146e3fec3788975171625947ec8efb129201644b8831312b21bc43948975072e0ee41018d7b12a101664b0805b00b218dc8098ba512da1bec4508af100b218dc4b0805b12310c4e5d2896d12c2016c189897100b21bec31b88a115e2405448cc5ff0bee25244b482cb040608640ea8fa30bbd0c4e18986e7174a25b44b0805b00f601e403e90191f56255426e86fb113622844528ac10f9e315c3bf8fbd080e13dc2ac80bf12ba24642ed83211fb20dc41cb8ca112a215541d682e91cd524664b081ef0bae25243948371072e2544570891912ea2f2c4b44fbd92c2016c2ec85dd1fda07bc4b48949059631aa7d5d019174a25b44b0841b154a140c29d80bf128a31c60d580f916660452189c96100b63eac4b8901918e2255420d8ffb0bba0c4c2814c719f5625c480c8ba512da027404b84dd0df622645258c7108ae10847de850e98e3258402d840f18e140665d2896d12c2405e2ff85f70dfe25244b488a1114a0b2c62b877f18d61ca41b88397123225427d5cba512da) (ReplayFast.packedGroup 6 0x5ac0b387290fc2432439a88bd163a1be44cf8469138943264d18a3b141d1f860ce83ab0b260cfc7cd90c7154a432484e90a30f9e1f82874c01d083e0e940328d28a1cf1bf45074d299a5243960ce81950aa534a600c8d28a1c700144df50e182d2054286fc005138d437655a8dd2a1b707840e950d9889213fa86bc2e30fc1089e11390d58112021c1e850d3825e04c40b680eaa1a338444d950cf8b5e17b2866c9c3136238444c350cb93a613744f050c9a15a1bdc44d88110ace335a863ca0d1412280c4d090c58cee42fe2d7886ca14726ec26e89b889df1124277426384c642ba47ac567139d089e04482f9044e3cb41b188f50b7a17542fc90ae91eb089c30090a3044e0eac85f88f5218715d4860c9fd160227e247ac227214642fc2a78479075627f46de88f4a17f3cb40a380870b2e28ac23584c1089211343028c5500d206b427f8c1d1f362c240f28f88a14742fc8519050a17f0e94515905091eb1ccc45e8b1d11e942f616b875f0dad42ee2fe90aea173080c3bc5045866e411285bc337063542d6508858113c942ce2c089dca163282c2c089e0a15f083c0e950ad8ace2752855c1d30bfe083a113c22720a1429e2c089e2a0a3022404383d894df0c6c190833501cd089e17c8597214e089c3768a6f0b2e429c11386ed05f20064796836306ae051c2a786eb08d613140e3874d0c0e4142854c5671395429e852846b206142962a983570e51089e11390a38baa16f42cb82f9011217fc10781d306c61542850c567134d427e1708a3a844f089c1ab8f2c844f165c3b2860912d2165c17c8f2d082e0d8c0a3854f00d213140ef874d05221b9411381d2a13b201444d86f713123f844f1509b873601a284cc14702e20db284bca230655147e0a386ef0dce15442ca851f0a36004c038909707b20da284bc013007a0dc47c3816f02e2389c27f812b05c2225c75c8f2aa12b01a42398d5aa1270bcc317864f1a36326e7c38c9a821f064c05b810ea1230bec1b7508f8c7219dc2d785eb0c261e34434420184021a242f6506d802a41b2030c2f300c142367968ca10aa9422e82c83209d8f3b1c28150898e4e1c8c3298aed02d605c4843cf2d0aaa328428150858dae1b44154827d0bf20b5a841c14d0aa1420604280870d4941fe2fc8fd8a0fb1bac17a82f7008541ee374831ea0f321cc3dc45318a622d9a83bc3a508ad41d63ac86629aeb041405e48b5916a0d2a478c69b11e132362968c8c9a2b074468a4431802e10c46ba507388f618b2838c38707c941be0d3819d09960aec836c013002e22420d3c4cb033a0aec00a40c7834e031a835c47b1dd941a61658cd2a0cf005c0098015113d41961bb8138a0c71d943a850619626411a82fc23b04720a1416c4d759aea14aa82ec2d30da9416e0e581c5046d416617b82f51121415e318862d03a2097a82ac4dd17ed414e06e831ca0a30224043806902a611e482782db0cd60a42827c6cd0d8e0a42826cca51eb205c425080689ecb15442a7814708e601a247ac6fb13f11a2e1dc85e50b621a2a0b0c387104222c445e8f6507ca289c13a8f4b02c223d2825c8070f4a16c4621477d8a7e1df268cc3991a313fae29c8fea8d170e1c1708733117a22ec4618799100e2ba43bf832b065a289c72183050042058c24a868aa093078c2ee47798d0a1de45da50478596384a822c1e10635198e39387230cc62daa821cbcf1bc63f425dbcbb7132941067de89e0a07f18dc43a503d84b2005281dca9116f9404e2d79012a0732bb4394503786da06540a9503581120f62819c6a50ea9409e81389e4a0631ca4817c39b073201a2816c7270e460e6c576502b88c21fba814c0871a91409e2ae89daa04b1d647aa50238636408660e83208b9719dc4f0427784f6172a138c27704e107f617581fd1ea5407e29d8e89135940761288366a0372adc51450198e9e1d4415a84cb0025405e34a869700253dde06b8ff280af015c7bb4f8380ae3e0a7c4c0571f113dae02b8f6a9eab015c7aa4f8580ae3e12006c05700192dae02b8b6a95db015c5764e4580ae3912544c057151138be02b8e2e9acf015c6b34d6380ae358a6b0c0571ac1356e02b8d5a802b015c00a401380ae004a00bc057002d35d602b8d748cdb015c3364ccf80ae333a68dc0571a35327602b8c9c9657015c5954a7b80ae29ea542c0571509013602b804c80d3015c0344a4780ae291a517c057145d292602b8a48a02b13842718a22a0270b8c50c4ffb851607e27f6c5bb0b7a224a7f4c28d064101c602b801700e1328e02b85970b32328a7f3c4a10a053f6602b81ef1df617742508f829fa70ee45054fcb8dbe0cba7e4c3b906593e1e02b8f869f7b1bec1d683809f57015c517862e9f47148c295853502153e6602b806908de153a7cbc05707360e641ab806908e6154a41fc057002e20fa7c9c4c50a9d3e2e2938f3f8162042a78fc3cd06ce0ad43aa4d1d833a3472776c6330c5a0ad412f4eeb80ae0054009801710a937363168dcd0c613b8637287470c593b461d68c429cd71eac3d94dfb80ae1a4c6ad86310e9e37362e082b304bd32fe02b8cbf0e4535fe2ec85e108ba16f402581f29ae713041ff847c9abf007423b826094ff064c53f4d35833a32ca64dc14706d93236217852298f718144664c6b8b5e184262dc29d0fca2dea1c0c8a50efe))))) (q (q (q (ReplayFast.packedGroup 6 0x271c4da8ecb131545c633d868513fd22ce6df88b310f245be4fa8d4f13ed45961799164a1d70acc156829087fb0ff41fd8633034e285c1b18557033a43aa8b6c2550c6545ae17d82f91ab145a637c8899156a1ccc5b78dd322cf427c4cd50c9936e0b84864516585f207da732c6e90b823992456c5970d3a22b28b1c6930c5d31562c98c54a20b0bcc8825161834e0954317863308f21a9a8add15b1419457e0cc8a20a2bb1d8c393514d941e28044cf914d140d456e500899f140e26cc31c8030a2b32ef44dd51578de64552552caa5136945563758d4305ee01fa8a9c6e705ea0bdc6ac50f3810243ca8a8c9d11ba627628a7c2bb0e9945260e98080a2770d2c89bc7cf213943ae265801696d3001489d90eb16d226ea89ac9c7136a3ce61b987469ccb02f403f4c37938e283473289a08e8f271c5048da913410e0600b8357802a44320dec2e917b501e61d580791e7206f41c085c70baa069c61b84151a6a10743a38357228e020c1eb85f50d4e18bc12a835f00d22d6c88ac51f0b450d5e3a381a714aa3d942a8808304aa0d5c31782910d8a1a9a3a3c7470e961d24317835f0dd51d1e7b2855104aa0d84317874716b530de79c83810b8e069c0de80790756445489a819d228e17ec2078c36a26b445479c83810b8e069c2ea81bd00f20eac7dc8a551966020c448880f0bee01c455d801ea22b0e042e381bd1e7244543a587490c5e0d7c5ad5115837a0f3c79c83810b8e069c2ea80790756101c7dc8a550a9e225c041803f008611cc556880f0bfe227c038885b09ba28ec42282df05c202fc71391059f0e0c821c0d1051a6a06f488a8381228e01e42068864870344548828d35037a3ce403c8089079a069c1c086e5089210dc7bb84ff1e7e2a4c2d15115837a3ce403c8fb914aa2192882c1bd1e7201e41d583a521ca3ea42a7838116321d2c26580170aea020c8a486010d4d2c6631883630aa90e0615d8a17010106f61c0841b03790f5e0098c36837b3ce41c085c7034e01e458c819d037a441449283d70e4544160ce90f38026005c87f4b199e720e042e381a700f20eac7dc85ff0bf617dc6598fa110b6224c00f912f1a1e0dc437c8b191b813e8654c801287af1d0c1eb43819a6a0e041e84dcda22a15421c0c0791e72373469a82bb214a285c23980810892111427f90e10aa20e041e94a6b8df20b8c535438181b60ab415982bb07561d0c39186d7226e07dc30389f90dee23bc4af89bf13f60e044fb4dcd874a439485289390a9e06f42658fa100ce373249cc3a512721552852c2bb1af2373279cc07921e617548968f39226a4414391872907320e6c0348499214a1d0c1ec510580f243cc79c85c70756441420a908d228a053c1b086eb0e9230dc2fa85fd229d30de4488575186d453e448888b003e216c8a6d10b229730246e94eefa2160b2c33b86391ddd441603c90f30baa3ce489a9104a293224c5808890986f30dc39a5105a20a44b41ec513581120acc1568ca11f5215540408357028e104c89a51478026130c7d45105a25a0f348a285972209451652a9143a246153a60fc2f7183d45065018c85134144fe2b389d11a1a274a89ec56714193e3e7c78990a277272417490c89e733ce41e95139938a26cc171834aa26f036c06c83a3226b0a4403448d38ef6234a899ca050c72282a79ccf390e9243cc2e3912d0b2e328403c86eb0aaa02ec1e8840f010144c685189bb17c625ea897d0ff112944b60438ca121c930061718c00a25727644e48a0513ce26dc50782e3225316bc5ed51278ace26e288bc00513913ce62a8854f032a3ce465050f3a1e6445c03c908d029e448c1b08d35224e0f642068080a24f153c1e68a2b0e92005c5e351258a5e3562891cca107f6020a890c34b1d662f3a88fc0db0101447627f90e12119446e60d8080a2330cd418e5117a1e642340ca9115a1c24362889c6cd0c0a07dc1d18290a223004c00f510f802e44360098864a217080c52150f3a1e60e942aa83570e52430a884c807171d441e38086eaa20b005c881c0132203249487fc567112d24e600b80131272107a879c3a50a9e430c87983d2a1f732a439450f38e861c8a870c0b321c143a68568a0ca18723d44fd50c19a561c7a1d3c5290b45089e0328067074d01e61138d35002a430c86090f300f143062de85d521e101e6861822700f234d400a83cd211a0d5c3948ca10a9e15d40a382ad05660eac86090fb21d2180c4fd8d2b13fa1cd445d8ae90e3e43f61c389aca1f7105c03481e50521430686182271942153c2ba8d35002a0f341d590c0a187089c69a90c3002943e64e0899b198e36a287bcd2b13f543d638f89bf06fe26b2861d0c321e717040d350c3810a01e400c908d21c2436203cc22700f2430c2de85d521da43c400a814d033a154c650825d0c5e17dc35350f185f20adc877c25703a543b61e683cf0029430e03c822707560e9404e854f033a00541e690c30c0e43a676989fca187067400a83cd0756430a769c99913ea374c6048c8480f3007400c80790b8e107c1d280651da6153a03cc227089a112487485d50bfe17ec2fb80791942069c00a819d034e32cc00a50eb800a1be44e24d298e6a1ccc33d90b08fc327144dc8eb912f5069e15d82b30c5d01e61d58d290a9e15d40ce81a7002a01e431682b303a60b7c17a8555026a) (q (ReplayFast.packedGroup 6 0x271a0b7c1310b8e46ac3918729179605bc8dd828102d631dc37586f10e7a153c24c8b6b0892113420d85ff03150a062a885550b2e32820c5c3711e362be409a816b21c2043c0d687e082df04c48d5872906e21c8c5e585c7145a062c2cc85930e7a1d0437590bd0c5a18bc16f8499047e0a040468b6b00d202040b8816f017233f20c0c34f0692060409d4cfd8892113420d85ff02563c6c8cc83ad226e0d220c5ca2d026246ac39483710e462f2c2e385510a9e05ac24c8a7f00d22dac8cd828123023eac0c5873b0dd60b7c09a8449089a106c2ff84ef19fa3c6c3f0c12b0fc20eb489d51c39b52267a8e0c9c5133e36a450342758d7209d435951bf92fa37bc4c94249869e0d2c14f8248a37b050403451bb8b32021c8dccca10a9d3d3e2cc80871e9e154424c8ca10d262e928dbc013028a466c03451ab8262106c8d54e838ee63a0a8dacaa911b546ce4dd83ad176d34261bc8d08a363005488051af81fe0f7a8d6d0cf140546ae09885f70bfe30dc8d291a9938a267c7808a06a34b159c8d1c95311c6274c7de89b8986730cc2a750f38b2e43cc44a51998fc22692113c2cb1331088e1748810826304c411387230ec604c41118e1f074a112427f80bf0e46021c65084730e520dc45b585990aa2466458486250e76407c37582df00e627e2898c209213b03f41ef48ad89ba0ba46234223915a04c411380790892113421b82230e52105c27f87231b9a0dc45b580bf21c205c43b183a11e5a164c3a08287050242f457c9131138a26cc4498f77075a0c14597909ca26344c47bb8013057a1bfc0fd889b11322cbc51b8305065e2f9e5f389a8a26301cc4404939816200fa111c41f074a01942a785551cce29fc2ba8223026a165c2c989390d3e18c4394823f06e206b40959131138a278c4ea898909ba0eb442651318dee2264525889b0f9e44c417483ad068d46561a1891c915b04c48be82270892465420f83a500ca155480788ad02a1406641d8988915b45d4391418d8c5a0ad43194131844e04c42ba818d13f21bdc44c88ad156a27f45b4c67b1a96270a456c899156a1cc44fe4223883e0e9403280670aaa387c53f8d4d00323bb437285291a8e168c318808904bd0636113818d16d211240988437088a22b403c901913f2105c2cc84ff234602fc8d28069159201e459783570d3e0b3c12782bd04460a4457c8371234f0c144d651a581b2462c34f90bd0101468e27f80db01c601a48c5869f1c96020280cc599083e0e9403280670aaa35348c080190d3e3bb431886e51a931d9480c4131844e06340988969082e11246a451a183be074a8cfc1ad196135262a7847909fe37346a49198a3371a7c127862e845746040a5807e826306342a8854f16d2089c2248969082e113403c84ff1b9a466435180b30316064c314862500fe077c83186e703a608ac09889f90dee228c59488d313f645ee4df895f1f7a27da88ed0f721eb1bdc44d8ae921ea27ea1d3c75520ae153a0c6c18d089244720c6c3a7074a06342a743a7a18611241d3511da32a45ea82bc4c519412da61138608874f45ec84684ff0b324382113c605223a10dc224822717963f3c39486c3074e105c27f8b6b02e20e8472582811f561b9488989fd07722da21d3c41f074a0194033854f0aaa387c31690571a9a02dc3728089074d455e1bf834ea22714a40588d58a17b170481e862e844f181411350179c3e11cc0428ba50aa2066c05e911321792e960a0814b222601a2113cba5223a10dc2268449044e405c33a8e1f074a189427f8c1d233615d42ca91572345466e2a88169016629fc0c5852502621bcc8aa80e4a02f089c88e844508922e9480b8417233e13fa80bc085083e019c85e4227a23a089c34b90170d2a462e00a8864844f44745d28437089201e4113841709fe399c23c91a10b8218ac8cd910d041a01a416882bc844f30dc20f83a500ca153c2aa862d0aea04d463b8a7f0b5a1b942e08529044e27f457c8b6d117a22ec3d2918b2145468e00289c5165a27228cfd1990aea467c87151a18c5e40f48d0824f22194686034825f01b202028cfc0e301b601a4725889110aa36044494e678a9e464c2aa4ba58c0a1114224911d0d26399c372862d0c5e11cc1d284ff23321cf436b82a9174946662a88dcd0d4602cc889ce4b00fd399e224860500f24474349874f1cce1ba416f8d3d0c5e0e940e784ff016a4662733c079223a01742cc86930e9e18142248c370dd617048cd919f1cce105c27f806921c2444c31585549ccf0e943188555047e04d4733519f844e13fc5b380db10f621544498ba183560de45d04227883e0e9403382270aaa07d48ced0e10641466e032841f09fe038c06c8af92333216c42a8893232f0eb451d4af985c22be28c2c9df230a2cfa8cad08d09fe464e0cb90e0a32324a42f7511da2fa44740c6c575031a27f28c7c7350e621a148c2418d93f21bdc44c8ab523121cd2099c13312420634097518d841a099415e518b8f9e0de46665189876626fa8c3c3b3138d46161d989c0a23b2f2c22486052239460e2cb8599070146060098150a23b45f42cc911d22ff23d461b517da2f625a261bc9c7075a30da8bdc54f1b9a45e60438ca08d9b170c0e88015039a1a6c3a786cd0579399e4df89f9135a0b8c1bc86f71cce0d3a8bbc56713a145d639e8c1aa2e7) (ReplayFast.packedGroup 6 0x405e04e854d1f0118a63148ed5a15e31f6374854d18f918a68428499205e43bc842854d0aea3b541b7825504b618a4034817110ca405c8a345d581d604c403c85d519db0be467645d5811a04c403c85d50dd20da40a788648bab023436280eb026201e42ea90ef99fa21922eac5750baa40662a6836905f6219228fc51f2109316617d8359010231626b2c575172e15349058368811b17dc04645d59f5218b48fe8892811b03ac0468d0f0b8e12cc2ea86c50aea04c403c841b1aca2e5c2a683691f021b9c90a408d8b8e1b14075813100f240640469085093215347c090850a9a15d476a836f21de09540cd807f00d205c405e4ed585f60d6444988911daa18ba877d0850a9a12cc5ad836f04aa096c88a8068a10b15541ae8632811b171c25981310d26166467e862f217a1114040808d16b61cf484250198baa171c36280eb026201e420d8419205e12cc6b28b970a3f153428f8f8185f247fa28fc4b30aea4854373836f04aa096c034851f02e234fc2d1819b017935962cc8cfd21e60be46b24cfd8b320bec0a78f7b228d1b16075813100f229542a785511eca11e40a6825520321b143028cfd06ce0be4040835699fb09540a68a5514e20a2c7c08cfd0b8221927c0c14d1f020d5a362d01901d604c47b282550aa205342a7847900f2182487783670f7e45943628290a1df2954538828b10ca17046b2cd611aca005280cc5ff026203ac7b282550b8e18bc2ea901905221b1415782daa03303ac098854f08f215440a68f6504aa171c31788490baa483c52a8a71240e225420d90fe98c3082c15e444d8dee42b2075c44d01d631843028c679da627f2520d17118cd1136098807918c243bc075844d1c6a15540a3900f0aea0be44fd8a4121820dc41b3825100d233e620b90c2948322ac55a89fd0daf45c4398444d85f2484c128836706e20e6490b40eb81d61814075813121de318448e8079088a11345e58281028e0be48c1869b04ae0d9c1d482d1057a1b5c0e691f6889b04c417c8079074e484c3728251173e33e2075c1310502051c0a690ef05f20064630891d00f2101c224844d086e31548fc85750b2e005412b836706e248641cc8069035a105c075810f135a04ac52089d52032278a520c6f911362b044e78a411305486617c8281029a47e42cb801504ae0d9c1b8921793f243dc43a89faa3f30be42a7921308be09441b38371073222ce87b89fb11664302877c13118c2451471a90af9f522192630c5f718c13d3e0a383a899f304c417c86eb1e9e33e42cb873d088a47e267cc2f90a9e484c6508251011242ba630c13118c2247403c8cf9201e17fc87752138a9e154424c814700d1475e8b887dea1df171c17c85d5083243bc2ba8e350aaa051c034825106ce0dc48eb9171165a456a877c2f90a9e15446508147011201a4107920699f304c42e38c6105f21bac2ea807905020534909854f0b2e1cf487780150e4633e41058371083643a486386f711362ba489f52138502051c2e382f90baa12646508069011209448554c618bee04c48a28e351f52224c44585752426007c6308890a42b1bac905c2fb2415484e0989145050216640a78147083610648799211a41a01a2907c1311eca48361cc8728a417224c00f8c27112148262ba91471c4e41b44928fcd107d3b7e50f84e91dbd2bde5f2867915ed481e12881d2950318e45408d0c9b5f36bc44d5205a3a6274a901c78d0c2548061c38d0ca3ff09741b74ed387723b4a48ec449123947f633a8b2d112147ee20e9104923b247427f80db01c604c403c841b082e0bcc7c3806906ce094443251f9802a43bc6b282ab0dad47de39e86ea923b24740989003218524762fd891ca3c70bcc5ce51d79422282c4d18a05226641a633b9068a1df43bc00a491d8bee2472862c693212933ae675854e972f18b40c686a6923b04c403c891d1f522e5a7c7c07f23612e5e2ea82f30bfe10647c3910506ce2c2c351825504a2224c42d888b218a007a48ec2f309320e947c385d506ce2c2c882814f0d4609541289122826304c45cb91d7123a181c871491da3c6475c0988729073e2dac24c8f8f0e461c3430391071cce247483d51f5a3123b4a6a2c0891a8947ce73384fe9e033c0450851f1900e2ea28f7cbc5131d47b6733908d194247ae04390e0a3d32ee44c751e79b52266a8f2c18d0966305a780c9c914163c044d14b97a3c62e5c09851e3a3ae27ec09891d70c0e18048f0c9bf23bf27dc7808998923b071c48e51dd946e2ee28edc56713f547664e98f011325475e2fd8130a3ab42a44f251d38ace28228d5c32106360ce40734f8f8aaa387c63b4ea786f20e1c4d2416f9c6228a2098c13102de46ac39185f70ec52ac60028ab10df1380e37c88a114c63e3c7018ea69bcf2714500899f0d0a379c6424ea793823a9c4cd5177a2ee280a44ed1711139473e8e78a0ea3032b1c8c051d18c721ad28c0cd4b230227028e7c973120627245058fbd1421473653f8550a39727141e1914ca393282c5078a05218a268a8e3c9c3000626c28e2c9c1000626ba8ddc0b7007d2ac65588f8ea14f429c5074e739ce627628cccb690e6146065f289c2a10b42143175159945245628a4c0df09fd12ce23c84b2a27740f467e430d88f20c3289bc5811375449e0b58c7699fb18bc42491490d4d1f861d9818ba24e))) (q (ReplayFast.packedGroup 6 0x427c58a871f21de1be444d8899163a1dd455a83b923b9427e45888ab163a2ad487391710e661bec788451f858e174c32585f90cbe19b474d851f220a3e247dbc0dd0685147e2ba863721923c4437c851f1136284480389b69e230ee45074e9b828e15426c8cff5136d01c61e783cd002601c26b2c18323a935468a38a5480e30eac1e683cf00e128ae8fe8a2a80e301c441f909f1c4d2fb62cb8bec97af0a2c68746a78b7217e436188ed0c5d0b1e2fb900f058d147e5eb9166890f0be41b782bd029a00521ebc2fb1f6d0b1e16385b90bee121c1868b9708f6147c1d581a7033a00541eb451f861a2e5c23d854d08e63e0428f8d64890f00c42fb82c71d3616e452a848703ce3d92243c031090e020c04086a718b718bc448c2551ec9121e23d84050c5a13245cb42c78bee121c5078a11058e16ec2de8891159228142d791330f1a354422f8fa8858f0d145078a87136e00c42ef81ef13461bdc5028a0b0cee16bc899890312e6226c4508ae90f1a315c5318d0d1aa2184c16385ed02ca122462d4a87940a282c5648ae924011dd650285af22661e348ff8d50890f17dc2a191710eea16b454385750dae22f445d88bf180e1e3462b921911f624dc5038a0d14023fb488387790c72027c30886130d66129c24383f308ce06e46c84a87a2e217fc52a91f68eeb3c442fb9171068a00c42a185df03de485c2ba86d7117a22ec45f8c07163a1e3462b86f7133e281c5068a01220e07fc31c85af15ee184430986b3150e129c24383f30ee9485e78880310bbe07a40f885f7243a295490b521d83de07a452a81f122e215442a7814700d211bc42d90bf1115486e21684049e2317fc78852198aea107a90bc893242b15442a7814708de01a2908ca03184a28228ffc45f0a9d456e8b88c6e9e2317dc8b8915b1e2216b437491f7029e29541b783690aea08fc1b886d7117a2c7437c8a07141a2a0450051f79fda16f42dd85ad10da216a788c5f722b600c4788814d0bbe23b489d82f906dd456e8fb915a9e23483c01885f723fe07cc17c88ed1e2136ce2818db309f547fe47686a1050a0a2c0f3915b23ee0d9c17d820d0df20af44508a63144a005c8ff883e944b2894041520f8062177a8fbc3ab23ed44ee476913b03e5482e8419209802601c27adc6971eb5323e23c86950c590e361c68c8ea2cf26bc1dc9166a3ff321444551fd88ea020a8fcc475002d47de37c8899163a2ad48ee51f596160db41598260a3bb1ccc5b78dd312c624bc47981611405432686491699342283484f89b4a19343248b4899f140226cc7bc8dd2a2d345a4864516585160ea2440c8811126427c42d513b85160daa88ac5bb0b7a00fa883c129140143ee00b814d0aad43ce8fa89fc89df1bbc27750ef870e26ca860c3b31e1942ee4e08b8b139142be4ca89df0406433a80ecf8705e646aa58aca0d14222c5450450198406264a075d10505e609fc07550178b5e17ba798c20b23413b56021803f0a4933e62c08bd6995b268c50289c918b3442c5328bb888171d6c2054b9d883e282a520c9a31392247637b91dd113122ce17c825106dd1efe29e8b6686b71ca439185551c3e441c1ad8ca88e0316442ca80168c530bcc37545c793a6278441d898688171bb42cb85990e9e1a6c00b413199524672018c03107f6006c20581310aaa387c87d44b3972625f2222c3ad137d107e52086f6881700c4205803107f615540a39211026304c401841cd81f23f92046c08d209d04c6207840d218503ae7c38366811b45941b340799c3e12cc0c680168063023409884450c520dc4018854f0aa245149098a7108be32841ae83990516180404488b30b8e42ea018c629088a02340988e350aaa0d6c01887230eae1c043df860718cd00c60988629088a38d42aa835d06b6051c70f808d123a01e401880eb0dda165c00a87bf173a07343858c591a4e107a62ccdbf06e2181c20b8069050e0af44fd8675218222c44b8cc07178a26623dfc5c70dd51c2e376875b195903ae0468629088a0dc42ba80eb0bf627f48b8873111762ba486089fa806338d47d480308c5311140468131123a01e43948629228a484c17c901c8c5338d47d48e1f0c52165c01882f912e20052018c881112a1804432888b003e18e42fe803110b518a671a8555028e18a417c836704a201a42fd8cf88c5338d47d48575111621947d488910bfa42e442d4445811a04c403c84450c5229542a785511eca29c40a6835d05161c2c37687510eaa1894883470b8c0211e438585c122751c2e300847901021a9c31785c710c918a6222808d026201e480b862907360e6439180690eae1c0438584991f521b166ac8d3e8c5301e4098901701d61114046862900f204c480b86c5215e1b1403c8131202e2474261854d18fa0e9422484ff18b205c478586ea8d8b17ec0464445811a04c448e807919da03ac394844514aa15447b2803f010201fc01e8083008622540a3825506ce1efc373852b0d4e1d44798870b0e1a3e6c07284ff21fd111603c813119da0234222862999fa17562fd8864888b01e40988ced088a4064857444581d601e40988ced011a24742e385fd096647942a6836906d60bec12d807f241103ae300808d81d604c403c86c5011a405c22285d51daa421424c901721de147a222c6050baa01e409880eb0d8a405c04684450c51) (q (ReplayFast.packedGroup 6 0x346c1798395193640147c18fb7064137ee8628dfb00d1499e2cc87529633181458c9267137224744c952679632499a3a4c5990aa10d8e3a483630aa1499e015926523ff159c61b4b198056499434982f323fe0194031814723fa326c7bd83cf163209746a8847b225d47fe01891ff00d200ac93286931c9609541c99259147e44ba932c759197d49161e790ed002e004c44b5153820a00fa6fdc6e508e637ea1b1cba506c60f42353c0df1fe500ae01592448a131c9c391839716d6128424d83259cce140a015c02b0d4e257c49589f713f2454c6df89f50dee226c450889914c62ad40948a4317aa374c7b3858705461e844198509064a20428a9c02b0d4e454c4fb867b13f21d8c37d8899156a28a44df9261201d498e4128dd2a4c3292439347898f1220b292fcb0909fd49762b2878ea4b7154487380b7195112fe25c84db097e18b292cc25507ad495e0a78082a4ab14ec27d525388e640ba928ca2f0e5131ce1d9837305c631ca927c1470ff6326a926c3ab1f21242e4858f649aeb053c17d8d74a2a7454c92251cf84ba074a8a9c6a7005627e44fb867b165a19ec4fd892b12be23bc37b88a11132315c55a8fc70e660eec2b591ce99c31b9c6709152a497029c0674b678a762d9a924c64f2445491e0fa81c703864882353c6a7248b00ac4fe520785f2481a921c00705de06d40c0434f869e0ec409d52419a36489291fc2f906d948f61598368a4770b8c446523988be154a91bc24d06cd421e3938fcf0e462cac64e816b210d1a9e30286a6a46b2ffc919c2fb0dd548c61b983e2a45f04d4600522d833a420a839cd6120e6224c68d847b1e3948ae6a589a49aeb035c6ba51678ca2459a914c39303d60bcc18d5227810611fa912c5c1191e489400a506b803a16fc83552258d2e42f2911c4730139488664d84730c65326e1798c9b00d1459e1c982d504aa07ac14850739ac2224c2df9072a29b053c17d8a5515de0dbc805c59504b6004a6b0c5c105f23582353c6a7005627e27fac68f084e17aa40ac80517711a9e01586a7229a205431b864d1a3627ec86c8ff51359205601586a7229a487c40a91dd2432438a40ac02b133224ac4af914d09e21a9c30586ab13f648844d686f9113622644528ae9165e2ad43bf856d22ce2cb45a387350d220ef450f8a27070e1eac40a856b0c8a076c1628c99061624048055167805648844d686f9114a1dfc44c8ab511362ba400289bf13f624ac4af88ef22ce289c1dd85a70ad63f748e7521b8b7e11ec90d522180561a9c8a6803120021bdc452877f11322ad44c189fb243e3ac44df91fd0756459c39a50d9a192038c86c521f8c9e11cc26c841709454876048809307d1459e01886a7229a1ccc33a857514aa3d946c2858122cd45368a68c02a43340bc3268728a42f004c41f51ff88e61364251509ba3ee346484d51fd9f0e0bcc8fbc36906ce051c8e451dd96d61ca2488c5bf1221473e2c28587143e15b43b651cb8126023c75b51c984aa01a28b3c2551c9628fc44f438b914a1dfc1c588e0a2bb00ec01c85eea29b15d401586a713321bdc44c8a37218645345dc89bea29b19347b28255073228fc1eb88650b820be46768c8f1eb60db40ca8014a17711cc2514e4f8eda20647274eed84fe4012353cad1005627d2284c4b10a120fd4204451f8a0614ec58442c78d0a2702015c6a7141e147c2e8802b0b72194c16385df13920754520903b136d20c68078aed073e4572015c5ff0d4e20c45058a050cee283c4d182cb1dda18dc0154eed9062403c28f48318d4e283c28f865d058e20c2520ceed1a1d20c62fc8a408d4f147c41886530d4e403a776c28b0ca616e40f48b6b08e63bb26f3ca29137120c635388311bce17fc8e54de78d4e20c46f34e039452270a6f3c6f711322ad458a83b321752ac65f5899a9063147c1638aed07361a9c8ae477590f222fa353c51f0ba2197416386a70eea16e42ef81f103d23bb4687847316d51dd63ba851f0cba0b1c2fc8de68eeb147c32e82c70bf2380a353c51f0cba0b1c2fc85d10eea19742dc85df0d4e1c8a3bacab10ee9147e2fb88310a3e473a588cb1110ed20c62ff88310bee147c8d48a0c96d3282433d91870e6520c628f85f70bfe20c45b486f6a03703741914b6991322ad480d8b690e5e0ba433d8a3b1339451e2d885ea9063270c4c8867b10da1be436f88a11132298c55a8a37106112ae25584b1110e301c09450bf932242fc4e051079412461c55d50e78a5610fc29348319236253c4c8867b10da080c34183cb0e6216c419785f10a1a12c44184a5f965e2ba44a68a5f151943260718502a13f05142a84c73902622f41a48733047e31ca781c37f05c60d22675c5b31e05090e1218b7a8ba317440184c93826a44e23bacaf91402267c4e28c8504060f0c649451f858e1dd432a8e450a3e051c1798f870ff60db228fc2c70eea195c28f863719d6281c5078a0d136619ec5078f1115a6289a675c6370df2226c5748ceb1422289c4db4ceb8df2226455a8ab70aea3d9255bc7350e6219ec7e947758eea147c16385ff156e3c448a64ab7956e19c424d91c922e233aa55bc2f307260a0c1b383ab23921be455b8b15a2e21cca543c8bb08be1e343084775858e147c31b909f0eea15d458a86f911322ad45b68a11150e26da58aca07141a28048778d0c8eeb) (ReplayFast.packedGroup 6 0x117c31b849b0c2211fc1f685cb122a259c49986871da14a064dd8bb112f546964e591a525012a3e02e861f1b7e0f04015917d0aa204d428f8af924b62a3c4df837324ed2a3e4df86f911361f3c57c8a8ea4b7154437890e71b9a29fc92d8ccb0e514a0648f89531886272a93bc9a723d32f6c4d451a5884e30926e6c6f11b9a337a86dcd0f0aa20a2c85dc16b00d1187e1e0805d0c3e18242dc86530ba2177c0ea8a410df2228457890a1113228dc44d8b2f16fa47a2850c9c313220b2c940461f8782187c2e88d4f8ca616e46a785df03de343c1d0816b0aa12a3e222834a8a3f147c27d4109a1ce42840848a20852b0f8c1f2829502ee2a3a850d21b007e439a691c4730c59187e01583c10c3e1bdc44d87cf137e11142a88135180226b230fc5511f7228b42a7847323ba28bc30f86230282051448280150416436a43dc373136110fe34e8d22878321ec02e91a50782431c37b889b0f1a48148bb854f0c7210fa52fc42d1f450f061e0805d10f64284352808514bd418e3789062a1433e4c1e04a5fa4ee17441b1487ba4ee17fc61b887b24ee0f04015869f0d3a16e42e886f711364a0c85d85df00fa28fc52f81e924fd297e0c58a5f21414a0e00b801522050efe1df927c90f700ac93b85d10b720f0434f83632176177c03e863308e64a0c0f8887aa5073a2428f8550a5033d144c8527f9eba01fa85dce450c3605042a94d4f83da38da1e0d27700ba353c1e085ff218d10fe22f8914878349dc2e8843f1a9e01748d289a10406271c174896f127623fc4eb86f7217628ec44c89e507820efc51b8a4b09ba0cbc07e888d24fb16c42d9876b07be3a14287443f887e0d8a8d2c5ff24ed42fe85f89c30cee27026a7c05d1a9e46928d7d0bd236e020287fc01321fd42ee01587651899353e015805d24ee17443b290730ea524562d78d4e889f27844ff91af133910fe7448551089e10fc0a08e45122a42ec5d25277a4ee27ea93dc427084a3b4293cc37300e549de02e917aa4eb109c2128a689da30ba4768517b91de45ea86dc2f521b5088e8658222a4e7226c663cae90f1a1c7c66386110cee3d8c4e14bbb938e275c5dd89e4991b1bc46465271a1aa1d52843c759210d49be37883d119bd01762fb805ca4cf295403f4c5b8c96316a647c5b9191d2f2e32e8bcaa35f16bc046519d88d601a286cc9b9203235ea2e4c5c9233a1542839c5510a0606548704e0b99461a6c1e68cfd20e5242e23c890a99270ba44aa49318eb22a22496c64d17951b3668d8c8e8d971bc466f46c786f22ba43e78f63069218dc705405d80ba27e2361cfb1010107de1d58c92811b226451b88a114c6226c10182e912590176015808d00ba07dc6df86c30d8e15d430286f71136228444c88a314c628dc52588631b6223bc4cc89dd040608042f78929111e144417582ed235d1b1e361802b011a01740fb8dbf0c0a1bdc44d88a1113223bc4af899913ba298c51b820104062f142f7867512521d4c44783ab05d60bb48d783308d8707dc4fa405d8b260172046d0d903ee00ac3ac86c31262430c179802b0e7a1d0c2cc85970d8e00c436586eb0d9a100c00b84a30c0a21ec7c3824d011924c601586c30b2607dc6df86f71136228444c8a63146e181449846c380561d6486c92670d86430a936ca551f451b0e30286c30d8e00c437b900111460d0c594892124da140c05f915ea4db2974378810b21cd499e302802b21b21b0c3ac81f724ce430a935c42f24d348d47d152678df2226451b88a114c6226c6df9267126326644ee89ad05c224c2933c6f119be323403852658bde0c9c446515f93ba2ec44c1500593ca2ec44c54ff79fee277a02ec6f1200a439c5f6805d0d36457a8d8c4dd247545fe8fc847ea21b0ba41a54edf965e0b8c1b98b451022008476f4dcd8b2606646e64bbb89ba2eea86cc6f7113228dc30290c5937e413e5dc89989fef2ec44c24ee1938e26d4725c37305c63b1a6e6c6f121cd20fe00b91b083ef07dc68d8dcd028e00ac34986510c9a18dc41f8f65145a15542cc8cfd08f637ec7fb89249bf70f346b080809b9b07dc32686370c0a1be444d8ae9186726fc7b18c369633226c5748f6311362ba451389a4910337341b1d0c50aa107de619904f210e2204015883f1866413c1b180790b3248942cb80310c0a443491281f7074601e40408b1922fe37ea58cc3a30d262c64875874e86c700ac8278e4b0d261d343a986e5034e3b841b1862ea09f00ac3ac883f11020e8c61980310c0a43642cb8599244a07dc03c910d243e0204827806922ff051406c84fd02e614ec0d7504f849e413a86ccc33243e2204018802b0d263ee42a88ba5218b438428148818c0a20fc01588811eca33f403c8599244a2192725c06500ce37ea1b1c47b06c501e62df847b00f1321e0a78c8707ad30ce0158bcb21852c663498e4b00ce1b946198c8f0c5e466c23d836324ce4432440c02b0d26392c12a8a3f0c5e18c423c8b1907560f341e7801311012c663728c7d00b920fe58c883f21b2346a41fc6051632487c41f887ba1b201a241fc02b163200c490f86931c9620fc2818fb11cce11ec432483f9c9640048fe8f8704aa49641d583cd079e28fc515883f1b0a1bec44f887b01f2080c44c8a3706613ede373831c96331814015926516323edc8bf50058b2631327dbc64f0ca2)))) (q (q (ReplayFast.packedGroup 6 0xba462140598212430c5b88059255e282437689e5138e391c5c3c3ad035603e45d5880b100e2ca44108119208e0fa402289a1057e2e1a723d2a1131501665b889d713ca137449d88ff138e150c4da82e32562284485a91871a9622f445d8b590f4a1f3c2b480590b6216cc60080a91c8d1ffe1b982e309ba06ac7088b7507620ebc3fb87ff165e292c431881f09520fac50f82c91c514ac6376810916e2275c4da92af25261c5c4e389e5075a251429f898aa55f29f43ad869b0d3236846598924a55b1b9c7ec52ab911e22ea954c8070f4a16bc54752a7831a01f43194f2f86761c4a5b8c18b1e5e159c5b889caa54b159c951c9cb13b2269c6f1c97d07663b346f18b3ea5430ce409b4f2f9e5e062a938c45b08ba3c4c26492709e5f430c3768f2f0ace4a7a737c3791cdd4a7e8ec929b253b0cec09b529b875a4a6a797c75b1b4229f434d8f2ea537272c4be8e9f25332c845d551f185d247c25d5c2e917554a5e1d2845307fe130421952958842133c2294d4f9a9e411a949c9c706e61f344c5833b0e8d4a4602483750f0d4a3e4e389b50f9a275a946c7a5139e13744ee4e339c6622f2945ce110676262a944c53300f6149a943c7a502c1496e19b83390316159c92d51f1a3e205820abc15702c138c626e8da39a96368c45d4b718aa204d42b389d9075a0ba45b883791c614a16059816901cd49fe19d8716923328448c38918a4ef3c344c68e11136d496e4eb89d9075a25f486c8b211d6122b6456898aa19b26ec4e58e1112fd187e7088982845743344e941098c3e08ac08492398eae2a22084c22b0bf60422228c72708a22daa084c22b0c0e04228efc3730225439e4e98fd32199042608490e29c8326fc4d689fd139e39044c141098456181c115810923be1bbc87385330a9e148c1ff84c1239b11fc03291cc821308ac30f91b10212477e4df91c7933227f48598e0ca3631d743315135910e1ae2462d0af14ca2eda383c8c51e51187e11585fb04561c1c30f8607226a187c115860723c146965328a509e733ce44e3517da38e282a893c2b704214446504867b142143ce4fb867b13f936de4e389d71422262c4da91871c211c1e38385fb045535062de8d408e0f08ac3038db70456187c29c870721e64436335803109f543ce3768d431b8e00c420b840d0ce60a3c1468c1f10c928f6021808314791c1e6db870721e542fe8b8867714091c1e30f822b217e00c420b840d0ce60a3c1468c1f10ca0bd46a187071f0542fe1158dc78a7213ea6dbc22b0bf636da6dec0152221086e33d821a821308ac37785330a4610b42178ce121ce13bc6a186eb0a9e042410689390c4a18ac1e982bd05ba0a1414383209b6f27ec11586070316187c8ef4815933a088c40a4d4f96422ee2099c0e1067214f40994cdf878626e2635cdc713cd29fe6de89fc949b274434289d88c3f1804115444f8de23134227875088a3199c391444f9f262522115c4510bfe08ac4cf805d140e113c4e28c5914011746532910a889f11442e8822b138a017450385b9089e194c2ef8a4113660dcc6a791c2889f11442e8822b0056113c34e869f24123ee42a8854f02960504239889300d2079c71b444f8456283422885b9138a00ac7dc8a2d0aa2153c09a8473089e18dc30f48799f7249fa3e6c3ad1c211e8e17186e30f461f3443c8c01122a04d491c48b58de2435466f487390e6220a440c0fd0186293230fcba5235e48222e4cdb71161114611589f8889f0ba41bc8f63075a22d21e0ce3313c50e7633481e70bbd08ae1e0802b00ba187c228822b0cea420492d8a890aa2153c39d845f073a113c3948637217e1bfc44d88990f1a28dc6358a8e889f04d489390bf075a17221cec05d0c3e08ac840802b08a2496c2e883630cea0e742a784c50aa2420453f439da17e1be457c889b114222645978a63146e46d48578a8f073a113c2d78a3724762f6c27383ad2349174e5be89ae873b16bc93b4265933616bc4c989952362263a131c9b9134a25944bd422b878200ac02e861f08a217444408a890aa2153c92d8263221a1b94373873f0ba61c840b5839d16d6177c16e8f9908d607a41068265057a08aa2e9c72915da174c8be51f98a064324576918d95f61ca2886c54f08be154409a8755075634d42e491270e5218dc37f889b11321e3451b90bf151e24545bccbb913392a3e5dc899a8b931bac2e483710dfe226c45287cf0efe443494242638a9e154454485d10a3e1be444d8899114a1f3c3bf8a8f0dca1b9c39f8b7900ca018c0b58141028a0b7439485d3231a11fc04482631455463600e918d23f12de657687290bbe0a2c1d04a8f8aa204d42a78755075634d486a8a8f0dd602ec63b82fd00ca2de2547c5ad0b8a1ca41b89285151e0d2c1718dc1131d4a164e18dc11321496e2ff8450a2fb05a41904edf835626126e6c01d0b763192440c02b0de2337c6e685510a9e435453f445180ba187c2289081005615442a784c514fe22048be4a7f8de229fa008c0111dbd2a3e865923b136129fe8738a7f016e01947d1842d08fd114602e86090c3e0f040158a8f24b61bdc44d88a11132228c3c68a63146e2ca4228917d937e36fc4ee81bd139d11462a7917d1b7e220427d850316ce021c0428451017e3fdc4699281250a1ca41b88319062e33ec11981fb14860eb47a18986a50b) (q (ReplayFast.packedGroup 6 0x270437d8899156a2f844e48759195e26fa58bc6890412433a090c167162e016467989af0b5e2be40904cf399e60b8c1b986fb113622645978ab5060a38041d98dd32309380602c86fb11360b8c70089df0b5e13cc4084e0185c62f6c8958bcb1b7d33ce02c89e31366280426e82e30b5e204445d8cf31c02283a679c0590eb232bc4fc4b1782ce01644ea86fb11322ad43ca89d9076645423cac759049332bc4e7416783161e543058167022201642a18b170491323e3258c8e962f2f9c084913d0df6159c44d8b2f16fa075458b89fa849327544eb88e312a6269c1bc86fb05c621d444d8b2f0f9e15b418183050ad609e43b98b7b0f961ebc3f29243019e028c124479582ce062c08880590f2a33cc5f34db595f21e92679c2e3227a159c4f2912914051e564ea89d711c6254c4e589a713a21bec3ca837905c6226c31f8641165e223c2b6830509d236d20b3c0590316059c94d89d682cf087c0b38be78ace26d20b3c2e302cd087e2b3898a82cf159c1b98eb9141904868f489b280b3042402c923902ce087c09092910dde14cc38b854f00ae12e41d2845c824348e402c81670212048410f42fd93b249dc4e441218dde14cc29387170a9e12e417e83a51cba0484407c07b0aa10bf637785b90ca6203c37580b9038a0bf210fc16724720164084821f25224a34084805902ce087c94890b9247227dc25f89bb214625ec33d858119e621aa25fc9dd0cf628a445e88071756260a10fd0b917ce01640b392390212438c2dc86530bb2176c20c81d5097e3ebc70e853f22fa23b431786330cea1314789845b008a00144dd89910b020b2c4358ab50fb6087a7d7c5b90ca617642ed81d5080e4a2c7d7867b252d3ebe4dc89bb12f626940648af3109620047d78d0ea52f194c2dc85db03aa4a8c51490c1117a3c843cc8b5916fa4b22871cbe700b2059c91c8109252e3874871529797ce3902945c22b138542e6084805902ce42e49489239251a4a2a948c5b90ca629042ed528b97ce263491c8a0b13b2279c86dc1ab12e6240c4e48f0d175603e44058807165220842b2811919120f948239290a1732f9c02c81672472042488b92b51c3b0cec29f87170dca4a34701c653064717642ed841921b5059e5f381090646059c37785370fce149c291833b067210b4217928b21c52efe1d98a291c3a30020b3d239021201645f3832302ce2efc8b883391c064a5c09b86e50dce3f6495d89bb138226442c090b8a57728a445e88bb100e1e3419c81370dca1b9c2a78fd908be2a3c48a863719a24772956c80706722ee44c992ad026d4a5e084923906464a3629f854f09724a5a701c9c313fe380c2d79059844622ea5dfca0b13fa32b419c90590dca04da0b3cbe715f22efc959805906462f9c91c8bbf21822be495d928d22e228a445d878d0f9e22f440385510a9e04d4087845f06960dc4394863715da24540b38afd151d067e4038af9134e43645d48b8101de067a95dd0cb13fe42c454d4bbf95f2279c4ec89c9120624fc4b98a051ce63c344db85af12aa48ec40e85a717010c8e962923917ce0c8c5df89c886472f9c961923921824aec69488bd11862d643bf92c7259625fc79092c1208e0dc44ca81ef066e0c8a965cbe72472430495d8d29117a201c95f84dd05d22eac9584d218e4234845b5432386464a142a852c992f203e458f52c7a19627844c390b117c54aee4f3898d140a39cc2d792baa5874b0c962c55125131bbc94452c397ce36fc91c92bd22e22efc51488bd100e260c5d589dc977f26ec85189c312f627042c08cf3177d4b065e7897ea57f272c5d5897ca57b279c4e4898d1ce64aee1748f079e0e2eaa95bc5330a4d4ace4dd90a325654ad64ec92af139138ce17183b3145238cc790422b876608aa957c9e7120624fc4b9898d136e1ffc505528da2e236fc57c8a29251a22f2949c75d1f9d496e3ae8caea47301643ae8a88a19b26ec85189c912f616046234f21a19a26a2741c9cb134e25f470ccecb16423f825f3d23900b12206790821703762f9c1b98e1112fe250c440923b0f4a20743fb88130aca32247218e83180133d63e2813a837733d44e54059a56e016437790c3021206ec02b8e190e1e148c92d896d0a9e3974670842f16b6328292dd2b71c321c3c0dd805700b21bbc86181090eb64a4c95792b71c321d6c92d81baa5273ee495d528ba516153a70cc059021238628f8c9d7252626d2640c1ab24c506ee02c86ef2186042429987110a4e148c077842f085a47c43b0854f251616e437582df01723b540e281cb0bba176c21c86370cae186c3aa83ab037608dc5528f39154a32044e189910e0f0e1c10182cb0e0d32066408f62a5171aa4650847f222a4ad28f8c0590dde14cc0848711256e1d6c8f889c713ae26d450890df230e4a2a95dc5270b72192c37585db0172071476a51f180b21bbc29380ef1e2e159c4dc88e312a6247c4d38cdf23e14abe4e38a111d8228a445e8807255e4ae65dc89a0a56f016460a90c2a56b126c2ec4baf89d22eba7c2c1e91f090cce2f38332a0b307bc7ec85dd081e4162958d2b113094ace4e092b18b022a6a622c203188a2f12956c6e525594abe0f783371f0a08f411c82d304212dc62ed81d5184501665b889c713ae279426e8059142242d48c38d4b117a201c5ac850f084a109c4b7893b11fe) (ReplayFast.packedGroup 6 0x390c68f8c229cb328dc5258b911e52143c10383de9b6b00944ea89e3138a0484171893712d623ec2ba91a29b5727f43298a04923305140b9468b8d163d4a3ffcdb511791d1e388809b0e31067e2dc8b70826f2dd44c140258242009409b86dd0aea067c4dd89c9137e1ffc3a389c28fff496c0c5419f826e35142d785ad05fe24646a38005033e42a44ee89df13ca17f4329816700fa18ba0cfc13705fe246400286dd033e1b7c2ba8dab03220bfc00292af1c824a2c6a585fd117a23044238b5910c63ebc57a8e791b621ffc9584dab85fe00140cf81911b55246609b891924b64a4c6df491985fe067c0028191123130862b38a0292330bfc9528918833f26e40028191254504de2cc85970dda16bc2d685751842396409b8757219a067c4df89c123d23baa866c9dd13be47a4833419f833e1d5c37685af0b5a43341b991571d0647a48f389fea2af1d5c4fb8da919ee2662866c013002e00544328ddf1115067e3ab86ed033e43342d785ad22ae47a44c2892f11e6258c3ff51e98ca61a7c0d3874ea2af260c49588ef12be1ffa866c013002e005479588270066206c3ff41379cb230840c58dab0dda159c09b89fa9b57159c6d54e59984215d47e7818b0eb61bb472c8e2123b53f3e3ad925b1f9e36fa72cc56713ca455c4c54c218b32165c2d689b919ae273c61089d71c671d5c6ef4c218b8e220459bc6ed253d22063768c21045521ee5f1898c8b8f004c00b8e5884571d6c34d874e804b04842ba8b37110200944dd90a3138608ac2e389c90e8f19ec4a788df05c20ee443588bd100e2d645c8832b065a143c10482072139171e4e386ed0eae38844df422b966e271c11582e1219908ae4dc857512f626ec3ab883a833f0bfc43d85c6804b0484440819f05fe0094002822b032314fc0258607097a168c0cd819115f908ae17f92af045619ec71940258242220459b80250e8e1bb409b91b78eae388209bc2ff23e204da3a3c3730dda0bfc3a3875713ee33dc586c3731b5226623a3d1f10e8e14fc66c4025824222040cf857505fe2c34171802522ae250c48791a3875a2552586c3ad1e4120ee586883aa2af0dcc41d4dab91fe25bc4f28a0912761ffc4c5419f8aea0bfc4e98dab13b20ecc6a592a3117a230c3bf819e9b572cdc6d589d69d070cec66e4dab9d061d5c6d54e59802a225a6d5ccf71b56264a478c67713a122060908b37110226ec4e389b911e227243ae82ff1f9e2be495948f1938e1bb42cb85991dd623c41d58945217e25ea718c5b91843192c0d348818242455c59b857505fe22040028c211c621d7467b4e3193ca38c45084c2185c624643ae92bd0e4e2db41b888bd11861e943bf84dd258122060908b3722ae42fc3ad85990b2e1bb461086ed05c60dcc440906712fe23c41d58e58910313742a182e305fe48ec40e8b45075a2202610c2e3131624941b98e590d3630828abcb3713ae496c4e74f2f8eba180c79750bf8c0214fc45c4e8385fe0eb47414b378e36062c59b85670dda42fc8ab519f893e136a8abd29f139d438e09c85aaa17f1c6c0c590bf166f159c17185750a8627644a989cb11c6352c59b83b3092a15b445e88bb0f4a2ba43e784e921ae183c09a8b7b0aaa1f14261813b02ea168a860c75b0dda4a6c71089cea17f1bb43ad88f50ace388494d50b996f61da40618304824301644e282ff02411a3636e927c871f1a341c750978096467a694c72d1a51407e0a5901e9ccb16fc732479d85ce1e72837c6ab217d25463788950a09b0cb407f80fd212d393e90e8e4ea08b493c034468b80721a2a7a5c0931e9528f601e8a3ca03f10fc8db4f7596ce407a0dfc427037d3bf617991f49cf70bcc77e446985fe11a2075c06701d508062d782009c07164c2a74e0185c22ea23cec4e30f3937ee34f8dfa99fb33f452a4dbb85c6455a6b8c2f5208910c637884309ac70a3c8264d5f8b82358a639c34521810e762de839c97bf02246af4acf8e9641ba409c3fb1ae108163b68b7b143e08143b44493892600a23d1c6f705c60dcc039889909e648ea3b8c09101260faa0fbc5e10bba2bb42dd85bd213e222a0b3c6531cf5004637d88a50efe2284531889b06e6247c4a988e313a2335c6128a43084e0042090c12102ce0164084877103ed081633f82050bd91dc64fc83c18b72380a1dfc67d143d07de02c89d513c613744d982e3140216bc91d87f70782204c50383730a8633cc64a81d513f207dc31b83ad0f4507de02c81090bc2176c372855103ee0e9a0b3c18b00b243a40b38be70a860b8c1b986fb0ace226c44c88a511fe24ec4b789e5165e1f3c525877f060a37645a280c309ba0b8c5ed85b10b661dc43e5813b077e30020b3d1a313ad048602c810902ce0484496864d159e237c4a789c51376428c4d289c90df6160444d8899165e2ad4525850f18e62f7c17282e7167e0ef41ef4bdf937e39ec0ea8bde98e70eec7ba4acf80b2059c090892d0c9a04242a18cf31c022b3c4d48dbb136d2b3e2a186fb113622644528b1d165e1f3c55a877f16fa07546398e7b13fa37641b982e30766352c5148bdb157a48744918ace98e716b463985db13f938064e58dbb13b133ce47d893713aa278c4d98a0f214e137417183730766352c45e88bb16b21e943e78b1f0b6216cc89c85691d263a1c6cf412182ce016409089c51376))) (q (ReplayFast.packedGroup 6 0x289c89f8637033d00be263802f134d208e35a882307d5190e4a988e30ee61ebc3c987d716b2201c3cc82e118460c140ee8e9d040e033c08884b2805f2e3421f89d70c8600bc4c9443f93ae18dc31c843e8c872e344eb83870c8615b45b8443f93a216e459b843f159e33042e346438592190c6694b8d8eae40b25b8c3870ad6084c4a988e30f261f5c60387991846191667781dc898f269c4e9888113b2131c4e9888124b6275c1c385f50f32191452685b90c962dc2322c9d324b6275c44089d9177a22ec574856b0ada289c3c68c070f3216041c3895311c60d142a1864504f2308a322c79300aa1fb443e88390c8a16bc3bc81291fea0a742128b8c91031bb4385875b17da2b3c2e385991b4120ee4d688811076273c4fe90b321e630644ee84dd12be23bc706489f88e6488c7d4889e9cc70ee46944e4792ca3aa47294e1d8c0e064470e4e0d900e2d64702c50f084e37ee212897185c20ee4826483ba186220437a80250eae1c8c31b92611b7e27d44e789dd135a27dc33b883b13322fac4b8888690771d5c67b8983128a20ec1d585751b4136d616186b49b2b03e44b24d39945a2cdc4928cfb879e3302679cc9319820e0459bcb3705f6053c7bd4cc1829a3e0462c4c93879a31ce87683cf221d316604285991696499a5c3c53f16d3181c93f4b4b88f643ea59bc69f04b637ec2df847b0c692b3e1e6924491031bd401290c310f71d747aa481588f21a5469d8a8301051ffe4038b5917223ca419691310a1d1e9e17083b9250d1b1e7318a26824303fc84e40258242271401289e3141e429c4ea84dd037e352c45e880716b2143c21283b312d623ec174904c881707bc7c282aa804b048401289b3081616b42d789f9140243a425fc6531482483c948440b824200944d989d50816283483a84bf140e278c26e89c5126e25ac36381090aea328c14987a70eef17fc4cf46c7938a0ba44f184dd2522280462c899f0d8e3c1c4c446c783de0cd47c2804b055708f411c82ab042117260d58bab100623e225fc12113f1102e09090ac851316e4702422b9346263443d820301f234e2090c121004a16bc11589a5137e27042fd92910315090e3ab8cbe845704842d786df0dba01642ba80250456090c25f840b0b9217ec9488a05231e22f414492a88b93273c4ee89f7159e471a205ccf323aa31cc36f86dd0ace23fc4b7893b1422102c5b444bf80b226dc4d38be7000a26b44d785fb03223eba121c22b00b2165c2cc8243097e1d5c65f84511b7d12fe02c857523aa430c25f86ed0dba159c0938e46897f2cdc4eb42438dda16bc2d689a7135a26bc7138567136a1d5c8f4422b80b215d41158243236233cc8ea86df0dba31cc2b388ff12de24ec5088d4b081706fc82588bc8487269c5f3925b135908ae2d780590aea165c2cc8fcf04561d6c3768cc10b5e16b4121840b13be2204833440b8eb61bb42fa87770dba16b42058881024e2612205c1271e55090e36f85ad1b7e27ec4cc84450d262ee43638804845716b44d689af1102389a090c025024226944dd89b9129e237c85180590aea08ac4e18243139219ec1dc8737117a2d646038b1f0a1e109c2128a690bd9090e4df818b0eae1142115d1b10315048601281210456172402c8575048626a44f389e1156e22f44038bb9132a0a240c884be848720540128059024208ac2e487ff09ba102c63985750a862d2c2fd9291170e32b48378ab7037e22f445d88c1100e2d643c68863151e2c7c73c850f1b62159410b8425209a0bc4177876f0ed220dc2b4824317192e1e5058b7918162ada5a5c815004a04842e491c6902b009402c8121045617243ff881505130cdc02c8d450bf607bc7c28211046a33ec16c831b05121ba477d4815804a0164090822b0b9215d440a8acf832212fc86d898c902b282c82c8ab68fff13742ba89b715f23654915440b8456172402c85750ec22f9c20583390a7e1c642fd90c28b9308ac02c85750dda165c2cc85c90eae1ffc4d4845113b91ffe3ff8cff0efa137440a81271286243c4bb8f2b05261e9a457c84f10d2394c456ca6914851ffe26e894b122e26c471382930f4e263c0938cf712f1049e5f181271755172602c85990b2e1bb411585750ace27944b7893b136a249450484dd05261e9c2e489a08f4f0b2c5dc88091016201c5788a630f4e208454f88af17122d2a2e4c9e51412181c587853f13162e1c4fd422b80b215d411585c9236226dc4d4922b09ba1ffa2e4c575081606442e48a111c1a26822e4cc7305d242a426e87a5117a1cd46ee440b8ace27944568a10845701642ba86ed0b2e166420591b111b6252c48b89a91c4e08ac1d58af912a9102e5f380590eb61bb46608575217e180420589e51342262c26e8f691771102e2cb85990eb61bb4660872d0aea1724115840b002600541d688270066206c64990668b932b3c1e882ad0b9218dc36945c99ec622c42e4880709ba46ca090c0590aea00944d3812113b2352c45e89cf0bf6201c95692be99e701644eb89d90aea352c45e880725362ee40c88992824304844eb875708a2273a090d0c10dda4a6c8ec853f161d00960128db50b5e28044fc85ad138a0b8c4ea89e309ba24dc4b588fb024215d417f854319e60dcc2cb859919461a7c149913d0ca642f48cd906b125a224c503809f075a36a472c881d0fee) (q (ReplayFast.packedGroup 6 0x87c4ef85af1ba622f445d88c30f32201c2da878d11aa1dfc0658f291c860824103876f0fd21e3c123848a843f194c6878079113e40ba0edc3e307d20dc42d483290e5102be26e82e117222234182879b0b6216cc745402f8dea009441d80af045600bc1ce85670dda19d40ed8a090e161d6c53e8bed0b3224920edc93b12de23fc4da867509ba19fc33e82e103b6201c5ac8b9120961e942f1868d01fa144a0edc8210dda26d421f898b05c224ec4b788ff043e268416582031712287c7148c9903b61ff221fc0f9128a3444723439d805e159c37a8025107602bc1158675005e13744da9111142242d42fa8ec10b72192c6478f5b0bb618bc49288ed210606441708c47131508ae92d8b8d073a282c1159170873b2e34837822b8ca616e42fd812f8e6e1762062cf0504c102be37a8025107604bc5c680c5015e00bc2b386ed11fe268449d85fb045628243ad90bf067a1c4a115c88710422fac1658b890d7215a42d48fdd09ea04e2097c0af117a10fc01780af025e22f45de8f14825f031405788bd005e20ec37a8025025e22f45de89a305960b8444384dd0d720e742d2822a873b221c16586b9099e2fac31b85fb0a7e0e7439bc41920610e766bf85d90bc21174145827f073a16ec1eb803c895318dc42f88210b521ca41b886b0818b0314017883b0dea009441184a889eb0ed416183e88953031405788bd087f2ef44db412fa4b6282c8588fd30e6d0316017883b015e22f4443885f0dea0094062821f025e210c4258a8b146e292c40083f1177a0b845c880cb087e159c1f5443f92e6240c26e8e790dea00941a2854324b638745058a050b5e290c54f8a690412288c3c8879d0f9604f2097c6f5004a20ec01780af10be221c45e80c5043e2ef42fe84dd253a14fc37285671422496c097440798921ae21f5ca11216a21aa10fc6ed2539031610984dd018a087c06481ab07d6210c4258a8b14961f0c40083f11cf21dec4b2811b01e601243c187690b660b942f681b318250fae10f81ab0192084c1f5885310ae298c3e183f1108d0fae2b38af50426087c06481ab15e61594203843f07d621bc594811b011e01243c4878506f638a42d2827521610fae0d580c904260fc43c48029023620b43dd87d9165e0faa21fd25b0c8628445f08a0287d70b846778b7518260e0c0ee421f977a2632062cb8d018a087c42b40c5971a0314425821f8f860faa062cb8d018a21bc59483ea818b2e3421f84dd1cf20fc410f856703562bcc50480c512de12a424987b905c203e44148a371ded10fe376870b0eb62fb42b384c7124902be017883b087e1e9c05789b70d56301c40384f5131e47bc1018ffc89eb13745ac85810bf6143c2108b1f01de13d4964484795e6046c2b2878889eb0cec025853f15fa3b9c22d89610832021c26d412f89ea101c09744f580963b9c22e84bb16ca136a057c02f0f4e1bd401283450a8613d405743f1884a451a057c4dd16b239e44238af50ad2301c40382e1172233bc2b280af09ee030c1f8888904063d4c4b943f185c2268c4a383f089eb00bc3d386f5004a2b3c1a284dd16b239e44238af50ad2201c2a182e117221594057812f89ee02fc09743f18b020ee43ff412f8676012c0c8853f0aa2043c09740af980e33bc26e83f109ea00a46d3882901fa02bc3e2813c959f1ef46ca8ace8f1301243c48028959f211c57a8b59100e13744c689430b0238123d3c02f10761bd401287a710472e345f347a78dea009441d8b8d005e1e9c4b788ff100e208c4d08889040603f47f248238dda1ef494e80c48f4f159c01743f1884a0fc42f5443f805e20ec3d3802f087e2d64403884709ba208c41d46438bea0a2221fc6f5004a1bb432186f5004a20ec5c6802f087e159c85f8a089113301c0ff880704062e442f88f29076a0f7a21fc6f5004a20ec0178b8d087d1e9e4d8925b17cd1a2e170868b0f4d208e57a882324b6259c50590b11c09208e4238af516b2201c26e856712de284485a8e048c8726c4385875b17da389c263c59909670f3c3a8443f8f7a0fae2b380c593160324802402f90761bd401289a7098e00bc4108887116222f4062867d0cf627643768b8d087e275c2b5856d070e0fac4c982cb1eda32421f5d29d123e254c471897d03562f341f583b71891031626380c513262fac21f8bbd13b110fe5c6843e818b2ef44ec86ed018a4a744be40c58356269c48f88e30dda2e344eb843f24023f1c83886b50d6615b44e883ab058604e459b82a102ea171a017c6f5004a20ec26389a71692201c5ac802f0dea009433d89d9171a10fc4eb867d0cfe03144c982cb096604444c9891f12a640645c88e5f043912ce1c3802d237d031633d89d90dda4a74062419f83820842062c6ed0cea25f406282e11a22294a062c97d05c235b42f484b2805f20ec37a8025005e276440389a7018a406415340c590761bd401284c70f3200bc4ec819f0d56269c444897d03561c6c2c087bd0a86190c5678aeb018a254c471882295d72cf473a4acf9fba2bac40e464392fa1ef432180c581f20312444c9d9180e201c4d3895311c6387466b8ff51bf617aa321c71b0b02254c471854312fa06ac44486430706208e02a88590ae5190e2c0897d0356222410988230592190a444c4d31cea2224359419f8bf6276435589a713ae0e1c5de88bb15d2) (ReplayFast.packedGroup 6 0x321a52bc5c10b7e21924a2c533113f181c3884889a4c21c8a437c86f205d220637585330915216e19d85370dde3362245c2f905f6356423d80791e3a28ba081c02f0dde2d6c16f848b0ec2040c4d389d313ae276433d8387077220b4399901902263a0c4be41038ace122c01786ef16b60bec17c889508f616e48f281030aa9122e24588478ca640c2421c4130bb120b660687328f8711e42aa4103828e3912017c103005e47523dcc1ef216d00be08186f5004a00bc12389dc873b30ac1954191933227ec83489f48207040c1ce89ce82071bd4012802f073a040c0c891da8b87295490a888a84870bb43b74191872e2f62081c39d21860e740c8802f0dea00941cb8d710206319a0c8c39d2186040c1ce86f5004a00bc179839704862ffc3dc8103073a090c2e186f5004a00bc1cb82f3066e42dc18e81eb1dfa48540c8928484871bd4012802f072e040c1798243029e0f5c3758efd1cf609fc39287050635090e37a8025005e0e5c081839d05e6090c3dcc7b9028e46ac0fa828d20051ee61798efd06da019c0318eed2039090e37a8025072e0bcc85b81eb0fb23bf480184a1093605342a7882d1a7d040e37a8025005e0bcc12191b10f72040c3768b370eb62d5469d8bed0b32440a3dcc2f30b82097442390930d2a00540a6836d24923e1a081c02f048646c437a802505e6040c37287b90d9a351412186f5004a00bc17991b102061b943dc8d510d9a067463e8fa88d9b053c64388430aad0c5e07f8e52820700bc121839d0dea0094179884710b61b340a78d510f86040c44083171a6a2c2a440cf8910df11cc7d4485b8dea00940178243108e0bcc19b91670d9a354442d90b71f12193c239908490b7053c179810310b60c6468e8f6490b7053c05e8d5714a9040e06a810301791b3637a8025005e090c42391b10d9a44ba423c69704b6424a366c47b005e090c37a80251c3e1b3240ac1ab13191b3600b83d90d9a01948fe47b99a7620540408f8e84871bd4012802f05e61ee43768b371a76090c69c8a2d1046316487f4823966e00548768cc08f730e7437a8025005e1ee42df85c1093e430a18bc14f05e63e1c18b8473017a355c2ab47c39dda07d414583d6893f0bcc1cb849f24b2346404087c28f730e7437a8025005e0bcc3dc825d1046074c423820f056e0ae466748478dea009417990b707260e545238d471ec9208e37a8025005e0e743dc882304ba07840f29247193618dc24d8a830cea351c2a9814d1efa33b41b889fb0e3e22ac55a8bbd13f9208e12e801905e60e5c7c88d7106da051c51791ab22c2491a3dcc6f5004a00bc17987b9108e208c18d832106724a141b68b0b04b634d41ec48239f0e0e4c239882310ca053c41d8557061a2e5a423c6f5004a0bcc42381f51dda0a34145916106cd211e37a802505e607ac4118865029e20ec7b2830d0b462e5c68e884388e63e1a41dca790ce5208e23d88230ce612847dc8e1f105b35742d1482388f647923dcc2f3072e32fc3dc8fd706351f0e03f83d88f730bcc3dc81f5051a458468c47b983d6127e801865920890e7637a8025005e091c1ce86ed093e2204385875b17da18a42dd85bd0f86004c3dc47c38b32499a3dcc5bd0b763cda330c65f19a1127e1ce86f5004a00bc33087b90f8617ec24f47898cee1dea24fc5bd0b761bd4012802f048e1e24416849f0672208c0338fa914aa130c23f449f8b761bd4012907b1f12035452a84191aaa178424f8f6a905b053c37682f3066e337452a85970b321d0c009836f05520ac411a47898b7a16ec01e80410f120cdc11c47c38f7216f437a8025005e0e74330824703de1f0c3c4c5bd0b761e223e1c1f10dda1bd401282f3029e295477e8599063202f4950810c8f731bd4012802f23c60e723c4c01f11162254777885a8cc31bb462e43fd8b720bcc0f491ce873b1bd4012802f048e0bcc1fe839d0bea1f0c3c487b90b7a20b40a788231e0a19840f883931a6a43ac6a8482d8b7a16ec897482385e629540a78d571dfa0c5c05e47b98ffa1ee400e81e9150a01941ca814719362c2c12b83d9010e11fc87247b98ffa1ee43ec47fd80c607c454247d99f0e01a40a38efc8f131f0c01783fd073a17d437a8025048e3e143ec87b90b761e2420c84d903de3dac6aa8a5500851f661798f871f120c740f892851df91ee632f87b88f870e7437a8025005e0fac32f85f506723e1412387b90dca4a823dcc5d90932104c7d4912e8f4f136422b47899f121cde32f8419194d0e761fe86f5004a00bc12382f30ec21cdc3c2839d13a627444c989d70b0218e41658af68f0b28445058a05134644cc837877ba216219c5f54737866e10fc37285fb0e250ff637a8025005e0bcc2dc87370bea190c3258f5b0bb607a420c91fd1f0e0ff41ec8d1d24cd1cde01786f5004a0bcc2dc843f048e122c8fe83ab07d60e744e989d9132625f42c08bb3208d16a6590833087d70ce41f5448b8b72195423991e4887f17f419b8fd887d70bcc7c38f89063a07c406e8068873b13743b08567222242d41f588bd16b22f8c4c585fb06723402194c6551935091e5c68ff9072e400c57686670cd2051c64d84291cf6095c52b83d8843f177c01885da805f1bd4012883b005e087c5c691d4843f00bc8ea802f13ce20ec4e589a91246255c47386f5004a0d1411583b905c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x202579c5bb0b7a020a577ccbb144a103c0414aeb85f62d32567c3b905c202b610180ac94fb08fc15e4a5d99e21cd24c8c2d704fa0a1c1b3409b813626da4b4ca5504ae093490a8080921b24242ec849b00d124262ee828d0bb121ee3f7814d14aa3e0403f47ef810a021c5a54737867634ba02cc02f0dde01ec2c980590a663154293842f085a24243ab875b05fa288459b8a5501d20be44408f1f06e2042c42d8191a1ee06444fb46c5a50a0c8217ec08714ba0f3c6609080840b23bc495895f0fdd03a6021803f0a5502b633d882c80f701ec02c8575015a03a48d8820505f9100e6058b6c85fb3c5c5b688bd100e100c2b382fc88074ae44e34205815a03a401786ef0c0614cc55f40e9805e01ec02c85910aea02b437782050eba03a4393872319922cac0b5855508fe006c00e840318c90816102831521be445c0028bad1f9a264218ac60307f1081678b8db716da230c3bf8567040903a694980ac81a70014775407b815a180401785330dde21ec38b807b05e61bac861833905e614cc3778d410b76091c36285910b2a053c009883b1f0e0c5439b407b815a00bc29986ef0c021c5c03d833d01d2034c633470188fe153a069c87b0c0214cc37787010b22165406988811ab216ec2078df4910316f480840d385f6053c0828013017a034c336883b22ca3ea46508ca6907748f41b647018a4e148c082842d222a40446ac40e9805e14cc37780ad0c021c5c03d833d10f603a43bd883b0aea1c046ac89fd229a0eac4fd85670e6a264c7bc89a68e0316fc23d87010d2e3dfa41dc9690a4e486c8a946cd86e2422a321c3b92295128e2dd85bd112d01ee056802f00f62764592875d1e2901ee03d84a3005e1bbc05686030a662afc1fc8b25246a1d7412385750b22165440782f9002a082c37582d3038e08dc02286cd16d901ee251802f0dde02b43018533157e0fe43bd8b250eba27ec03d85750b2a203c8a683ab0e6a159c321480f9ab2042c674407b80f6295476a477b85f23b12251c0ad24b63c5c01780ad0c060fe492d86ef0a662c3c12385750b2216545b6860309460114366c8bd0f7a0ee43218567131626d40d580c90235128e45e83b90946190e4be89d7134e16d61c381128947201c3cc8567131626d449282e11e520b4c609822b83f6075411b40e98a661bbc3218b5b081e45aa056c0e9015a16d411589c91e1a282c4d18d4f131908ae056822b01d201642ba86cc845702b4074822b1e02445c50584a3195908ae05685b5009a00bc07480590b2a16442ba86ef233222f445f88c3100e315c3bf880f0ef614cc2fd87110ec24a4411583b3151e12742108128893b116c22c849d09b508ae33d89b91dd60a4c115480f867a30522dac0ad01d200bc37785b5222e4a844fe45b5815a03a402c85750b6a1b323bdcb7913851b368cc88bd100e43122dac0e900b215d48cc88bd180e02b401786ef0bf64a84710917d0ec216d400291c5221626422dac5b902ce1bac0e28bd703e5128e2dc84be85fb337c86c40ad81d200bc3778533161e216c72080e9005e14cc3778b0f10b60bf430380590aea3dcc3b0919911861dfc460886311761f3c45e90e70a86128c056820599be25f44d38ecb137102b610280ac84e31f440ee42058ad236c43de88d3100e2be40d58e750b56134410283b31d9a0fa448b8f71189108160d585ab09a239d42b48db10f7a234c60388070f322be448d89a51382098c60985b50b5e0ee47b880f104e20812056c7bd11a6201c57c897b12f2243c4c283b306e633346bd8e010ad216d454d8e93015a081c6cf44a382ce0754687837115f222f446187990efe0c0c4d28bcf12f10fe619d87e686b72e3c4d3422b91be246c4c8897b05962fac82381ab0ad21ae47ee83bd0271040e02d905e81d300bc29980e9218603a43b08e23005d03a6081802f0dde03a491a8533020603a401786ef0456091c2ba8595021614a421089fd0dae22f460391711b7e17aa123c80f0a4d04a68a581288457040c0748c6710b600ba076c729094640ba074c103005e1bbc07485bb0b7a091c6ac835b01da2764526822b0aea1cc4461877f0dde08ac2c8897d07723ea45e6847f06e2199c39442478a6600ba076c0e9048e040c01786ef01da0d6c19e890c86b71bbc2dd85bd1ab2053c11585910dd2041405e8c150bf604947d48ca109723972076c02f0dde040c07485bb0b7a356411585910aea1ba412385fd1a5e0cec7d48df1029e3ea43948ca106e20e6c2f080ed03aa02f4077835b136e26346118b3912c90d6e36b88bd06b60b844d78979077232021adc8071f9108ae354852681d300bc29980e9005e1bbc37582fb05f2040c36685750dde1bac17d82f91ab20b7c1ad863715da051c2aa83ff0a5203bc1fc8a0b134636ac115877a87f345c443583b918fe22f21adc3f906b61ca4237902e8d9b1bbc6ac852308270ffc2a740e9805e091c29980e887f317643948413205d03a62fe86ef0dd60bec17c8d2f0e22356419d80e900f616540d7810b0a520fe42ec8aed0e423dba03dc5230a4e0ffc03d8556820700bc377810305e6350c5ad86eb1a76127c432914d029e1b34577859500263df412d83d71f0e0e4c239883b0c61040e08189cf0ace220253cc2af0475295e14783a89103040c01789fb0dde22043748a57029e21bc577836d2016) (q (ReplayFast.packedGroup 6 0x11418389a912f203e408b450995d614223a2d1dd199619bc63b8d468a3f27142c985c913c5093600689f8811b00344fc85990b2e0e0404687450b32165c126851f081a105c71a85551836020417a86eb038e04c43a5cf8718e9147e6a2824d811a0ad43a0824d0e96147c575911c8a3f02343a0824d0b32165c28f840d0102447463a837115922ba44fd8d0113ea48044fb451f811a1d04126911d011a0ad43a5850989f6140c29d8b0918b1093628487230e4e147c147866e811b16642cb8381049a331c04682f71f62036c20b908d028a01a46a38d4da2f627ea6a3d1dd16d63fa2046c24d0b26331c2cc8d47081a47b4846808119520bd41908dbf03c21bec4df89dd011a26626a3ccc71a8b164c2818b6719e134fe1ff8d54998f09346638f770b2634e637d89ad113234be51b8c09888a3022664ccc90e51331e1268599198e42346a68ca919961ca488e4cc7849a140c6d98e6702e2332c22f872921ee36fc37b889b198e3b82693c6091ed5315603284171b6509362cc8597070216642cb83cd18aa0bcc6938f8718ea0d9c12687d89a4f164c5b384171a2333c42814d098cee27da680c9af136234344da4cd981ae13f629d84fc98ab003466c83cd0eca1d3c3738d011a1231547854d09828e01a41268367050e0af45b4c1fb16d1340603284171e16053c6d94cd999b21c8c80187290e7a40bc1cd8417246a36ca66cc3cd0b2619ac6658cd916ce3e4412680691fce33c605f8ce98dfe228c594915e99bb2ec44c34cd98b32165c66c851f08fe40bc7d48c750101147e20b849b0a3e155266cc01b081a36ca669cbe71ec933067dc854f0aa211cc0a08d1b174932b60f88e36994f03e47748fee9507052c2ab477d8d3a11e4541877c9937196c9064c7d8c6e43d2188c73d0e821d0c2cc8b371aa21dec0b183110dd6426c63e86590c6215541ae872899230de431c8874991f0edc51143d1a2723acc5e643a787a20e9a227c765089d2c6658c86f698ab3154643c597028e05c42aa883b02c611fa63ac2f9002a095c876836697ff0cd47ec4bab9cda28c25b4c6f71142298c4fb8a4313e92c3e06d896c954b0be41884aa193f643f48d3493d941a26cc877893c950347342a74a79a0ce3cac2e48eea92db0bcc882839304fe0db2485c1ab130516a62d48a08916305b47cd48499e2612720b1c5970b32005a006c00d0eae058c380c53905fb3a244fd416382c600343ad87570dda21242c9852f164e3bcc17e88b1048e323421687bf1aea288476a83cd04ae0be41b38bd70e0122c63768b370ef61df451048499cc2212242cc53d0e6d21260b1800d0eb61d5c37688490ef61df467948498a7221243df8b69032343f40c84849a46a14e442484fb081a43dc4fb8dbf11de257c4fa898313ba43f44d68b7910ca19dc0d580f91a1a24f40d88a8117fe22c4060829f076e201c5ac87a507be0cbc2738f0f1445212687b870713ee27d43c489988efb165c34e84791216155c2df92568603004c00b803c82db06b40b684fe82c71df40b181090dda14f438b833b001a1d6c3ab87bf154a0c0479c477d82c61bb43be852f048d1df60b186ed0a721df438387b090170eb477547b1a4be15423bec53902c60424006875b0dda01344b692708ae7485c6d48eea8207040c4248a7882c700343ad87570dda058c2b987bf0a7a26d45b48f388ae714f45b483019cc247820b1c00d0eae15d42c98e6109e2150c3be89c7131627941d681ab17560c0409385c910160bfc27488631cea058c2b980d10f6221623bec9bf1306131c4ee47078a722c3a2d4c98713c2270c263d2991fe10036376889f00190c064e3898b136a38644f242a198ea296a006c00d0dda0c0426382a1154233ca263c4c7001a0c0444486ed1fd616a43a6869d0e0d16a62cb8706898f1bb400683010ef62cdc2638feb05e634ec5ad877d0b520a841c045a9966e131c64385a90e99321e34e8c928b530eac2c985971e56419c0099217035603e400f82cb040616a41f443018dda0c047f58e2f154a3ce455091e0922314f419e43019c5e3fac00686ed1a860c043a8874f0542166434f89250026485c00b8d091dd50c0600686ed1a8638bc7f585390e2204242cc874b07a213ec27f8301223d1b0e48886c2990306ac07c8c7f85c22ffa632c33724512ffe1968b2120e100367f5800c8177260c4df85c913b9003637680bb0a7a2ffc00684fa97ff14f43888e21221902ee37680bb17fe14e4550910d0e213166792836a97ff1424393800d1e4a140a05dc6ed17fe1bac05a80bb18a9227e29c889e98ab0a042814bff8dda2ffc550c5fb1541311e6bd89c28e9305343a44137826e26b2615c3d901893066042807f05f60312609c9e12196143a062c0c506dd30364d68c0993ba3f844c14bed93ce26dc7f0898c826f273c5bc813697cf0954328862e97af01946934bb39b82268a3bac6110eea1cca5d6c017002a03a25bcc2e113592dc652a854f228a010c01e84b908ad29c63758f6514e2196c394412f8aa2051c576812e96cb155c0a7836115e61baa383c3cf079a0eac71390ed002e004c49292170e0e007a466c607067623325aac2f9090e0d9c1b782871e9d2d365e089fe9697284450489a11406475c604910a967b28444da89a122220b8459cc20310592c9641d83d705f2020257bc5bb0b7a) (ReplayFast.packedGroup 6 0x14b44fb89bf1a72470a2b9c1090a763fcc7ba8527017e2124039804b238113e602085510622105c20d808d001a025c0a386a70f62096629681039a7227e204bc06919360542020c00d011a0c4420d840d0082025c2cc859723061a7c04090bd0c6e43d44fc40978b2e33ca020c00d0b260234188841b0b32165c04b88f9149e0d0449484ff089601043a0869f02061c9c4fb83710ae5010620d892909fe112c1a08417081a09640348a2f0e5242f41b882870516010400f8081046615ca12cc40d083613e4225834113f22be437b8899146e09648338f2b1016294a12cc6f7113228dc44d8b2f15f206bc04082590b8218d42a6817306e229ec0ea8b4118123c6a53dc3031359293e2c9831111f2023404b841b0892289627f8929817e02ea47cc08d081a16642cb85930a761a9c517872300621d0442490bd00791df63be8cfb002507364f2898b039a26d23a2c9bf13f60dfc8d3466b868208d2188c311011a28b47dc854f0aa211cc3358b6721923ec46c2850300d202fc3a287bb06c601fc0f28e3701751eee006814d18b248223a2c085166e0542335c311032118564df898313ba170e6538e3e86230c442c9808d0b862d9c8648fb10a06399c23d8473097234fc0348cad0b32165c046800d1a4e0d5c127c081049e170417a8f308b9317fc82445c38b260c4428180bf09f614ec0068290844b2be41129281185e4012188c5990b2e164c2ba808d001a2cdc4118ca302c6004c83388271036023459b81a38dee228c5948899149628dc27d85030a7602fc7958be31ada23e427483f51252109c0d18a2285b702fc148c291138a278c2e4898885231bdc4518b292502392c112c979176226a204bc31111110236006808d012e106c4fc4097801a023404b8291138a003480089891b0a140c4f180bf0b910236112841b011a025c148841705b636fc87b854f08be1bdc44d878d22dd0b6e8f685510a9e45e43a24225801a089404b808d06c641cc16d451f9406245450442258522400404b808d0aa20d8c6c28503017e089437291f919d10a4600680970a3e27144d9829123da02342a88ff3026a26241b983ad07a1147e148841b012e47b427f8ff30a5a34e21c9cd2f13590b6e840851e852302340c84225a10206543aa41e780ca11bc03f8150832349546f94097811a00340c8822508362954864824d0a9e079c22f8a01140e3fb404b8a0c83cf0234112819108362954179854f0aa2140c0a6829100ce0e4c35881e722fd0a460a686a308d6126c14881e91ec10a4690a85c30102007c5b885af0cee17fc4369216849b2bb48014225849a064404686150f7619ac20b8f87081a0bcc006854f228a484c30b847f098a09440f28c9705223e24372822505b51eee0c88615082e1034179808d0a9e2d9c909847f1a8e323467846b1879a48da112c2252341185e4b48f408c2b06448008d851a2106460468191083618520f3c08908362bcc512890903ce094417c90aa832300340c889f88c2b154452a81471b6516a61e7814d1e09147e3b28752832302342a881470a9e29540068db3228a484c82b825105f2147c64b86e503222da48d04191832227ea28fc54f14aa15440a38db3228a328417c8c8d094a484c1288c55205e0d9c37c83ab114222645318a3713ba27d44fb88ef12be24ac284cb79188619dc1f84097921a18e42ff8915133e21dc603910a811b025c284808d0836140c0068e890a76262405f851e8a1300342c9809713c6281c6518a01011a106c1e6850920020bcc4c48503183602fc50686390b5e19dc5d887bb15d21e34309823f18520d9a284c00d012e328c1e68a071402023420d8e890a06142429d80bf161208fc4c4855508be16a417d883b06e219dc006859313c615d40d588f90f761ef43c6882110be1ac430b45a99d1214ec20d85031612155422f800d1312328c1e68509047e02fc2c989e3140e280479285af0cee293c39486370356185483c88f8812f023420d85931d12140c29d80bf159243247d88c1b012e399c2d485bd0b76225442a801f1922222a2d4c45f083624342ff85a916661bfc87c85af0c7249ca04bc08d15920bcc2c98c1b1d1214ec20d8fb12192140c05f85990b2e31641e68af7012e15341b4836f063229ec2ef4c59a0ce31c4795409785e61bec04b8c5896672ccc80240978df6226c4518ae91652401404b8cdd13c1025e1e68d0d06e231d41b38081047e025c210908e9837164c744853b08363ec48648503017e16642cb91f915da2bdc53cd00314f12b26046841b0a063a2429d8b090aaa117c5648c1b1dc231dc66386390dee16bc9394c1b811a106c2818e890a762c242aa8c1b1592293e0068765149d306e2cc859702c6004c62a847e949f106c2818e890a762c241e68509056a1d3c52781711e152b26046841b0a063a2429d8b090aaa165c844873d1592306c23f801b1b99331e4d78e4b138131de4d88e4b1385306e3338cc89593023420d8503017e3a2429d859318362b2437d8c5991462ca47fb4c1b93c231c44c34ac9811a42243a1841b0a1208fc2818e890a762c242aa873d08be2b2417d86eb0b5a1bec44d878d0cee1862564c08d1d1214ec20d85031612155422f90890e86142411f8f250e5218dc5644117822e1bea564c6ff11361e3433b8616822f228c594889b165e17fc11a823b03aa))) (q (ReplayFast.packedGroup 6 0x106c2c9800d00ba1a4c0c6810301021704085418d8b2601040468599017610340a8810f08361a4c68d8d6f144905467bb86a724820202098d21f0d920b44912806901021a9c0d78102821f02ec20d859719e60232085c34107461bdc44d88a315d22cbc5948225017e05cc2a68635031a0ac431b824f1865040e0a28eac8177495405d8593001a0b6c28140bb8b32165c2ba800d008201740468e0b166e208c3be81630602010c37d845708b2228c267853b10c62e0c795403f801a0bcc7c3910512da16a418e81eb03ca053c0d68343007a00fc658408d82160234006804100ba153c2a88b67017632840438089020647b427f844b074e47b46508087082e106c020800d0dce043c1a18fb7124232a2087cca10112021c087814522460784098410f80d205440f582d500323e9a081c00d02162d9c046854f01763284646841b082e0bcc8a292131f0e079414883208177042c5b3808d0aa2153c006804100ba3ec486485031b0a02fc081869b0d321eec05d890d0b7a16ec0f392268207042c28180bf1b0a4324046854f16ce0034020805d020641cc3aa86e5121a02ea081c10b1b0a43247d8808d0aa2153c006804100ba0534081890d15e616f42dd8af708020c043d392268207042c28180bf1b0a2d9c006810282170734006808d0346153c6508c8d021e042a0e6c1a3021e47b47f9410f8346103420d808d0082043c82b869b0d32155c52a814d2315043e04681a30836003402090870a9e1544650814d028e323408781cd161209641d58357136628344f18c8113110d5e37d8899146e303212cd213228a094417c804106ce0a3c1438258839b04b405f89f90df2226c59781cc857b43bc1e88988825b06b429d812c83470644046c041011a165c2cc8013057a1a6c71a81a3082e42347d491f3028a01a416884f91add0cfe0258236834701042cb8599011a004c15e8417211a051403482d10346106c71a869b23e6110c22491750db10af60468fb1011a0af42cb8599002601042fb869b003600640d1850301b2399c336847f0bc2019c26c905d03e50af60468fb105790c466ab80bc857b165c04685990026068c2c9808d19b224a428141a380360104843814f1f520bec1e6836917ae11fa046c5990b2e068c20d8381034602342cb8599082e1034040874b23da0bd4006908d16ce32a42e18130834716642cb82bd02c6005440d88270b2e16642c99067001a328c2ba81a2857b02348648041057a2bdc3368c50857b023428190010b260034148c0bf020733a44fc408d8b32165c046841b02060e0208bc3cd1165040e046840d0102106c0068593022e040c8468b0900821a6c2cc8597210e31d40a38a5707520b4412ccd6f09fd045e046908d081a020471a853b23e614ec020869b0b32165c2c99087001a0f3463a814704ae295c1d48f2716aa00c4168820b0daa0cfc2238f9a811b16642cb8041011a058c00a804306020e042fb845709b211fc2aa8ebb1b6502362cb8041011a17dc57b8e891686177433089090a7618dc336850316123c942aa847f003a07cc28180bf001a01048438593022e2be449e8ee10df621d4451837916524a0208bc04105a62c2405f800d210e164c1e68c8706d60d0416f82b1022e24f2096d097067e04b2127c23511520af20e6cb79154102362c9800d09f636cc281853b017e3c940b482910a0602fc020800d210e20ec16f89f90df6226c5978aa080830234127861500823d747d040418622106c20b80410c2a023412783570e76003434f825903991cee27c867286af006443c83568c2b0034188841b049e010420b840d011a2a6430a873b19f635344fc473b86220104127873b0836023454c83808e77023420684170c2a2a6420d8085166e1a7c04090bd05ea19cc14681310aa1185600691dd16d62d9c517890501c60bd419085c3863a15ce0f08342849f01041888417011a164c2cb8599049e0bdc06d80130d3e3ddc6ab80bd0a9a05140348d7909f30a3c1468c1e86af036c8ee8b6b1eee06bc48c8a2e849f16642cb8311081a106c1ab808d0622103420b804109f216642cb841b001a1a7c04090bd05ea19cc147828d1f06093c81044f9a3ba32fc482873d1a8509663728c96839b407c2a84041839a0104188841b011a00342a88cfd1eee02cc12c84fe839b02342cb80410b32004c59b8593062200347bb810b8216106c69c410b936627144f18989075a3862020c08d00822a6400683110836010420b840d011a13e40858cfb00fe1cec03189f90ae6039430681cc8ae70234188810b09f233ec0068572839b105c39d810902ea106c37b889b11322ba45978a37149607340fd89fb0b86185422584fe8b8700e457c89bf236a080c4ca894712ee170c4ce461583be08e20e6caf9039a27dc477895f1256185211cc34104711cee8de85508ae7106c4fc8573017e3fca2b9c6f911362cbc57c87451359042e02085730e761bc4296810b0a4d1cee2b9800d0622106c0468cf3020515ce27c804106221034046800d0a7615cc3788ed5002a1a7c64b45738622105c35380690a76003420d84f9008210340468cf30212212401e85c1002a27e463e919a89f30034188841b0082105c206808d1512154427c814d028201fc0c9810900d228bc2e08729174a2be41b8828705161cec37581cb0ae62c241a084ff046a) (q (ReplayFast.packedGroup 6 0x22845318a4303f6475422887430e8202ee37b88a114c6315c44d878d13be16bc85781ef0bfe34843948637017504c627184e11cfa1dbc417840909a209d492e402980220bfc00682930aea04c44e886f7125e258c26e8899149614440c18569084e00a2098c59300220bfc00682930aea04c44e989671266432c37b85af114222645318a4b153e14440c185690053109437b889914962f8c07f80fd143e1eac41580cd108a124401441318b5e04c42ba86f71132292c45188631b6205420c6c4250cee137437b8899149639e444d8ac115ea228462b881105e20bbc3b483df0f5220a407b80cd092621120b5c14f15d610a46a4415183061374288889b15822bd44508a63008104c600685750cee2eac21384250dee254c47188a11132298c51b8a4b1486042c4a988e3025b13a43708c8f2099048e2c989dd13ea048c4fb412b8446270a091c00d0dee22645258575139e394c0c1889b15822bd426e88a310c636c44508a631b7e010654f8040821f2a7c4564041884a22b2008c00d0b26004450089b3004a0f3450386770b5e00344ea85750b26278c2b484dd12d624dc47d8293187e10940388ac115d21e344fc9201141a40b43a080410a22214c42b8c5714c6203452181fb025602e6212842709ba3bdc1038b9110520f7c2498e5a808319dc26e85af187e1094213896b126e23ec14982e114d203fc07e8a4307be287c438880d01720102038c67709ba16bc61f8425084e25ac47d88ae802300444ff89b10df6226c1708070820701041ef8a1f0173090471440718b2616bc00690cb102101062138b9101fa0f7c50f879f03b238a2008c00d0b260104008807113be26ec4d4803f85c60dcc01f4071808200342c9801109ba15d437b889b114222644518ac114c6292c4318af5030639e46d88a3700e249ec4e040718aea292c03840119396269c00889b8808300342c985750dee228444c88a314c6292c4318db10082269c4d788db12ea26a41f88e6d219e109c6204041801a15d42c986f71146218c6d88899149628dc44d829300822744479892f13be060c72980b90dbe179c1958b9101fa1a3205cc59313be00344e882e1118d010600685750b261bdc45188631b622ca44508a6318ae226c3c68b2f15d22c741e6808d0526040c02088e71246172c2d78a43184a15a490081fb13ca40b43a0873d110204b4098896512fe02e4095815102d502e621086f71142298c44d8ac1079a0fb40878081016e31b405c828106e242bc7738ad50bfe012c09181d5055505ae204882f10661e840d285ab1c5212a47e241318dee226c597878d1142315c2d788a310c615d42b4812d110207ec56080ef021e04ac098815189a2081c2d586b904ea15941f090b8821f0fb41f7810e82630a4c204882f1066081c3d080fb0ed504b60fd80bb0c6e18ec31e872916f60dc40108e148083040c37b889b1582226452585751ca6060c57a88a310c636c44508a63008104ae17382e501761da431d8dce821f020427b814f05f62872081c00d0aea1bdc45188631b62226452588a114c6226c57485930a86238c48f89cb240219dc5218c25084e275c1f88103021729a428841038dee2284531867707e2315c44d878d165e1b8408183851555040e33b81030d6a3bfc48a82c909a61e2a081c6370c7618f43948b7b06e200845d740bb8d6a184c15f8a7c811b27dc4fa86f71146218c6d888991496228453189cf11de27740c180719ca6010693a8a42807f01cc2799012801b023405d80410d2633040818a2d00e22d9c7958fa1002a3ee400692091442010c5569067210e249441380331036017408781ab0df6226c4528ae90efe00fc7758f630ada3a7c2b58fdd0eda0ebc742403f80e22d9c04680bb00821a4c66081031f4228b400a8fb91442010c5568551243e3d940a387bb017e00fa038c08d145a040c05d80410d2633047139087124a00349048551026a1bec44d87cf00e23bac40590d680e30234516800d020602ec02086931982482484389251c4e0e1c7d08fb9002a0b8451086fb11362cbc18280bf0606075401e805b00ba154466981470dca04b43aa823900e1040e05d8041011a1a4c59b8085243e00347dc855121c2040c5b3836309fe042c0a2816b0102350c17a8fb70ae60c82081c08d166e021405d855121c204ac3068102825702ec2a88135011a3ee40208b37010a421c00689c5141a0eb40a882bc8207040c02080bb011a3ee459b841b010a054469c4103811a2cdc0428363017716642cb85930aea0034020805d0176040c6518163144200541808d55021e3cac070853b02da04aa087c015060206ac37d88a310c616ac267845708360e02081c08d166e02ec006804100ba487c349908716ce040c098806301c6432427f841b08861b4436c8cab0c6e0afc1a18d31186e0dc443a89c51192267a081c0bb16ce164c0468041243e1a4c39e8d430206103404082f701b613fc08581450621042e68d806905a235ba081cd43166e164c28186c31a7e399a05dc1030176106c8c141038082003402e808d243e1a4c08581310d4e01040468693243e003402e810b0262421c08783a30176103420d85990b2e164c0d781030102170481e86350a9a24a40b941319a3601a416886d2821702ec20d800d13f21664020808d017610340a881af210e043c1d181310e86) (ReplayFast.packedGroup 6 0x315c59783cd1f222cdc149826b0482160c2bf89af147202ba120c6f71142315c1358a6309ba22645258e7911362b0457a82930b5e2a7c115c583143e169413a8e288383048c26e86f71132292c44d8ac115ea228c4318a371142298c04683cd002206c415a8f910cea2cdc14985110a1e36c40e0810b219d07064d78b9119de42720d8d02d079a02243aa86e50dce295430b839b0e420e644b492131f32177c04081c1090e078c16e408d82460f3459b800d052606c433a82b51f2202346df86f71142298c26e8899149617b42f58a9f13ee160c26e86f71132292c73c88a118ae09ac3cd86f71142315c135850d14c60fc426e8899149639e444d8ac115ea28dc29080b9135906c626e86f71132292c73c889b15822bd4452877f1142298c5978b371b7e0f341498011001a1d543738a550c2e0dc41cb839b073215447cc81350ee202040d8808d153e160c057822b13ed02be51b80af135d08ae1498c250a1a0f7c3ce89ac811b141c0464123802224c4006822b00220424091857f13aa0904124800d13724a440b389a703aa40ea124c00d13a627544dc891f12a6238c4e88677048b1bfc450889914c628dc1f88ed0848300344ea822b1372004408481230afe254c48f88e30a0e022437b8899146e4afc1d68ed121b20fb4219804b0a9e08e625c9076845700344ea8011166e335c4e7800d166e27441e6822b13a619dc37b88a114c617b411c82b515d62bdc097901884730f34006875520321b94097c5ff025d048e11c800d13aa141c1498123001a1e5211cc00d13aa00441e6822b13a62cdc4e8867717560f3411589d312a6238c4ea86f7114222645318a371496290c085c425084e04b4085422b8d361d643a9418199120602112c57f0b06137437d889b1132229456087cf14961dfc57a8e79191248743c887970f9604ec4df82e91b2607661ba83e304d20d1a0c0d21d18921db41ba83e282c7427c7d54011801a01642cc8597002200540b18013001a44040088ca3001a165c2cc85c70b26419c00a81630026209c40d80330aea060400f86fb1132292c7298183084e109400685c720ea389c37d8899146e0b8482680ff01fa226c52583b50d1a231a0c0c1630b32165c0098015001a171c37b88a114c6209c40d859320ce15d444c8a4b1ca603f40c18427084a03fc5118a43111628dc0198ed11dd60e042dc8653205a1ca481787411a45048626e889b1132204452585b3030604847294011801a15d42c98011166e00940c085430c1607640f34127824e1bda0f3c9cb13ae26e41bc83ad0df60ba41c5889b1132229457487cf146e292c3bf860f06920d2c6bd81b91d0e0a520ecc6f7113622644518127158228dc431803b23aa109c2128af51b623b440c54181802224b4008818103b216e4006859300222cdc01286f71132292c4518863146e226c56081e713ba00342ba85930526004459b80251b6208940d141e7801a15d42c98011166e009437b88991496060c4ee41d98302079c00685750b260a4c0088b37004a1bdc44c8a4b1146218c6d881a3146e08ac1d68d7b0bce1e8c0ec422b801a15d42c9829300222cdc01286f71132292c45188631b62068c51b889b1582089657a803b24f5079e00685750b260a4c0088b37004a1bdc44c8a4b1146218c6d881a3114a1dfc51b88a114c6226c5978c130306239c49183ad05d22ee419681cd03b326a425f89dc839b0ba41d6837318460c145a28e43014239a468f867d0bd5068e85188df1376143c28880fd01fe0f7c2d982eb17b506060088b370b26003401282930aea048e4e589d31372040e48f895311c60eb417486ff113228dc5258d7b065a081c07e80ff07be39b4287867d09ce3b42020cac115ea13742d780408023003402c80110b26003402e8103004a048c8ea800d139626ec83a89a915f20dcc37d83ad1d72226c44c8a3b12fe2cbc51b826500962df479482d30455048e2c9800d020600942ba85430246060437b8899184216bc2b38bba8303238c4a9891f13a2335c4dc89d70df605ae1bc889b11322ba43e78a4b0ada3d8c320863f16f60544408850f05e20bbc0b541518f8a1b842748baf048a0602091c593001a040c0128011052615d43ac90750492137437d88990246292c4798963138226bc72983ad01fa3962091c00d0aea0044081875920ea092444d88991146218c6d88caf1496060c212842709ba39e45608af5146e048c76889a4824716bc91d89be82070044006902521d2003400890250b2647540068011204a017408190c3024616642cb8af70cc21ff43a587d882071bec006857500221aac81281510ace0044812800d0aea1aac0a8889b15822bd444c8a4b0306137473c88a310c636c47298a370526280c4da85af084e10940d180fd01fe29a408141a3884a109c17382e507be1da40d2883d0aca13520a8c8e312a6247c4e88cd7134e275c1c386fb10ea226c44c88a50c8218fc5978a4b0efe15b43b9879316f61ebc3fa8151111a143c17382e502d710943b441518dc213a45d78303060a075c06781ab0531049e44c8a4b1ac9048e34d83cd029e2bac58582a91f0e136436a849b1f5100460068059002100a609389768023164c0068029004a0f344ea80110b3227e4091873d205a44f2091c2f30dd605ac7f640298b26004400681230052277c4f085cb0dee)))) (q (q (ReplayFast.packedGroup 6 0x2ff452a89f9110205ac44940718246071434f800d008202ec8ea86cb1c621bdc44d8ae9002201c405d800d02461a7c0e2804123aa1b2c08482ad0de202140e689fb1ec618dc91286d5024e1aa421d41cd801a062a0e2c01102461a7c05d80710082325c37888e712ae279482089ba82471bdc091807100221a6c00680410176475436582ad0756062c44d82b7038a226451b81cd0f9e0ba473741cd82121bc461b82e9065a03bc5568527088214d411d823703de0d020e2c6f7001a00440e28dbf0a86058c378889b114222645318a3711ea25bc47f8a0305d220447a3832d01de2ab429384210a6a17ac4c5868701ea40520e2c8f5138d058e471895313ae26e44e883790df60ba444d8899071621d43e78a370c7e1904750834a8247004400680410176113c8ea40bb80e2004449880bb0212048c4fb8239002201c449880bb0d3e042409181d90d960eac15b82ad04461bc40e2812702c61ab485284730022042437b8899146e1bc41748bb9065a03bc5568527044a26620e2c0110d3e1b2c15682b707561bc408485c10dd6350c16f81c50df2226c59791b5114a1dfc44c8a371142298c90e86f105262ee46bd832d007203bc5568527084207342208237131d08e60088071126202ec0848123137d089629a8441047647741a04223801a273a0ecc01100e224c405d80410212048c4ee41b1874a12e411c8c4f08a5058e34f87550566058a093cfb9010102ee008807101761bc4149800d024e274c49988f7138627fc1d685af05d21bdc51d889b113222943e78811146e1dfc623832d040e03bc70a85270fe2154409a853503b2261c1668e12824f01c405d801102121bc4006812713a2270417486f7075a28ec44c88a5133628dc3bf832b065a07ec0778aad0a4e104c2a885350882261476f8e1107d226bc15f823703de078488d41278dee02ec00888a114c61bc40428c2508422ab43548fa2817701c40208011137604244ef89e1001a272c37b88a114c6290c0fd8c2511462ca462b889b0b5e172c85782e919de20444ee87a3135211440f780c7055e0ab405d40c791ce248c4ab8235046e0cd4022897f018e04c2038c041001a0f3403881270d361b2c8ea412780e20f340208011001a418c8ea407180221bec4508a6300e21bc452a8127110202040b5d21500ce19a48184127879a1b2c33a8011166e295437880851b7e17ac2108fa280e3004402089310df6228453183cd166e277c2e590af00e20ad457589dd15ee04ba038c93103622772020c00d00e243a400680710a8601040b5856709ba141c149896f11fe24ec4e382e9075a1bec44d8899114a1f3c51b8a4b0efe330c196818d1912081c07e83df024e15fc0fbc7970f2215943e58b7b1d2607620e0c57f0b6216cc3b580fd20aa178c115416b8a0e238c4a9891f13ae26e41d686fb06f238e40f385af02d501060388011166e0f340e080410d3601743aa86e523b602242a8854f028e3284486404180e2003459b81c100220f3414987650ea619d40209176821708ac08540418dee22845318899149613742d78a9f0bd6474c26e86f71132292c73c889b15822bd44508a6318ae09ac11580410a2107060388011079a295459b800d0526150c4eb8cd7139e2bdc046869b00ba1d54373810e83032a140f68068821f1bec44c8a4b146e2284531889b15d2254c471810f134e060440882eb05da06341ef8bf703470c9c2f7418d8b063d420c0c95311c6139c8c89019025a2ffc2138f0f12f9043e1c38a27186a2b52046c9d112a6238c4e986f70c7219dc44d88a115d21e3462b8a63227e245435a86b307e215ac2b68273094e1e2a038c0111262141c006801100e20424012808d0246043c4e186f713fe16bc00682231135048e04280890d3e16e43298d03233641ac8d78550821f0034283812300e20094046801102120a4c37b889b11322cbc51b810f030206340ea85d303de2a3a0c6c089002246e40fb418189ba1bdc44c8a4b1cf2226c5608af51142298c62b85af0cee404c6128a9f04d608ac28885690319043e00685070246137401286f71132292c73c889b15822bd44508a6318ae0a4c4a789c10b5e19dc54f83f10456043c288408d8246141c0068071004a137414985430dee226c44c8ac1146e292c57a8e79011a259c4e182e9198604f4085850e811b00342838071004a1bdc452877f1142315c0468095012609ac4a786bb075a1462046c54305260034283812300e2009426e86f71132292c73c889b15822bd451b808d137e04f62bf83ad1da20024112408d852600342838123004a137437b8899149639e444d8ac115ea28dc04640af95ea060450f408d8a1e49ec0d14071824600440468a0713f206c415a83cd15d62bdc0578b3714020a4c0388583025e267c09e8869221504f64d9899f126e23ec5978569059619dc170910b1932301c09c913480e30f345758af7015e26cc59b8a010b5e19dc4b5893711f613741498c3f00e2109c597812f133e04f450f82e1193238a209ec5d1172102be17983970c2d023604683cd002206c415a8aeb15ee3e4433a8123166e0d1426e82930a861bdc44d88a1113222945608a6314962bd473c81c107e202bc4b389ff1362160c2bf85af219e15a43c885eb0f961434097813d0f3a0f744ce40af89ba1bdc44c8a4b1cf2226c5608af51142) (q (ReplayFast.packedGroup 6 0x1782057c9b9075a058a046c9d7138e031c501405d801a00fc8ea800d007e0234902805d0ace1bec44c8a4b024e226c5608af51142298c26e801112de280c03a818d162e287c057896f1c5215442a78267028e4672057c0410e92249202ec05d0446003466b80cd13a2275c37d88a114c62c5c0088a55015e28aa066c00d00821d242e340af89460be4087408d801a00fc8ea800d007e1aac2a180af011a275a057c0bb020645da04fc8d10d4901c613f8260807f003401f802500e2409450340718022010401f800d004a482c25289e313aa1374500896b126e23ec0388805109e21a4442818d2216267c05789b3072e0bcc33b8c25162e33bc1f880cd07be055404f82ed14de4134696924c815f280400689d509ba06340088041241612944b5893711f60b84057884b1002032c066c67701722c5c09c8a1f0d6618ec3b640af894a13742b482e1031a19dc11d80ae80e31294006802513c62b04038812110a6215c5ac8a630efe217c1a2800d13aa24dc47d871b019a2c5c2c181a5076e15a40ec4121801a275426e818d019b19dc00689d512d624dc47d80cd1012315c53180b9162e39a2085c1ef066a0c6a066c9b3068a00344ea896b126e23ec38d89f9038a0eac2b48677015e0bb41208871180e1dfc44380b9047239a431d82c310320f8a057c677209a0cac1f882091cd2301c44380b880e3129433b89e3001a27544b5893711f601c4429885718ae298c40680b9162e2e44734407193c600344ea84dd158215a42528677004a25ac49b88fb002206344fc8071133e1ddc09783ab015e202462b8a63017208e458b81390c76101a057c2e1158219dc82683f110e2301c3bf8887049101c6101910b14ca15a433b8a431e52301c443823a807f00fc03889df13fe41d44d782e1001a27445e58dbf17b501c601f807113c22f2c4ee4071807e02bc03885af001a1bec44d812b20ea2be45ed40c78b5e06f2057c03f00e21bec4508a63162e409426e86fb1132292c0c6889b15822bd44508a630b5e259c89482ed05d60f7c0d1851280e300342a188e3123e335c4e99075134e1bec170889b1132229459787cf146e1dfc81289b9075a35ec5dc923b06e635ac721923104120b340a887f0807f003401f89d111e624bc4b189df09ba1bec44d8899114a2b0451b8a4b0efe063403a8071138209142b280ae80eb109c0914071801a274437d8899146e2284531807519de0fc40388209076a0e72038c4dd1132292c0c688a118ae226c4b1892f11e6287c3cd876b0a4201c446a4075801a274426e86fb1132292c0c6889b12c624bc47986ab0cfe287c3cd87ab00ea25d44fa81c5075603342f485e50a260c9c40840758df6228462b82e117b601c60e08120807f1aac006801100e2042403a88e71246272c4dd85cb007e0ba41d686f71352231476c88a11146138462b8a63165233bc6128a431cfa07ec4ee882f03de031c15f86b909a2102203ac0750176040e37b88a118ae19dc13584dd0b5e22645258a63153e0fc4521889b15822bd41048a690456394a03ac8e312a6247c4dc8677048a01d42bf810280e31aac0068041002201c447389571246272c2e586f70b5e2284451886d18ae298c5948995148607ec10480b902d6129408589a905e60e5c4ee81ef00c20c6c05f833512fe06ac557410b8d56172c00689cb0dee228462b80b90b5e21b44ca892312ae239c02080111cd2042c4ee416ba106419a085c6f7114a1dfc44c8a3702ea0edc5c49067171e0afc07a897f0bfe0cfc52a81e3145502e6164863d0d6901c605c800d02d61bfc45088a314c62ca403880bb001a1fe437f88a114c6226452588a3165201c426e8a3718ae16bc54f810a83b339d41f482c91c9d033637f889b114a1dfc64484dd1132292c0c68a371142315c195833105da148407c80cd108a15941bd85191892169435d41c58852051c1264071872e0bcc521901903de01c20b5c00d139e02ec00689cf02d6129437b889b15822bd444c8a4b146e22845318c57021505ae020801102d504be1128755098a29542a98af303b102e600886fb1142298c44c8a37038a04bc525812711362b0457a8c57008202e4252810b8cee09ac6128a430412042a124cc8904d62bd426e818d047218ec62481da84830fc45118a42847709ac57a84dd031a0ed450f82390c76372a11cc26b15ea1ad4359848d1891089637285ff14aa15440eccaef028e2bb205ccaf509ba420c00a8013002e389c41382e10cee16bc61283f114862a7c10480b8839b0b845ed412f801a238c4a989a70cee30941f8910b14862e4421389931446027c251812e838b00344e7800d0df6226452581270ff228dc4508a6318ae226c5608041002205ac25281c50cee09ac5bc89ad184a0fc452183b5017329a405c41c58df622943bf8899146e2284531921d0a1105ae8418380824f00ec01b88b71245048e2bf8182815f0ba41d684dd054a163c05740bb807600dc82a892280e3018418d80bf066a2ec44be4041801a0164038800d21d2010403889e301761a7c36581230b72194c0d3412380e227e205dc071017627141d682e9002224c4503804113c600344ea8bfd010a022450089f9021216bc33b8123150215445568527084210d429a89891c2226cc83e8fed028a2bb42f081ef196a267a091c01b14bd02ee03880110082) (ReplayFast.packedGroup 6 0x344b942bd857a262a161cd6914210af650890b5056b2db445e880716b234147dd42af92fa27644dc904313990ab655a8fd0855739cc006818285430db41b381951ef90a4e4e589d90376273446e8a9d0e65060e149818313950a661dc8f0c852b286c4ed429383063352148c603157d08e6170823885033c144ac836884cf2db41dc8265a21222f2131caf904ca15d459380ef194a02fc127826715be098a132c52f1bae2be41278b6d117a1e64131918722e5098e57c82a0849f207455a8821100e2db47078fc8832f065c126c41b1eb109168b887df117a201c1334197832e3d6211cc3731cae2e020cbc60707f21bbc2978abf049a091413186ef152610bc3ab8b27047216840cb83d5082e103429784ff017e093c115d02f04560da2127cb270aea09d479142398aea105c3ab852f0dde13fc1278595017e2c2471a826515f209d450589b713923c341b98e57047109d64df89ad233222f43cc8af91bf1099e57c8fc884cb122c81791f710760f62131c60707f21bbc2978abf081a09141318ef3087209940318ca507923c9449c8f3f010a0b6482d87290dd61704665426584c60f2429780e509fd098e297819b0491096650589b713923c347008b210471093e75f84fe849b1bbc44f42499e7e13fa122c6030eba381a120c55900b227ca11dc7611c0d08e61b98ecb17662e1c4c6422b85f62a92112c1d50615088e1c18b95184507de7518dec83cf16dc4084157870e055a0eccfe110062ec20e2c06915da33420e0c6e9080906c62cf800d0b45068e006802a8307137c26e89da82f7038c27f4179882a140a0b5c1630bb20abc22186d082c7176422186da82ab080c53b8bc482a301646c441238ab22762017c02f0ec640b438d8889024500be283802f029739844fe4131939226dc2838373075a04c209ec2f3063a3e24071828d00d104c65f6898d100e20845e6412f900e0582095c4e51269048e4fd80bb151200343b14109809617fc205410582f605e419640bb820a02ec506800d0aea283c36b88bf18ae22f46038799140216bc50386771e2204a46778a07001a283c4b5893711f61d8c844902d08a2275401289c51366141c6d18dd9026102ee2ba800d173a041400685750176107c50840bb8aea00343b19089205a114405d8af90cee1be476c85af165a228489589d9120624fc4b98c5714c6141c559856919de04c2082c9f90aea107c081c00d13f902ee5029181140102be0d286af1711027e32889410da501d60f885da80bb005c6de4041859209e435a403f8c7e19043c74011802e004c00a888a801b003402c8075001a275489e801100ba2a6402e809f00ea00fc02080112412271400689d50de202bc5568e03020e066423d89890d9604ac3e689b2815f271437883ad241200344ea80af024e10b44c4812b21a102be9048d350d95017604f803f0022042403a803f0de2010400892091966017204fc075001a275489e8075001a275401f86f100820044081809f110202ec0578aad01de048c2358475098a40bc91389390d960f5c0a78105075609844c4896d13662e3c401896482471bc405780870aae053c7d1409f82061bc404f908324d1027e217920a80eb01d401f8011013e04267c988b4813f027c03a803f0de20044043926d015f1bc426484c116ca1b2a04fc075145a01d401f8011010e010404f8f9324dd027e03a8087007e1bc4008926a80eb027c01f801100821bc408780751966023204fc011008200fc378810f1a6a0044020803f00ea027c08486cb015e048c2dc8322824701d4008800d007e1b2c3788041013e043c0918e0315ae11ec077810702561bec57c8899114628dc5948ba904c5048e03a8011001a00fc3658041013e1bc4087842d024e04ac09189ce825745546a18625150603a2093c1071e79048e4df89ad088a187a057c61b0a9d01d601f801100821bc408780751e662b5a03ac543001a004401f80410de2043c65980750ea21b2c35280bb015e1afc08486750842048c2168a810aa2149c0a58435008617840f191fe824736fc559410f80262eb204fc6f11eca196c12a839907ae28fc04f8ced01d102ee01f86f10082004452a90831759027e37883cf21da005c0744075807e1bc4020801100bb027c365403f801a0174012800d0176017401f860b0a864754087818b09ba1bec44d8899114a2b043e78a3714961dfc57a812700ea063417483ad19864874644832d041207da087c9d703ce26e41d683791c7102ee008803f153202ec02e89bb007e004408785b90df6226c5978109097e059c4d4812183aa2df2087c0bb002200fc02e800d125a1bdc44c8a37021226ec1d68bb71f7210cc0d8854e817700fc008805d02120f0402e82230176150c37b88a50efe26fc08783ad2439043e37b8899149601d444d8ac115ea28dc2228d7b048a08242f4813d0305040e516920a80bb00fc5168103079e003402e80412505040e01f8a2d00ba004452a803f10f60034020883e819b1b9c3728891199d02363aa8b3b0ea10176008803f011a01742dc8a7080bb00fc02e869d008231cc008804107021fbc0a68f8100fe3d94437925880bb004401f808d00ba1d547cb8d0e811b1b9c4448f650e7e346202ec011007e1d545168c92807f003402e89d5007e44f202ec00d007e150c02e91d5015e159c04640c783de))) (q (ReplayFast.packedGroup 6 0xf62150c3cf079a004213fc69f012d09f6377894481b3036403f425f93462ee44e441ff882a17720fac25d247d071e2dc8c5a83771a441e28732830f16c46fe4185883617220bdc40d08a504ce2ed85d903e21074034408383321d52040c679140d01fe03f808301020042087c1410aa904262b089d881d70cfc33540e995b236e2073c8d9153a237205bc76b1cfa0fbc27b40b1866a042204bc59d0b36004202ec03700723f9202bc5ff1685010e47889d2802f2f6400b4033a1aa1d3c2658750802f13fc071803301b600ac00b8d710e52196c633403380d20174394402b881a13ea00ac39705e62dfc3ab875d002a006402180330056036c05b831d152e015c386870f00ce14045878149206a2122015c04300662dfc06680150eba1d5c01582f3072e039c94280b1107603a404b83d91a3a4ada074c6ef012d039e00a801905e60e5c54b80e580ce351a05bc033002a1bbc0668b7f0eae0bcc1cb8c1f0a5e065c1ea8eed07b20db404480b71f59033600a801b00322dfc3ab805914aa3ea47d8849f1c6900ce00a801905e60e5c21480b301d62a5a00acb7f0eba1d5c01582f3072e400c0198043002a0c74073928519960db441d8b0b0c4201641ec8d1d0332033438186ea819b033404bc9dd1b1203944e689d3037619ec04b40e58682260a066c6ef0a4d00565bf804300660164801875d0eae0bcc1cb83370e0a00548d5806500c60b64375401585e60e5c1468eed03ea3e441b682a1002a00740e3819500ca332c1ec8635011211f2021c0432006194c1cb82f30f7200cc31b8b7f0eba1d5c015928506da2c2c11f83ab019a282c50289a320de2f044398dc4819b45c439988bb117e1e3462b8bc115622d32021c39705e6400c5bf831d00c21c142e686ea8067400c5bf839700662bb433380e3027a018438785d70a0900ce019853916fe400c3ae80430cde017625084fa808705ec5174033a0062dfc3ab865b0cd23194633402b872e1c9c179839706720c7406e8ee500b2035400a831b038609fc3ab802b010a098451780170b7e01a4043875d08e2305a015c2f302a620ec1ec8b0a802f020c040807f003d00561798397206e3e42009c4bd0939004600f92090022485c015906d0dfe22943bf8899146e2ad44508a63002a005c0098043104e206c0198a2104060ee41988f530dbe0bb45b6805d0e6617bc2ba850d030e1a448338a1f0f2214943db81010a5a225c70982c51c5101765a3868f096217c202dc6e10dba2f143978a3a8057005c00a801310ca00344ae8017002a004c17e802b0622249201ec899146e080c4508a630bda1b7c197832b030a16c42f881ff15e203e407e83df0ed22fa4747402b802e004c00a80e48023005400b8013070200ac44b801101ca2252008c011062241b2015c3470023007c90486f711322ad45b68133019a226455a8675003e1cb400b8015002600f402d85750b0215ec3979067108203a401583d9021e2e2c372867b00220174326862d0c5e11cc84d825f00fa09f411b40cd91322ad433a801f24121cb400b8015002624943c085750b0215ec397906710820f640878b8b1c7200441bc80cd10a904ce1dc801f15724822074c6e7002e00540098b3f0e6a419c2ba80e881a7080c399882d117a1b7c7d2409791ba162c6cb401f812e005400b8013008600f4069849d003e00344ae8015002e004c29c82fc81a7005c00a80130ba9007e00a8013002e025c00f906d0cf641b409980d320ce025c00a80170026010c01e84dd112e14e42ea849c8267034c83385810e6222f45ac80d320ce025c00a80170026010c01e83810bf6127429f8be31e55034e00a801700260c8c1804097802e0054009809706460d8a04bc015002e004c021803d0c0206c418585391fd6116483683d9082e034c4209143002e00540098827103600cc2a884ff02d202fc870809723fa0bc449240d3802e0054009830b0c0200f4021853908b2106c7f5906d20ce0c9c7e888bd16b204ac2ae8f2b112a04cc3ae8f5501a50c9e3008015002e004c021803d00b60c9c1b1906706ae3cac29f8cf7119a1b3c22d43638c02005400b80130086288429980590a4a22e42d04357802a005c0098327112e0d041a3d06d001a3ed21a0c0f915fe2c7a193c015002e004c021803d0c0214e47f5832308b641b483384cf0772160416d885d1e550c8e3779124856b160415a4311801a3eca185c017002a004c180c30100b22102180c017002a004c17ec559112d0bc671380ed87720b840ab40e58836010c01e80e50bee197422c84570a761364178850281cb03b420d8d850086020c01e8e890a0614ec07284db08ae1714178c72923ba3c92072c0bf00fe020c04080650cce29e407240ed810601fc040841b01da01940338667038a177c2ff85fb242e07cc9049003123a2152076c08300fe020420d8d8520ce007c0218827007a206c26d8a3d08ae14e429d85ff24123cac0d1921712ba11f437f88a11132298c52588e9119e162421280f301ee0f7452180110ca6177c07692a685df018c12a8faa85bb0b7438a42e785fa0b9602c81f685bb2d8438b42db8c0e067e29e804b19ee0cec4588087010a3e543678c7b033e08f215ec2bd13c90b663748f87220a1a8c1b6883b0c42345216ac6e701c63d32014c2e9005230444ca402985d2304401442d192b6) (q (ReplayFast.packedGroup 6 0x284210dc00d0ca6192c0578637043628245058a07138626c403d894d000622ac2fe823b156a42c48cc421b8436194c02c90e88437003432980af0c6e398410d430d9a8201fa10dca0d141e086c4e242fb828a01fa0e7c47b082a0c92057c0af05f60162057c0af05f642b417d80af001a194c18685751c8a18dc19481cf14ba3c5a0e7c14706e20fbc0ce87c300222c140e743299c8a051c1d5832907df0dc43fd836a865340fc05742fb861a39140a38328815f0bec329864b061a39140a38a09141a02bc4eb83298aaa3cb423d862305f20dbc84c8b5b033a13fc28d81b0815f25bc49d800d142226d447f857506521bec44c88a3114a2ad4431877f1f3a0ee41c1886b0d0238a40578a1e865315d44b7893b001a284447f86fb114a1dfc44c8ab511362cbc1dc82e11f3a1a041f28e43034a39a2186ce9b1c890bee72281470cae0c3431185571c8a051c32a8f8705e620ec68e82fb00210c362dc832924410bee2dc800d061a195482891fc85f30be417d42258e5217841b8822487af141c2bb90b1001a27b20acc159117904be0978f2887a7302c57043d196ce01621e0c3c11cc227da1e4c53d019a13fc06f9250878b14f438a43c193a6016461c423b832e08ea1d7c4fb09fe423420b86a2823314e408c439d8c0e0334006839d066e26b419d898300b243dc11d82bd13ba03e41d743b1819a27ea1d7cef902050e7602c839d0a721c621cec00d019a1d82162c3b90d8d0ade1dc89b6819b033402c41ad9cee4612066c0cd1b8d04760b8828b06320e82066c0cd23da0fda066c539019a003427d84ff211a051c0a68b09035a0adc08e8afd18cd047627f80cd09f64234584811d023e03bc162814d028e06b415b89ad1f361f9c277857504cd0b16006853909f642340a389fd056f10745769030856334d406242af879e004212bc5ab18622f8a122ce21130108be567899684530adc10740d3931e26dc70483b901a508862cd86991899078e947898a83a71d5c0fb41cb8d3a1a7c00841c58bfa0fe40e281c9803a006c3778533085a148c294819b101d07160e285fd005e1cb413e8cdb0442072c1e982b7224e0be42de81c90d6e06520e5c1c519b6088413e85fd03c616f40e481cb03a629142ed41e3838a336c11486ef0bfa0fe409b8533002610bc0cb8059042201fc1178085056242442d0928883a7088c0e985fd03c6059c12241c5838a08be11181d3032e04dc02c86ef0bfa336c29982450b72194c0b385d9045e4a9c20c8d730025091609b819704fa1d5c14c802f00b214cc3778245078a2c54077839d1179088e19b8cda83a717f41fc819700b2269c157872d005d07160cb813700b217f41fc8015038a16e4816875703a6274c4d388e312a6247c4be89d1139a276417083b91fa2044c1628c0f11760dc41c1838504ce08243c6872901ea0ebc31b891483a7065c09b8059002a0f143ab8d9d0ab226044f981d30aea088c07789651006317a0e9c9f313da19dc4c080c90356256c47582130dae22f445f85650ad21ef462b811b009202e43c3402f84fa1d5c01741c5832e04dc02c86ef0bfa48cc03f82f903c6074c90381670bba176c11f88a704ae09f429981c5083218dc39082370eae05442418439088e1a848b883b1002213342ba86d711761e341e08bc1078b15644f543c1978227421d8c13f1a3a0da40cc8524875f118c81541378c0204da1d4c57b13990e9e4cb84df13250e9666f89d8873b301c5d1852887270a644dd897f1352477c5b642af93720dcc1574137826e1d7433183930e260e743884399876626f21c9c13717361d743938c9d0cc63d54326925b07ee2be46df86ed05321bbc02c81830f4a1b8c45e880d0732097a09bcb9b0eba1c9c64e86631eaa193492d8af9026e1bb437782991b7e0fdc02c81830f4a22f41cc802e817b02f403f41378eba1c9c7aa8f2f0e22198c1b8925b0a6614e41c987f7026d0e8e3a7819d0e990e7629f833c87331bb43778d7d0e721a147e889ea87033b744f4416b9372272c66b8b9882c7058c0b585da86f717dc3304363875e0ec41ba906486af0cd480d4347801a20c2185c9a91b1e160400689b685fb1bb48db40138026148a03ac5fb25421b94373807505fa0e7c18542858bfa2f720f9c5bd03e505ae0b5828505ad0bde17a82f700fd0d06165815480eb19a403a433f8eae0c9e6d0874f21020c8e26581b086231b94373843e86170ce482943018b72192c6ed42fd8bf607120e7cb251076073c17dc2fb00fd0bc62e7850284b316e42ec85db254e23b4120c813098a18ba08cc7170e2a18043b040d18232046c05080d084571a5434b801081cf261c4f080f901cd088e37792b681d7181407541d985e60db2098c2370882112c0e0409ba00e22ea017c60705e226dc12089d9032e14e43a3875d013600bc02588b1010e212427d402f8482276429c860705e226dc3a3875d1416065c4f3898d044600bc098409b85e226dc12089d90c0e14e43a3875d032e279c19d809b131a03e412c84fb09fe105c20680bf161207641d5822a844706ac4f380f905c224fc48189f31afa04ac427885716b2157c597880d0efe217c7748b910446438a178c24113b2005e29c8e61002e2c8c5b5424189e2090216cc53f0096181c8698afd00362584043843309390b163ab857b13b106561b68367032a) (ReplayFast.packedGroup 6 0x4e00a80750bf6096403d85ad0dca04948b883a1009a1f7c45e8c07035a14cc54a8012835b060c6be802880f706b42fd801504b201d402681db024a45c403d83a083b71bbc299842d002506b600a85fb04b201d417b812522e200541d08fd500f70a6403d81ad117a22fc461880718ae1dfc95f855903b60b2c4cb42598b72059c32992a70bb2204c20c840f011201f4188412593fa17ec09285b91cc212442ed844d04b200545208d8884b327f42fd8125089a16e424885d908323984423805904b112464fe83ef0249113622689fc88fb0be4375445d81ae13fa188c62f0c66131423e418b892213c422e849d024a0f0424884f108ba010c188805903150c4694e831100b226ac24989ea893b01644f8449387722b4c90044919cc2016410d448b85c22a6a22ec5610916049422e84df008626d417083f125561cca245d2a1062215845a5445d8ac2280a226ce611e2d049622e814b13b1022e2fd841b089a0494045445d9b0e159c00680cd1421010e1e0867720de00344f5845d08b21bb424587570e2214e42ac804288bb11741e0448d9d9e2f4a245c5fb1a1227d222ed06f001a19dc6a94459941219dc5014401a0de282a1cfc52f00b23a8a18fc31f107615442aa84c300210c7e0a68a5885e32c24140417982f20c7a0f9c41b0bf614e422e8459097607ca0bcc17905ed0bbe1778aed01c60e7c28185d7082a10d2177c2f105de46341e4c5bd07910bc628182ef883a477216ac2f320062bb433380e305aa441417886ea838f121c4d982ef1356071c19ccc63136d071e17789ab038e26d44c78487136625e419c86750ab2269c37e8899146e292c5dc812b134a26a4213875912ea10044d644278de231343a783cd012d0ce665b82031296236c48b86fb1142226401e886d14c628dc4d486df0be20cbc3788338880310042dc862f11da106c00742ef838e26d424389b3131e00344db842716de00344db84270cea0adc10189790df628ec45088990dbe2be45318ab5146e2db42f783310aea108407780f9135214ac7b286e505dd071e4c7848713661bec44c8ab5146e2ee44d2855d135600344db842701a62dbc33a8b6d0aea071c4d644879caa120e02c8cb888eb15744da44278e5a0f1615b8ab881a71cb4069418b8f0a45c40c582cb078a158466b901913a20ee43bc86390a8a1dd21e2c9eb23a2219c64243bf82e20daa141c28306d50c561f88b3c855f1e342a38914850f19fc1df40c9930203244e6415f8d320abc6d0403f82be27e4143803f13050b6e18a82da867303bc553428782be27e46958287139e3fac4fe811103560ce41e2857b13d215d429c86ef048d0f160af89f91a563fac4fe871d077220945b6433982be27e46958287139e3fac186c9fd056a2772143c15f050e27e207bc4e50b1a03dc28841278de2025c64681270021057e18686f711322ad47df815f1fc6344c19c417b885a05ea19cc56d08e90c364fe800d197908863ad870b04420c32160c14f0179057e31f89f4807f1bd40af833b007e23d20afc99913f234ac0af8203067226b416089fd001a3fac4f48561139d0b064af88ef12560ee4097428789e201642b089e882bf27e46958ed313fa1d6c5b1403f850e1bbc4ee8d2b0dda29fc4fe8bbd117a230c4038c070efe0b6c4ee895f11de24ac4fa8999040617cc1dc8427084a3d4c0fe833105da1dac07f876f143e00fc160815e850f34ac1e282870eb6180c63341e785d6079a23ac9f508d71904102419388d6064c00c446ba376064c00d4463968e1a3c79a445b87720582227c53d1fbd0e8622783a088a317ec5a141f38836467c26d8b430bc2019c0f9444f9cc226fa226c52f19c90f262dd807e84c714bc3778137062a0a4413143a180b2362a143c53d0e2d08f66eb80ec806314f48a4833b019a0f2427d84ff145e04741d08031050e012c11e44418dbe179c197443b896a0a6c3cb443585ee0c82219c0bf017910be72281328853151448a43938e5a0e4a096c4e70259051638d8144883f1cb455b44138dbe33aa19fc137067d054e15a8d6881b7052460c407f81b601fa0a1c14300fd05260a4807e81af035c03f40d581aa01fa0a7c14f00fd02d605a807e816702cc03f401b8036054a00cc01902a5102e3788528880f194c200840713ad10262f48330880f194c0128dea8803370c32989e507de2834203898b004a27c4272840117dd101e32980251c8a07dc06f84058a76235a18bc58d062d10064f8857713c90fe617c8b5a815b02b44cb43f1877228421f7c0250ca60ca673081f6861b1bb404b84b3003d086e68589d6839f314c69d807e8317264c2b0899681cf15ec4cb407b81ce27b2012ce45001a02bc10d802500f6432407181cf0bae13fc3738709063d05167b1818a804b18dc3258e45015e194c10d83290802195c32a802507f21b9c1f886f711362ba41f7800d0e3e0dc437b830d0aea15443518145064207a403f44018ace0fbc4ea43f98652003410d86530c9602bc2dc81cf18a6350403f8fb90aea0c3422643f1881e486a186c899156a466478b40258652086c00686530c9602bc72286f3004a073c37d8899156a37743f08d28839f16e40e78c530619009601283ef88364322194c00d0ca6192c0578a11141a461c192ca1122222ae210dc00d0ca6192c057821b064a18dc58c4325a20e))))) (q (q (q (ReplayFast.packedGroup 6 0x2fe204ac09501af24dc01c80370df2228444c8a63029102564958095127e00343ab80d7124d025604a81290e5a244c04989230dde00e401d813f126617d400283a102b217cc49783ef05120c0447685b90c660fec1fc4159922e0176438880d00b904fe01c8035007619ec2f88a7517f1025601c803b012a24ec09b8757002a24cc49f891b0cf630b45144095812a24fc2b3891f0f7e04fc4874149946e3f2c8ae413f8126248c3778039006e00ec1dc83311012201c53188210be63ac44978c5d074104a604989230252088c48b41298126248c0e2893b0252247c02c8561124d04a60e2893b0a5e01741708e8110090256006855d124d024e04a89270126035e2ae893a8127024c49b8095124e139401c8037007604a406b892f0b5e31a2094c1371266025449384e50a0e00dc01d8757127e35f40ac88fc81af377c495409381260256006893f15fe003449f8581006e00ec28a4093924e139451a8e78812316f42dd80d680db0bac121406b8d0a04a41f9877480a70f3c1b4813f24a1014612e8255029204fc2388068809f27b409b89ee809303e419783310dc206245f14023805a008c3c38048805b013c168802d00a20ad44ab404f805a01444ab8091012a13940358256805b250c049802d12de1574036896b12b60f444a5853d1bae00b44b783870ee22cd4784402d80a2255c036896b005a01ac168813712ce014c6d8402d812601b44b5802d128e013c4b986ed04731d5c44f404f80da25ac09b804f12cd0146036896b005a251c11c896f032e014211cc02d128e01b44b58239066e252c170833b12860e1c19188210f320c145ba80bf194a254a11cc06d12d61bbc01689470126065c297896f04720b72049c06d00a225aa037c503083a10545b5843480db1bec037806d05a225cc13580930122228c45288630efe0fa41d58db10aba15d4468896e80db0ee403644198792140a135c9670126025403686f907560ee445088a312e6315c43186b90cea1d542ba8db0840b17fc0f7831b0dd22d5c17b406f80da01bc598408f828601a2037c863077225cc16886f112ae15dc6d8406d96264872035c5770b020b42029c86118ae024c04a8d16805b024c0478eb7005a2a8c4b5405192a601642ac895a809f19ec1358883156a15ec398402d805a0b44035806d00a201bc0278053040a39842ac8952805b00b44b7813704261cb44af83a79cc2004a016c3a7005908e63968238805b00b44b38093012a221c35c867b04710c8e1c38770805b00b44a584190ee248741b883790756253c17983b912e61bb4110875b0ea21d3c68e8322883320841d3cb49239500b64af802d12c60e1c3b8882116920c040ea8e70805b1c6c035806d00de013c029802d08d60dfe73082e4805b0e1c016877086fb059c32985d9254e12648ee434f881a14020a8c147063d052e0a581508477181c11d409988f60be2013c2ff074e00141be82130832009c04c87cf15d20dfc171855d129a09e424a87730f9611442268007036a0d3a1becb2f06f9114620c87cf1e0606d4226c41915d2253413c84950132009c3f5442f83aa325220cc37f0a390fae2dc9162874f0034184837f0e360b8c0fb8cbd1d2235da184c309074e0fac006839f13ce016429e84c713190fae2ae83a70e3607dc297853d204e0f9e2638980874f2cbc1bf871b05c60c1405f84ff05c90c265748a2705c61f3c1d9860f092a026486b815b165e2aa43c98a8d1e061f5c0da846903b9026604c82398aba0b4204cc09912a60c244b5809301220dfc1d983e7103a2ad41d380bf04710e9e6528b3f12ad0c26597837f05c6341c184855d12b50c2604c89530a860b4427f86fb1146218c6d8852d0b02255a04cc4f10ac2256c04c805912d50266597837f05c60264279830481330b8c1bf856115d2253431b86f512b62cbc560809901860c240ea895f0346385c2f0409985c62044574894d00da01ac02787cf074e1f243f4813b013236ea1d3c2e31022241c46587c0870310347ef8500868f053c1b64311a28a38d42aa42c3882e3b1a138ce1f0362153a120c5d9121219c20d9ca0b036609044fe8f1913fa284450786f7113622845748c570aba27cc0d18a27136e3c5c28190c90792177421781ef06222812120c1b3142244cc4fe85b91e2e27f431b8b4303460b0a0d9c1b30ec609044fe82711b110c466e289a284e3106c28183c901c62bb457d872a848306cc1a389fc83671d8c12089b7141e272437c889b165e2df40d98ddf13f906ce1208763136e445c50781b313b2272450589fd042642244f98a0506e6240c49f906f0df6404c44d88a109da13ac5978c5714c602e486780210ecd06ce10989c9141e282c481893f0df6226c4508b2f18ae298c5be89fd0366377c502906f202602e470a8270836727f40d98a431bc109063b1824085171ba416f8a60848340b44fe410f82e2043c23d80bc81af035c28041db851605c403441ad8b7211420c5c14f0aaa494c18f41258702260c5fa89dc81cf15ec4f6401380b2004c0fb407b802617ec0c585b900f60fbc02c85db0bb2106420783eb06224a9c03ec07d0112204a03dc013031616e42fd83ef00b201ec2ed40138bf604940098059035a034c0ed80e7074e122c4cd41db959e0f020d6c5b902ce194c03dc8ed0bb2090431940138bf6005400992910199) (q (ReplayFast.packedGroup 6 0x19943944087818a00c400e814d010e0c4427d4087a10602bc29e8e1f018a00c40438ca10a0611ac0318fde815f02bc062c03108f6387a057c00d015e053475e89f901b600fc06240db87e22c0450840c593f22b1c5b68d90806305342a8803105f206740cd80c51c3d00c617c814d210606741b780db03a2043c01886ea821f0be4841819d029a0dbc06d81d10dd600342ca86f28103020450040af829a021c91680af05f20fe41b786e50aa2387c0cd80c508fe036c24d81c3043d03160a683691e0a11cc7c0810f00d102be06280af00f1031620a85bb003a0a0c916814d010a031417981a308d615420d1c1a3121111ae00e808504c2387c2818f4908de40bc4ac4283829a021401888810506154470f819d08d6140c1fc846f08f601a413081711e910fe644083f901b511ae20a83f921190a0e018814d0506105417c83f9225a3c12141c031110205349168f050dd20bcc48485fd2276177c147828288d319fc6da445b829e155221fc6410c7e0562199c9e3214e15dc00689ee85b3480c44242d18352069467a8158824b1b7c44c8a37007a0b44152822c8053499428940178062005c0fb80170e0204942ae82d9005214f43768031029623ac4d58dd701d90b663df8028824b005c01881f680531bb43778017057a00a437686ef002e0af4018855d130100a601486ed0062054a014c01700621bbc8134017802e0ba41d0801505c200c44d58cb7002e0ba41d0801505c2395200bc1370dda1bbc0188d7d02961bd420f88bd16b2005c0c187a500523694288821700da03e44bc83b90b660f72036c14b1afa107c45e8b590306369428880ef0782052c092801300d9049619d82d8805304dc00a8029006201d46cd402987421bbc01881830dda35f40a5841f117a2d6440386e70dca4afc014843f0249005e00b81370dde0ccc1e8ce6113b90cce376814b07721bb437780311afa052c20f88bd07a2230c3bf86ed0dde00c46be814b0dea3954199821704cd0cce3d288070f321bb437780311afa116c5ac88070b6616c412180fd0666145a22dcfe109e20cb407e87a91c86114c067830708a3294409f43d1883e230c3bf88c1117a201c3cc88bb08a2116c27284e909ce23ac1dc89ed054e2e3c1e8867b040e142c721845309a2090c0ac8489096d116e47389db030e13b41dc82a7040e390c12184530ab60562229c38511c111464d484e5135511365458a37188910ee0b08807079510d612181588857088c0ac406d93322b3c4d64035806a01b2016c02d1e75104e01a802d08b50a1e01a802d050d0fbe0168035087504be01a802d025d02de01a80b686c700d41b1403d806a00b401e40ed806a00b40764157806a00b40ab412d805a04b21efc02d20990f7601687fe87a300b44b843cb806a00b434543b1805a00d4768438f805a00d43464161805a00d40b04351805a3ef21a7c02d006a2552191c02d20290c06016881885bb00d47a542d1806a104a162c02d07bd0a360168ef0850300d473e427d805a38a213ac035005a39a209cc035027109c601a802d1b31002e01a800a84d700d43b54251806a1dba121c0350ed108f601a802d143d08b601a802d0f35088e01680350f2d069e01a802d0f4101de01a802d00ed067e016879280ab00b402a4195805a1e3a0c9c02d0ed905660168b7a829300b41ee413f806a347a06bc02d006a0e3a049c02d14d100c637780590dda052c730819500b214e459180931cc21bb40a5813f029204dc27f80d7017e00c458485510aea09d20a4c13f0dde016473086ed029605643b089dd19ee05220acc6ef0dda0164730813f135a181c0cf82bd005a00d4376814b0a723984377814911ce08f20a8c2b512f104fe37780590a722c8c0498e610dda052c37a84ff017e05440ac80d7053234a41d088bd100e413a06bc13f01ad0566016803513ba26b44fd858104ce085c076415180b214e427f80930dda1b9c09b800507420564115814d1a6a0a02049c15100b214e41d7806709f613fc846840d23da02cc7c3825103ca024a0a8c6ef00b239840d386010a720ebc3768151033e00144df8223032613ea111c60100b214e437686e70dca022426b9051041e2644782822308a610340a78251173e481a111c4d7085613240a786d5051a481a0a8c6ef00b23984111803f0a721bb40a5815111562ad48598b6c82a31b9c38f83711d4e054427f4223819a1c0402c41a780b239841d886ed02961bbc06680591cc227742c090f7034e0b144d641a78dda052c37780591cc206564ee83d10291064e650827082c700141d0415980b21b9c3728be7212a051c18f817107ed0546584831e82930ad44c1413f87361b9c0a840d7993601a204ac5f50cda04ca049c6ed0dce1b940ca90f119cd017617489c48077064c2944039805a00d43e782e91452352c1e18db91ebe0f2c25a8d9900ee02ac05487ed102233341a8826d1c7500de17b853b01c20d3a01ac0931246035c3778095007200ec01a85ad0b5e24bc49583ef00ba17c433a8037127e19ec49985f506021b4c3898711045a058a01bc74f189a069c04b40358126248c06b809504fa457443889130126248c06b880d0fc600e401a8037027d0176438880d0fc6024c49180d70dde025401c8035006e017448b8285122604fe197833105d20e845fc83b91266088449f41299546) (ReplayFast.packedGroup 6 0x1b945398d5a8197085401989ef0df227c45d382e1006627bc05189bd13e240bc242889b165e23ac18180cb05862732065c27911362cbc065819e84db1104289421586e218dc39489f0841327a47518387006627bc1708e9081af035c2c2823c81af226c44c8ae9156a035c39841b5949628dc52983310dbe1b8417582ed005208240c682c481cf1ccc0738734831702fc0708bb1130105fe01989ef160e276a0bbcbb9132d05760d080f5022904ee0ea8f4480430eb41b982e11136226459787cf146e032c7008cc5060a00841a580c302fe04ec40887c909c20942015c02b0315023e015826c80a3096c12a8051002211b45ef808e81d70a7c23340a3875a0dcc05688a50efe0f94171889b165e0c140ae80eb1d4a390c5be87cf069230040da8177014604ec3ea87c881d727b401989ef06e60bfc1d686fb113622644528b2f146e1dfc5be8cc507c607540fd8215057e03ac4cb4103820627a2178c0ff065a06245f841e38436159c0f141918aea06446be41858b7a06120c5c4fb09fe105c06c806880f3007403c82f9029e0dbc796825b00210266444809905f2062a04cc0990e4201e20a9c53b02a50b9e1e783cd00221a6432682f114da130c173863085e31934372862f05cf0d543924105914a1dfc44c8a37076e04141f242b991322ad41dc8abd16da22845318fbf04c628ec02d822d0dbe0bb43da92650a1a0402131c20319050926057907a848f0ee45638e3916d9089628180bf044907b606e80af150907260a583870ace072402c897d07523b0a0e4c14b039207fc15c83a105fe1c6c27f84fb017e103417c82f107561cd445e87991e11072638d80170c0e1c443b0814b070e0bfc13181f302961c6c00b86070e221d8413181c905f20b9c1d5905107aa09241d782470aea297431b803f03da3a52124c5a10492149a0f9c1c905f2005c30387110ec239843bd82e7224e41441ea801104560b4c12d81f30c0e005c7fd8d63046e1b5421e8447222614020f9c347107607cc8dd852685cf0bc427f42b982960c2445d8b6c8453094441b420f81420cb2106c20d041e08a415c8d60857b0f4c6dc41a393f6068c29982e683470c445088017057a14fc5c392a113420c544da820305c2068c4f88059229219b40a942bd857a0c46006832913f50c3e1358e2485eb00340fb42858de218a2132c5bb07f61762122c2f51f8106b631c88770851009601281ac845f16042bb814b001a00ca0ffc1ff029616046be83d100b107fe006855d0065074e58b82c482bf226c44c8187146e0f7a073c67b01cd026692881471e3a026418f41538836024462840d387123f7443a40ad8066374203ac5850b0e15ac2b6842a809f0e1409c403393d23984019804f03a6052a027c0ad01a601d44cb804f13e21efc0a940d3815a013c4c08075132e27c40698153935623ac097c3b9040604ba069c033009e1cb43b085f513e2005c1dc815313b614bc57380d30dd20bdc18781fe81a701d44cb8203002e034c4038c07066203bc5ad852913d610842f940d3802e22f40af40ad939a013c2b389f080eb013c4f8801711d62e1c03a89ab01da02fc6ea80c880eb005c027870703ed013e01980ad009e17f419b81ef1a420812027c0ad002a0e6406989db167e230c3bf86f5009e265c82380751301034e39681c5026e0e9a056c6f5009e26ac05681c5045d022e0e281370116004a056c9ab0dea013c11789db002e0ad494e89808067005c37a803302960ee418880d3009e02b433d81c5050a1ccc14a82651355034e1888981006627c4069815313b5034e00b80d313da17d44f8839f0e21057e6e98b5b13d5034e019814b13e20c444c083b9002e19ec39988bd100e301c6228997050a16d44d540ad932e1bd40278137015a2b3c1d0801501a500ce01981370bea057c4ed8e0703ed057e019813713e209140af832707cd057e00b83a10e16057c3a64327806604dc2fa88b90a7a07da019ce1b062226040d58245002e1d346d082bb064e1a941d589ed008600cc14a83a3132e0a144d58c7f205a27c21d1d047089a2072188c0171c4109162ba8245026e0c42158c243087d0916193801713da010c70d82b107560e8c4cb844d103a411c12243a39c36276c00b86f50bfa3a0c142871113020a544d58e47193e2732193cddf062327c47308e7e815b0ba41e180ac8383070417c4089811202140d840298dc22a2c525802885b315d42a98d7c8563005c193429f906a05620cfc19f10fa191a14bd1a5221507ce7a485a08117065c09b81f3011601320d3c017067e1d5c09b81a712920e8a141c59b191909b603f84fe843f2f0c05e41d187ae27820a8c1511351069e00b81b10022453c6d0408b811607ca0bcc0e1066a07bc0bc4087883a021a0d1cfd118163d4a0cec11d0bbd066e2fb8e94821f037c0b940db83362dca062c3e904e60c02000c001017716bc33d84ab0e6222f445d8c070f1a17ac257891480032b1c5f28b1101762aec0c481a7107208f433d891517822b2c38f816504da12242a281930002119a05dc5af0cf602ec45f8e771d2e0a7c16c91d0817719ec62b8a630d6a0a5c5da408180860202057c5bb0b7a0352043c65f0bc100c6481868511e50076042814d00620074062808705e60ac2043c0c5006200740a680870e36033470f8551062211bc05d846b205e))) (q (ReplayFast.packedGroup 6 0x1dec319813b001234ec1ac8729027905de17c862708f905b637482f907f645b201dc25506ce0dac37482f922da28fc1ff803a821f02646b0810f04aa14e4015413b84b6095400e8f650022130c796845b06ca34ea087c0991ac2005c1fb810f1a7602cc1b7410f87ee026437482f305f218d41fd84fb0a7a3f7c58483be8133005c04c83611a76043c08cc0b307ed043e00b877a8133005c3bd8099002e04ec69d85bf06be043c1ea81190c6a0ffc23b8ef3003e1682087c017027634ec1a9817701320eac0d881a51afa05b40d2814b0e6a22f440392511a1e043a0b6c18f02da14f40d7410f821e303200fc3cf079a007a09dc1770756005c17c847d033218ac1b681dd03620dc409b81a5205e052c24c813b1a52140c45e80bf02a21e645f941dd85f2005c23e81990c560db40d8902f09323d620ccc0990332062c0d2c757111106660d2801708fa0be482881b103ba00440cc8e6501b228bc92883550c610776159883b149218c20d8c0990315069604c8119079e40a409b818b834605fe2ae800882ef02640048015027b15740d1411983963df204cc00d003a0f6404c82b303b23e1c23985548133005c3bd800d20a215442aa847b0276005c3bd8099003a00340d8852f03e60cf408c413b8a7a1172096cf870279042e0d283bd07c903d61d089c481af0f2403740c58296283a056c46508c210d2037c50300de10742eb91dc8153088c6e440a7870e1bec43a856d0ad6226458e8641156a05840c98d130776035a030c64b0b723142019c5c11ffd002600480ad11322ad43ef800900c2160401989ab015a226455a8d131f7e3f8c11687b504461fc43e888a50efe28dc44d8b2f0e5e19ec17082a7171e29447218207059a07741f4830703562e12030c0ad11322ad45b68008806700cc4f78061146101d611180750ada39d40ac4061956a01841dc800880c3002468980a71302018439a8733018a02a44f840c5835600cc4f7800911d61bec71c88a507121dfc1f4829b00e902a60d5803313de0bfc38d86fb114a1dfc1f483e507de09cc40b81650721029e03089bd05e60bfc004803313de04441dc80a90e360e5c06280a7132e1bf444c8ab51a260ae2062c03313de018400488eb139a1bec44c88a5156a1dfc5b685690b4e15940628246814b029410740a983ee00241dc853102fd00e61d982dd07c21f1c0c982690699001e55e82e90072001c1384061806627bc00483b3160200cc4f7806106ea0ecc39688eb1afa161c2c285a70df622644528ab50efe28a41f4829b047a09f44e68dc313d101861d98ac71c72352a004c009135601844de82f301e9018603089f1006627bc47583790df621d424a80a881eb042c07a8009135627cc02f89db015a228c594818b001226ac4f4810b137a03d4314812d1f0e1074281412d80663edc19081ef080a0d0a085c06103ed03ee02f818281eb01844f889e9001226ac0fb80ad114a1dfc1e4840513023fc44de850301930f242e791fa815714b446b406193d200244d5803313de23ac03089bd01560dc45b58485019103ae20e841881931bec054c2e9075a226c44c88a50f9e28dc3bf8acd06920d2c1f283e304d202a416840ab93e630f44f680ab05be1b9c17b80c9130206ac01989ef075a23ac37d88991146229451b88630efe2b341f484f507ca03bc14a80f505920ddc09c85ab0aea3aba064c0c9132e07bc1ab9038819300cc8cb89ee815700cc4f786ff113228dc4f980ab1302042c0bb40ab987a27b40d580ab132e07bc19080bf075a02b444c88a3114a28dc594877f198a046c1f481fb008a0afc2ff8236815700cc4f783ad20c101864f98009135627a45bf875913da00cc1cb82f313de1bec4508af100c226040858997059604ec1cb82f30642037481c4061806627bc4f4800913560e5c16a89cd0df622943bf82f313e62dfc3ac89ed068a1c6c475811103560324055827307d20eac585928500c230ec18e40c98356044401989ef0df622943bf82f307ca37bc1d58997161607bc36240ab8ad2159418040a781c24462051c72906e23b1a004c20913e200cc4f789f311d6032400480a313da1be433b863d0c76228444c8c5714c628dc61282e11db20fd458b910b19de032c05580a7171e01cc1db838507b604e435c40cb84861f440ac81dd070a2b52051c0a3204a26f2004c2e1006627bc05189bd11d640944f686f91db219dc80480cb1136228426984d10012029c3c68c5700e6245405c838501d5032e2d786f90cee402444d88a109a613443c68a63122a184c6128a4307e6119c0dc8228819308244f8803313de028c4de89f311d627ac065819f13da1be444d88a1113222945978c57146e1dfc23480c907560f341e7845312ba12941708b8f1e52390c077820701f60854408812d13b61bc421882f916b627a210ac5b10bca090c35984d302b103ee37c8899015603ec44681390bca3bfa064c20913e227ac0648d0f13d103264f9803313de028c4de820913e227ac0cf89ed01961be44508c5708d2298c1b880c90cea072c5f586b30d6a05d426882c9047a1f4c3228ad48193028c4de839b205e292406485b913d1032605189bd1ac20dc4523862d04b60d641ae846d08e21264008803313de0b840398ec7017e087c064419f8d261d64326819e81970824065419f97a20b9c3a7902f0736) (q (ReplayFast.packedGroup 6 0x1bd400f80c5001a0024272801315f201c42f387a480e308bc42840438dea007c0628015004a0e8400680090aba068c1d688211d9601c4021898280b300bc4bf8043803a005c5c3401f803e0074017801713ba0ad45c38982803f00541d0801f1a96010c45e401f805e1cb40ff8d7d0346007c02c4043804a004c00a8af9100e3d4c0fd879900860e841b983ad003a00bc6a58393118601ec3bf88e48087009400a83a106e60eb400e802f00262be437a822f15c20af445e88bb1186085c60787990f9e009c3bf81fb0692068c1f181b9057e01ec021801f001213941ee404395c222f41d6804309ba0f7203dc5fd002a0e8419d842f046900960098486803f0094066401d80f60074038801e803b007403d4071805e38cc038402f805e022c00680090aba068c3ab8e1b003f004c00a83a1003e27dc58689ac805f022c00680090e5a00bc09e408b802600541d080050116007c11d408b802a004c1d0800510b601640f1808b1c81010e6f189ca803f005409b81a30026010c00f814b01260b6c57c80950a5e093c0e48a5a812b004c00a83a103fe02540a84093803e01ee009801502c5010e09b82e48027024c009403f801a0022009c013007e17ec00b83370e0e33fc10281ef00b234840fb4013807e004c09b837e802700fc08080431cc2004c3ab8e1b00e1010e00e83a6807f040401f8009021a159c0d181370086137c6df80150742005c17487a5117a01ec67f87571452052a03dc03f0012043426f81011b7e00541d082e90dc62034827403f820200541d08017001a0164066814b0e0e14e40d1803f053201ec1748b1b1c9104362a18101002a005c08683370e0e336c4be81831b1a05aa086c999002a0e841d6801507420ba40808a511012298c09e8dbf026e010c5e24101823201640868131139e04640804131802a17ec12c407b834602640ff807a81b70bdc670842d01b62a4a08cc539002e350c047407b8296005414c840300f5024e04980172541024e3df8092821f15644e7410d8346159c10d40959a96009c45d407b802a0e841748a511b7239348d94071802a005c19f90d5034d01b60e18070803f04dc00ec0990345005600a813703461bd400e80990189005637a801d018a0034004806d027a01ec00f8017002a0cfc3ab83ab205a0f044fa8b79052e227c4cc406d8dea0074062800d00f6007c00b806d0ace068c00a833f075602546df88ef13ba36b45bc834e812b159c5c681a280db1bd400e80c5139e2e3417a401d80f6007c396801d034604dc06680151afa02540368095003a068c00a82e10905025603d801f003a0ee40d181371a52230c3bf88bd180e201c06680090086005c37a80951e522e3c10b810d13ba277c85782070b5e114c42c897f179a03c41b88383015a2e9c3ba410d803e00740d180cd001201ec1dc81371a5222ec272809505c2223c73089f4812b005472a401d821e22f4403801d012a007c730803e812b007c01f856707721cb403d805911c6060c1e589a7003e293402c807b002e4a84149401d8772043c45d8ae9117a301c2b3807b003e289c00e809500b2273447189d11396335c38f8f9f19de1dd42b1838905da02b204ac01f021e22ec5748a27002e39847698707135900762b3872d00f6007c00b86f50102293453f8b6f012a0bcc3df855d001200743758881021a16ec160410f80f607fc5b6409581c60f2404a407b803e01ec087811904423b4c0a5411980f6007c021810f0262068c00a80cd001204646df88ef13ea26b44fb8b791332319c113820322161d5c0aa886910e22b9472881d71bfe1f8c19e84ed048608740888be88263026400f807b021e319a08cc059001204f403d89cf021e007c00a80590012137c03d80431b7e26b41708add1331043e03d810f032e046400f839d0315046608c807b021e007c0cb81a3007e14bc6df801705b60a4411089af16ee052c15b855d0eea002422f8ec90aa904660878197034614bc08c82db0442072208cc07b003e0e74004810f032e04f2087c101139e01ee126805900f607140fb407b982a01ec1268059067a00540fb407b849a01640fb80170a6e1cdc126813705fa01ea085c97702562652080c0590ab20022073c9a706b6114c0528bcd019e01e67358100803f007c03c82e4803f007c283810f002a04dc03c805900121ca44448371205e1d5c242814b0772039c461877f117a201c3cc83b90abe156447189a706b60b847218113060a042c0c987b31709007e00a813700f2016400f88890eae00242ac89a705c201b200fc07900b2005c2ba8d7d19161d5c00f875080db00240a5806d030e22ec20f401f8d3a007a087c65300f2024e02c8d9a80db35f40c1814b00da107c45e87bd100e2d644698da51ea614440df809280f3005c3bd810f023201e2087c0171a760bcc03c840d0a0613ec0b4844e813300340bf4079802e1dec087809902ee34ec17980790c3a186c1b5828f149204ec208841500d219cc0fc81710d2e1afc36086bd09fe08443898131122104ee28184fb02e2113a03cc0170132043c0bb8d3b00f204ec281841102da01a209dc0170132043c0bb80791a760bcc7ef853d02760954034841109f504ee2df863307f613ea03cc01701321dec09d817100f21ca40c5413b802e0264087817702760fec281413b802e026408781770b7e) (ReplayFast.packedGroup 6 0x17fc20d81310232022c03e8095031e08943fb8ab514962f94062812b007d00066e18eab027204947468015161245c40cc85ad000204c400b8101012a15745f08a870011000600a91710df6226455a86d70aea42d40e881f700023ad44ef41999b863aac09c8e8d1612049400a85ff0836015c120849b05b206642ae8008827317fc20d84191429049601f8dc3027206b427289df13c2049437c82af113506b609c8dc3008a3aac1708ed913be261437c80f9113228645fb8a37088104e66e180451d5604e401f8131023201f404a85af09ca0b8407c888f0f4a213c0d68d82827300fc08089e5140613941708ed88237053c0fb40918bf232140a5402580e217e40ad85db0dd216ec05e4017826218dc0388017018a00fc2d7820902360464080863d0cee009420d820f027214ec048420f8836046402b85df029607541a0413980fa06ac09e87291b860dc404a818f09ca095c426855f076e0ed409c411d823a140a104c017018a00fc0388bcb0085015618e832103de0542012c017018a084401f4017802e024c0128071026218dc0098209041e01540f182150b5e1cb4816813b0bf2056c10d857503ae2f5416988bb0f1a08743948009205e117c13284970c320be436a823f05760dba10ec14f0e5216ec421902e843717e40ad81f7029e09940d14055804a005c009809301ea0f0c396813d042a28a445d87cf0e3618dc24a85690e461ca409d83710d560d241378054842b159c080420f82622b8c0494209802600940a5872d02fe2ce20f1c095031e37a20afc2031725056e2de8cba82a716ec20a85d8802f078c00b807d020201c439686370e46054c09d401783c60404396863702be00940f180170116125409e86ab0436082200bc49502021cb40388637002e03d41d987230276083c0ad81652241083e355813d041e09ec02a420f876604f43558055179e09bc7c641e38e5a0094098813d0c8218fc38e856d032a1eb411081e2841306ac396821d0261078e278813100e204f403e81e3011616bc5c588bd0f4a492c07641e38e5a04c40bc814b002605fc53340c98bf20322012c20900fa078c0a58025018a04c409e8495041e03d41d9821521ba207210ac1ab1fba411c74f83e506ee0152107c0710412083c10a807d004a04c400b81010e3a0314110c1ab043b05fc931421b87060e1402a4215804a18dc10a811b02761c8c08042158d560824049807d004a03140d58131027a0854931827b092a159c2b48054842b00940bf41e383c6085410bc5670125085603881e3023617e431b805d041e03260f78b5d01921782012c03f00e20094108c55901250096012805d002e083a104c209012601c431b805d05c2022c00b810102a6046a107c2e1011508262b381e385c2022c0808637200601720ecc63d0c76056202ac05510fe1922036c1d9107601b20ebc1e303ae0042102c1a3232600220e3ce35194247ac0fb414997e6022a09bc53b1645022604481f68253156401f412593c2277c31c89e4823704c431c8118808b26b40228bcb08ea00fa07bc389032503ce2ec85df0bfe23b2022c0f7011626c4079811b131e011410181288237011401f81250116012c2ff897903561bfc44c88a314962ca4431811b017e04dc0558cb6826f26a418588e9252a16aa079c0f7008a022c07986ff0096228c4bc8b290356046c05f81491d1a04da0a4c149007d03de01f808b024a081437f80f30bfe03dc0a4c52d196d03de45188631132292c4d4830b11d2156421089a708ae14ec2678b8312f103ce04589b10dfe22943bf88a310c6226452588a115e2236c01f898f0596071c4d4830b11d2233c2c48425196e14ec4bc81ab20c2240407b855f01e616ac73a83630292157422a8300838f14d40e34205807e3a2465b4125883632da07fc0ff024907fe35a848f0d7100a636f802881b714b406d401d80660072000c639000100662a180188037150c00d41f98a861202004c555001107de2a88008829f053c00441f385f600220a0c1410011051e0a38008829b053400441e38b2a00220eec4790011075e2c88008839311ec00441c588e600220e1c3b9087506fe192810083732a2c93241b38dbe114206dc03701b5060637d809281f717e40c0400d801a03ea0d8c6f70201069e2dc837c82f714b40bd41a596a604f20d1c54f0011067e2ab8008833328246138100832f038c306401380263a620c7c0130665062e009919480bb004c02e408d802602320c1c01322d105fe0098f1082ef004c877416d802630da0b5c013235105a6009902282c7004c863415f8026403a0aac0131839054600983428297004c4cf413d802623ea09dc0130ec504de00985408263004c50041198026281a086c0130ebd04060098a0c819b004c3b240958026278a049c01313a9022e00989b280fb004c4c4407b80261bca038c01313f10166009860880a3004c87440438026014200fc92d003e003402140518aba2832021ccbd13f500be170815f13b9007e32585b918a2007c0cf82f4803f16e4349864b0c5a007c00685f70bb601f41444025802600346bb8a0c803f192c1f5401d8c5e01443164017872e0b5200ac1b30027010c009811100b1004e0218013005e00541d086f5003e03140128373075a007400b897f1e422f3440f80270472068a021c01507420eb402188071af6)))) (q (q (ReplayFast.packedGroup 6 0x19742fb8dc3012a2f8445e8799044900be00c802f008a00ac01d841b1796018c32985b9001e015c0ea86f9113622845978af116fa4282031c02b005e2f2c031403b803200bc022802b007600ac017902500c700640228dc30df6226c45088991146298c5948a4b0002106c01f8e890a0614ec05f82e102163fdc885888f09ca278201dc5b90ca61ca41b8902f083a140c05f8082806f1f940ac402f805600bc32e80370075016606080f1022900de01b802b005e1974394902f083a0b840514037806e00ac017865d00771ca420d811d033500de00c8339003202845bb83c5136d00be01580150276377c816802f07662b1c0a1402f9382270c33c8ac3165a15d4104402b80e200ac00c8037008a00fc4df82e306e61be4039889b1132229451b877f005d002e0db813f001609ac165887f050e1ad40ff8646805f26fc5978b7d05c611140178e43014a06ca017c2e30f9e20442a48c00805700dc01786f11dc614b41418059205e0a843bd802b00c6196c01d40599dc640bc141852d0de2409401f805903f2023c17c840d085a0702017c07113ba006401b8045007e1bec44c8a4b119e23bc44c8a4b0b12139451b889b16f23d5c5c880fd005e0e3c408405385c2011201bc9fd006e0064278807f016a141c03c80b50a5a006403f808b006e03d41b983b309fe02fc02985750e6a22f43cc814880a73614206852d09fe014c77181f7026a438405986a302822efc2e0825301b102d600c807f011600dc07a83730766063c04a8d4b1bca22f403e87990a76006404580f506e613fc05f814880ff2b1c7e88c0500fe3614206852d09fe00dc0298ee3003207dc09a90e101661a8c0a085c104a604e457c82991f560dc433a816f137d01fe01b86fb11322ad403f918915b501fe00c86fb113600dc44c8ab50f9e2db42ba830b226e07dc1d9922e806f27f40388ac71fa2006405080b500fe14b46c2803709fd01fe03f8c02816b14ec09b84ff205e037c09c40a1911204ec3268729001240ba03fc0190aea07dc0a38139205e105c0c840798af603d41d9808b06e62db405a848d117a230c13388070abe1dfc050807f168a01e205ac149055a1fda004c1c5001201960e8814d045500de5848154803300645b580b5006d00e644d8899114622943e78ab516521dfc46983e307ca20540be81ab035200e44bd403780322dac075839706e2035c032803f1dc6033c01b86fa819f1bec452877f12160f9201bc89914960eb401b406580320e5c14c837101ae019406782991a490196032801916d60e5c14c837101ae07140d185751602033a032c019072e0a641b880d700ca3d0c06d406581ae00641cb8b6b090a0dc437d88a31652234c452877f11322ad444d87cf05320194067cf43131901965b687330b0e0b1c1f183e5035200e2029c12d09fd00665b38018806f25ec09589ba803300dc00c92511a1e035c02981970dfe23bc4c189dd088a226407c81b4806f045c00cc06520ea0bbc00c803701c202d439480e50cdd006600c806505de41d43948503082e1034067866e80330194177801901ae0bbc678406596ce0192067c2f7023d0196067860d019e0194281840d05ee0c8418e815103c201ec5e34155801238d40fb413982aa04e2067c0d70df6226455a80e3019e0a640a1815596561ca20a1c2150029033e0679002825b08140e384fa824f0f3c00d411f8642079419081eb0315045e3948cbf0c9a04ea032c72700ca04ea05ac0e1016903ae5b583970cce1074075819d0a05014e1cb82f32006014c9288659025a06bc071815102e644140f08143081a140a047c2830d620a8404b903280331c9c378852d011e00640a88d32803341d400c40d785de01c2037c2030295019632e91dd00de035c394806500ce0c646b340db9a4a2632067c727165604ea05ac41709f9020e2ef81d5179101fe05280ce809715f411e40198de214b477180db00b22dac0f583210096006202cc66f02e1012e1418ee309b614b4378804b00b205540bd807f016a020c14782208107011405f859d050631d40388227137d01fe03f8b6b1a65012e771852d0de2012c10d8b6b03d6036c0bd842d1a6e08c418d40199dc60a0c3ac84db0a5a1bc4293801900962d9c7c5908101050066038852d0de2149c291842d12723b8c00c8ce116d607940b440198a5a1bc42938523085a24e403180bf007e011476b8227020e049c00c8117137d012e03186f10452086c2938ed71272012c093811f03be082c1678232845310b41c0804b1a6d089e17192788437025c37882cf0436092c05a42219dc6370c27f872923ba02fc1b8902f008a088453589be8443370c038421b8de2025c3a1874118c202d605a8bc682e301a427f81710e51085656d872d02762d44104c7230e4e0a3c0d181f714e642ea0eec1dd0345031e2fc80c683b7071431941d1828e06b46af814e835b07242df862c833307145cb418584b61a7c3174125838a068a06cc6751f55000620d85ff1b863aac0008e8d017e036402b85dd0cce076c092807d012a063c09c803f09ca2f8c7548bb0827304ec39341259d1a036420d85ff0bba075450a80bf1b862b1409c40d98002061474685bb01b22bb439483710bfe106c2f081d501ae02fc6e18125179204e602289af136e33e44d441258002061474685bb01b22bb406b8dc31d56) (q (ReplayFast.packedGroup 6 0x34600181be819f000c1f840cd80063c5a065c0032421030600191ac8177000c28f408d8006023205cc003030502a600190b48147000c76040a1800606c204fc0032281025e001816c8123000c8c3407f8006058a03cc00311fd01de0018a0280df000c086406b80060402032c00301990176001898a80b3000c4eb405380062822027c0031421012e00189e4805f000c4fd402580062682011c003138d003600189fb0132000c4fd89ad13fa23bc00686f88013193c004402185da0bac1624019946e2ad41e180e90e690046317809f0da60aa416b400f828e346c032400d963a104a003c1a30392046a002c1d703ba07dc0a680108007008c00380051796000a003c003007e156400c89d3000e000c02286fb11362cbc01291b5114a1dfc4518863165222645258a371142298c62b8005007e3d5c01789d10ca616e40258073060604140ea8167001a06dc00785b1004225f402780e700a60eb40c289b8809f157c02740539396039c378809707561d540e58107086e1124205400d800a0064001803f000e011437d889b1142315c5318025165e46d444c8a37005e2744025830303aa059c08280730b72194c452877f14321394006828b01ce0eb44dc805305f219d450b40538bda17fc80c404f8aee16240958e9d0151012e0028019000600fc00380450df6226c4508c5714c6009459791b5005e27441b88d0e805f274c4478dff0cee442c27680b919de156c0654025800e014c00140218356016427a825104d608b401084d10b55008e001803f00320842003c003007e00640038210804315e40254007800600fc2ac80190006001400385b90df2226451b8021050a069c4dc83ad0bfe4362010c0190006001400386f91132292c51b88e3007e272c4748589084a0ec47fc89b8800f000c01f8559000d004e2d780ba800f00140018bcb003200fc17f88e313a2274c2af855b0df622844518c5714c62ca433b910b0172264c01181950f5a02c44be81ab01a10016001803f0032043a001c0030032084400180190246318c001c013000e16e4035864d00420094002808b018a03d41b980030bf2056c0b385d906f6075420780fb192a07cc3fb81f7156a38f2002c06b002619340038021004a00bc00285f902b616e42ec840f06f603ec0f981f70aea3604548804e805f2be414c806b0d56272437d8899156a28dc51d8f5700572db437d88a50efe00ba012c5b90c9a32fc0d38d3d038a4772003c00700e1008603580130c9a0024009921900d5001e4fe806b0d560064012802b0532001c57c86fb113228dc55a889b01061f7c6898abd137e00844088323065500be2c2858700ee1fd42d3802e8057004c03586fb11322ad41dc864d0e661cd433a8575035a00cc08d40258dee226455a8b6d00d6004c3268575024a4772010c5e514663312003c1810772226c44c88a5156a28dc3bf89b91bce352c5dc8ae103760f1c25a800704460282009c0210032024c2ac802100d6028c32e817f005622f445d8799100e1f3c03780f500ba004c045800506e630047008303060a04d407781d5017e0092009c0210262031400c8093005622f4037805d01ea028c0358c070122230c3bf8807117605fc32e80790d56084c0f78b5d002616b43748811018207b463c406f814601ac0108131018a00ac45e8c070122201c3cc80cf01160a9c037865d01ad00ae01080c5002600aa010c0210df6226455a807f1fa2281203fc02100322b4409140218042281403586ab07721bec44d8899114a2ad451b877f167e01fc4e087df157a344c17482a5000e088c51d80a183561fc4017407f804201ac50283b90df6226c59780a3019e26bc17080d91476266a010c5af0142028c0358ad112061bec03f89b701b600844e440db8df6226451b82e11eae2284531889b165e240c06c89a3147632645e283b70d0e09d206cc65d0bf2035e0ad821d0e520dc461181551bed01fe37d8899146e01ac051865d00fe035c035865d03ae400c4e4825f198a2b342fc81ef16be031c16981fb01de08dc22584390a51035e37d8899146e226c3e7806b0146197406789c904be0a6417485f916ba07bc0ad81f70b7604d405986cd0695033e03580a30cba400a03fc9e7200601fa050c01901422762051c0a300e10306370813d00fa06ac4168f57005e081c14087f28147028c4fe40bb913620444508a63113200a446a81e703a502d65c589f4814729fc63740a1949a31ba035c13b00d6377c038813b00d6377c047c01521e631ba041c1a511b5020657a88e680d7020c00b8119002a020409d8131011e028c45d88bd180e006404980a10a0e16bc09e817f11aa16bc05d8c2500d633bc18740a3945240b407a40a18262078c816805c811f01c4041d15b002901fe0de89c880f32ee40a5404f9392069c0b38121136d00ee17081cd030e16cc12880fd04d900be1f48fdb07c900ae0bf873280330064015802f011600ec5e5841b00c6194c2dc800f01e607543178675039605d408c805702960b2c09e82e1041e080c10c87dd0fb62d245978a37110e3bd464c8f57009e1ae2031c119002e04c40008789029500ee015803b0ca6377c2dc8c51027500ee017802b018a006404580170262004c2d7803b01ea0b8c1d98bbf14521dd445e87a508be3a342a58204807700bc015841b018a0064045902d0276) (ReplayFast.packedGroup 6 0x3601780990019003e0d58d1301a612b47df8074801b0034003830d1305003604c808f0012157437d8899156a02d40814009801615740218009001e019441d8004800f003400380a0801b001c00b804b003e00940088019001a014c03c81111142226401e8af1149619fc33e8bfb1d56011c02c8783062e088a00bc007003e0044006801900161be400b86f100862d6c03f401f81160066003802e802f226455a800700610046006800700a600fc02780cf1575001e2ae8007001a00fc00a86fb11322ad473140078aba003401f80150df222740058011002e0834039800d007e005437c8899156a107c2ba8006802f022c008c02711e90036006803f0022008c02584e50016010c0158017004a007c03b80790b5e080c37f88a1113200f45318a4b0d0e1a2475585ef031a08b400c84250069000e036800281230324001405580aa000a046cb4f0005022e05880028113285400140838792000a03ec133000501ce1fe800280df4414001406982d2000a032cf87000501867c4800280af2c2c001404581c6000a021c2f3000501060f88002807707a4001402d83de000a015c011005d008e008800d007e009c011401181320036006802b00223aac01140118006002c179802b002e003437f8899156a2284531802d00de013c067809f0e6616e433a80108073000c17985b9041a0ff40e7402d8006192c3368395028e03741228e7a802f000c19a81ef0492005a006c02b00163aac00681090056002c631800d800601bc05882f30072192c2dc802d001e003400880d5043e08aa01cc00305e600e42dd85bd015e053c05e8bc322a602246154039800617dc1bd87fd1f0e01a40a380dd048a3bf2015c02b005d00c602780cf15b500ae01588f4805b000c007825d03ea17047c3864f03b5009e2988002801b17dc671400b801600fc0068023001a00b4005805d0dfe2264525803f004e04ac6e1804a805b003401380030162025a015cb670005009e006802e80333b6c02c4017a0fe000a006c0990017003402780910086000c006804f0016025c5a780a318dd003600b800d120627241a88a0a801b005c14c8abb138623dc0064017804e3774005802700de00ac37c889b11322ba455a8a37028a1f7c31b8017000619d45a785f916be031c16386d10886006200bc567002d00ae00186fb113622645748ab5028a456431b86750d0a46142dc8b4f002317dc00840278006002c01389c905320ba45d08a3b131a05e44d140278532002c37c8899156a1ccc03082c700620032011c55900b1005e1d290d88017002c00b8023009e1be444c8ab50152352a00bc9fd137e23bc8c4800d95761be444d8899114a00345748ab50efe3d8c6e98277092a00b2006c3b30715002e005802f053227f44df88ef139e2aec37c889b113222941c5856f004d002e01789bf0aba000c1bc82990df2226c57485311ec6125401c400380fa000c03e8045007e0034045807900b21bec26f82e11136226451b8a4b1eae002c025858905e200ec116400b80fa022c00b8053007e003402c84df008a1bec04182e11db2226c0c3881100160dcc0328022801716cc37d88a118ae0b8403c8ad5020a01cc061826b00160a1c020400d801a01f4022803f002e022c03c80530df60b84046804b0056139420385b90136015c012408d802e022c029807d008a1bec4508a6305c200fc44d81870f1a01e4046837307060e14011806501ae01dc0418cef09da02b412181d90175023603e804505c2003403980bf0155022e04c807c80cb005c032808c81072284531807d008a005c06b80cb0182179c6d7407d802e0054041806b027a022c0bb811900e219ec0bf81c301da1ccc05f84f30226024c03e8a13002e046433d806b02ee022c04a818f177a22ec46088c31d562ba4431877f00fa2c0c5134083802e005405c80cd0df6020c58e80a5014d033600b80c5819e010a05cc017056e2aec4d840a7802e3f4c0b040a59576309c0c486fb11362ba444c8ab50d0638ac2b68f67047a15ac0c9409b8406226c44c803d102228dc33e80ff065d010e55d8052802f005c0018017008a007c01f80430df61574015c03f009601dc272802a8087005c022801f007e010c04d80770b5e1bec6d784df1b86016204dc099002d00ae2d78dae804f2ba455a877f1ec609dc6e9802c802f00ac00b806b027a022c01380c4802f005c06686ab002e00ac04d8567019e02e2015c01700a2005c06686ab002e026c2b386ab04261bec44c8ab51f7e033c015409b8df622943bf8899156a226c5978ae9134e01644718a270ada3f8c1c380a71f7e344c2b58223005a1ea406982790356403200bc04301b601ac09e808b018a005c013c12f0295005e062806b004e03d46e18095014a04c400b809b17c1029603d80d8804f01ac01383b311762cfc05240db8086036c02789b7070e1bf444d8ae9144e18dc20d85f71d2a140c0ea80bf1791036e02186f911322ad403080db171601da06dc899156a2c745b6808301b6226c574856b11322ad44508a630b5e1a146e985eb056e433c2b6838d05460a3206dc413135d03662fc864b16b6054c17c4003800600fa046c6f112a2109c150827f01190296689806b027a0b8c0138a290766352c402881f096a3b2c0ab80a504e1010e00680708007000c02140518006014206bc00308b1))) (q (ReplayFast.packedGroup 5 0x106c001850280171574002400980020142003c00100e10016000806a80070114041866d00f90006004800100b204a400240018012002c002800d000e010c000804b00be003c041805480030024008800301ae01e400686fd007a0004012400f801a002c032841d000a010c007805e800700240058011001a0064001806500263b8c0254013801a002c00880190006019420e8009000a00941018007009a01dc2d7805d007e139407c8c69084217dc3d34011800e002402e800b000a00fc00680430b72017c02586fd1132292c095400380160034002800702a2009c01f804300aa01a4022803b0022000c09380b2802300fc021836706d2098405980850035003e041850280130264002c0050022001c002805d0012016437e88a50efe228c5948899146e2ad44508a6311362b040278079001a002c02180cf1f7e2e2c5b680230e662af4116823d00ee19d42dc8407011a0074019802503fa28ec131805b0dbe0bb401a80ef037202dc1f684328013001402780c5000a013c006800b003200242dc840718a1002603b8643013d001637c8899156a001400491d70012001437c88a114c6315c44d878d15d2002c1a289032266281450584010e3e290c5e089151f86059414e8489006d002600280150012001437c8899156a15ec20f4009800a1be4452877f1146218c44c8ab5001a002c20f8575001e004c6258008802716e40e28655033202740cf8313029d003e003898711ee003a004c0650086015c1b381472391001637c88a50efe228c594889b15820034003801f09e200140408009002e263450289e70556008c00940178df2226455a80210df2226c5608081113228dc55a801713be0ee47dd80f90e66102401440178df2226455a80170ae2228453185af1ba6118c1de802c800b007c37c88a50efe228c59488a114c6226c3c6800d000e00140158903131a28142d78571162e2354011802d0d0e2acc67784af08460ac4308402d844608f421f88750ade03da011c0070016010c0d083b702ba008c1f2402b8df222943bf88a310c62ca444c8ab5000e234c007802080470dc405f80548043001c5c58984800b002c2b0864b0b723d6c002401f8df2226455a80090046007c00486f91132292c51b88a114c60034003800b003200b40158903131a268c50282010406057c80b8049004100b663590ae80571be444c8ab50056001c4518b2911a622943bf8863001d00ae003898517c225fa00fc0090df2226455a801f0045009e033804100c1008e4ec83b922a1007e6e1800c803300b42fc8091010e19b4022806e80130034005808d001201ec01c4017877638b2008c0cf01a1) (q (ReplayFast.packedGroup 1 0x410b80010006002403180068013000c0028001001605ac003803908363614004807a8017001c2dc85ff08360222004c00b007d000e00480070bee) (ReplayFast.packedGroup 0 0xa)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  intro h27 h28 h32 h44 h46 h48 h50 h51 h52 h58 h59 h61 h64 h91 h100 h105 h115 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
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
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2465319 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3570,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u51 Z905 51),Z4159,(R u51 Z905 51),(R u51 Z905 51)⟩,(R u65 Z1682 65),(R u100 Z2690 100)⟩,⟨⟨(R u71 Z309 71),Z3823,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1091 70),(R Z1902 u69 69),Z2814⟩,⟨⟨Z496,Z3936,Z496,Z496⟩,Z1286,(R (R Z2167 u105 105) u122 122),Z3083⟩,⟨⟨(R u7 Z700 7),Z4023,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1490,(R u48 Z2388 48),Z3341⟩⟩,⟨⟨⟨Z35,Z3616,Z35,Z35⟩,Z979,Z1746,Z2733⟩,⟨⟨(R u1 Z370 1),Z3862,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1126 7),(R u70 Z1950 70),(R Z2853 u115 115)⟩,⟨⟨Z561,Z3958,Z561,Z561⟩,(R Z1320 u122 122),Z2216,Z3199⟩,⟨⟨(R u32 Z745 32),Z4046,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1528 u96 96),(R Z2432 u112 112),Z3390⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3701,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1011,(R u100 Z1834 100),Z2762⟩,⟨⟨Z424,Z3885,Z424,Z424⟩,(R u32 Z1168 32),(R u71 Z1997 71),Z2889⟩,⟨⟨Z610,Z3978,Z610,Z610⟩,(R (R Z1424 u91 91) u96 96),(R Z2272 u112 112),Z3245⟩,⟨⟨(R u65 Z821 65),Z4085,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u27 Z1546 27),(R u121 Z2532 121),Z3437⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3761,(R u70 Z276 70),(R u70 Z276 70)⟩,(R Z1053 u69 69),Z1860,Z2792⟩,⟨⟨Z463,Z3912,Z463,Z463⟩,(R u57 (R u27 Z1220 27) 57),(R u57 Z2072 57),(R u57 Z2928 57)⟩,⟨⟨(R u46 (R u6 Z648 6) 46),(R Z4002 u50 50),(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,Z1466,(R u46 Z2335 46),(R (R Z3314 u96 96) u112 112)⟩,⟨⟨Z873,Z4128,Z873,Z873⟩,(R u32 Z1601 32),(R Z2593 u122 122),Z3512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3577,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u51 (R u27 Z916 27) 51),Z4163,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,(R (R Z1716 u36 36) u50 50),(R Z2695 u115 115)⟩,⟨⟨(R u71 Z313 71),Z3829,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1099 70),(R u46 (R u6 Z1914 6) 46),(R u51 Z2819 51)⟩,⟨⟨Z513,Z3940,Z513,Z513⟩,(R Z1294 u58 58),Z2181,Z3088⟩,⟨⟨(R u7 Z706 7),Z4029,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1496 32),Z2393,Z3359⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3632,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z985,(R Z1768 u36 36),Z2742⟩,⟨⟨(R u1 Z379 1),Z3868,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1139 71),(R u7 Z1965 7),(R Z2858 u115 115)⟩,⟨⟨Z574,Z3962,Z574,Z574⟩,(R u27 Z1339 27),(R Z2220 u105 105),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4053,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R Z1533 u96 96),(R u48 (R u46 Z2450 46) 48),Z3412⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3713,(R Z164 u36 36),(R Z164 u36 36)⟩,(R Z1027 u5 5),(R u100 Z1839 100),(R Z2779 u50 50)⟩,⟨⟨Z437,Z3898,Z437,Z437⟩,(R u32 Z1178 32),(R u71 Z2003 71),Z2900⟩,⟨⟨Z618,Z3982,Z618,Z618⟩,(R Z1450 u61 61),(R u46 Z2283 46),Z3256⟩,⟨⟨(R u65 Z830 65),Z4089,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u27 Z1552 27),Z2571,Z3445⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3786,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1060 6),Z1879,Z2797⟩,⟨⟨Z471,Z3920,Z471,Z471⟩,(R u57 (R u27 Z1229 27) 57),(R u57 Z2080 57),(R u121 Z2943 121)⟩,⟨⟨(R u70 Z664 70),Z4008,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1477 u125 125),(R u48 (R u46 Z2342 46) 48),Z3318⟩,⟨⟨Z880,(R Z4133 u50 50),Z880,Z880⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u51 Z2613 51),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z950 u91 91) u115 115),Z4167,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,Z1724,(R Z2721 u61 61)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3837,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1105,(R u46 (R u6 Z1923 6) 46),(R u51 Z2824 51)⟩,⟨⟨Z527,Z3944,Z527,Z527⟩,Z1301,(R (R Z2193 u44 44) u59 59),(R Z3099 u122 122)⟩,⟨⟨(R u71 Z721 71),Z4034,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1506,Z2419,Z3376⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3645,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z997,Z1783,(R Z2750 u125 125)⟩,⟨⟨(R u65 Z396 65),Z3876,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1148 71),(R u7 Z1976 7),Z2875⟩,⟨⟨Z578,Z3970,Z578,Z578⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),Z2253,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z792,Z4059,Z792,Z792⟩,(R u32 Z1537 32),(R u57 (R u51 Z2502 51) 57),Z3420⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3719,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1035,(R u100 Z1845 100),Z2783⟩,⟨⟨Z446,Z3902,Z446,Z446⟩,Z1193,(R u48 Z2019 48),Z2906⟩,⟨⟨(R Z627 u69 69),Z3988,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1454 u61 61),(R (R (R Z2325 u105 105) u110 110) u125 125),(R Z3260 u125 125)⟩,⟨⟨(R u65 Z837 65),Z4118,(R u65 Z837 65),(R u65 Z837 65)⟩,(R (R Z1581 u91 91) u96 96),Z2579,Z3488⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3792,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1069 6),Z1884,Z2803⟩,⟨⟨(R u27 Z477 27),(R Z3926 u50 50),(R u27 Z477 27),(R u27 Z477 27)⟩,(R u57 Z1235 57),Z2117,(R u121 Z3037 121)⟩,⟨⟨(R u70 Z676 70),Z4012,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1481,(R u46 Z2348 46),Z3323⟩,⟨⟨Z889,Z4138,Z889,Z889⟩,(R u1 Z1650 1),(R (R (R u51 Z2619 51) u52 52) u59 59),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3602,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z973 u28 28) u52 52),(R u100 Z1731 100),(R Z2726 u61 61)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3858,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1118 7),(R u70 Z1938 70),Z2840⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3948,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1312,Z2201,(R Z3104 u122 122)⟩,⟨⟨(R u71 Z729 71),(R Z4041 u50 50),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1516,Z2424,Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3670,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1001,(R u100 Z1829 100),Z2755⟩,⟨⟨(R u65 Z408 65),Z3881,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1155 71),(R u71 Z1988 71),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z599,Z3974,Z599,Z599⟩,Z1417,(R u100 Z2263 100),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u1 Z804 1),Z4079,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 (R u27 Z1541 27) 32),(R u121 Z2519 121),Z3432⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3749,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1043,(R u100 Z1849 100),Z2787⟩,⟨⟨Z454,Z3906,Z454,Z454⟩,(R Z1213 u96 96),(R u100 Z2049 100),Z2910⟩,⟨⟨(R u6 Z638 6),Z3996,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1459,(R u48 (R u46 Z2330 46) 48),Z3292⟩,⟨⟨Z850,Z4122,Z850,Z850⟩,(R (R Z1585 u91 91) u96 96),(R Z2588 u122 122),Z3496⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3806,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1076 6),Z1892,Z2808⟩,⟨⟨(R u27 Z484 27),Z3932,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u121 Z1260 121),Z2158,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z691 7),Z4016,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1485 32),(R u48 Z2384 48),Z3333⟩,⟨⟨Z896,(R Z4150 u50 50),Z896,Z896⟩,(R u65 Z1670 65),Z2686,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3572,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u51 (R u27 Z907 27) 51),Z4160,(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,(R u65 Z1685 65),Z2691⟩,⟨⟨(R u71 Z310 71),Z3826,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1093 70),(R Z1903 u69 69),Z2815⟩,⟨⟨Z501,Z3937,Z501,Z501⟩,(R (R Z1291 u28 28) u58 58),(R (R (R Z2168 u105 105) u110 110) u122 122),Z3084⟩,⟨⟨(R u7 Z701 7),(R Z4025 u50 50),(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1492 32),(R u48 Z2389 48),Z3351⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3617,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z981,(R u51 Z1758 51),Z2736⟩,⟨⟨(R u1 Z373 1),Z3863,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1127 7),(R Z1952 u110 110),(R Z2854 u115 115)⟩,⟨⟨Z563,Z3959,Z563,Z563⟩,(R Z1321 u122 122),(R Z2217 u105 105),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨(R u48 Z746 48),Z4047,(R u48 Z746 48),(R u48 Z746 48)⟩,(R Z1529 u96 96),(R Z2433 u112 112),Z3405⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3707,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1013,(R u100 Z1836 100),Z2768⟩,⟨⟨Z431,Z3886,Z431,Z431⟩,(R u32 Z1172 32),(R u71 Z1999 71),Z2890⟩,⟨⟨Z612,Z3979,Z612,Z612⟩,(R (R Z1426 u91 91) u96 96),Z2276,Z3247⟩,⟨⟨(R u65 Z824 65),Z4086,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u27 Z1547 27),(R Z2537 u115 115),Z3439⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3762,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1054 u69 69),Z1866,Z2793⟩,⟨⟨Z466,Z3917,Z466,Z466⟩,(R u57 Z1223 57),(R u57 Z2074 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z4005,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,Z1468,(R u46 Z2339 46),(R (R Z3315 u96 96) u112 112)⟩,⟨⟨Z875,Z4129,Z875,Z875⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u51 Z2606 51),Z3515⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3578,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z925,Z4164,Z925,Z925⟩,(R u100 Z1720 100),Z2700⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3830,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1100 70),(R u6 Z1915 6),Z2820⟩,⟨⟨(R Z521 u91 91),Z3941,(R Z521 u91 91),(R Z521 u91 91)⟩,(R (R Z1295 u28 28) u58 58),Z2185,Z3095⟩,⟨⟨(R u71 Z714 71),Z4030,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1497 32),Z2394,Z3372⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3633,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z986,(R u100 Z1773 100),Z2745⟩,⟨⟨(R u1 Z383 1),Z3873,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1142 71),(R u7 Z1967 7),Z2859⟩,⟨⟨Z575,(R Z3965 u50 50),Z575,Z575⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R Z2222 u105 105),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4054,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1534,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3413⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3715,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1031,(R u100 Z1840 100),Z2780⟩,⟨⟨Z440,Z3899,Z440,Z440⟩,(R u32 Z1181 32),(R u71 Z2004 71),Z2902⟩,⟨⟨Z619,Z3983,Z619,Z619⟩,(R Z1451 u61 61),Z2294,Z3257⟩,⟨⟨(R u65 Z832 65),Z4113,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u27 Z1553 27),Z2573,Z3446⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3787,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1063 6),Z1880,Z2800⟩,⟨⟨Z472,Z3921,Z472,Z472⟩,(R u57 (R u27 Z1231 27) 57),(R u57 Z2081 57),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩,⟨⟨(R u70 Z667 70),Z4009,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1478 u125 125),(R u48 (R u46 Z2343 46) 48),Z3319⟩,⟨⟨Z882,Z4135,Z882,Z882⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R (R (R u51 Z2615 51) u52 52) u59 59),Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3593,(R u65 Z25 65),(R u65 Z25 65)⟩,Z951,Z1725,(R Z2722 u61 61)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3839,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1110,(R u6 Z1924 6),Z2834⟩,⟨⟨Z528,Z3945,Z528,Z528⟩,Z1303,(R (R Z2194 u44 44) u59 59),(R Z3100 u122 122)⟩,⟨⟨(R u71 Z723 71),Z4037,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1512,Z2420,Z3378⟩⟩,⟨⟨⟨Z88,Z3651,Z88,Z88⟩,Z998,(R Z1798 u115 115),(R Z2751 u125 125)⟩,⟨⟨(R u65 Z399 65),Z3877,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1150 71),(R u7 Z1977 7),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z579,Z3971,Z579,Z579⟩,(R (R u27 Z1348 27) u59 59),(R u100 Z2257 100),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z795 1),Z4060,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1538 32),(R u57 (R u51 Z2503 51) 57),Z3424⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3721,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1037,(R u100 Z1846 100),Z2784⟩,⟨⟨Z448,Z3903,Z448,Z448⟩,Z1196,(R u48 Z2025 48),Z2907⟩,⟨⟨(R Z628 u69 69),Z3993,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1455,(R (R Z2326 u110 110) u125 125),(R Z3261 u125 125)⟩,⟨⟨Z840,Z4119,Z840,Z840⟩,(R (R Z1582 u91 91) u96 96),Z2580,Z3489⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3801,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1071 6),Z1886,Z2805⟩,⟨⟨Z478,Z3929,Z478,Z478⟩,(R u121 Z1249 121),(R u46 Z2124 46),(R (R Z3050 u91 91) u115 115)⟩,⟨⟨(R Z682 u110 110),Z4013,(R Z682 u110 110),(R Z682 u110 110)⟩,(R u32 Z1482 32),(R u46 Z2354 46),Z3327⟩,⟨⟨Z892,Z4139,Z892,Z892⟩,(R u1 Z1653 1),(R (R u51 Z2620 51) u59 59),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3613,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z975 u28 28) u52 52),(R u100 Z1733 100),Z2729⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3859,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1120 7),(R u70 Z1941 70),Z2841⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3951,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R Z1317 u122 122),Z2202,Z3158⟩,⟨⟨(R u71 Z730 71),Z4043,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1517,Z2425,Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3686,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1002,(R u100 Z1830 100),Z2756⟩,⟨⟨(R u65 Z411 65),Z3882,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1156 71),(R u71 Z1991 71),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R Z602 u5 5),Z3975,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1421,(R u100 Z2264 100),Z3242⟩,⟨⟨(R u1 Z806 1),Z4080,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1543 32),(R u121 Z2522 121),Z3433⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3756,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1045,(R u100 Z1850 100),Z2788⟩,⟨⟨Z457,Z3907,Z457,Z457⟩,(R Z1214 u96 96),(R Z2061 u112 112),Z2911⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3997,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,Z1460,(R u48 (R u46 Z2331 46) 48),Z3295⟩,⟨⟨Z856,Z4123,Z856,Z856⟩,(R u32 Z1589 32),(R Z2589 u122 122),Z3508⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3811,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1077 6),Z1895,(R u51 Z2811 51)⟩,⟨⟨(R u27 Z486 27),Z3933,(R u27 Z486 27),(R u27 Z486 27)⟩,(R u121 Z1261 121),(R (R (R Z2164 u105 105) u110 110) u122 122),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z694 7),Z4018,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1486,(R u48 Z2385 48),Z3335⟩,⟨⟨Z898,(R Z4151 u50 50),Z898,Z898⟩,(R u65 Z1673 65),(R u100 Z2687 100),Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3574,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u51 Z911 51),Z4161,(R u51 Z911 51),(R u51 Z911 51)⟩,(R Z1687 u105 105),(R u100 Z2692 100)⟩,⟨⟨(R u71 Z311 71),Z3827,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1095 70),Z1905,(R u51 Z2817 51)⟩,⟨⟨Z504,Z3938,Z504,Z504⟩,(R (R Z1292 u28 28) u58 58),(R (R Z2169 u110 110) u122 122),Z3085⟩,⟨⟨(R u7 Z703 7),Z4027,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1493 32),(R u48 Z2390 48),Z3352⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3619,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z982,(R u51 Z1760 51),Z2738⟩,⟨⟨(R u1 Z376 1),Z3864,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1129 7),Z1958,(R Z2855 u115 115)⟩,⟨⟨Z567,Z3960,Z567,Z567⟩,(R u27 Z1333 27),(R Z2218 u105 105),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4049,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R Z1530 u96 96),(R u48 (R u46 Z2437 46) 48),Z3408⟩⟩,⟨⟨⟨Z141,Z3708,Z141,Z141⟩,Z1022,(R u100 Z1837 100),(R Z2776 u50 50)⟩,⟨⟨Z433,Z3896,Z433,Z433⟩,(R u32 Z1174 32),(R u71 Z2000 71),Z2892⟩,⟨⟨Z613,Z3980,Z613,Z613⟩,Z1428,(R u46 Z2278 46),Z3254⟩,⟨⟨(R u65 Z826 65),Z4087,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1549,Z2568,Z3441⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3763,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1055 u69 69),Z1869,Z2794⟩,⟨⟨Z468,Z3918,Z468,Z468⟩,(R u57 Z1225 57),(R u57 Z2076 57),(R u121 Z2936 121)⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z4006,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,Z1471,(R u48 (R u46 Z2340 46) 48),(R (R Z3316 u96 96) u112 112)⟩,⟨⟨Z876,Z4130,Z876,Z876⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u51 Z2607 51),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z948 u91 91) u115 115),Z4165,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,(R u100 Z1721 100),Z2707⟩,⟨⟨Z315,Z3833,Z315,Z315⟩,(R u70 Z1102 70),(R u46 (R u6 Z1920 6) 46),Z2821⟩,⟨⟨(R Z525 u91 91),Z3942,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1296,Z2188,Z3096⟩,⟨⟨(R u71 Z717 71),Z4031,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1499,Z2395,Z3373⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3641,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z988,(R u100 Z1774 100),(R Z2747 u125 125)⟩,⟨⟨(R u1 Z386 1),Z3874,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1144 71),(R u7 Z1968 7),Z2863⟩,⟨⟨Z576,(R Z3966 u50 50),Z576,Z576⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R u100 Z2251 100),Z3211⟩,⟨⟨(R (R Z789 u96 96) u112 112),(R Z4056 u50 50),(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u32 (R u27 Z1535 27) 32),Z2488,Z3415⟩⟩,⟨⟨⟨Z188,Z3716,Z188,Z188⟩,Z1032,(R u100 Z1841 100),Z2781⟩,⟨⟨Z442,Z3900,Z442,Z442⟩,Z1186,Z2005,Z2903⟩,⟨⟨Z622,Z3984,Z622,Z622⟩,(R Z1452 u61 61),Z2317,(R Z3258 u125 125)⟩,⟨⟨(R u65 Z834 65),Z4114,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1575,Z2574,Z3479⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3789,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u6 Z1065 6),Z1881,Z2801⟩,⟨⟨Z473,Z3922,Z473,Z473⟩,(R u57 (R u27 Z1232 27) 57),(R u57 Z2083 57),(R u121 Z3026 121)⟩,⟨⟨(R u70 Z670 70),Z4010,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1479 u125 125),(R u48 (R u46 Z2345 46) 48),Z3320⟩,⟨⟨Z884,Z4136,Z884,Z884⟩,Z1640,(R (R (R u51 Z2616 51) u52 52) u59 59),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3596,(R u65 Z26 65),(R u65 Z26 65)⟩,Z952,Z1727,Z2723⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3841,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1113 7),(R u46 (R u6 Z1925 6) 46),Z2835⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3946,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1306,(R (R Z2195 u44 44) u59 59),(R Z3101 u122 122)⟩,⟨⟨(R u71 Z726 71),Z4038,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1513,Z2421,Z3380⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3661,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z999,(R u100 Z1827 100),(R Z2752 u125 125)⟩,⟨⟨(R u65 Z402 65),Z3879,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1152 71),(R u7 Z1978 7),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z580,Z3972,Z580,Z580⟩,Z1415,(R u100 Z2258 100),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z798 1),Z4061,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 (R u27 Z1539 27) 32),(R u57 Z2505 57),Z3425⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3722,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1039,(R u100 Z1847 100),Z2785⟩,⟨⟨Z450,Z3904,Z450,Z450⟩,Z1202,(R Z2034 u36 36),Z2908⟩,⟨⟨Z633,Z3994,Z633,Z633⟩,Z1456,(R (R (R Z2327 u105 105) u110 110) u125 125),(R Z3263 u125 125)⟩,⟨⟨Z845,Z4120,Z845,Z845⟩,(R (R Z1583 u91 91) u96 96),Z2583,Z3491⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3803,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u6 Z1073 6),Z1889,Z2806⟩,⟨⟨(R u27 Z480 27),Z3930,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u121 Z1251 121),(R u46 Z2135 46),Z3052⟩,⟨⟨Z686,Z4014,Z686,Z686⟩,(R u32 Z1483 32),Z2382,Z3328⟩,⟨⟨Z894,(R Z4148 u50 50),Z894,Z894⟩,(R u1 Z1655 1),Z2684,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3614,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z976 u28 28) u52 52),Z1736,Z2730⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3860,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1122 7),(R u70 Z1944 70),Z2846⟩,⟨⟨Z555,Z3952,Z555,Z555⟩,(R Z1318 u122 122),Z2204,(R u46 Z3178 46)⟩,⟨⟨(R u71 Z732 71),Z4044,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1525,Z2427,Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3689,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1003,(R u100 Z1832 100),Z2757⟩,⟨⟨(R Z417 u105 105),Z3883,(R Z417 u105 105),(R Z417 u105 105)⟩,Z1158,(R u71 Z1993 71),Z2886⟩,⟨⟨(R Z604 u5 5),Z3976,(R Z604 u5 5),(R Z604 u5 5)⟩,(R (R Z1422 u91 91) u96 96),Z2265,Z3243⟩,⟨⟨(R u1 Z811 1),Z4081,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1544 32),(R u121 Z2523 121),Z3434⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3758,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1048,(R u100 Z1851 100),Z2790⟩,⟨⟨Z459,Z3908,Z459,Z459⟩,(R Z1215 u96 96),(R u57 Z2067 57),(R u57 Z2926 57)⟩,⟨⟨(R u6 Z644 6),Z3998,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1462,(R u48 (R u46 Z2332 46) 48),Z3301⟩,⟨⟨(R Z868 u50 50),(R Z4125 u50 50),(R Z868 u50 50),(R Z868 u50 50)⟩,(R u32 Z1590 32),(R Z2591 u122 122),Z3509⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3816,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1086 70),(R Z1900 u69 69),(R u51 Z2812 51)⟩,⟨⟨(R u27 Z490 27),Z3934,(R u27 Z490 27),(R u27 Z490 27)⟩,(R Z1263 u91 91),(R (R Z2165 u105 105) u110 110),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u7 Z695 7),Z4021,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1487,(R u48 Z2386 48),Z3337⟩,⟨⟨(R u27 Z900 27),(R Z4152 u50 50),(R u27 Z900 27),(R u27 Z900 27)⟩,(R u65 Z1676 65),Z2688,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3575,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u51 (R u27 Z913 27) 51),Z4162,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,Z1693,(R u100 Z2693 100)⟩,⟨⟨(R u71 Z312 71),Z3828,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1097 70),(R u6 Z1909 6),(R u51 Z2818 51)⟩,⟨⟨Z507,Z3939,Z507,Z507⟩,(R (R Z1293 u28 28) u58 58),Z2170,Z3087⟩,⟨⟨(R u7 Z704 7),Z4028,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1494 32),(R u48 Z2392 48),Z3353⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3620,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z984,(R u51 Z1763 51),Z2739⟩,⟨⟨(R u1 Z377 1),Z3866,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1130 7),(R u7 Z1962 7),(R Z2857 u115 115)⟩,⟨⟨Z569,Z3961,Z569,Z569⟩,(R u27 Z1336 27),(R Z2219 u105 105),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨(R u32 Z751 32),Z4052,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1531 u96 96),(R u48 (R u46 Z2439 46) 48),Z3410⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3710,(R Z163 u36 36),(R Z163 u36 36)⟩,(R Z1025 u5 5),(R u100 Z1838 100),(R Z2778 u50 50)⟩,⟨⟨Z434,Z3897,Z434,Z434⟩,Z1176,(R u71 Z2002 71),Z2896⟩,⟨⟨Z616,Z3981,Z616,Z616⟩,Z1449,(R u46 Z2281 46),Z3255⟩,⟨⟨(R u65 Z828 65),Z4088,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1550,Z2570,Z3443⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3784,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1057,(R Z1874 u5 5),Z2796⟩,⟨⟨Z469,Z3919,Z469,Z469⟩,(R u57 Z1226 57),(R u57 Z2078 57),(R u121 Z2938 121)⟩,⟨⟨(R u70 Z661 70),Z4007,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1476 u125 125),(R u48 (R u46 Z2341 46) 48),Z3317⟩,⟨⟨Z878,Z4131,Z878,Z878⟩,(R (R u32 Z1611 32) u64 64),(R u51 Z2610 51),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z949 u91 91) u115 115),Z4166,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,(R u100 Z1722 100),Z2713⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3835,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1103 70),(R u6 Z1921 6),(R u51 Z2823 51)⟩,⟨⟨(R Z526 u91 91),Z3943,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1297,(R (R Z2191 u44 44) u59 59),Z3097⟩,⟨⟨(R u71 Z720 71),Z4032,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1500,Z2399,Z3375⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3644,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z991,(R u100 Z1777 100),(R Z2748 u125 125)⟩,⟨⟨Z391,Z3875,Z391,Z391⟩,(R u71 Z1146 71),(R u7 Z1971 7),Z2869⟩,⟨⟨Z577,Z3969,Z577,Z577⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),Z2252,Z3231⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4058,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u32 Z1536 32),(R u57 (R u51 Z2499 51) 57),Z3417⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3718,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1034,(R u100 Z1842 100),Z2782⟩,⟨⟨Z443,Z3901,Z443,Z443⟩,Z1190,Z2011,Z2905⟩,⟨⟨Z625,Z3987,Z625,Z625⟩,(R Z1453 u61 61),(R (R (R Z2323 u105 105) u110 110) u125 125),(R Z3259 u125 125)⟩,⟨⟨(R u65 Z835 65),(R Z4116 u50 50),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1576,Z2577,Z3483⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3791,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u6 Z1067 6),Z1883,Z2802⟩,⟨⟨Z474,(R Z3925 u50 50),Z474,Z474⟩,(R u57 Z1234 57),Z2086,(R u121 Z3028 121)⟩,⟨⟨(R u70 Z673 70),Z4011,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1480 u125 125),(R u46 Z2346 46),Z3321⟩,⟨⟨Z886,Z4137,Z886,Z886⟩,(R u1 Z1644 1),(R (R (R u51 Z2618 51) u52 52) u59 59),Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3598,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z972 u28 28),(R u100 Z1730 100),(R Z2724 u61 61)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3854,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1116 7),(R u70 Z1935 70),Z2836⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3947,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1307,(R Z2196 u59 59),(R Z3102 u122 122)⟩,⟨⟨(R u71 Z727 71),Z4039,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1514,Z2422,Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3665,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1000,(R u100 Z1828 100),Z2753⟩,⟨⟨(R u65 Z405 65),Z3880,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1153 71),Z1979,(R Z2883 u64 64)⟩,⟨⟨Z590,Z3973,Z590,Z590⟩,Z1416,Z2259,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u1 Z802 1),Z4062,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 (R u27 Z1540 27) 32),(R u57 Z2506 57),Z3427⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3724,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1041,(R u100 Z1848 100),Z2786⟩,⟨⟨Z451,Z3905,Z451,Z451⟩,(R Z1210 u96 96),(R u100 Z2043 100),Z2909⟩,⟨⟨(R u6 Z635 6),Z3995,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1457,(R (R Z2328 u105 105) u125 125),Z3291⟩,⟨⟨Z847,Z4121,Z847,Z847⟩,(R Z1584 u96 96),Z2586,Z3495⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3805,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1074 6),Z1890,(R u51 Z2807 51)⟩,⟨⟨Z481,Z3931,Z481,Z481⟩,(R u121 Z1252 121),(R (R Z2141 u44 44) u58 58),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z688 7),Z4015,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1484 32),(R u48 Z2383 48),Z3331⟩,⟨⟨Z895,(R Z4149 u50 50),Z895,Z895⟩,(R u1 Z1656 1),(R u100 Z2685 100),Z3563⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3615,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z977 u28 28) u52 52),Z1744,Z2732⟩,⟨⟨Z368,Z3861,Z368,Z368⟩,(R u7 Z1124 7),(R u70 Z1947 70),Z2847⟩,⟨⟨Z556,Z3957,Z556,Z556⟩,(R Z1319 u122 122),Z2215,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z739,Z4045,Z739,Z739⟩,Z1526,(R Z2430 u112 112),Z3388⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3690,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1004,(R u100 Z1833 100),Z2761⟩,⟨⟨Z421,Z3884,Z421,Z421⟩,Z1163,(R u71 Z1994 71),Z2887⟩,⟨⟨Z609,Z3977,Z609,Z609⟩,(R (R Z1423 u91 91) u96 96),(R u100 Z2269 100),Z3244⟩,⟨⟨Z814,(R Z4083 u50 50),Z814,Z814⟩,(R u27 Z1545 27),(R u121 Z2531 121),Z3436⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3760,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1051 u69 69),Z1852,Z2791⟩,⟨⟨Z460,Z3911,Z460,Z460⟩,Z1216,(R u57 Z2070 57),(R u57 Z2927 57)⟩,⟨⟨(R u6 Z647 6),(R Z4001 u50 50),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1465,(R u48 (R u46 Z2333 46) 48),(R (R Z3313 u96 96) u112 112)⟩,⟨⟨Z872,Z4127,Z872,Z872⟩,(R u32 Z1595 32),(R Z2592 u122 122),Z3510⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3817,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1089 70),(R Z1901 u69 69),(R u51 Z2813 51)⟩,⟨⟨(R u27 Z493 27),Z3935,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1269,(R (R (R Z2166 u105 105) u110 110) u122 122),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z697 7),Z4022,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1488,(R u48 Z2387 48),Z3339⟩,⟨⟨(R u51 Z902 51),Z4158,(R u51 Z902 51),(R u51 Z902 51)⟩,(R u65 Z1679 65),(R u100 Z2689 100),Z3569⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2465319 ok2465319)
