import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2442263 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 131955623329876) (lf 286739) (lf 286739)) (lf 7449468971) (lf 794709) (lf 132507192074449)) (node (lf 2080579607) (lf 3825639465) (lf 1826911) (lf 3195139)) (node (lf 14966579355) (lf 516143) (lf 128108474179749) (lf 3178813)) (node (lf 95668787273890) (lf 14027432139) (lf 59930565189677) (lf 3408255))) (node (node (node (lf 1679533) (lf 126459138850916) (lf 1679533) (lf 1679533)) (lf 62125695688745) (lf 52232909905947) (lf 9445818463007429755056)) (node (lf 1269787) (lf 136351858458776) (lf 6510338141) (lf 3162383)) (node (lf 6644129827) (lf 6778560579) (lf 135805324288167) (lf 3318163)) (node (lf 128104447402121) (lf 7449731147) (lf 130307900350637) (lf 138548666662936))) (node (node (lf 3422773267) (lf 417827) (lf 1810525) (lf 141303956185273)) (node (lf 981886983818403986) (lf 102816351084699) (lf 1859683) (lf 3178789)) (node (lf 55528894341157) (lf 6912860231) (lf 136904835899561) (lf 3457387)) (node (lf 129205167038635) (lf 7583965263) (lf 1957999) (lf 119858847760436))) (node (node (lf 10182981046451145187346) (lf 101716973740181) (lf 123709890977949) (lf 139104060407996)) (node (lf 14832345237) (lf 103916399665325) (lf 15772442819) (lf 3309873)) (node (lf 1026919682362613922) (lf 129206375243971) (lf 131407546245291) (lf 3375481)) (node (lf 11879686315) (lf 6241820693) (lf 132507192058063) (lf 136351925076026)))) (node (node (node (node (lf 1335443) (lf 125358956118106) (lf 1335443) (lf 1335443)) (lf 11879702699) (lf 696345) (lf 132507191877809)) (node (lf 10671546515) (lf 8120639529) (lf 6376087631) (lf 3350935)) (node (lf 1318945) (lf 12819218590) (lf 1044961022799544484) (lf 3547567)) (node (lf 1384489) (lf 14027432133) (lf 68727060930637) (lf 3539327))) (node (node (node (lf 647215) (lf 138553766936676) (lf 647215) (lf 647215)) (lf 97318524526761) (lf 12765561280206010400794) (lf 203416228479026)) (node (lf 10404224882845128286226) (lf 11584834534455804051498) (lf 123710025212113) (lf 3293455)) (node (lf 15235063971) (lf 55531042086981) (lf 8781695141208057757862) (lf 3375461)) (node (lf 128104447385737) (lf 14027448523) (lf 132507057823949) (lf 116559507521576))) (node (node (lf 10403094675) (lf 12148170899) (lf 68725718605909) (lf 136905708339384)) (node (lf 6241361947) (lf 846779546229620890) (lf 6778806307) (lf 3227943)) (node (lf 95119098552483) (lf 15503843527) (lf 1117020816129425576) (lf 3309935)) (node (lf 129205167022243) (lf 132506252353743) (lf 62129856897071) (lf 128654940913716))) (node (node (lf 99516339626131) (lf 103915996881045) (lf 139103053766861) (lf 25636487230)) (node (lf 2080595991) (lf 139100906021021) (lf 1603340847750594628) (lf 3473717)) (node (lf 2751782947) (lf 129207314800843) (lf 131407411765419) (lf 3473785)) (node (lf 11879686309) (lf 14765695124) (lf 1080995317913796814) (lf 1835104)))) (node (node (node (node (lf 2751668233) (lf 136354072559706) (lf 2751668233) (lf 2751668233)) (lf 11745452199) (lf 8120967193) (lf 141303419314385)) (node (lf 88520954929301) (lf 66524279119897) (lf 123710025195727) (lf 3547567)) (node (lf 88521290514584) (lf 13356277955) (lf 1612349146651181126) (lf 3342667)) (node (lf 10920724715757726105608) (lf 15906480325) (lf 110016382146554406048989228) (lf 1245208))) (node (node (node (lf 1695919) (lf 138553901154406) (lf 1695919) (lf 1695919)) (lf 97318457409704) (lf 121510733373595) (lf 16510632114)) (node (lf 102814874558611) (lf 105016045559987) (lf 141302345490593) (lf 3227925)) (node (lf 12013887651) (lf 125908377247941) (lf 132506789404901) (lf 3539301)) (node (lf 8560118009301034107016) (lf 13893198023) (lf 139104127590605) (lf 126455112319016))) (node (node (lf 12013756563) (lf 1482805) (lf 68725987057741) (lf 208915598770268)) (node (lf 10805813403) (lf 33539064504349) (lf 7181459523) (lf 3457321)) (node (lf 125905692565667) (lf 663623) (lf 61030211084331) (lf 3457393)) (node (lf 3020251173) (lf 131956429430988) (lf 7449960527) (lf 1523770))) (node (node (lf 117108525703317) (lf 846776247694688404) (lf 123709890928797) (lf 141304224686305)) (node (lf 6375596055) (lf 1135011022429913260) (lf 130307766132963) (lf 3408183)) (node (lf 6912548903) (lf 1053962173398221003) (lf 1071986469458493610) (lf 3375485)) (node (lf 15906218149) (lf 14966907031) (lf 1076488969238724782) (lf 1966192)))) (node (node (node (node (lf 630829) (lf 128657893703776) (lf 630829) (lf 630829)) (lf 16040452263) (lf 52233044189259) (lf 9445818464107210014896)) (node (lf 720660063086346376) (lf 136901614280857) (lf 14967070927) (lf 3244301)) (node (lf 2885984291) (lf 15235342531) (lf 13208364209366475784230) (lf 3391835)) (node (lf 101716168335525) (lf 5436465227) (lf 132507057873101) (lf 126454038577176))) (node (node (node (lf 1812111379) (lf 136355548954736) (lf 1812111379) (lf 1812111379)) (lf 3959857203) (lf 122060556427418) (lf 25233924152)) (node (lf 120409073901723) (lf 103916399583387) (lf 1153045214564941984) (lf 3162395)) (node (lf 29139809902627) (lf 1026937276964839618) (lf 132506789404841) (lf 3457383)) (node (lf 102816082665643) (lf 16040714439) (lf 8855504637150434525356) (lf 138549740404776))) (node (node (lf 46732801122323) (lf 11363464596172608782356) (lf 105180088500219139439820828) (lf 141304224522429)) (node (lf 10805813397) (lf 68723570810925) (lf 15369789603) (lf 3244331)) (node (lf 125906229469349) (lf 12175328513094859710530) (lf 13355938164705535475754) (lf 3424627)) (node (lf 7315267629) (lf 6107586579) (lf 110620845065368920025317422) (lf 125356808634426))) (node (node (lf 954848893111279762) (lf 1396149973103820822) (lf 139103053717661) (lf 141304157569248)) (node (lf 12819112095) (lf 1564735) (lf 130307497681061) (lf 3359035)) (node (lf 96218610196643) (lf 6241787981) (lf 62129722712165) (lf 3473789)) (node (lf 4228259887) (lf 16510599318) (lf 1657386792661942320) (lf 123159530176596))))) (node (node (node (node (node (lf 548883) (lf 136353669906516) (lf 548883) (lf 548883)) (lf 4228243495) (lf 8120967253) (lf 132507192074417)) (node (lf 1252017190694215698) (lf 3825639449) (lf 6510338139) (lf 3219847)) (node (lf 12819095703) (lf 516127) (lf 130307497435301) (lf 3195197)) (node (lf 126455112851618) (lf 13758980293) (lf 68726792478797) (lf 3441023))) (node (node (node (lf 13691617436) (lf 128658162139236) (lf 13691617436) (lf 13691617436)) (lf 1369121227842879528) (lf 12765570287955625001034) (lf 811091)) (node (lf 50031738724379) (lf 136351858360472) (lf 53332690051153) (lf 3211535)) (node (lf 11208532131) (lf 55531042021443) (lf 131407143297191) (lf 3342687)) (node (lf 101716705222821) (lf 6375989319) (lf 139104127639757) (lf 98967321215016))) (node (node (lf 5570256915) (lf 3959840803) (lf 53332555817037) (lf 140754200477928)) (node (lf 1286173) (lf 855787295844221098) (lf 6913040483) (lf 3227941)) (node (lf 10773132750418941878306) (lf 13893165251) (lf 136905372803241) (lf 3309933)) (node (lf 102816082649251) (lf 7583965261) (lf 62129856929895) (lf 123157382692916))) (node (node (lf 86321931657363) (lf 103915996995733) (lf 121510733455565) (lf 1153060608667254972)) (node (lf 14832607389) (lf 103916399665309) (lf 15772442787) (lf 3375413)) (node (lf 1026919682631049378) (lf 129207314784459) (lf 130307900334251) (lf 3408249)) (node (lf 11611234469) (lf 12544200348022960848916) (lf 132507192058031) (lf 138550948364346)))) (node (node (node (node (lf 1597587) (lf 126458467762266) (lf 1597587) (lf 1597587)) (lf 11879702695) (lf 8120868889) (lf 141303419347177)) (node (lf 86871620378770) (lf 8120639513) (lf 6376087583) (lf 3416479)) (node (lf 123705863954589) (lf 105015844126878) (lf 1062975421309026468) (lf 3162443)) (node (lf 26940786663461) (lf 14832771277) (lf 68727060930605) (lf 92369177608216))) (node (node (node (lf 148439304618014) (lf 128658296356966) (lf 148439304618014) (lf 148439304618014)) (lf 132503030849709) (lf 12765570287405265141786) (lf 2023651)) (node (lf 10404368998033204142098) (lf 11584834534455804051482) (lf 141302345490653) (lf 3326223)) (node (lf 11476983971) (lf 117111747289283) (lf 9076843046387410583718) (lf 3391845)) (node (lf 6789194545579406164104) (lf 14027448519) (lf 132507057823917) (lf 119858042454056))) (node (node (lf 12013707411) (lf 12550824099) (lf 68725718605901) (lf 140754200363192)) (node (lf 4093878293) (lf 855786745484361882) (lf 7181492323) (lf 3375401)) (node (lf 99517145063587) (lf 126457663250626) (lf 1117024664621465768) (lf 3375473)) (node (lf 837765199746654370) (lf 132506252353741) (lf 7584211023) (lf 131953475846196))) (node (node (lf 117108525670547) (lf 846777897163571364) (lf 139103053766813) (lf 25636356158)) (node (lf 4228112411) (lf 139100905971885) (lf 1603340847750594596) (lf 3506485)) (node (lf 56627600613411) (lf 129207314768067) (lf 129207851638955) (lf 3539321)) (node (lf 12685025453) (lf 14295793812) (lf 1080995317913796782) (lf 1867876)))) (node (node (node (node (lf 1245321) (lf 138553095848026) (lf 1245321) (lf 1245321)) (lf 12819226795) (lf 991257) (lf 141303419314353)) (node (lf 101715094462613) (lf 66524279021593) (lf 123710025195679) (lf 3383707)) (node (lf 123156108132508) (lf 13624713411) (lf 1612349146651181094) (lf 3277139)) (node (lf 10920724719606218145800) (lf 15906611405) (lf 110016824881924623630434348) (lf 116558433779736))) (node (node (node (lf 13825851550) (lf 131957099724906) (lf 13825851550) (lf 13825851550)) (lf 131953275027628) (lf 122610245001371) (lf 16712130791)) (node (lf 120407060603027) (lf 105016045559979) (lf 141302345474209) (lf 3277077)) (node (lf 15235113123) (lf 116561924366530) (lf 136904835916005) (lf 3359079)) (node (lf 1400875) (lf 14966972619) (lf 139104127590573) (lf 128654135607336))) (node (node (lf 801725406134829203) (lf 33538661834789) (lf 68725987057693) (lf 208915598770236)) (node (lf 10537361557) (lf 68723570860085) (lf 15504023779) (lf 3522857)) (node (lf 125906229436579) (lf 663621) (lf 59930565173291) (lf 3482023)) (node (lf 4094009387) (lf 6107603027) (lf 7449960495) (lf 116560715481146))) (node (node (lf 117110136316053) (lf 846777897163456660) (lf 139103322218701) (lf 141303956250849)) (node (lf 6375858207) (lf 1135011022429913244) (lf 128108474425541) (lf 3424567)) (node (lf 6912532515) (lf 5436448843) (lf 1062978719843958954) (lf 3391869)) (node (lf 15906349229) (lf 16577716375) (lf 1974385) (lf 2031736)))) (node (node (node (node (lf 147339658756124) (lf 131956428636256) (lf 147339658756124) (lf 147339658756124)) (lf 16040583343) (lf 52233044189211) (lf 8892402629997261095088)) (node (lf 828746454143238280) (lf 136901614182553) (lf 14967070879) (lf 3260685)) (node (lf 3422855203) (lf 15235375299) (lf 128108608643271) (lf 3195229)) (node (lf 128104447402149) (lf 6376005711) (lf 132507057873069) (lf 128653061865496))) (node (node (node (lf 5570207763) (lf 138554572243056) (lf 5570207763) (lf 5570207763)) (lf 3557187619) (lf 999920078253801626) (lf 141303956300009)) (node (lf 120409073868947) (lf 105015911276715) (lf 9445746397716005126304) (lf 3195163)) (node (lf 55528894275619) (lf 125358554316997) (lf 136904835915945) (lf 3539303)) (node (lf 129204361732267) (lf 16040845519) (lf 9298240007368015970476) (lf 102266661453876))) (node (node (lf 29139004497941) (lf 11363446580124630417428) (lf 123709890978005) (lf 140754468831452)) (node (lf 12684894365) (lf 68723570810909) (lf 15772475619) (lf 3309867)) (node (lf 125906229502117) (lf 113813212455107) (lf 13355938164155175485482) (lf 3473779)) (node (lf 4094009381) (lf 12470404363979179180050) (lf 132507192090855) (lf 126456320278586))) (node (node (lf 954862087519248530) (lf 1396146674166186006) (lf 8265136760400524181660) (lf 141303889133792)) (node (lf 14966595743) (lf 516155) (lf 125909316706469) (lf 3391803)) (node (lf 127004935774371) (lf 6241755205) (lf 68727060930667) (lf 3539325)) (node (lf 7449485359) (lf 16510402710) (lf 1657386792527724592) (lf 125358553464916))))) (node (node (node (node (node (lf 548899) (lf 138552693194836) (lf 548899) (lf 548899)) (lf 7449468967) (lf 6510256153) (lf 141303419363537)) (node (lf 10268893331) (lf 8120639541) (lf 6510338127) (lf 3227907)) (node (lf 14966579351) (lf 12819316910) (lf 1062977070778040516) (lf 3277117)) (node (lf 126455515512999) (lf 14832738507) (lf 68727060930661) (lf 3473791))) (node (node (node (lf 385055) (lf 131956697071716) (lf 385055) (lf 385055)) (lf 1369155862660497452) (lf 12765570287955625000986) (lf 811059)) (node (lf 50031738740763) (lf 1531963) (lf 6510338129) (lf 3244303)) (node (lf 11476967587) (lf 6778626117) (lf 9076870068535266394310) (lf 3490145)) (node (lf 128104984289445) (lf 7449731143) (lf 139104127639725) (lf 102265856147496))) (node (node (lf 82814444134824463330082835) (lf 12550840499) (lf 68725987057755) (lf 1153058410315186360)) (node (lf 1946378261) (lf 855787295844221082) (lf 7181475939) (lf 3309861)) (node (lf 10773348923201055662114) (lf 127007486173379) (lf 1117024664621465828) (lf 3342701)) (node (lf 129204361715875) (lf 62128917192781) (lf 7584211051) (lf 125356405981236))) (node (node (lf 99516071190675) (lf 103916265447573) (lf 139103053766869) (lf 7449862207)) (node (lf 8117414157133615939732) (lf 139100906021045) (lf 1876069) (lf 3391797)) (node (lf 1026919682631073957) (lf 120410416439491) (lf 130307900137643) (lf 3424633)) (node (lf 12684992683) (lf 121510330671253) (lf 131407411994831) (lf 1736788)))) (node (node (node (node (lf 1597603) (lf 128657491050586) (lf 1597603) (lf 1597603)) (lf 12819243183) (lf 991329) (lf 132507057856721)) (node (lf 1253401) (lf 31339638497305) (lf 12913153249393756454942) (lf 3449251)) (node (lf 123705863954585) (lf 5033730115) (lf 1062977070777794724) (lf 3195211)) (node (lf 31338833174565) (lf 15906513101) (lf 68726792429645) (lf 98966247473176))) (node (node (node (lf 1433759) (lf 131956831289446) (lf 1433759) (lf 1433759)) (lf 132503030849705) (lf 122610379350219) (lf 2023603)) (node (lf 102815008792731) (lf 11584825526706189451290) (lf 123710025212065) (lf 3490067)) (node (lf 12013854883) (lf 125907840311491) (lf 9076870068535266164902) (lf 3424613)) (node (lf 8560081976655523119240) (lf 14966989007) (lf 139104396091597) (lf 123156577386536))) (node (node (lf 10403111059) (lf 12550824083) (lf 68725718605853) (lf 2072701)) (node (lf 6241361941) (lf 1548349) (lf 6913024067) (lf 3408169)) (node (lf 125905424130211) (lf 5436399685) (lf 1117024664621449384) (lf 3408241)) (node (lf 1053937981860438178) (lf 123159329751244) (lf 7584210991) (lf 136351522422836))) (node (node (lf 117110136283283) (lf 846777897163571348) (lf 123709890928845) (lf 141304224751857)) (node (lf 6375596059) (lf 139100905971869) (lf 1603336999258325028) (lf 3522869)) (node (lf 3154452519) (lf 981897982156300482) (lf 1071986469458690250) (lf 3187075)) (node (lf 15906250925) (lf 120960574849172) (lf 1080995317913600174) (lf 1884262)))) (node (node (node (node (lf 1376393) (lf 125359358771296) (lf 1376393) (lf 1376393)) (lf 16040452267) (lf 1794139) (lf 132506789224625)) (node (lf 101715631349911) (lf 101716973658265) (lf 15101321423) (lf 3178765)) (node (lf 123156108132504) (lf 15235326147) (lf 1612345298024710182) (lf 3424597)) (node (lf 10920724719606218129416) (lf 8707854109071898132676) (lf 132507057873125) (lf 123155503644696))) (node (node (node (lf 1204243) (lf 136355146301546) (lf 1204243) (lf 1204243)) (lf 1466419) (lf 122060556427466) (lf 2040055)) (node (lf 120409073885339) (lf 105016045559963) (lf 1153045214564942032) (lf 3211543)) (node (lf 8338730055520019054755) (lf 125358017388738) (lf 128108608659625) (lf 3408231)) (node (lf 10994520702001000833058) (lf 16040714443) (lf 9298240007368016167116) (lf 131952670539816))) (node (node (lf 1220629) (lf 29140480991253) (lf 68725718556749) (lf 208915598639164)) (node (lf 12684861595) (lf 68723570860077) (lf 15772459235) (lf 3162411)) (node (lf 99517413531813) (lf 1663051) (lf 61030076801067) (lf 3359091)) (node (lf 7315234859) (lf 5704933443) (lf 7449927759) (lf 119859250413626))) (node (node (lf 117110136348821) (lf 4228325415) (lf 139103322218653) (lf 141304157634800)) (node (lf 10805829787) (lf 1135011022429847708) (lf 128108474425509) (lf 3473719)) (node (lf 6912598055) (lf 6241755211) (lf 1071985919098699946) (lf 3416479)) (node (lf 8707709976289488486564) (lf 16510599366) (lf 1657386792662171728) (lf 2064508)))) (node (node (node (node (lf 1417373) (lf 136354475212896) (lf 1417373) (lf 1417373)) (lf 8781505959783715651750) (lf 51133398278219) (lf 9445818464107209818288)) (node (lf 828750302635278472) (lf 101716906541208) (lf 1008928926708908190) (lf 3293453)) (node (lf 6644080675) (lf 1017924579749298371) (lf 135805726957799) (lf 3277149)) (node (lf 101716705222823) (lf 7449747535) (lf 139104127639781) (lf 131951596797976))) (node (node (node (lf 1812127763) (lf 138555109113976) (lf 1812127763) (lf 1812127763)) (lf 3557187603) (lf 120960977551514) (lf 141303956299961)) (node (lf 837756402579759250) (lf 105015911276699) (lf 1153045214564843680) (lf 3244315)) (node (lf 29140078370853) (lf 1630279) (lf 136905372803301) (lf 3391851)) (node (lf 102815948431523) (lf 8781650092566125297862) (lf 9298226494919463764140) (lf 1474612))) (node (node (lf 46732801155093) (lf 11363464594523139899412) (lf 123709890977997) (lf 140754468831420)) (node (lf 14832378013) (lf 11658617006051033448476) (lf 15504007363) (lf 3178801)) (node (lf 810742502202319010) (lf 120410416455883) (lf 131407546245347) (lf 3539315)) (node (lf 7315234853) (lf 1744981) (lf 132507192090831) (lf 128655343566906))) (node (node (lf 1237015) (lf 1396149972701069334) (lf 9298167940976811278492) (lf 3162371)) (node (lf 10671579287) (lf 4228341807) (lf 130307766132933) (lf 3440955)) (node (lf 127005338443943) (lf 7315497029) (lf 62129722712141) (lf 3359103)) (node (lf 3154468903) (lf 135254830006422) (lf 141303419363565) (lf 126458065109076))))) (node (node (node (node (node (lf 141841429446674) (lf 123159932829786) (lf 141841429446674) (lf 141841429446674)) (lf 7449600047) (lf 991317) (lf 141303419363505)) (node (lf 10671562903) (lf 3825541145) (lf 6510338079) (lf 3326211)) (node (lf 14966841503) (lf 12819316894) (lf 1062977070778040484) (lf 3350935)) (node (lf 126455515504802) (lf 15906480331) (lf 62129722662989) (lf 3506559))) (node (node (node (lf 647199) (lf 136354743648356) (lf 647199) (lf 647199)) (lf 1369155862660481064) (lf 12765570287955624935450) (lf 679987)) (node (lf 50031738707987) (lf 34638710399003) (lf 12986944728738600452128) (lf 3260687)) (node (lf 12013838499) (lf 6778691653) (lf 9076870068535266394278) (lf 3514795)) (node (lf 128105521160357) (lf 7449862223) (lf 139104396091621) (lf 1376296))) (node (node (lf 10134659219) (lf 12148170915) (lf 53332555816989) (lf 140754200477880)) (node (lf 4093878299) (lf 855787295844155546) (lf 6778806339) (lf 3211559)) (node (lf 10773348927599370608674) (lf 15503777987) (lf 1080992019110461608) (lf 3285391)) (node (lf 129205167055019) (lf 7584096337) (lf 7584211047) (lf 126455917625396))) (node (node (lf 117108257235091) (lf 101716973625493) (lf 121510733455517) (lf 25636487262)) (node (lf 1302559) (lf 139100906021037) (lf 59930162520101) (lf 3424565)) (node (lf 1368103) (lf 129206509461699) (lf 131407411962027) (lf 3449251)) (node (lf 15906218155) (lf 14765695172) (lf 131407411994799) (lf 1785946)))) (node (node (node (node (lf 13020446866) (lf 131956025983066) (lf 13020446866) (lf 13020446866)) (lf 16040468655) (lf 794649) (lf 141303419347153)) (node (lf 3825410069) (lf 66524279119913) (lf 15101321435) (lf 3482023)) (node (lf 123705863938201) (lf 5033746499) (lf 1892455) (lf 3244363)) (node (lf 10920724719606218145828) (lf 14832738501) (lf 68726792429613) (lf 102264782405656))) (node (node (node (lf 1695903) (lf 136354877866086) (lf 1695903) (lf 1695903)) (lf 132503030833321) (lf 122610379350171) (lf 1859763)) (node (lf 120407194837147) (lf 11584834533905444192282) (lf 141302345490641) (lf 3178773)) (node (lf 15235080355) (lf 125908377182403) (lf 9076870067985174806694) (lf 3457381)) (node (lf 8560118005452542083208) (lf 16040730831) (lf 139104396091565) (lf 125355600674856))) (node (node (lf 12013723795) (lf 837768498751226002) (lf 68725987057749) (lf 68726792364093)) (node (lf 6241624093) (lf 33539064504365) (lf 6913024035) (lf 3424553)) (node (lf 99517413499043) (lf 4765294601) (lf 1925227) (lf 3441009)) (node (lf 1417261) (lf 131955422773452) (lf 7449960551) (lf 138550545711156))) (node (node (lf 99516339658901) (lf 828761849185206420) (lf 139103322218709) (lf 141304224751841)) (node (lf 4228112407) (lf 851282596235411612) (lf 1603340847750348836) (lf 3359031)) (node (lf 56628003282983) (lf 1053955576194228418) (lf 1071986469458690218) (lf 3219847)) (node (lf 12684992677) (lf 120960574849172) (lf 1080995317645164718) (lf 1917034)))) (node (node (node (node (lf 630813) (lf 126458870415456) (lf 630813) (lf 630813)) (lf 12819226791) (lf 52233044189267) (lf 9445818464107210014928)) (node (lf 101715631349909) (lf 136901614280873) (lf 15101321375) (lf 3195149)) (node (lf 2617548835) (lf 13624729795) (lf 1612349146650951718) (lf 3359067)) (node (lf 97318121824421) (lf 1695823) (lf 139104396091627) (lf 125354526933016))) (node (node (node (lf 1543675923) (lf 138554169589866) (lf 1543675923) (lf 1543675923)) (lf 434227) (lf 999920078253801626) (lf 2023655)) (node (lf 120407194820755) (lf 103916399648923) (lf 1013431976714698912) (lf 3227927)) (node (lf 1351717) (lf 125358554259650) (lf 136905372803303) (lf 3424615)) (node (lf 10994736874783114616866) (lf 14966972615) (lf 9298240007368016167084) (lf 136350717116456))) (node (node (lf 29138736029715) (lf 11363464596172608782372) (lf 68725718556701) (lf 141304224653533)) (node (lf 14832345243) (lf 68723570860061) (lf 15369789635) (lf 3195179)) (node (lf 125905692598437) (lf 12175256455500821782594) (lf 13355938164705535475786) (lf 3391859)) (node (lf 4094042157) (lf 6107586627) (lf 7449927727) (lf 123157785346106))) (node (node (lf 810733705035423890) (lf 1396149973103820838) (lf 139103053717709) (lf 141304157634784)) (node (lf 10805829783) (lf 1135011022027194524) (lf 130307497681093) (lf 3522871)) (node (lf 10847144907794660253730) (lf 7315497035) (lf 1941613) (lf 3441021)) (node (lf 3288719399) (lf 14899789974) (lf 1657386792662171696) (lf 119860995244116)))) (node (node (node (node (lf 1679517) (lf 138553498501216) (lf 1679517) (lf 1679517)) (lf 1450033) (lf 51133398278171) (lf 9445818464106941382832)) (node (lf 828750302635262088) (lf 136351858458792) (lf 1843297) (lf 3326221)) (node (lf 2886000675) (lf 1613893) (lf 131407277777095) (lf 3342685)) (node (lf 128105521160359) (lf 5302214727) (lf 130307900350669) (lf 136349643374616))) (node (node (lf 5570224147) (lf 483379) (lf 122060489179290) (lf 136905775456441)) (node (lf 981871590655615122) (lf 105015911211163) (lf 1153045214430625952) (lf 3277083)) (node (lf 55528894308389) (lf 6912794691) (lf 132506789388457) (lf 3441003)) (node (lf 129204227498147) (lf 1712209) (lf 9298240007367613317292) (lf 116560312827956))) (node (node (lf 46732801187861) (lf 101716973740197) (lf 139103322218715) (lf 140754468700348)) (node (lf 12684861589) (lf 11658900734477227884572) (lf 15504007331) (lf 3211569)) (node (lf 1026915284316102818) (lf 120410282221763) (lf 131407546245323) (lf 3252619)) (node (lf 7315365933) (lf 51132995624981) (lf 132507192090799) (lf 131953878499386))) (node (node (lf 1677910035) (lf 1515577) (lf 9298167940976408625308) (lf 3187075)) (node (lf 12819095707) (lf 4228341791) (lf 130307766132901) (lf 3522875)) (node (lf 127005338427555) (lf 7315628109) (lf 68726792478821) (lf 3383707)) (node (lf 4228243499) (lf 135254830006422) (lf 141303419363561) (lf 128657088397396))))))
set_option maxRecDepth 524288 in
private def p2442263 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27c62e7866693df072416149bd8c6a19224c7c24d13791cce4c7873293db0d9c18e49038ca623543a6486385960b0c06a88628b6f16ac48145b58b6a00842db49eb847e0bec15549e9803e00742dc49e788ca197c4f2c439086a07cc06a888300450c1e081810707f10c16183802d060926464c8885090f321e412b49e388f211dc011447388e611d401149e1803e008417749df878e170c2bd85f493bb09bc13580df00f1276e1c683cc8eaf1d5c31449d9829a141a4bbc53d0a19224e193889309d21cbc3ad48bb827e22ec4bb49d78986131441549d581aa10f2350c76d0d4122ee45d825693a70c4c1b749158a22245427449d181be16ba4e7c23904ad273643b8276939715fc32847158ece1c523b9c5f50ee61d324e4c91912b91cb63b3872c938b27143c249c78996173c4b846f78e121bda4e2c7390a21270e2b582ca93830bec13c49bf80a202f23b9c7750ee526f602682c4935b18dc4d649bb827e096a4dcc8b70ccd1c063198700936f09e403e83f8914f18a433388a70eb126d647c896b0cd526ce0bd852690db18dc43649b1848a1daa4d7c5330a4d1dce3b98650935b0d1c1fa49ab8f0a17e43a8c7530ea126a61248630934f15e44d2c4c509d51a96352802a934714c428249a192da09e2392c7270e49267e2bd865092a7002c05d8952933b0dac42d82c1087d266e2bb850693330b4c32a48498c72161442449978caa1a2e3b9868b132b1d8c31c499391361dc24c8c5f50efb1df44c7c77f0e9526362f7856c93170914162498980e6027a4c3c9170ca926163288983922e199a4c0c8490c71257e19e895e92f301544bc497f80da09c24bec1590a9525ee14f8073054525e618f83ea92ef04fc44b45678ace0b2a39bc6350c851a3639b868d0f06199a4bac57709d125ce02e825a92e305c428948cf82e218a428988cf0ead25be13b896d8f061bce3b386f292d71e0c4b4c7670e6d259e26d856c92cb01541f14963859a19524b0c299013d257e2e0851092bb1714333495b859a19824acc87b09d5255e22f865e92ab0dbc21a495386de10fa4a8c93f108f211c396494f878e17d24a6c3c70bf5252e19284e89293113c32849478ce2198a4a2c5770cc1250e0b8851492830154137493f8afe194a474c27711d21bca435c4c50d0715e427446818ede1a02191c683064621aa430c8610055156e2ad855906ee0d5a49ec5cf0a251a5634a801a909321243b2467f864e13a233ec67f0cf91d2627488490e59176601585d90d521c843a4470b8eda1c2a179c31307060ce2178c2f3003a0bc249dc65f0cba11e42d749398caa1dc4349c6930efa214249bc04f011524d61c683890a0924ce2f1817f0a4d24c6441836c924b0d24492492f871e0cca496c00d068e149429585e3030124ae1c783389253134c284492789062042433c46b10cd1bb61a1831c8d231bb43488638924b1784292492389620272490c1ef0045247e14c8646923b18d413f8646923719ac48cc651122f22d43b8491591361ca2489c1590a7e141a381c76f0e051dae26a86308d57056429f84d50b2a141a1cec39b07391a46348876a8d1300ac34486aa92230b4c155490f8c5e15ba486c0bb087d242e31a864692130c441a54907846e096a482c0bb0595240e2d480228da71a4436949018baa199a367c7670d9d23fe33588fd916a1ca22d7c5ad0b5d23ee42386e691f3171c47bc4c30a2123d626185c70a2523ce10b80328e0314dc321439d873a199a16fc70105bd1b963ba86e491e3239433348ef891e0fe2395c7750e5516be2d780228d971bbc36548ed8c6a0fe2475c6390b8e2292474c8a70cd1239e346876491cb22dc31c46b98eda1ae2471c66b074e19a2351c02b01561a8c35dc76f0d75238617282c491bf1ce428a46d18662008a347c68f0da1237624c8369087d236e247843891b30cac1f348d78b66008a46ac7750ee5234e24b83f891a31bbc37148cf8d161cd2466c4830cd5232e24083f89193126c1ff48c786d610fa462c45b0871230e12d88c18d221bb245fc7630eea1b9412d48bd852e192245dc72f0dd122e626585cf0a2122de3b088b58efe1df2459c89b0ec122c63b287670e9d22be2228654915b130c27646c98ebe1b22455c2a90df31a4c37c48a98b3a1972453c7670f0522864508760914b1d84451c6930efa19a243cc8790dc92286349877d0cd5227e3398642913b08e4169825691371dfc3994899864e13b244bc4c309d5225603683e891270f4c3144883870a220a448c5090a0e0e442d58022911f142428383910665221e1dc8886911b176c2ba488b8c6618c2444c4c50afe155a443c21b006522161c3843c91070e1c32d4881856e10e243fc1b9058d21f626c863090f71cac43cc7750ec521de37a87398ea61ce243ac17302ea2136426800690e704dc2854871817610e2397c68f0e5d21be0b8827690db136c318486b8d02001a434c50b0a0a15040ae486788d2008a432c2e910a5218e2b7857503e60e1c01148618d46217e00d86978d061a5a42ec5c30a2519f633e800690b713841b5857290b3001c00d867d0eda1a5242bc27710ab1d84377c77f0ddd214e2d285a30045214617d8668909f0d9418e484d80561a043b786a290971a8c01548498ca2211e3468776908b0c54189856c908701cc1f54841850a1ef241fc0d30045) (q (ReplayFast.packedGroup 6 0x171440c4aeb89aa141a4b6c17112da19a2574c63511971bc43c082790cd60a9e03e88ca840b100415341fb83f608140c74a7384f22844539808295cf0f540db4ae5864e13ba571c5af10a62b6a570c8b514a92b7e3f7895d0fe12a063f58a930a7a2a0256ec8250b8a208a56dc7ef0b8a1fc256cc0e904f12ab631a8aac87ab0f5456bc4d10d512b564298ad389c606fc2b7405f84720b4402f825895a3096406282aa959f13542d0850a959b134c2988506878b161c1e285f495970a3c3f94ac9827e1a444e74ac781be0fa2562c13f09dd2b0e3c186e704b2279e02a83e8854f0a9c4f387f4958320ec5578830957f20ec2e3883093cf279c3f24abb84021a8a4f2c65f13ca196a542c0391509279e15284650cbe2aec32d49d588ca197c32d81f313ce27542ce85b10046035406f843d07da2af61d989d293ab119432f865b03e6279c4ea80df0046220c21e804914a127560f9846507da0e4419a80230626275255dc1f307d2037c1774ab9903a101c3fc4ab78bb61492153c7e9054e2a9a55ac28f059f08e41674ab395562922558c6350c8614cc29e880b101e2abe2e38850955b190c5448a9395261faa553c4010fc925e620787929027100c3db42a78fd20a9c3de480d954a1c4c212c3d90d090a9e40687a7154e1fac555813f051e08e431c87630dca095c3b088b50cd60a9c55688130dca096c02a870907d225e4220862308492ab609f828f0dca095c16686e504b6015439583eb063e13bc2bb865c954f1fac5538aab89061f9a553ca890fea1fcc3f68637027e08e439b87010c8e2a9c13f86370dca25e412d84c100aa0fa41f58477066a00341888a6707ea0414523849d0a5e00c40c04aa994da18e2553c78114912a8609f89798e561b94276897904b520363f48aa1101a120c2068810954b1344551c3d70e252a863f4880d154210343e64a9f854a2a7a550c2a512622a7e2068a5c953b142428281f102b92a5e49a83cc92631e0c47387f30c720a3c53142cf859e04f412b480d8c6a190c299880d1026207c3e787b91062120c544480d8c6a190c299853d152e12041fa833d101a120c40d88171262171c54e8818901b203c40585c71262203454ec4cb0a222a6e39c878510a124c62ce89311533278c32d4a978f7a18d43218a97152502961ec83d7014a213254bca890f4d2a56207878a952714cc3f64a91878e20ca498c5b309aa19740f781e50a1615bc2b9832f076a24c2547c70b0d292a36541866695170bec5354a8994920bec140817112db25b45354a878a7a141a542c0ab00c21ac435e48a78996173c4534a838fda2a062e387f094ff134c29986330a4929f6269850494f70bfc17e886094f300f42154a778dee09da53ac2390e2529ce35b86a494e32924389878094df220c18e8391071e196a387c6850e1d29b614482850f4529ae11f827694d306ec2b84a6787d60c441fd48638392218a532c28b05121e2a531c40d0f590a4e08080be832b0a4c008819494c316dc01183310a15297e10a82190269297652487e094b7072450f856e94b3287c2b64a57876e0ecc18e493d899624f252aca490fa1294e2e1855694a3040405e4a4f93ae29362bf84e89497131427447758eea20cc2bf882494930bec3354a478776127401681050bde147c1fd4a4589c6290e1238630948317fc305856c947f1384318492d925a28f620684130f2924b640e840f0f3d1f0626e85248eff091c318812904d51dd62bd858510451db640a84110f2d1c6e38d876d0ca11dbe1f580e107cd1db632982d30f8611143e0476786260cac3ad475f91f6194a3aec01f01791d6e2b687270b7d1d662858721824a1c823abc13f11391d5619a83e68e371c6c328474786d60c72393c56d03ce15d2390c1e302b91c6e3eb84450fa91c6626e892c8e0f082451e401b8e0e006a003c707000d00ae390802a8d371d1c34d46878e8e1a1a342c75f0d091b0e3af86c28d6f1d7c35b46b18ebe1ac238bc76f0e351c363b7870c8daf1dbc36b46d58eda1b52354c7670d511c4e3ba87568e131dd438c46fb8eea1bea353c77f0d4d1bfe3bf87168d5b1c2437f40458e4e0112314c75d0c511aa63ac86288d4f1d54314469f8eb618a21edc71307b50116356804480571aa4015469b8d4e00aa00dc69f00351a6634c801a8d0f1a6c00d40078d0e001a342c685000d224e2628892922b130c48a48e1848a2382499c4df1265223626d888c860f18d418349d38706274a51ec1e1046528ee071847f1473008417b4a37869214ba51ac619075e1882519c34d0be928c61b484db0bca15b2517c53b0c911d4e2a086488e831d4c3a04a2d860219a2492c637124928ae2b2843c8dcf1d9c3734a298c6e18c239ec7750e79289e2098792944b10343fc4a2383720872510c1010589287e2cc859b00452876429865c943707041614a19881a200a350c6a10055285e0f381cc942b114c509c2db0ca92846103820504ed283e1818a0d890e19aa02dc05b05b60962505c0cd04b11a7600d87210d391d963b382850eca18e2504c57b0ca5240e48185f4940f130c3fd4a05891e0fd2340c681000d1a5e111801b0d2e1b7a487c90f0585280e0e382c29403015412c49ff8af21ffa4fec12d02560b0a3bec77d0bed27ee222865093f3171c3fe49f7922e194a4fac1e3058527ce0b984cf0a25) (ReplayFast.packedGroup 6 0x314169823907ba0b44241848705f6016c1408ad115861ddc3b886e70df2096454282aa80b708e4146805b09062c3a168c2fb0cd61e0446a82d08e4b17541a089c51201129e46a88ca85a30a04561418b8a6626f2084c09b013a036408940c58f4e2a9c40987f509a203142078ab307ba19b43c186e70fe21e1c39287850ea21bcc11c87e70f22120c17d828104f209dc54482cf02ce1fb43198015078e042409f818b152621542fc410980fa08e412d89cf00aa00dc168809900c2042435984a708861a1a42ac5c10b8a149c26d87ee90271fd417d84d1047203143368465102619a43c187850dce1bcc3a887f107d20154140827704b609640c582cd128a17da409c46504720a942e0840f10261e0c373879105020fa402a807104b22b8c4ad481388ca19ac240843508720fa41f3838306262c040388067107e02f4017800f15aa274a3bdc3e9160210e238fcb0d08691a8e401869188022072268c4d10f6e2154140881d05a608e434882fb1006249c22789990ee21be445a82ab055219a4409866a8d2320743db8ad90ef62042268c855081a1eb41478691082a1c7c3fc8afd15e20bfc17e84d08d231a44351471f87ba0a3c20a871e902708044094ad985f62b441ee82fb15b12b262858a9f8e4215ca4ddc403100924c602a89ba90ab24c411c8a9f0f5a20741478a4909020bec564863707f201f413c88550c7115f62e2881a87870f0c2be85f495932b2440b4ab989c618c254fcab9153d2c36080843c9603034c02480769573270411c82a5081a1edc41e82fb09062044240828115721b8c37286ef119609dc31b8171105d2b260b8863910aa29aa55cc46507ce0fa421c843500aa034c02480bd06260e0c12c802f059a0dbc558c8530cc1282e11c8a0a9383270455c4aa58b3a1982505c2d11415286636b81b69383100450c40c5818a1ef242bc2d50ca60754154480785fe0bf442547ab847e270238dc7cd081a1f0a102c17110ae18e2062c0c5040a1eac14080c5040a1c6c3d5c7ad0f561dee17d8aba8e371dec3f446a3900e08e4169881d15721a2c4cc871b0dc61be4351471b85a608e412c8055133211041f446a3916a0aac20d866a8d232074348881d0d160b4c4e7813904720964167881d1592201c17e82ff054a1c6c4cc837f089a217c34e884b0db61d0c24489950d46216455285910b9623c2351c6fb0d451dee062820505f62b4455d840d10222ac437188c1116a1dec586866a95632aec580875710122aec5618771116a2ac2580c23905a60bec55d87f7089e26643b886f9116a0aa4334866b11c608042438afe957711142418999122e19aa493c44f13321dc445a8403124e19aa074c0e9007a02aa351c03900760ab438981ff161503165818415040a2aec3d682fb050208e4169871f103a2c6c3bb87710dce1be445a8259055619a433588e3018a00e458080ed0d452c6e11c82d31332194c1bf88ab162e032406682ab1633096437386fc962f1164343871c8e3f1a2c16982391332194c38f8b15819a2c4634882588e3f0dfc22c871f00361a441674abb9606105410282fb162a2aec13f8a6d12161eda55dc23905a62b4455d866b0f061e0437388d50df6273c12c899905560aa40e881190072114434c869d0d0e1b0c36d86bf028a02ac49f8025036d2aee568823905a6121c2428b110eee1dc437386f9116a096415582a90cd200e455d4b1585022b4456c4b138a661cda561c23905a626642208b11158619aa568c23905a62b4256cc41504720b4c589841504720b4c4cc8451162219ac3c187810dce1bcc37d82ab15b20f6a589c7770ee21b9c37c88b504b20aac3358039090e02ac35e86b1161e0182588c4a113312ba6140823905a62ba4568ca150eee1dc437386f915a12ba620a823905a62ba433587830f021b9c37988d50df609e44cc82ab01d211441ed4ae9882a08e458688d515d1016e50a88fb00b52c3e242848704720b4c58687770ee21b9c37c88b504b20aac154866900ae2aea586c485090e08e416989990ca61144455885f0d3a212c3a18b0d0cd21e0c3c086e70df60f6c1554b0d84720b4c2e982010b9a0aa42c886fd0dce1d5a455c23911552c2e2a981b696130e041e64b0787d2200a42cc9cf059e04e442c4b05865e0f9a1edc239059e096434380390d7e02aa002c001000a0f6a581c4010fd12c0611c82d30b9a174c2eb82011036206440b82a909b614dc37e86ad0dce1dec4e787570ca604dc4cd8814956b08e41698aff11c61e0c3c086e711aa1bec02f82cf13320aac22a8ab50d721a5257fc23905a61a6c35086bf15fe2664329845508ae1a54455c2cf03aa22ac3714aff84721ddc3b886e70df22ad41554af18f5a08e4169881d051e2b2440a8afd0ec61d8446a86fb116a194c15486690aee15440d985c115e215bc40c4afd8c7220722aac555036d204e24284871026113c4cc87770dce1054169884b0d760a0455ac23900be096402c80aa89a30a3c11c82d30ec61d8446a86e50df626643298ab5139e017c12c837f027201641ef86950d321a1435386b90daa134405581b705592bee319852e95f31f2c2e387c695ef1f242e287ca95eb28d41e643238cbe19742d9886684872bcc35384ed04860c8a579c4c9098e1a02102c2050fd12bc626984d5102e173c40c4aef8d121c8c2464aed9036))) (q (ReplayFast.packedGroup 6 0xeec2b64233841a08ca59dc2e504e12ce622486548e0319cc3804b378d86051253bc3a30a2118a6314817114ed2cd610d83089667150c14e4b318c56190a597c1810a5d2cb62e886a096570e8421540f1860609e4078866a965316345628b2786f6194250cc2d914310206181808104f12c9626a850a96471154328430d861a0d5a382c6870e0a0b72467c5f506a214422e1c5c30996233a506c2ff14192c6e2e584850ccd28461808a110cd12bfe0e3856e95cf120452a4ad7827e25664ac8638956f041c08082c68cfb131c264867c956b0a6c3234aaf805e0d2a3afc75f04b12ab631686468227027c04d80f702251a9e353877094f70ecc21e40fb81f6044a4d2c141134928ce2d0859f00452756039826c93430bac17680229243197432d850701c624824cdc2e705d2278c01183910cb524c64ea84650cbe196c17382e9123b0e4401148f5816a10f2458c7770ca522ae31682c50596079417b48a3858a079416541fd8bea22c431c41b583fa047c0da485d93160b241098a1690b30564283480f8e561d32406c72d0dce13ac403c62504ad017e237865b0cbe07cc02f8023071a036e25a84bf01f6044202fc0db01be017a3c4c4db156d1d0e16c87338b1e194a374c4c904761c4a1a9c5850986171c3748511122a25a43a783530be91ba62e384c30b0a1ba433387830f0a1cb43a88a3309d11ba62e385850dd21be61a885f48dd3171c26185850e9e1d343a5872d11aa22d444b84e90ca2194c33481db064a033c374885f0d691bae22083e68dd3171c2c2820303f223d439985f68dc703f404546cf89ba137c00746b587461ab6079884a8d3f0fa41f580e30da11546265885c884313fc28083948837122448043fd8bb6149a1f0c3fb076e24221eac3b912110b4618f83e684430cc44d142018912199a09cc46f0fc904760238076818b009c3d340a3823207440db4045823a0512013c045138a028c10082fb004d00a64518770804f0a0409c82d30472009c062813904421b8c0144221933211241f04029827208844cc4027804e00a42448ab4859f04dc4cd413985a608e424f82d107aa03163bb87710dce1be445a889d059e0aa41558ae30cd204e407680c487ab0ff458d42d18912238c48b8b1a8403028c17d82d105020b4c11c83d50eee1dc437386f9116a227412c82cf05520aac33488e30272016407682010d4a00ac34286db15cd0f5616982391332194c22a845711561a7442f874307aa16443ab86e30df222d415482ab0cd2238c076820110950f5611c83290dce0f5412c805910b10ca637e878306510b46140880105a608e424f82d10eee1dc437386f9116a227412c82cf05520aac33488e30272015401c80ed04021a94015868516321b6c40781b708422b5a168c80105a626641688b1a81470b4c11c80a305a608e424f82fb0cd61e0c3c088d50df62664329885705520aac14080c906fe1a743a186990dce0b4c11c8757113a09642c881390072154c342880d07aa2c5a1fec48b09120b4c11c899914d6106c225844d0556217c356884b0f122b8a1f0c2d304721be445a82ab15c6238c0768afe87b716142fa432985521544334422184720b4c1f0825881470bec33587830f021b3c37388d50df626643298a6b05520aac2c4857b0502032411c82d3113a096409c86950d0e1b5435981b7004a08840fe83db0326112400880a28487112c2268a7a814f1dc437f84228147029c0518060808b01143d3405f8cde11bc1f784bf09720eb41c483ce808b1a7c4e28aad0fea1fc4337848104720a94591891d00be1ba437186eb0e5e1bfc45a8ae30fce201c244848b0c6a1fac425813f134e1c343f786b50fca0f4c19482430d4e000c02280a709860d6403e87ed08520ff41a48441096a196c2d183ce8d6b19bc2378ac311da1ad404884b8900f19bc58982a509022c8c48e805f0dc622d455787ec8d6b19bc2378ac311da12e402380d900ed017e3f3848909162c9449887e507a608e43f5813f00be096c35a884b100e017402c808313422b8a498c2390fd624c45614b258cde2c4c3f685c705f625b2591c45f0972196c32f80db164307cc1774b1f87d20fac2368b1d86220cd258cc45b07d12ab634f89c50fea1fc433782a5155a1fac09f8a550f060a0439686e7134e273c3f782cd143a11d432f4aad8cde13945564b0f88121f92586c46d0669269e09f89a69617199c4ae85c710551a7e34f87a695fb125c24a8032959721ac4dbc8fd12b91a7e56589b680bf04fc11c82cf00be096c42f805906522bcc397869e95e3101c3fd4ae9880e1ffa571c2fd15c3173433448d78b62235a56cc0d9097d2b56209879a808b0f4c11c8059014e0112561c46f07d1161e2e2866886530ca42c38ac4936f2b0c3f887f3090208e431c87610dde22d417d86690b8e1fb431b89b695a3101c3f24ac395960a943f9863915c21d8255dc6330a6e1922559ca6b150a1a54544c4510b121942542c45305ae1952535c2d51433162c32949c580b61ef24adc17114d505ae267816b0a2525161f38927862621561c1833490270284156478780aa0fb2268c46507d1016e02d87e88243048458542d18472110420d83e90556015458c40c59096171450c405b8f4e0314268805b05f608e4168844f1332235431a828111950b4655d8ae90fed0a36199850a80b7) (q (ReplayFast.packedGroup 6 0x2002643c237040921ae3e687cb0f921f14420886a990b0e241994c838c6e0fea640c379162d31fe05a80df059131f624d803297eb2dfc5fa4c7b842e0c2263cc46707d131de04f8753002931d65df88b30c7131ce26983fb07f20edc5d14b3b848a2cea638ca7b13a610f2637ca7b087a274c1f64c6d8c3a185c10481e10a7e08c2635c53f10b131a618f86ea98cf2d8c3184c658c5e09ba631c08907fd3186269853518bf05344474c5d8492091c6294c5b908601cc1f4838f13c6268462cc15504e5315e26985350a4d31561f5876f00ed285e25583e6826704cc50b4c53868e003a628c3470a5d295e18e8a5706e1313e106861c989b179c2f2803298971b0c34c4c4986d6072a623c349006531165fc84bc9887008c19883e69883007c06c83cf096d30fe60383e896fb056c5be850a97ff124c5ff4b2d8ba62cb261ec6130c1607d248ec3e907ce037c48e4c3b887210d405a8363004530e631a83f494370b9c50d4baf85161e42121c93b04862b8e32e865b08ee2682346c5cf0d1a24f22d6c14b04d5090e2d689a084031d8c3b088d5116a2b8c5d782430b960802121c2ff14d6090c3508b78975f1d8445a8ae30ec62354535866b11c6122c350884b175e2de20e2c1c5006530de25b8611097130d616480ff017d30ce08884b698631984617c2e9185b0b9c0114c2b8cbe196c17488d692f709ac4bd827096e319c45b845d98cd2238c2ec4c298f021bec4f54c27817e008c07f82e7184b06f41614c238bba30862ef8032983b30742708c1f89c6003a60ec56d0ae608542ee803296a70b2416180ff16a5077e0a0889703be095a60dc5970ae1306623384630045037603980dd07d12e7e2628b9e982f07bc0b14c1593421974609c1f104e130461c8839307d921660ac88590a120e445be4c0f82e2205a606c4b9097a0e2c1e74c0b83de038c17a4b4d83e607c41394a21889e272a460c62f0c5621f426b800e9137214c2b746d386be10d228ac0d717c90e961fc82df808e022a077c1071441032e1408171098604fc27687290e62226c37786d311822efc28a827704f62d340c7825704b60e9407781d701961a8416f4c0984320602603c46d08e2008a602c4630879072e2b9856d042a072a601c56d0ae2138c10981ca96d72dac32d4a2f8c6628ba600c3b1062e0db25ffc36300461184057843897fb09345fdc24b001d2f9607e8be48c1f12e430784b697f303640884bf78af61f224a5c5310a4d1c76262893f0afe272c2e984eb1296033c0ed868710be1c744258487091611625fac0b505912fce265855697e302240074bef8206014a584c3a9161109f617d823f04f9260e1a987ca815307841184041808202a248ac32712291bfe4c189ca8743173c3e44207916a1bfc33586670846081c1d085d8949b13145264bed847e1eea5f5c38506dd1a9e353865097d31f6409f87a497cf007423f4be5809a02f25f1c4c309d12eee179843f086a035c1c7847e9717037c17b4a4f8aee15b43ba49a5843200ca013c189004d016e128805a86b713841ad45eb8a9e293a296c581134914a629685288bd317a401885ea818b0944062435b86b62e2a56bc28f15ad1d9e18a8766844316a411047198c6e1c6233fc4c50cfd2da62f18b689707138c5c1412183aa04825c7c3b1177513de27b8b8e96ab04945aa46e3809a1b8a5f0c15d0a152776004815313b92f7e1258630976b2b845da4bdd801201da5edc85f0d592f66169875e97af01cc5eac29504dd2f4e169865297a30a6c4de4bcf825a06025e6c12502bd2f2e1728660979307242b74bc780e609c25e2c00900f52f0e11b827a822f132408b84ea8e67175c3348203177d0b5616a87328d9709ec36581909783002c03b4987930e19a25dfc4c30a252ef631a863097770c5c1a54bb98b2e196a5dbc54311792ed62e685f8976709143184bb1846e09625d7c44d0896217a3b3c32f0ecd2eb622b86549757141428581a70a9528b62e68a2c8b17162c32981d70bed2ea60a98270974f175c334439b87360e9c2fa4ba586d610d25d1c31906952e8605d82c8973f15fc2754b9d8b1a19423a4c5850e912e6e2248650973312741fc4b97817610f25cac9df089e1d345c9c8d5133d203e1e383270bea203c2744b91862a0cd25c7c31516bd14b6315852c971b01cc1f44b8b8b3e0cb42b683b90639164629a859097130b9412282c290ab211442a4b87938e1f725c2c0e1125e002c03c4b83839215ca5bec26f04d6037c5be4b81848a09ac5bfc2e105c6008a5bec1f300452b860fc8ae096f714ec45e4b798ca219542c482d70d292dde31682c50596038c0f280228cff15e433f4b758726038c011442587ae10925b9c24513a92dc65b6847508e616bc5b7c2e70cb92db632f865b05d216ba5b5c85305da197a403c72d0dce201c2764b698a722d9e0be8526929716344a54b65820a022a5b1c24710f7092400745918a7216fa00dc01b0e8a1642435c63910f621aa53dca7b08712d8607180d7058d2d7e1c8833496bb0cd41f64b5b87060db25acc0d501792d5e338865a96ab078c0e54b5381ae02fa43cc285046e21e431c46ad87361ab25a8c26d04e20a5c0af4b4f8c6e14ba5a6c16f03f6144a5a5c4db0bce2bfa5a4c49b07f12d1e245866a968b173c3344b438642131c2764b418b8215ba59fc435167b) (ReplayFast.packedGroup 6 0x336c33b8d470611353e0e085729a7f30f40fa8c4f0c0634b61de8032949f0c14185838f1a5a0f9460c8d3f1a9a348427985351a7a293c55740298052267a527c50109e60c14185838f00620834527800f056202ec029895307e618c26a6c53f066934fe1828d3f1a4213cc6a5854a99b7041c66d4d4b8c6e35265fe8630990f20ac64387b29a7f0c2c69684651a4214c422d86771a8e2abe69f8aaf0611351e0188cbf189d351637183f69a87092c0b04d418c5e138c6924d3f8612040c08383f69a37091468d4d3d998e07042b7857306d217ba69dc86705ce0c8a158c2bb056207d269cc289040934de3188a4510f534d623080229a67041c31b849911e600cc10d852e9a63103440f4d2f81c2038c1384d2d925e0c2a695c135001d34a63e980c50f7d349e16987bc9a4b014c0074d2394da1fca4adc6f311ce18e43f087b712b620ba48dcccd1236322a627c21b189d34861858d1f871e0cd268ac3f717ca10fa2d6cccd0b59336e01780ff13a610fa3a4c827107a1d2441c485586161d761c7833a8b5b1cac46a86510d050c2e2d6875d061634542798cc710aa0cbc66d8d1d1a1a003a68ec871001d215668e810706161d7468a84f3198e340c42a4d1d9a0610d268dcb7f04e134561858d191a2a1d7466d892710ab215468bc3bb00653456185875d0436249c42ac571057e10f2185c85519b61d742798cc70615300e6818d170665215668a875d19b63464601800b00660eec42a4c038b5a1d7466d8927087a02f400f801d1722072a42ac85518060cd268cc927086934563ae821b10aa3452601c0211805345e01081ca9a2b086c5348c029a2731c4687c0bb001d33064b58b448ebb16b43ae8501060a343c6608ce11a2321c467984349a1f00c4109820d13a62e5c21e800f056a02d41968cfc9a1b00cc1d98b969a1728f403383e892ff09244bf4d09968a1f6c11c82d306522f4a683c8371062271c3dc4b95900620d45ca883c9a0b09cc659843c970f1f6c5c387a49a070e0c18983329a03206c40b8819192a1eb267fc7e10f9a08e41554cfd83ea008a67dc7e3018a1f3a5cac81d105e2e5441c4cf98fe22e543f44cc1805e274c6604cf78fde2d143f64cf58c6210e421a805119e51d763ae85ad18e202ec6798435056a198415e8cdb06122cd463d8031041a003c1888315091e2d3c65f8bbd0cee18742a24cf38626003a678ccb309a133be5c683e905be01b46298c8297d32fa43dd43a187421f1a3aec75d19b6339a676c40d102933ae6598c7099cf339c6384ce99032103c3cd4ce799660fa2672c8370b9e20c2671c29504d932fe1c483cc965f14ec3198b2e8ebb1d741798cc119c20bcc21a4c9582e215423aec75d05e616b417c821b042e083421e843501760ad415e800f0cc23252656c8410fe5325618a8cbf192a0c7c6568481091e2d3c3ba4cad8c3a32f466948ff91fe19ac3c188e70c7232b265ec63b0c611d7665e80ff0eb932f665e82f3086e041c670c4990065337e5ac866099bb03545f24cbd805a0bcc3ae843c9967012465e477593ae19ac3c187810e5a2354341877519651a0e41488370d0620ea66bc7750ca533463e987d7080a1e3a664c8050806207a3aec3370676002c3ae4cbf87120cea658c3890c39326600f802105e9325618883368b5b326466d8033192a293c65f85ac949f13642808cd08b5b325464c8cdb006631c415a866113a610d4240824b054a083410d82f9063e293c64e85ad192f275c6588543199220a441b883b0cd615e464b4cd58e5a13a2664c7750cd61e0c39684e90fd532c664f866b19921e0c3968cb08b5b32740068cd519ae16b42a3414f829e07d266bc61d07120cd266ac6410c761dfa527cc9518e20ad43308c9913a610d466d8033041a086c0068a4f0a8a0cd41c4861d19a7123c33b4a4f992a326466d803309be334463882b50cc2274c21a84810436003417c831f066a0e246698137191619ac52787830e5a13bc3f54cd3891e334a450c8a11995325664c8c9519b600cc109821b19aa13642b78cd699b7041c07f843899ab32fc66a4cd98cf2191a66bc00919ad3356016800d00120cd400f8cd499af0fa465e8c7099ab02f46384ccd8eea33344144cd3841a086c6514cbf89c6331a64acc99001a32fc64a84d90a02334401980b9020e10dc4e98363066533461258217199f070c09a4ccd906e15e441d4ccb975e18e2664c7af1042208c5a2896b138d331e10d82130add33165548cc38f6e1f8401387cc997f0034199801f070632fc660c10701fe10da65fc009017a10f265ec0d3017932660178c9900620c2a65dc9c50fc5244611c89109973026c04e80d900f532de2658512996b1ffc26587fc981f303c3d64cb389d21944647cc8f0ff532c64eb8caf89da17ac3e4813f0f6532b641a8827149a20f2655c835104e20bc41e8b4511fa17aa654c8230b9e2082653c8350d1a20ba652c231194719dc30e4c9b8a82326a650c1710d1916b614b85ac993f20a441887b90f9e032e11b80ca993b137c44549d793ae208c26588209937061409a4c99849600bc64c84d90a0229ec15f8c7b026932660068c9906ba0cd264cc4990869325e47e84e8992b003419b4c938cf6196a648c353102d323e2278814991b09ac138829500f114862908630991720ec41b8acb105132263fd87ff1596)))) (q (q (ReplayFast.packedGroup 6 0xe24004843a886f014405e865b0cc213cc21b853f167e0d2c66e867a886f196c330850109e6152c2ff8a410ade340c0f28a6101be134205ec051017a180c21b85310a7e37046758a9a9b6b341c4b58d2099d733ac6da8895938a22545544dc180a210dc29f8531017a370454dc7e1106a1edc41785cf1536271a6e0cd031b5e36466bb8481086935de6e087db0f62364417d82891aed37066b7868d081a303a6b7c7dd1ade1eca6dfc5cf117224f43338203074603cc577471b8e36173c6dec7fd0806205a6ddc7ef1b73173c3f644378c0602f40288ce7086d36de1db834a9b2f351c3b487610ea222d4690866905f61f746cb87d699d733ac58c4db5971a24b221bc437066536be24784349b530a245314da58af617da21bc3891a0614042798c991b6633d429a8d47172a10dc6c2c8410c72359e3b088b51abb21443e84cf59a061fcc6d084379a0a09fc31c8761116a295424084371aba18b41238cf48ad329242b487dc97f32fe425c4cfd9a8e23c2610c7dd018a1f225fbc04d001d2b9e5fb87ca916727143eb489591662e1a301c0bd005e274c38f456992ba1f7a05ec56900a213cc44a8c21017915a602884f3112a2cfc19880bd0a0212ec65f853f0a6200b40c284bb0e3e19dc57386030ad2369405b8cfd001e0bc4123813498432cfc61083e91ace00ca662c1bb00652b9e636856e8977124c21c896701ea17fc30084ba912b014405e84f31a06300c2b685730bba1c7c0e240bd80a213cc2808895017a14d45188da906620f3c6c28cc50ec222d46d08ae71b5d36864e287d09b0b2d8c4bd4cfd92ce02bc2b48cfc817b2254028850109e6152c05e8331167e36141a58da10c5a2d8c6da804f07f536d61278033026204b46b6820f03ea366c011807107d136866d0803307d235fc0358d67004615a410781f49b67123c6d74db180e230fa6d7c67509692cfe1b48b3e9adf08fc1448d6e9b5b07146cf4b3d86d22cf26d5c9c51ab2330a6d4cd030e3e364a66ec48f19b902f66818333180615b42b98d7f003e002405e802f0bdd225602884f305e222546d3cb63145122561788c9900a21404279833316c60bc464c8d85112a2d6453d8da099bb10e466e83f69b0b00bc6c28da5893610e26d1c369092210d26d0cd9f038a003a6cfc56f134a34aa6cec2a901d602aa6cdc013054206aa0ecc5f903b217d26ccc2ad055607fc0db4d978fb6277c3ef4d958166003a6c9cd031b0335fc01941439896050a21dc4931b0102f605e81c5077610ea6bdc7fb1af620126b3cd7f06c635b42b781bb1acd35fe2b682150ae50ce642887d880a335fc02883390a8926e63b089b9116a36442e38a490fbd364652487da9b1f26e46c6c8410c71362e0bc81349b13052409a4d8790a21f8a6c2c02d0bde259a6c1c02d0bdd24ae2c28bd2867328c426d8339124e0cd466d856d180a179c08080328673136c518892b06720bcc01085730e3e07140e54d81887612dc07a80bc9aff347c64b83369afb05541354a4d86a61fc247ec8fd149935ee40083530ff9324640a8c911035325e68c8c71192e0fa26bcc85105f635de4ad87829aeb0b4c1564d7387f635c6023800e9adf0bec1024d6d89c607142b740519a3e01426b5c4e3037e15ca028c0511a9a0e0c19b8d619ac60fa24b3c0af016e3584011405192ce01426b4ca6d11e1359e0118d6580d6003a6b1c435192e10f24b3c9270a92176c4b34d6195a6003a6aeccb304e12fb611b8bec9a1731c42688c97820232ca028c051192e34644938335066e10f400f8a5100921342028ccdb091e0142655c7e1104e20d441e857f149223f452548ff91fe18e43fa87630e562932028ccdb063e249c19a8337003e0e3c6028a51009201446ae85391a1632aa6aec0090042057c6ae8c9904e1357e40e879f080a200a6aec9c50fc2356620687d6949b0bec5264d218fc620c441b8d178b9e2142526c7d9149a1f725f4c7d90fba2fa426284ec99b7249c19a838f086932ae3f082fb1955325e232892a8e371ffc201881886171fac158c9cb0fdd069e185838f060a1c6c6908313062a345c66d81a70a020cbc29e85330a82325c15883089a8f351c2e385c51055351e41685cf10650ac610682b11779325e17c8023016a118421f84810cd621563c18969154e34020d3c3051a42345c66d831506220c4c38d830b071e0c7c42a845b07ca119460c8d471a86086c10b8afb0cf2151c64b81a71215325e15282f91a36356c64b82b5090210fa6a3c30b10aa3064182871b1a420c5468b8cdb0622116c6a18543041a351c65e8d3f0561354624883bc9a431c6c1828d2109e62ff45de4d4399c230e269fc2451a85293e29e83348e370c141858d510e36219c22f82e7064619ec52783051a2e336c6a8850106161c6c43382e71ab600cc1888313093234fa38dca4f1aa20cbc28083051a2e336c189830b071e1c6c2308d590045356e109820d03e93566247843f057e0ad40fa820d06111d962bd87f08e370be423f80b501c210fc68d84810e361a8c33587650f0534fe21f82bf056a07d430a8d3e9aa3293c18a83111aa235642a24d17862a0c4c2b98cc7108a0afc21f81071a2d35666998d568e93209c41a84c50e91355e31b83f49aa3293c18a8313060a0c2c42a8c191a9e35426aac2bd0c61354e14287c49aa30c2c42a846508b6) (q (ReplayFast.packedGroup 6 0x69c6108b831b92249c0d38c21170606842798c1f1a06372c21982cb0ed6070445580df0d3d147661081a713de147468e49c38bde14cc493498d858215ca28ec1a7184227bc6e7851d034e30844f7817909e614cc6e2898c8a3b069c61089ef02f214f46e842f38e3e00ca0bcc1791842069c1798b830a3a270c563451d834e30840bc82f3170614744e1c9c31b9114760bc8b3f0a3a27f40d38c211a260bca4fec1a7184205e417989fd17072e0c219863e938718bc21989c293fb27f46a68ca7870637224f7c24b13dd27f628e89fd0a910cde60f84330c7e372c16581c1038e008c06f800f066e343260ecbfd058927f628084f305e605e461081a7194e367c60e824b039227f409a4c1d983a37162198dcb058930765cb871f1839367e0bc8ca709e62cfc179851d1842069c689cd3708660b1431f862d1b99329e27982f302f230840d38ac7983e0e0c2198d030c7e372c60f8433059607045638022983f10f415c85728c7f092c31f4337820a014a179c1791842069c21a843918760da40e082f317fa0b0a179c1c1017221c444081ef183e367a0bccca71a260bcc61081a71b8a2af421e871f1bba376c19b866113360ae42ff861319c205e410e4ddd9842371455e871f1a26092c0d38ddd03870b0c0e18ce09bbb329c6ed8d4d004206846108dc5157a10f405a82f69bb70bcc28e85489b8b0bcc66d4d938fd6327c4a88dc4994f14741798544991b351c3334a61906a20f44a8882685e7147461081a109e61404689800904960bcc29f8015191a2dc433082e705d229846eb80fb1a0601ec21e82b9026a059c240829f013e329c55487690e721fb449e87ff08161e6a646c51d09e6140468982f30a7e30846c98abd0e3e092c6d78499197e19dc646471b9b5e1c6c4784d93849610d46eb89d31b2600c40c24dd9997e3232179cc211a2614740d081a705e6324c33082e7091e375a179c4f3049614042a58dd51bae2af438f8dd909320bca6ecc17919c1375e21a8439070602d40114dd5849606f46c982c31ba7059c1668551108218e43b487391a8e1fb465b87ee8aa320d441c85511079344e6898c209b832af46e4451d9842069c6e08a311696147412581c9006602e4165451d8a3a37466108dcf924e37226e6c00f1b8f0934318451d9b82136c61081a71b8e092c431851d0ed5371e6e08c21169628c40d38dc71b920e0c2198dcd0c5a0b1416581e50046037c01981051a4937363b58dcb849a003a6e4cb97001d371e68e8c209b8b20d441187c90f6604fc43c4dc1984231c405d800f0c6e37026e1ccad0fe21fcc3f487ef078e17140fe477d92ba17143be4dc189be2f7a6d9c3b7077614ba6d3c24b09be0bcc0bf80329b2706f409a4cf98a7a13945498cf90fc927d60cd821c925f1cf42ac463f83920b2a0d0cc21034e09140d0863f071e0f9460c8b7f13ea346a31fcc21034224bc12283e900da18fc602cc9d001d18fe0d08b8d184224bc31f8927066a336c602863509320d2c37183fa8c7f09142798501066218c431f8b80999f1fac2bf87ee994b0cc468d492f83422e3449681a7184206841f4892f124e36ba497c06d00ea09141988b7f00460b0c0de800e834324bc0d0833692a325442f54c8d80660bcc52f820b0c3931b639988608343308412284f3177a30840d085f189e6352a179cccf0065068628084f31842069c1798b97179609140d0853f066600841c48d931b2e10d424c8c6d0be2297c0074c6d8cee31b4652861d191a003a6cbcb971b21364e61081a705e636ba695c739138d32361058134834330845e5850109e6069c1798b97048a152c199801f071232346d98d911a8e2e543188435087a0fcc24080fb057223c413f8baf013a06846954d919706003a69bc56d1afe17ba2a8ca090eee25a42a887ec85e709141c182f316fe1404161898b1a3602ec41f81bd19e5339e3ec87a501961f6a610cce700a2249c19a838f1ac12fa62b48c210f061cb45f48a4b1a1703143e24ce780a20cda66ec1710f4d0146028850109e6337467383e51a6e342a6c3c993133d25be06287cb0f8e1e8c3c681710b8e0a1c17d896f10a134de633862d0c7e09ba673cce700a2342e2a0853d180533c66b18c7113a600bc6594ce799ba0144299853d09e633c44c6871f19cd26366bf8b3f131933c602884f30a662e3c67889d3076630e2678c6351a6d33ae5c783f499bb014428084f3051a340c49784f3003e02f45de4ac184e209ac14c8078817b10f438f89be80a302f40288465125d01463f98051158202f427985310a6a11046d38cdc958302f40288501158214fc49783e50fe6116c2208ceb138a36343f1876311aa1d92675c44116c609c413782cd04fe18e43b188d50caa1fd2560c7f3017a1104028850109e624bc2a583e51832116c6758d8d0ec61d8446a88b50eca2b043f14ceb96c609c45ea81e51996239c6cb87770f0615bc4b185c11b0d337653686390ec6235467d87658caa10ee69387d0886f19443b287ee817b014405e865b086e14c421d867a886f1fcc21b8051017a196c330843b19ba0cc44d0867b0a7e225266ecd030cf614fc6c8443b886e02f421d8c711a1610d44e9802f19e110ee6818dae886f10dc02885350a6202f432d84f30cf6198421d83311342300e3e88603818a1ef221dca311a060ccc6018d93003e) (ReplayFast.packedGroup 6 0x14be3ba8683017a1204220831f065e119422d852f11fe1d2448d82fb1ab123fe29780bd08b61194341832f0eea1204220831f195623fc4db85391b5126de2a8878111fb23541858d308a5f02f42328683065e116c60c8775085e069c45182450a5e33346e1452f834e02f42178c19114609141c78b7708b61194341832f0eea120418f8c2503720b1c1668b3f0cee14ba3bac683062a02f42168d7f18491a0e05e81a718420e3c199842f18320ae61588dcb11450ac612581bd059505e65fd89fc817b05e40058313062a0ae40e180bd0869070e330865b087a1c7c65e82b716b102f634182b1090205e4189831503860ae4006800b17d2123c616831f0676007c05e8c8f0a7626dc3ba88fd1919323e010801f02be32645608da0936f33344db883a985b14cc2a08db50ad21e0c3c289690ea234043f787f113be1fb25f4cc25005a1204188800d00160c7c197848f0c6a0fec5f48679156a022a5f4c02d0a8e33bc6668be8984b126463e4c0f8936350a4e4c3bb0bd926ae24980328d07123c0bc8313087a02d41588481062a070c15c81a7184a1a0c31a89ab181e14ec66687f10fda26dc1a989c8981f120418a8635063e303a4d5c00d0a6615044fe85e903060b0410e8adf043e1e0c4d5896919f2341a612c3130e3e33824dbc837100a20a44db881e9393208c64789c8983f2004200881a981f18c41228bbd95be2b1666687830e5a1fac455c8ab14961f22341c31506220c7c197832b00462b1429d82290bd214741668682958b06e42a386330c620adc69f81f514a3083c1058afa9157292c56287b285630ae40bc800b06260ac429e8d610676007c528843c85630ae4158866d0cb50ac615c853d177a05e4189843d062a070c24785370a861204188831f0c6a0fec15286e30fca0ac41228cbd123d0ac63f589d7193e1fb465788ab0e5e113c3bc82b0977b05e4189843d016a0cac011831505721c7c2a1853d062218d46a18631045606e4563c2b71a7e07d215cc17905720c4c21a42b982f20c4c00582b9158e10f438f8cde8a5f0c541888499093632fc2978032944b101c5124b83906a20bc65087b6958f05e415c8313062a070c21e800b14a22b1c00f8c9706752b1e0058313087a2944068801f0e3e2d6418a8501065e2b1c5c185351b5e33d25c1c48109320f3c5c18b951a8e23c413f8d0510812e0e33a84be958f0c4c24085310a7e36bc4facd770fe515466dd866685730ae42a8848f192526de26285c5101d15460bc8313087a0ae418a85510cc20adc514452f8bc61874105852e918719841958c2c8aa305e418982b917960c540e1855106562dc43518481158d15460bc8313087a02d415c8c2d0cc10ae60bc8313062a070c21e871f09020c7c15c8551118633344fa8c89080e26da530cb7f058527d6461831f0902322c66689f5059a1c6e329871b0ee127d605a832b0046230c2a6831f199a069c24089f5136f20d44138839136e292a4fac481093200cc0be81b90452087416185c111e2091465648c38a6a230c122863713f923964728ade91871fcc2408aa90ec21c6e45a8ade8aa30ae42a2817906260c540e182b90bd210f405a871f0902069c197832d0a9612640118033045214740dc821d059a2dfc0b3855110821c6a15cccd3057118ee1088b4e8a431f143e789510f9114760dc89f503e90ae60bc8313062a070c21e80b50e3e0c440d3863b0a720ae4122851d16fe0b841c485210bc618741058b4e8efb0a243d34521806608c45c1451d862a0b0c28e820911851476006877d03990ae631d853902f20c4c21e871f062a070c28e80b5034e298451c863b02f20c4c38f843d016a0c540e1851d0a72069c53084990066178c15c82b7004607ac290821c94c300340b08315062229840118389177a178c30e820904160b0c316852e977b003401981cd03020b0c3168db294c30c543be822b118607d23bec03317060784161862d179e36ca31dc179062610f438f83150386147405a863b048a069c18f8549093200cc11688c305860b345bf8a6106562ba420387fb12a2201231dc179062610f438f831503861474240863b059a0c7c59f463b8a3a152405a8481034e1df40118389093200cc116863b0c391df6240822f170600cc0dc877d03e92e0e1d683bb0c392cfe5308ac79082274e6dd88f0918706e410a8cb100451df60cd821d0c7717046c787f28a3b02d424085010a7e0cb40118499006606e411581f516fe123c65f861d0b8235a43f941c38e3e2cfc6c0417982f2308428e81c30c7610d421c8d111bae22044e982b9193a07bc0188cdb09e6326a31dc1c30a3a05e461081a709022af45cb843d0e3e0adc15c88c30cb618ec336866f197a27f40078c9d025e17a424c8033043a087c4d58d470cce1e143a887f10efa17e42bc83c7102926ae40c8a911066351c4d5866693fb13cc31848c3984205e40e1851d157a10f415b82cd1b823274240831f118627f4341c9d71a8e199c3c187810e5a235466b868293fb13cc5de48c38a3a30840d0817903862af421e80b51472293a0e1c51d1842069c0e18d111bae092c61241c3957a1c7c6e4824b03851cc639882370502230a455c819181e1a3228ecc210a3a22ac4388435087230ec44080b903de0da400784e31b5922ae28e8c21034e2e0c45582e905ce329c01148ab8a3a))) (q (q (ReplayFast.packedGroup 6 0x20c05e86d3181e142c0a68aff184321c40078b59887210d405a835f00452bfe60c89c117291b4e5c18c0f16b2053436946ed8dda003a369c631177a1b4c21c843f070a2dda369c00f016a2bfc0118c190da51bb61af86ed00652bfe05a8023001e0d7c57f8434981f2e0c05e8bff82ae142a5f4c44106aa10d25f3cd47108218e43b1873d0fe21fbc3f684cb0af615625dec0bb10e2228c162843f18322704071838508fd2e0e041854a96b302f428544f38e4213cc0ae408396b2020c24d84d514c217740194b598106135453085dd0a7e02f401980b916b20914285815b02a610e421f876b17fe30641b1836b16ee11fc0078aed82062bb25acc4d50bba2984019850b01721354390885b0ae62d641b18c3b0e422d640ae80230496038c1644b5983de05446e582c8969f30ec59fcc1915ff27045124aed81c2014a530c5df15fd280e6638a029383117469a45dd86d217742b649618cce173c57440838106120429f80bd091e258435b8083091e27024b0cb8314ce201c2e78d688563056c68d40838562258405e80830d6f210c4964083856214fc530882f0f6e20d43e6881d09960a0411b8171138e1a3439a873b090a121c38986f7178609dc01f83010d4a1adc207808294c30ac429f8a6114cf103440b4a6195521da439c8a63138e201a527c8a31831288e35086dd044927d60f78c18936f116c1f3496185621a8c1588a2486cb0d94019495180422f9a48dc43f070a2dfc486c98b0592084c0e648fd9b7e2d1243fca6d10a90ac61588871017a36bc21c80b510fe091447e88c10c6123f6315850b02b6054c011835f001d21fe1588439016a36bc5c7853f017a0fd4315862d0a161c8440282c305f21fcc42088558c721d8445a8cf6900b07bc17b42b1817a14fc22e846100460ac44028b7f048a056c318827109ae13646b883ff171e24340074805817a14fc22e846100460ac41fa833d0fde21fc45c87ec8be310fc05d81bd0372003c1a1817889e707bc16342b18c5618b4285815102b61c840f782c9058602ec21882f90c5621fc007831d067a348c15883a1062a36e46434315905e22e441a42b190fe19a43c187ef11ce22e431c882e82f300cc05c843e817b0c5402880bd071e05e458e8d5682f305e4028832f0be230820bcc051062a02f41c783330622355a028c179017a0e3c028833a834318d41ff4051834201441898315017a0c4421f80d717ca0fda0d3c3c70ff1068628084f302f20c5405e838f03420a341888c388343068405e81a710ce117c173867b0645069e18a80bd071e069c1588023016a038c162824b049a33cc21f43bf86d6003a158c1a7017a0c540bc838f003a11fc6818333034213cc6a782b10172002c1888855093e110420a854b0eea351c1df4775907a14762038804877f17a421b87790ee21d4445a8adf0fe20efc01981b9045208746e9851c877f19a40798397077a0efc2fc848d15c21a2439141a18a7a14040bc8315017a0e3c681833300160c4421f80d70172008c42a81a105ce0c8c30885ff0eea30f242ac5011a362e0403c809307ed06860bc80bd071e340c18a8333087e035c23f84f30046353c188800d0a7e069c0c181a10b821fb442a887f8e721da455487f290ab21543db89c7106921563f78cb7080e08ae0b887a8834310fc05c81a10456288c019422b879235420d0c615045634b20bcc1a1017a0c541c78749034202f460c8315034e0cbc61082b1017618d40bc4749963a30e22d6cd1b048a078c53041a18b5a15142d680bd08ca306418a81a709e614041978c2103420ae46ea8d0f05610ae66a78431057116b605e845b08ca30641f28467062a0e3c22085ad163a0fd43158749062634546a7854910aa055468d48558fe6363447e8762900f103440c4775837234b23a4c315017a0e3c2d68b1d07ea18b431584651832069c18f8c21034235341528b77017610c40078d4f037a0b0c1668d928b5b02f422d846518320c541c781a709e6140429f832f18421a0c21f80bb017216b4316800f037a04d40c2867700623762341c431171e2ddc1fa42b1887e0ac4451824d19e516b60bc824d13f914be299833a8a4307942b943158a5e126424783150a4202f42168481071e0cec27985331a6e15042998855191914be05e8465062a126c24786350a4210b4240838f08820c7c2d68b1d066a2e4460783fb001635fc297853b0cf218d4323808b05322ef2297c9d7090214ba2d6c0bd18320c5431a842f034e27f41978c210562372a297cc8d0b5a1e02290c315017a10bc216838f0882069c18f853d0a8614dc5278b1d17220cec00a800b001a119c1f28c1908ca116c31a849b1a86299c3188d7f0a42093c04580fb12c1148615281b9048a327c16382cd0fd619544a885210eee1ecc140813f100d0c5605e831508be14bc4e0463b842a18ea2b4c2e710fd0c5629787750d0602f42178481071e11040d3831f091e11fc07080e31236309418a8c89199a1d2464586510ee222d42018aed0ccd0c5618a83110a0226dc4fa85351b5609cc2b4827f0f061e0447388d50c7220f441a899f107127d65ca8c8d0f02235421b8cc8936f0b1c4c58211042a2d3c6568cfd1729246e05e838f0a5e0cec2478499197e1dd461280bd071e14bc23f80e3085e12040d3853f0a6227d41638209042a328a47fc4070ff9) (ReplayFast.packedGroup 6 0xf9c22d8289850a1f0a0cac2850f7d05ae6a387e30fbe1f743dd857b050a18e40fe88f1114a0f1c1e0830306022bba0a3c1470b2a135429f82b50b0605ac285813702b6054c0e5836306d6008c0ca87b70fc2003c12480b300d2014c03e882f047e05c4042879f00220a1c36541958b0605ac0a3859509aa142c0ad82b502a614fc0e58363004613d40ca84070f51065614481cb06c6008c1b58137032a0bec19444f580ea1b4a1abc0b308710ca60e5836300460dac4ad87830cd612046ca8b3f087106563ed87a5001e065412480b300d205c431c80530ed21a3c042819100221e3a0b5c2b5028e165429f816b107a1f343f0823905a6135417d81b30f6e0a044ad41b38dfa1e0c154866903662d020b5c2b5028e165429f858302d508161698239055105ae5548761116a08140b587da840b1354194885082d72fb45368aa90ec61b943b086ef0ed21ce426a87a50f7605c4102827b060205ac194c5c10eb215ba0b5c8f10a2605ac28b86b5099a1a0401b887304b5051e15a853f1b6a0d5c15a853f0be6139454d81470c7229941448a63080e1ea415cc45b1719065614487a4828f09443b187690ec2239c46a86fb0e7222d43778b8709fe184c415823f05120bec078885104ee215c59681690d82051c0ca83290ca506564158761116a214411f84ff05121bbc0788b2d0dba174c3b186fb11aa0bec42b87690d1e0b5c11284f50d2a065415c84550f3211045c687fc8c27271c6b7448d8d121c8c206848c8b0713f402844ff8f62345c3d944f59056160c11f80f110a22cb434a4357856a14fc20a8357106220f441b87b90f9e32ec147849f09fe18e21abc35709ea20bc41a87cd0fc20bec4e282d3168a123c3c084390df6028467f44ff8ed21d8439c88b511f913d655487630ed21d8447388d50e7222d45c384f50f921f1c4e387a289eb13fc27a882a89ff345c6b744f585f634221abc44106ad13c65f6882f106a1edc3e687e10502271c0b882fb13990d5e6da8357155220bc41a87cd0fc2173c1d0c2d312710d5e3b187690ec2235439c88b50caa2e1c42882d307410ad601484ff06ae167c51982b5016a09145bf8d2f07e728ac16442b580520d5c2d082b50fe615dc42083f30c721d8445a8a8d090230ea1f9c441138218e43b188d50ca220c441d881f0b8e0fca1abc357056a00a427f84fd09e2152c27a85bb070e0e4c1f386131b5e2e52309c1a5086913d61228021003a2df417081e71a360a540cd82c3059201e405c830900620f3c27a842f07cd13d633a8c45125912be6a3866888431cf42ab43f3878e07f21abc029056a15dc1ab84810fe6210447243578fe61fd41ab8437088210d41aa88410c721d8c39e8d470fde2fcc3f643578eee239c6c687f2856b00a427f85950a7e16a415a85b685731d8c3b488d50e72194468342b5856a0ae468d8b8100de0a8a15cc48106ae1fca15ac0b5056a09146978438856b0ad417c82b886e7306421c42b990fe1fca15ac0b5087202d4341843e81070dbc5cb4029817a00a415a84d50a16020c1b98399023e0ae44338aa505d2008c1b18d96857313540f78d3d05722a921ccc4d50a7e17fc390856e86e734ec32d433785ce219a15ac2b500520cdc1b988c10732324c23286a28733117c1cc4373856a00a41b9830f19250dce19b802908be0e644604337805202f428582b5066e05340ab88670cb6324c33082e900460dcc0078399891e21c21b9cb5906be12bc21043378a960ad63f9802916e20ad41878bca856b0ad40148b710a7e0cdc240835794da274a19bc4d909ae003c1878870856b1fcc29f80bd0052142c0418721002a0cdc004824b02a2048c433865b0cc218442ff861305d2008c1ca835d06ae0be415a8439090221f41f9829f07ce32e4450435784960b2c10e80b900650cde29f8029017a142c0418b7102ba07bc330830f88ca28920cdc24d1741020e5e5815b10cd00a601484d50106066c59e830f198e041c019430f967a34dc1b5842d06c60cdc689419b817a020c0148b2509aa047c1878d9103360d8c1b481c902a215bc61d80230bde331c5b0430f849a02ec5de8871087e34f4663836306d2008c5768032833702f4007811f86d60c742b68035877234da014c083082a351c0cd86ed098200a42408c8d0f061e043c289690e7a1d4427a882f107220f441a88c1062a1a342bd80350aae15642fa839906e60c3c1ab811f0e1d13d624084f509b2135c31582451a8e23c413f826f0bd335c46394029848a351c2f480288eeb246433445e989ea1364122877504fe2e0401085e911811dd66a386390ec222d4460866905f22ef2376c19b017a142c041897c8da730641f645e9848a02ec48d88708337020c05e819b0c56135c26c86d3090232343c287510bd206946398d7107d500a641c883d106a23045de887105f2110401446d38c56230405d8ceb087d066e5c180831a8e02f4369819b05f219a43c088d50e7a1bb44178839107a20d4265857b133e2fa42ab46ed97fe142c0a68b3f18411b4e2408c8d0f0a1d442f481a507ce142c0ab8c188bd320bc41c883d106a277c247881c834b123c512419b9706020c05e86d3049609342858157034a066c2f4800f15fe2d622f4c5e9087210fc60c838500462d840d98be70ee917a6126824b0bd202d405c82c10046087437646d39706)) (q (ReplayFast.packedGroup 6 0x3cc246419595a2022401489d7082a0654418883719ca06d431c840d0826207c3d081cf857221020dac7630ed21d84395873d0e7222d449e88b9168a080c1d186b5067e1b5c386855b05f606d42c081d109d5065656880890052073c0ca8c1907ce01441c885bc832b00a44eb8481004200740ca805116be2c742f589270aee003439787790ca211046888d14832b0a240ca42f1821a32ca144c9b70d6d08761708155048a09aa0e7c7630fde235439583dd09020d442e8871c8113022450f859b0c1a182c2408029039e30641b9843501a6249c1f641cf89022894085c9c10969022604480bd0902042c60c8373086a0d8c27f41b38e861a5205bc4e30bba02dc019419f801a1384624410b8112289405e8481072a27040118357090227045d280bd072a008c00781b309c617746b6810b186d059e19387e4816f177c6b6408982ce1204014808919da02dc578408982ce12040148089016e34c404480bd07ce00a42408167011202dc0e78441033e06fc3b187690ec2235439c88b50caa19442c6825b090a121c10e899905ae31b43e3425b8fae26643e1421d8f7620d43ed41bf8c721034144419f805202dc05e86b6816f008422d88c5174a12ec6598b5c8113289404481670e1e067c00e8481037e10e421a8da317ca02dc0198b8f184606ee0dd856f0c560ffa0dfc481174a08bc178800f029206fc0fa419f89022e940cf800f15a606ce2ff86010969067e0aa822f0872368c02480b70066308c0dd856f18ca067c182821c811302f40b38441011214741cc84410ec902260b3870f02aa02243b888b504b606cc42885c115a61b4c3d2c4e106d61c9a369c00f16c601945ea40898e1e14740aa822f003a12044b1808903ea13841b581bb0bba290421f8a590066180407a84bc81130554117848112c607d40df81bb001e1b4c21f8369171e00cc04483f68da7092436941678902059c2cd8b4e82cf12040148167106633b437f80210f6e116c25d88711b461e92419c02915e2059e3878ad11066299c24086ff0f0e07040b384810dfe1e1c11781c100421edc00780bb049a2ef40cd843f03de0da433b83cd189e1ee403381871b3520d650a8c6c906712043db845b118a368c43880b90f4b1e9400747dd85f20b2a3dcc24d177a2fbc01947b789c20dac2ee8a6102f11ec61228bf50045059e271814904962b4c09a85c102ce210463a47a589c62984019439987321dda1cac3cb07291e1e170822f0f0d1e8e4e08c3a8f0f07040aa81f487e709145bf83f2862b20bc41a85cf061a199c4b583148eb302ec1268bbd11ba0b2c24d81c700651d1e271824b10c51c8e1268bbc8e1f00a42a446ff983230ea0a7c1bf029d07ee1228b7f03f51bf64d086608da7012413841fb858a0b0c05a86d283f307ec33481f90406063a2ebc4e10e8d05be0b785d7177d1bb61bf84e88da7070401143958b320d8c22e83948d972354395858d164e2f8a360c45f0ce22ee2349c36307291a0e16d8bac8c2711445ce45eb863e25d402845e983c62f32186c6670f021cf446a87830e5a1bfc5cf85eb127e22241bd81db019e0e7c547830c873704fc5cf43518e7a23544e58be9111106ce2038a26828f01b41f640298b06051c0d9859d09aa142c1a88029073605340ab81cb10ce2a9432d867b06c6008c06a886711b5174e51284f188ca0f9a22ac83310322a442fa439b86a2152a0d9c7f306a200a40a38583073611540ac84f111ae0bb40d944f182b2142c26c84d70c5e351c6ae878311ce332c5ea845780ca003a22ac351005211520d9cd471aba1e0c4738639199609fc0d944559a8e359c1e0c77d0c710e6e1a880291a8e3612187c45f061d00a60a3802911ae0ba423580b506a20c8c46d867a8733239c0ca4351828e160c2d3802907320d4426a850b02b6054c43381cb154a0d8c4d0435186a2051c2d380290a7e2a6a1a8c1470b4e00a41a8853f0fa2299c6b785cf0efa35e21ccc14706a2169c014853f0b060e6c2d384d50a160e6432d832303de219a1cdc89509e10d462d3845f16ad0ca622b84550d290ad621f80d71465051e0a387f2836701bc139416b87360e8c3a789691171051e0b582b5028e160c2a5815903661354567850b146613d412d851d02b22b3c26a850b146613d42bb83510c7209fc14583290f02235432982cd04e601bc203879286a31d8445a83299506214212dc4070fa506ce0d9825b0aee142c26c84d70c56351c428878311ce18e413f85e918c9096e0d98d4704b620c441b883b1a4226443c1896906a222e212dc1b31a8e0ca431c827f10a21e0446a86530ca20b34220827304d60f9c6b1862d144a2e3c50241b3880e104c3e988430f1d05ae0a3816b056a160c12d8bed09aa065417d8761116a19a457c8abf0ec6235447382d317a615dc0d9425b856a2fb40a382b50f760a1431c87630dca1f6c3ef85c711e212042a5816b09aa160c1e087d304b6142c567859f18320dcc27fc83f07d9096e09b815704b630643c343c1856a1f6c0a387df0b8e1eec14286390ec222d437780f10fc628b43b487510ec62354478816b082a0f042bb839b12922bba1e0c147050a18e43b186e50a96135415a8583023e2eac2858137029a06a412d8973001e01543c78085013505ae15a81470b0610540b581950653351c3498760832b18e42068407032a) (ReplayFast.packedGroup 6 0x2ddc21c4aa989aa0704519857295372ad42a38642860b19bc18243538f321e741a9879691b7236c3f64a918af61fba547c7ed0fe21fbc4c9c993133d29c604a84b694c7243405c87230c7e003a486c02d005e24324abc29b0ea50cde337845f12ae0cdc617838d0969297601788e48b7f007c00e85be89ff13fc3fe4993932622e252dc54317a1294e26c8bde834b06941644a4f8c42185c107823094870c6461c4a4192f2205a515c66d066e2db423585ae94431fbc51087ea944f2f444e94a0584962ae24b5c3f507f22e3c4b549df8b6e14124eec2991379276e3d587d093a71fa44bcc40112f1274655387e89387270c3ff43d1887e2fac21c43bd886a0ef423483d0939b330445c49c3880220624c1c867085e19640dc82c88da71fc436987ea86470c8c3e5497d801e02143dd49758fda1e9c65087ee8387070c330835f185d25ae371843e92cf07c40b2496383e60bda442c1f3110925861c8833a860b0c1419b44318862353a4adca970c4107ee17281fb04b6003a0fdc8671796168c0fd48858b7e0ea44424949803e00742dd4939803a056c448491d853209145bf8b8104da056c03780229237142c05e8506886310c416349199146073219bc65b066e19723e3c7c70f8a260c3e7490d86d605e247fc36b0ae923f64a883a891eb093407788a31716014a472c02d017210e421f83851476254423f82c901c21ee4472836f001a0732472c36b0392003a46dca4d0fd506c611f8a70835f06c40d7820b030d231664a87a68d6b150c35a46198c3e276c30c48c18016003412748a594d62de2060c0090181017e337805e9143127c02d40b78b4a02da41ac347106922562708d4090ff0a5462d47db8e5e1f6a0fdc1fb00451ee605d87b88183309c060487d876a270a439c2451219218e0708c4090bb008460a4847848a2172013c251004d16b601085ac906f0f94678483589ba34ca419c00d18c1203e11c8bd8811300740444807847235d23edc1f312391eee3158c728f6f138c52d448d89b212323d8c25119591e1e1f28b848443134c110475986262d6a397c1f316e91c762ce8aea8e1f00e46cc46ed89aa167428286eb8d22141a1c3c3870b711b4e3f486d30fdd1016202879c8da715e440746c195ea188235bc5050a0e340c54f46b58536192a349c06504d91a4668186299afe2d542b9411589ae1412072c0e501f20452308c0f70221182e14187908c031fec44487fe8bff324440f45eb8092034c03c45df88121e42191c7c50af21f22114c323045226822eec4010ff9174e67584348ba3085c0c345cf8b8e20922dec02f1b050ea61c985be84131364521412f848e1dfc318812f04110e0625a83a907020f3a2c0c24713b9156e14c806f021e31da28ec1e903d609c227ac63509ea0fe228ac00b011513d61fa8b8f09e913fe2e787fe845316c411444f5886a145421f44bb92d2145a246c5b302a2142a243c15b0a1512163f287bd12e61e421bdc37b0dd90ad61dc83b5063a003a0cfc36b174a0ad40cf440b8996294a1ffc3690e4d0fce3f586510b0a1fc21ccc385087d0e5650f85dc86af0a3c3ab4351885e293a18acd270ca509861308a3e861f0214007430d9ac60fb2182c85308d6219432f42b987d20f9c5808c708513104420587f884b707040cd422988d2196a104c1ef03d606aa101c5a50e0e08a444d8573076a17ba0fdc0b514561ec20e8cb4d183101460e48134805301440148544839f274432d41bf84960b220ddc2090c39069610982c481ab08fc31440b388ca24ec5dc865b0b5e274406a8c6e8113287c2ef8a6880a31fcc014808900a202cc0d2848f19d9069624089d7034a119410185508167014418780b3005201441878d1907cd02ce512867113c902260288597017a02cc04481bf03761f840e781d10f061b9c12d87cd047207ec401866107da0b3402a8cad04b1096e2cb80bd0dfa2dac308869283f7123c34841d1837629720e7c465039d06ee2cb80bd0376074434986110cb507462cb81bb186106fe0448051037e200c20086c1103906ee433842d085e02de17381c11a9e18bc16440b381120144240859703a22e9421c843506c60da45c78bb90bfe259c05b8033001e02cc02681bb0045074624081bf039f200c22f8690811301442cb80bd011106fe2cb80bd08ca10e421a8661174a196c1f683630bfe20fc4b382e71965022636085d280a300a420a808900a206fc4138315107906fe02880890052073c0df8ced005206fc5338029037e34c420a81d10f0625a440385cf061a22e20e8c6670b9e201a0e7caf10a3a23fc4b08781144a2ba424785cf06a101463f981cf005201440df8cec80a3073c02881d10f061e0439688d5081a0a2440f8817098617ac0fd86eb04b50a2601481be83a301440448a54837f116c6d78927136d014602881d105121e0c47381be8513073c04486670cd6170417c87470eb2003c270836b0aea1c9c0e38c250dfd07460e781d10e1d01460e7802908b60f9c028892711ea287a101c7830e5a17ac1f341fb8e5a17ac14441d1832a30640e88599017a0f9a0e8cc1903f61ec401182bf09ea0fcc02841cf95a21fca0dac52d108e1d0a044c0890fe506562cd8786811300a420a808915a206544108823036a18e42068413102a073c3cb41b58ed21d8439c88b5127a22e45a282030746))))) (q (q (q (ReplayFast.packedGroup 6 0x199c3c088d50e7a1fd43008a210fd1059631985370386213c10f800f00660594482421f8c6614dc0e1800b0731070e1db83bb0a49042e27a863317be087c07c810b093613d407c86331b8e0d94007803318a620d41df81c30ad20b1c433835f185d070e27a86331b8e10bc21981c3063a0e44297435f86be10f21b2c6330731087e27a83bd09ea0ad408580f906ca14cc2cd821f07fe00cc05c835d001e0dac38f88fd0ada02f428f85d68b3713d41b28533021603e410f89ab07ff2d2c2f381c70aea10cc1b588851499087e07c84f506ca14cc29d82b509021fac3f2821f15bd0f2638d87f4877f084410a8afa8733314c5544365834213d431986790c850d76082810711e90cde328825b8b0a1faa105c9190595068624780f88337179c0e38575120a0efa0bcc20f0416149a0b2c211042a149a085c49901f313d407c84db02160684367410b833613d207cc16509ea03e40bc85370ce617841e4861f0c2e07b4085421f864e2b120bcc39902f107d6204879c83370d2461c417989ea03e40b28179066e18cc0cd85330b6a02f41b28d48833713d407c8633122a10fc05d896a82f30da42f283ff138210d207cc4f50c6603e429b889f02c905860e0859b0add03e61cc8165066e13d407c81a1001e066c29d8533056a05842da8ccd06ba096c3fa85c501720b0401985ed088227040fa821f0fe219443bc87510eee1cb40bc85f68bdb2d6421a81f5062e29422e2c1a1001e14ec29982b502c20cdc2da843f08720c5c4e085c50372356c163435d82ca0cdc27a82b501f214cc666853b059a096c15b8881087e11041aa87f50caa1ddc3bc872d0e8205e43f588890fdd096e44584f4833703e427a863315f20684629417995ba059c45540f989ea0ef427a81790a66059419b85f10f460f3c07c819b10e2096c019872f1695066e0cd83458bce00ca0cdc00f06d61d6a07cc337121a2ba400780f9049a32f425e417982ca0cdc27a86330be21e8c0bc884f0e46298c00785a106d600cc2f3875a82f313d4319890d1b99059627a8165145605e426f84db0d9e02ec43881a1087e2544018835d0335068605d81a110e105e627a81650a6e249427a863302ca14dc1a2824b145617b40bc436f803e28e21a2c4f502ca14dc319836f0bc22454292843f068a343a1b7c165145605e427a86330a6e213c08180b906de10fc126800f062e232223fc5370c6624a428281990bfa19120cdc47f039a038c0cd416582ca00c4017830902f10e661258c9d09e90cee0de82c8857f00c4017830882cb13d40b284db06762bb405d81a18732254a0b2c1a109ea1ee4299853b057e221c125800d09ea0ad41b78da702ca00844a88954910f13d43dc85330a760afc0d0824b09ea0ad41b780331b4e259c5a547b982f20afc12581a109ea18cc2f6c84f06df13d415a88e4857f13d40bc86331aaa13d40bc85ed057e086c21f8439070a0dbc18b898f0b890afe27a8533034205e43dc80bb057e003c5d288fd10b51ee627a8533034205e421f8439070a0dac47e847f198e03843dc800e8bdb06840bc84f50c66213c2f68af9017213d415a8a5d087e0c5c5fe45ed817217b2427caa911e6221c29345ed89ea0ad421c843f14760e141b5847f001e0384126846b834a1ee20d0c4f515ea05e427a863317be068210dc21b0bd906863198dc7034218c415e8439087e11ac427800f062e171410d898f842e2bea427c99d001d0686319800f0c62263c15e846b087e267418b8af882f313d40d0853714561c8c3678925077a28ac39184f50a6e18cc427800f131e11a418b8179087e178c05a852708fe082c1c9838b0c35263e21a843901722aa418b800e909f1c8c5318a1f001e02d446344699456254427a85370c6614ac29285e3134a073405c82b514760b1a218c3491aad0d961a2884e86771b3c27a42b5848a222a0d0c4f5151e0d940d0872311fa2eec367833b14620ad21dec24b19390cee27a81a10e461b3c5478bbb06ca23f453182b5856a092c44542b592a2003c629831d070a11fc5b0863b0399068627a8365151e11a4617833b069206844c786cf05690cee234833b09b62bc219dc4690862254c19d436590e21b3c19dc6330c62092c4b542b589ea00c4017863308d20cec318824b049a2ff415a834506ca0ef23e2c2370f89298e5318aff969600ca57cc52b0a4a08642f64af589b62bb42348af192a61b3a576c4f510e21b3a2e2c5ed165d15f640085c50ffd10162be85c5080910c62348c2f10ce11ac42981c108612b1e3f286d38fd61fbc26286d2933b214c4ce4aa98a5626942924a8f89ea18cc2698a530c6209344b5cc53187124561da83b10a49185629383b90a55183633986b48be3008422e8c3a89eb274424784f5122a18d424783f9187219cc32186470ba62e3c29e8543138210fc2f8896b012a12f41e4860d0c2a2e8c5638630922b274424784f5066e30e419e8a8f155233346bd88db19ca2452554c9d1091e13d461c8b8f087e02ec31a85d3138217c419b8a8f1af60cf4502800f1486216c2ba85770b82236c48ac831122a20a2547c635091e0cdc61c833d0ba62e3c220846113822aa454787f486a70d4c3d0455989961562575c17111d129360d2819b17f5258e52687ec929325244b14ae98926298a482c24d120927de16689f70cd52b4e0f881629573) (q (ReplayFast.packedGroup 6 0x302429541338c5e2dfc68d883f059206942b181328a431cbc07184e10a41245639780e309c2142c290c38f062614840114905865e0fb4397850a91fb0fa41f5833108f923d631a83e707d20f8429782df11e7126c1fa4399873226da458c38f08f9203640688b091cb007423e48d195760a643808318881f103c3c848c987d222fe0368c0491570b2416180ff1669229617d87d0910f01d41f448858ede008a40bc7f5101f11243f247c9806208c23cecd1f07d514be1f08909005e0b7a1e4c80f0fa10cee4518b8b05890bce23783c884070bcc24088ed00fa080c3b2844107d201544ed88d10675080e101877685e714bc02a83e908820bca3a5c10507e914be52a87830dce1fd419dcbed0f7a096416987d0825f22ac337812f17a20c663c8840f0fd1058e1fd83f5020a221a03bc01f004201dc0048162856b30bc60e4293834a0c22127c10505bd080e37989da83572294023412f915622142a0853b025e21fc33786350356278c1f383e900e2019c0118391065602f40078203140a14ba101c7f11a8e1fa4127874b116a0cea0d5c66f0c6a080c1fd83f5010a021c24081ab1a8e32343c287510fe21fa4127c7eb129e15e43f741ab803a214c0d580bd09e106ae00e8853052612741d980b70355080e010866f067a2e3c58e82b507ce13c432b8203049e35ac6a78319001d093e4eb8d470fd6093c19dc66715561fa2127c7830f0a25a43a88511105a205c41583c70af217d210ec24b0675080e0108b1d07ce195c5c7833d0c6a06ac3e887ef11ca1fb20d5c24f1ad6003a097c53b115619042a0866f110a18d445f83e7008e13c44f186590cae08746be862f025e23b41fd8481148e0cf45c7856d13ae06ac6a388c883571e643cb879d0f1e0bec4da412f917e0f9c4f1853b008e22ac32086591afa18bc0aa8635002604bc10e84f10ede15043378885126e00b40828187187206ac19e820313ae1f243cc878f0f36239617d89cc8f93351c46487c910a21e0c4b485111016120c40b48c994aa1e0c4b48511081e205a45fc53b0a82229645283e18c6a0f82455c6350e6e191c55a85410a760a5c02388a507c30f8447648a5910e00bc0828889921230e2443c2df01160fa40058477066922162a1884d8cda1cda023c63507d63154023800b08e723b46db83fa8683197c2d28472867f0cfc1a0884c910319bc42cc65d0cb60b9c239484f8e5e2b8a296c62f0639094e3958b9f027614b446a84c5139624fc1bd825305b61c4c34c8425162d20d632d838d097d037603a829901ba027a107c5e70062083c54b86168bcf28d44ad452787f2021c019451f848a09b45c0807503e2008a1dcc4d50b3a1bb429383b90a3e17bc5c78d7e8a4f13542b6856f062e2e3c68186370a6a142c633872085e7295448b8764825b04b4316862f0c2a149c2f3855f05e51f5626a8a330a16056c0a981cb070a008a3e4c46508de1f5424187d68f87134c51447b998e20f9a3d1c81b080620023cac15b0a0d1e4e2c48b228e83134c63347239a5e2b021e8c0b907a1187e2d5861a85130a243c984030f291726055811905590ca65358329114906062e4861e825704ac0c0471b81560ab233fc1e30399187e0ba8bbe8bfb17f43f7460189a6252a2fec67f0fd517c64488157004517b626d853b02b9175e22787648b8b206440a87c3134e1eb20d3c1a710010ffe32f83ff0cb50ec61d8843e8b371cbc609404b8096003a1d8c3b1062e0f422b4c8bf0c71155e37e89a1182514be4f086608a531f243e58a090f9d13de0ad8ace859f0c54167889c88ff13640a8850688d3235c011866103de141a202c29510b10ffe4f48b208793266c32f43b794da2c421ccc4fd01790d96269832f14a637321afc641017a24c42da435d848a346c17081e30591093e005800d049e28fa15ac06707d507465c680730532074414c8843017a1922132c9270ae2087e49384f70ae9087614b821c842b13dc05e420b926213c20d0c249111505762f38b668217223c54e815d00420cca07cc66f0c85020e2f3857480a713d407c810b09ba137c26d80530172041c10f4053842a068451584f50a6e042c26d84df09ba18bc07c86330d9e02ec10580310bc6069404180530a5223cc15a405387e2014c132864881070dbc51d8082842b13d438081a18342085427a810b09a61b3c28d84db0c660fec0428ac70afa1014674421581f2124427a810b0c5e1b3c05d8033034a03e427a810b09a6136c24082cd042a33341e442158cde117c6178883172d068627a810b09a6136c26f84dd0c5e130407c84810c66068410a83b7001e00cc05d83f1034a014c3218649059a01541328679130609fc5cb835515be1e0c1af835d15ed0d7e56f878313861e0439e855706460d763738bb0842b13d408584db09be137431780f9042a00c410dc00f0176082e184820a842b0854479821b0a51085610a80330a52003c15ac211120908564e48215120a003a10fc02d001e0934105419b926600ca0b2c1811b65042e07c84f50c66042c29b81c302ca24cc63e416589ea18cc07c810b0a6e070c0b2849b109e066c019416589ea042c15a8a2b01f20594016849301720d74007821f062e1c7c4a88a3b039a2ada10fc4f501f2042c0b2802d0172041c51586330a6e124c0e184810a4a14ac23485c1030210f41aa8abd08fe) (ReplayFast.packedGroup 6 0x59e2a084d918bd03be30587bc815b02b407782c501ab040c1fb40cb8a8218d407c87e9025e15045e8897881671fd43f285d70fd1017e02f806582ce1f9431a81910196019402680b3109a14dc2a1866d114a090c323827f08121e643c580d50f1d090e261824280cb01943f5424388121e620f5c4090f1902ce05981eb07a61f9a0f5c1670fc906ae40583d30ff9068e40483d30ff5059e0b381918cda1d2c06541678cda213429b8065048606aa0b1c3f507f6058c08282df07d5032e03287eb109a14dc3f6884d0a8619340c887bd0f4e05c41408a8b0fa2032c0d1816683231ef442685430dea1ce434786f10e56130c3d38171128604fc1408191069e22b2059c84d0a6e19b405984f4839f24ec23781cf1585068e336885d12750196336853d0b4e1884032862b0c8a196c32e80e303d6008c1c7838b12ee068c52740658b4e14f433680648c43169c29e866d0c42248429e866d1661248649a892091070cbc285452b88de251a292c52b0a490a36441828c8bcf0d1c3a04231865a008a107c5e7041e08c24b9c4d313451e562d9879492d70a640c549158c6a2eca454c4d50b2a2a1a146c4d50b3a22a432d80e3004607bc48a828c9107168c32d8883071e254a47dca4d034a04c46e5475989aa141428386290e421d641da856e849b1354502876b153a0934197800e86cb0d9454e48e1898613240bb48dd848a0b2244cc56f076a15ca439c5e5146d21c603880e307d12176617866d08ee2db20e1c6350692070c61c42558e5a1c54354889904aa0f8a07fc2c9058603fc18447f9853628ba3fbc7f909061fda41fc48313091c9e23384f48e4718f41f48b051ac91b465d28d1c837f07240df41e1899a2a8a0a4c14903c2362232bc4dd068e0fc66ab849519060fc46ab463d980e310a2f5c0f7096d1786283850502b61b422c0c0750ac711c41f443fd8c6e134c3e189a907f90a261448d5e82cb059401945578776127227cc1f102bd11d60e18aa887fb158c31b824718a60fea1c8c39107260f9a057c0af08790ea6401844910210e562f185e100650c3646e8369093210d406b85e509b628c4393839510a60ea2174c4db07f90a9e45a86ef14920a9c3d542cf95b2036a0fdc38f01c611f2053c7f50fca205c1e980a71735079e20687e883c7306418641478c5a15043a982970f7a09fc4ab82350c5e03e40f387f5028e1f4445281fb1195051e31680f90fea1ef43c882350c5e09341258147001e1f9c0f183110fca14142848577026e2e6c47d897283f7235437282ce83cf18b44ab862d18720fec24b893683c70cbc62a414784960934007805308b62c12099c46f0cbd045629b853b018901e642c88d708ea0ba432f40658cb614141c78920809b0b9412280790012002c026806500da2d440108069866a0faa032c04d022a01a4287807900ca091417281e30bd6069431a8631061200bc0778ba318c501361228133025201e4004885d0cde18d4318876b028e01343dd4147848a0b941648873003a079a034c85d0cde019412286350c6201a409984d3148101a631a824500f218c4094800910ba19bc03282e5028e078c2f580690592079c43984db1481079e01081e708f62f2a0f1c12900f2002442e866f048a0b945a88021003a11ec2ab4147822a01e431a812910ba19bc12282e512fe04bc18385e906120b24018804d173104ce03c82e500da25fc0ad89e307d104a603c800b0012014c4b58871172e051c0fd8abc822b01e4004824505ca238402485ad16a101e6032824505ca045403c826d0bd606944c5830901de040c476407990ba078c08a805300f22f2c336824505ca0a5c31e81291582007c00e81330c6104a612282e503e217a40af8b89059222ac4c1800d025203fc00f89e9061215d4018836c83c7078c03c8bcb0b661674172811510ba01942f58873001a13642c081530c82223a0f1c2e5048a01e45e5885d04da2cec31e84f90c61045603c8bcb022a235c03a8b3b0a060fba08ac11500f221745e5866d03c616e428fc39107cd078e4438852837b0f9c1f48391107d045603c8bcb10ba09141728021003a079c2d9851f130618f42788b910c6101e642e8065048a0b9432b896b16a601e44f1847903c606f4135800f0c7a263c31880ef148501e6391812503c6003c03c80e1133a09b426b863d0c6101e60078079004609b45a8838f0c82045242ec2e50cbe21744cd896b88ca014a42ec2e50cba197c1c9896b048a00244ce8a1d0046211c024885c933b00740708b5093370b9432e865f072625ac1228b5303ce278c011872301c204945a84065848a0b9414c8b7304d609b4029806f00ca260c0f18023133619741c9865e93370914172829904da01bc5b9805300ca260c135812503c6263c01681cd10a6003c2708023005e19b41b0856d0bde28bc0c585e8931f091405f81a50612262a4c1c24505ca30d45c4496b848a0b9432e865f1152235c2d980d71a5e054c4394967961e1e424adc9ff0ff525560b883a3920217541d1851692a7167426a8ac886830d0442c41e183c206b21a0c865068125462378bb89297191c32485430cf124c61f083ea92530fac1c783e88b5f16bc03a8ac29233021c042819b001d0fc631b83f1020a2aa248bc1c315520414641474b8c6a247a2b1c247126e314c3a540dd8532037403981128a57))) (q (q (ReplayFast.packedGroup 6 0x3e036800e80f702c4007406380c6003a033c067001d013e027800e80930124007400b801601ea05fc00b017d002600480be8453205c3f34147825a051c0f18541144d08265fe876a828f078c31a81470ed504b60f18541025a28cc2ca8bd1008e0f841cc847107d214bc16f84971871078e2ce85770b2a01ac096803701761fd445287f105f21fb43f385c70b6a1fa451984710b421f6c4f7872281772a0c3f687bd0f4e08dc1408aea806f1fc405d80370fea1fb43f385c70fca1e9c40b8b9b02e21dcc3bb834d097500de3fa87bd0fda171c3f387e50f4e06fc40b8b9b060208dc0b88281130a1a9c3b98777099e133435687150de61a041f18037178506fe3f383d30fc9067e238872283231e4414387a6826b26a451f800e825b135448a812d146616742ca85810cf21cdc27e876e825b167403585950aee229405dc7f50176203c3f340d1852e1d4a05dca830ee901ae51980d100d602ec0cf89d10e4e221a05dc06b0b2a034405d85a1146615dc26a8135033e00a40df81910c5a078c10486510ee222d409687f10fd2357420189f8841311044438289080a0f020f1c5770ec623540f186508323064451241e3937212843f441bf905e20e43f0881d0b8e13c4428419189aa06fc0c8419f80d602ec2d0819e826b1674068881f107a04d44dd419f89aa078c1b5819f068e309431d808283c7135431b81918c62082443d413580d61684519812d9832221a035c3a10176034409687d700d62712096c2291466170c05d859500d606442088cc280d716841148c1903c602ec2cf859d09aa1644035812d029a05ec09a85651ac101ae2d080bb045206fc60c8a33001e01ac1f442298b3a02ec2bb835b04520e8441e87e10f9a200c3cf82d304720174141875e87431674068859503c60d3e33c8b128453034405d8229116608a42ca80bb069d08a61ad80d10b2a0e84114881c87431654200822910050d6e0688a2483c716742ca80d1017628cc0f1835b0f4636f466485770b8e10ec32989030ee222d433384a50fd10d6e2e18a3c83c7165406880bb03c620e43ef87cb13a2016c2a0839883c7167406880bb14660d6c2e181e286b703442d0835b183223d4496435b8b3a034405d81e389ea200c41e87e1105e20743e685c7089e0e82068c5a1138228cc2cf8595091e368c21c83cf01a212da0dfc36b065e078a05dc0bb037e014a05dc0bb091e06fc3518a25037f28cc05a85a1183210f41b5856517fa0b2463f869e817728cc05a80bb037e038c21c40bb946602d44638bfd0b42167436880bb001e1cbc070846a81771b441b4843f01ae02ec011835b001d175e03e8bc28b8701c463c445f802a117c3a54243924e090a2dac445107d090e3b38b5f0ad900d623e8385072615b401a8242874708dc2618281154105be0b886cd0de21cd43c0818f01e205bc1d18a228b67169c17388651531169e32f84791439021604286ce88bf0a645c680dd09662622186c6cf0a36021464142298c6a255c27a8229017a0c342f68032873304bc2be438789ea19240948647073214f433c41a1852e07440398b8d0c5a338c4fa826e817b0e1c0d081290b6a169c05e8129136e17fc666845f07ce110432887770ef21dc44b48751116a33346a38455129e20b41ffc9f107fe22e22d3c5a7025215f222fc1290bfe333422f45a78342116c31a848f17a222f43bd457d8cf21cda22fc8290252117c41d8ce5161613c63c28751129d117e094883b106233942408c39067a23e44b4874f129d0ffe240833d18710e1e0d083870ff20c64247845b0ef508a60438b488343259c14d8a2f09e904a6094822908be274c1ff822910ce04a427a84f105d6068431786930d9d0686114886709e20bac09484f50c660ffc3bf863103422d8c2be875d18a6355c216852c8afb14cc3ca4113802a044a278c22908be04a427a80530ff236821ffc22908be04a4029829b0532368207dc3f901f60262114c065025213d43198053045213c43378b13123e0ffa278c229025213d402987f909e214cc26987c313ba23044478127021513c6094805300ca15f460f85a70bfa256c27887d28b4f229439488b50b0d15f609489c2870f18cc5bd4229845219bc09489d0845304a427a8633070e14cc114864501960a721c3c0650252014c32d865f03e60e1c21e80a113ca12041668daf19a230a456f44f19002069c2be899089a318c4093888e87ab137c31843b9868e1f0215cc0df03de09a41774129825213c441b84d0825311943f780650fe204a43de812f07ce0fa43d382b900aa01c41dc87eb027e1cc44d342b988ca0ae21dcc33111ae30c2105c20b00a50e2e61589e30b662dba03cc66f00f10a363de82370519085e10b8184869f1004694428d8f4e170c3f7425f88121e6a124c8db0fe906463c680c50f1d04c63218b330c8d022e065863500ca13542ce81910a66022c27a8131051a19bc121859d09aa2e3c4a983d50ad9090e1fa83fb020a291c24e83b30ad904c6045863500ca01341dc876b07ea0fec1248b6481170644299859d0c6a01943b5808b07ce011c3b7804d0fa9022e29984d5065e0f84027800f0262022c2b9856f005a21f20c8c59d019618d407c871d0322090c324876b04be049c0258bfd09a21d62121c4d50b3a141438e86ed1a06013454f419189aa1674282832f13a1) (ReplayFast.packedGroup 6 0x56c23c88d707ca142c246844e824f00842d88be0821707ac3df40a78f06239c665409f90ee21ba03bc157035901b601b806d013e01dc255846d08e223b461c811d163a0faa03bc06d013e19bc01b80130c6a0f9c1f48b0102160c4419a801f004201dc1b78bdd1ae223b41f088d30902311c053853b0bda05f466681ad04661c1c16387d115be1e0446a83150fe9029e1f3810b06220fa401b806d066a007c5ee8d7107c218d41f38311053a192428d80a6821700dc1f4863518720fec24b82de813f00dc31a809f18720fec24b809505be11d2069cbc117ba35ca04fcb1f006e027c3c38b1d003e0e2406d40a79a96300a04fc6350e6e01b401b80470ede146c1a38bdd009618c2036c0370c6a01b439b864709760a5c2368547012a146c1a38c66812b18d461c83fb092e01a616f851500d101b601b863500da30e41fd849709560b7c1f4406d8cde0924036865716c6232432b8b6308da0cd445f83ea80db00dc0368a1707d619bc31a83a5005e0e84124834716c632f2036c037163a0c44236838916c601b424a83a1197901b62c088ed0c2212da01bc635006e247c14c806d171a210c03984b3095611b463b874880db00dc4ee8635123e19bc14c87f100da13944ab896b0ab6005427a809f0fea026c26a8095014e054c0ad8501061e008c1b0831d067a2a046ae878312d21fb466e8516814f1fc401b8635123e19bc036895712d6156c27a809f114a1fd404d8147014e0a6426a826b0a162d8c6818845062235fc61c84950bdd029e16682f502b62b3c0f28d030ae217041148986813f25ac31a8957123e19bc3f884f5013e026c3fa409f848a18d43b5409b8452025e3f687ef1b0e2312036c0370c6a247c33787f5006e18d448f866f00da0a643f887eb0fca014c114858500a6091432887770e5a1c540df832715ca10141f1406d80da18d401b891f0cde0922036c03713ba0c3401b89dd0a76005431a891f0cde1f4414c87f10fd61e9c3fa87e50b0a0c9c04d872d0e2a1bcc04b84e90f56188c036409b8fea1ddc3c1865114922144220822909022b6c4778ba50c62291402740978fca0c9c39687150de62b94274818d0c4609f4036c07d11de026c1148964806f18d40058037013e19bc3238a9b061a025c03687bd022a1f42036c66f10b201b44b083411a960d1c6ab8a6f063a12541b840978cde18d4561846f012e12fc14483e6813f002c01b809f0a76092204fcc03006e002c2a3830d002a1fc431a87f5014e191c04a80870fd61e9c3de8585027e0a04085880d1a9631341668a05068e26b45978afb091e12c41df8c7b013e0b1c0698008814f09fc00580370a8e0c343fa87f10c6a029c66687eb02171e9c3de8adb0fde04fc11b81b5134e054440640a78c6a352c50283471aae320c240848f092e05940498c4d077e2d2c2ba8577043e0d541f580a70fcd00de31a80f90fea002c31a80f90c921fc45e880370fd609fc3de8127046e09243d3810b027e2b6c3f7880d173e06d40a8c2db0e521cac45a874d11962b7c2fa83c306022f6a093c25b0fe9042e32b80bb89b6352a01bc27f0fe218d43e88bed114a33ec25383150b0a342a005c7f10c6a255c00580f90c8600dc26983f10cae0d24322810b017611042558c0707f2021c187803308fe05440bf85771b4e26bc45285c10eea1fd205dc63501f21924269865707e20d2413f83e9017601540388067092e18f423f81510aee369c3de83c90fe9042e00586350fe2255c01b84d30cae1344085410f824e18c205dc63514e20fe201bc63501f2300c01b848f0ba6116c27a4037821e00dc2bb80bb09aa1ada087c7f5049a1fb43f387ef118a25d41468735082e2e4a005c63512ae00540058641012a01f429987bd09ca2a0c54987a702e20a0411b827b0cda1bd42408739094230e205dca910fe9025649183f8801714cc31a8957002a1fc4323827f012a23bc1fc88d307f61eec2408495171e24241a58033001a0eac005810f012e12b405f83eb0176142c434872103de198c01b8c031a9e0b1c3fa8c8d15ce0be42bd8783046e1ecc41586f310dd02ee2bb88d7006d002e2998099097e038405f800b08de301c60181b9097a078c4a480ba897b14cc285880501770b1c17c80ba87570f3c1c6802110d1025631a8647012a1a042408c0d097a0eac61c46818f7a18d44ab853300fa191c13f82370cdb2a343c186f304f633743f6465f889a1a6220ec73d083a102a32dc0971069191649a83ce87ff191439a878107fd191639588d509d231a4328452f871e2e42127c3e907ce14bc1f0824f187118ee52d83188c6708dc09f83a302dd18862268a128c17237c37a45fd821a027223ac46d07d1021631b8c8307ea021c04284748bab0d1c1a486371231169e45b88cc8013169c07e80088b4f2fdc07e80be8b4324042ea8a768a6b19c44a840298a6a00a22c8c285046e03c22b2c29d031513c63fc845e899f291400744bb87ce160406d828987120a22252c31307cd128619e851688d714f444f444f89ae003a21fc5a7109e2daa202c1371281080e31a806514b62edc07782028807068427a43ad879e00bc1d68bf887832d8c13843b78d9631b21d0c51b17450d6e51985e0869b245c1fa430587d22c140334289879e0eac24a83f48507102c20c865082cf09441db40b1801a059a036c3050251)) (q (ReplayFast.packedGroup 6 0x2354169865500521bec10289110232107c012403b80ba1fca012c02911aa2f4c0ee82d30caa0dfc34e86db0d321b0c34386bf0df608e40a2893f1b32010c055802501d6028a013ca0b047200a446a82d30caa2f4c1bf80a10e26077424f86e504b20f7c0228b16803700a446a8bd303ba0b4c32a837f004e1bec372823906ae0bec147891104b2282c00d805907be00ea022c02911aa2f4c0ee82d30caa0dfc08a865e8077107c58b4029804e2354169865517a60dfc372823904ba00a427280cd008a006c01d86fb00ad016646a8bd30df608e402bc71305f6154c102404591aa08e437d817280771b9411c82d304ba235432a80cd08822f4c02a89cf00ba1bec1ef803b00ae075442b82ad01d6107c05586bd0d62011202bc03b07be0334220837f00aa1a1c359804580c20a4458340298dca08e4169825d11aa195406689cf00520f7c01d8045011e0182022c8d505a619545e9837f0df608e435786b30d721a1c0ea8857055a0bfc20f80aa80531b9411c82d304ba235432a80cd17a60dfc4e7805d0e2600a41488057104e19f40d94029847223545e98ccf0a9e1b94169825d139e017412880291aa6209a014c8d505a619540668bd306fe1bec11c87430dd21a1c34e86bf0d661b6c0f18d9908920162013c6fb0dca2354169823917a619545048a1906fe04841ee8029089a009c4e7825d0d0e1a7435986db011e078a013c0290df6235416985f31412286432a8bd306fe113434e86db0556107c36282390e26009c022402982420f7446a82d30caa2f4c1bf8a190dca094401480c903120a3c4e28a0b093e2c5a064c02905fa23545e9858505a6195450c8a090df60322014c2a504a2235402e85f317a615dc2c282d30caa110409083dd0dca08e44088827198600a42278b068243235402e83150be6200c19486d50d721a0c18682d30caa2f4c37d86e50472009c114812104b90c5618688d50be62f4c2c28a1905a6282432a86fb05fa009c064c2290192201c1558119166e1b62114c8d517a61614169865506fe286450486fb04721a1c34e80a10d7e1b1436d8713028a0aac02181191b39016646a868305a619545e986fb04720f7c02c8713015603ac11442fd91aa0b4c32a8bd306fe286450486fb0dca08e44e7825d05220334343869d0d7e1acc36d81e302430f7c02c871304520bf417f81210e3508a6102891104520482186c8d505a601742f9865517a60dfc50c8a090df61b9411c8415167211341d486870d3a1a6435986db004e04544e7825d0522078a08ac8d505a619542268bd306fe1bec11c81150619028e051820485570b4c11c82ab100e07fc051430d81421c4a08ac41f084a046440340a183ba312c022405d8142017437288d505a609443f88bd30caa28242c2857708821fbc3f58b0509aa045406285410a0e03bc0a683aa822b094444e81370a0e150430140a180ba028437282d3047219cc18687eb0a7a192c13f889d04b204dc02a8114861b0284372827d0f4e0a043ab427d8ce6150c39b41158a7a11ac3158563112102863f481150df62354169864d047228545e986550aee0dfc22080a109ca09f409b81dd12ee22a434e86c500b606240a2830d0232204c638427d822a028429e82d30dca273c13f89bc81432354169865517a60dfc50a81150be61bec11c8ccf0a9e028400d817385f6215a050c8d505a622bc3f388d517a6333c169865508820174372823902e623545e982d30caa11043a1854f06fe285445786fb047204ec273869d0d0e1b6c35f8d99014210e424082fb03620814021827c822b235408a892b0fe109f60518229804a02aa08ac8d505a619542208bd30aee01743728239022a205440d8a0900b620642a084d50a0e04dc0b9c9e704b9045608a81730c9a016c2a0857c82e72354169865508a622bc37d8821104a173c5048a1915661ae436a82d3054a0ce44f582fb0f0603a410286f304fa05cc0ba81b6822b193408a857c816708cc348891a80bb08a427a86e511aa0b4c326823904a20a9405987e5091a24ac3f885370ce6192c13f82590eae01743d383150f21123627a850f11aa0b4c15287eb1526134c38087f117a628242bb87ef0dd608ca114c8d50c9a08a44cc44758c920fa413f8a00889f015412e81371236143426a8836862b18343f88585062901162738044882f11344cb440598320d4445186e311d90fbe1f483eb0a420cd2057c0e301be02bc1b58d2487c7019c1f543a5801a138c1d243e183de037c01143cb97da25ba1e1c7a70fda2a0c4b643c1865e08221dfc3e907ce01c442988c283d701cc0f543b581260f82034c63518720fec082806887470e8c39a40db8796036a1d5c06707d1036e23680da874b15bc2b983b506d90a363f681bf05190e8652f85ee86e3003c136435587d214bc1f542f387361ed2099c4dd09be003a02fc66f0c8e11bc179813300be0fbc32d8c2e8683146c6a5430d8fce11143fa42f58cde0d02144c63518720fec24b8514846714cc53e421f89b2135c1f58d710f7507ae0da815b0d3e0fac136832f16c506d613781b504e5078e03080010e1d06e62e5848911e106d6317890516c505fe0bf815193c60bac0a8417f82fe235c03a82ed07da140c19783c082ff05fc1f3418d89b2113a0bfc3310df9054623c89e311ae056c0a882710c5e220c5b1415193c6) (ReplayFast.packedGroup 6 0x5c414086350fde25d44e384810e760fe437b85d682730a043194131806a046431d40978c6a09fc14087530f4d00d63f8864d00d61f9408c82490cf21cdc2a0805b0fa208dc09883e7043e110401a809682631934124806b0fca18d41978583041204e43f3412d8e7225a43c28283191904663f680b102621e9c14081190be607a43f5825705b218ca08cc1310f4e0a043f68171046e02c412886350c9a092454180c511d21f4417c81190fce04e409684d5028e0824582832f08e2301c28581c109e615bc2de80be828f07244f7836f074904c611b80b104a218d4326827d0fe209244ab813101de1fbc2bd81390fce2c6408c8055079104e63f78a830fe21fb409c857b191a229c4c2841d0f0104e626584810916122414183f512d21aa419e851907ae0f6443a413784fa01b2098c541025a135401441198c6a116c4db8173160a294c68740b18fca01ae03580b081d7071c3ee406b80d62c0c31a8673123e177a054c56f01521872059c327149501ae5818635016219cc0988b03016219cc2f987bd00d60f7438086b509ea1fb43f587e709860f4c22480b30caa1ddc193825481632c0c01b85de813718d4339813080d72c0c31a806b0fce112423587f1013602c408c8771116a154424087ed0fde30e419e89928163026c581863508d600dc077806b0fce11240a3876517da2294253409b960618d423583dd01361fc43a980b10a8200dc03587e709a6195c1f88139011e148c09b816f01d62fc4469416f88920f7408c87770dce03bc3de8237090904664cf87ee81372c0c31a846b006e159458186350c9a0f74035846b006e04640a3809b03e9051e31a846b09aa051c6a482d3051101ae581863507ba13d4299889f00d504e626985330c6a315c53f8199011d01ae1ee805308761f440358adb02721e046ae41398c9a235402e85288217060c0c2821704321d1a035c4f509a601aa059c4c305b21e9c11b8281027e1c4c0b7406b80a601ac05940f997822d7a03cc2cf07120eb202fc7f501f218d402f804d042201e411b810a80f318d402f82f50fca19bc10587e7110215dc03c8211027101e603c87ea8273224c12f40f98fea08443c880f902721fac0bf8b0e827308443c88b0f09ca019403640f984221e44032813901f21394204806d0fc903e63c887eb161e19bc31a80f908de198c27e83e682731f443de80650c6a278409c87eb01f21504062413984221e44272840904221f9409c83e901be2f043aa421180ca00da04fc7ef0fe21fb43d3823f013d05b62e6816d11d1047e26183a312e100d631a863117fa0cbc299803500d6047a095c2110255091e1238ba8851f0ef431a84d30a660d92141c57b0e7e1ddc1414215848a014c445821502660faa10ec34313d9030623c83e308ee278c2328c2f0182087207ac28f01e903f6212871281eb04fc2b4409d81ea03f404e4257827e08dc140825711761b942c7816e85ff18d450242fd8b96212a169c31705a500d626a85330c6a0824582832f006a03841f542d3868634da157c52d17f90ab6143886e838716bc295417d838605ec0be8afd00662fc447642ab871e0aa658e806883d70a640f5409f813e3252152c5790fd50a6e24e8888852301cc4f18659047109d601088e484bb13541ad4259848e0f5211cc29518b108a600783e8844704bc0ff4205806218c45e7861483ff0a7432441b580e60a540ac81b483ef293c36087c90799068619881a083d318d4235411d87f2218c08e407783da01da0f1c01d0c3e07a444841dd80ea0634243802283ab0ae428541d3820a24da0afc00d02bd05ae271857282af05ac26585c703a625740ab873f0e7a25a43a688ce83a71e0c3c289690ea2233a0b5c4cb0b8e05ac33387830f0225a439e8511073e102a0abc15703aa03cc42585c7081615640e9877712d2239c49e82750c71074e3298651019e074c1ba885e83ab171c33489cd0f0a1d4437c41578996171c0ea87850b0e2b840ff81571b4907562e387510e7217dc0fb893c8367135c26c8456834316a4286413d827a0b6443c419f96fe0692083c0cf162d035661283b1187100be01780b9005a309421c83b108c623cc06a8ab8805f00bc486836b09c21c7c60c81c11a9e07cc55b40af81260faa017c0b9005e0dcc5fe88a3015e18ac0168d4b155d02be05c802f17fa0dcc451810307f100be0178bfd020e04141a880af0e3d00be5fe802f07a2041c1a880b90f7102be05c82c511460d8c31f80af004505ce197820918e1055e497874c829b10ac2138425088e1a620a2c30f07f1048650387fc82330f2c3e84115980e147c01140eb8c6e21cc1a2403f80120fea01ec6fb047e214452482fb0f56284407883a714e600ac01f803d0db61c4c4f582af03a61552074c2a9055e031c07440cd892a10c2064c4d909ae0f8a055c02d01fd028e600875a81431c441ac408f8a120c444474061825e252a02cc18d07d9015e61f80710c7901160398bd702aa30fa021c347051100ee5708222805314142838331029a055c0cf8022804f0a6c03989d5171a06841f58871116100962db85ab1b61006e012803b11aa0b4c32a86e504a22284536805b0036009a012c8d505a6017432a86e5031200943d88a0a804b23545e982d30caa0dfc01481dd0df608e434380a10d7e1c4c02182ff008a009400085c88087)))) (q (q (ReplayFast.packedGroup 6 0x11e432e805f00520ef403b83eb015e190408982aa815f0fac31a8355066a0c44292407780d20ef404d802f0aee198423b8009025201dc31a83e5015e2ff406080d3044502be26e834714ae0fd204dc02f00d2002431a809b199e1fd46178477015e0f9c49483bd0656034e1a08d72815f0024017809b199e1fd40348c2f08ee019456d81290fce017c03b87e90906199c3c186e706460b3411b863508e9026e017857700ee01a426985330466141c19883e103de30bc12583e8805f00bc03dc07700520a3c034402f813601ec3f386350a6e1924014809b0a6e1c640148077053a01a40178635001214dc1de80af006601945fe8d0f11f60f8c445836f172102be01882050c5e137410d407b801201dc04d80650fea01ec32887770e5a00a43f787eb0f4e0e6c3de407b813601943fa807b014711143f4409b80122b6c03d87e901361cac3a6894f0fe1026e04d87e700f6002409480770fea2b6c01480690cf2028c48587370e9a0d7c46a87f107ce110419b40a38fd2253c22a87cb05e6209204dc00915b601ec03b80290fd2120c33382190fe101ee3808077005201ec0c5800b053901ee10f806880ef01a403b87010052117c31a80430e8201b203bc04d11a219e43f480770fce085439b4077809a1fd4468800909062b7c1a78781199e0902014c07b00d214ec3fc80090026026c380806d0086134c0be8029072201dc2dd409b8a761cdc31d8678812724a415483ea80f704bc034c7e500d6017c581400980d2017c03580090fc901a600489d080b706fc354404787d20fac195847c807f0eec1d784b68013002402d8635140a00fc023807b0145011e3b7801d003e18d4197831100d20fec1fa85c300e230fc0438556807f011c31a8a050012016c01f80231252024c04d80a397fa159c6a4409b8c6a2814023803f004624a400485c1147e13841958361048a0abc10e88691afe2f0419e83470066021c47684810cce1e0c4b487eb11ee1fb2049c049147e13841b0898c807f011c31a8a0500b6070401f83e707d2028c3178bfd0626353a01fc63500b6011c01f82e70382008404988a30c5e2ff46a7885b0a420c5c23e83fb07ea0a2405784ab0c8d024e31a805b008e00fc17382e10382008450282b7147e1dac06980bb013500fe0e082c3058e18bc5fe8d4f10b60c5c01f40478c6a002402d855d072215842af87db0c622ecc6a482c7008e008c4298a1f14661fd40498103055e0d1c01a87c6820718d4188806d07ea10bc13a40938c6a0f9c1f48311160201b41fd809319b1011e00e8b610379002602d86350e8e00240e081c702061f9c023862f17fa07cc2bb839100461dbc197831107f60fd4034810500e20fa44f18afd063e18d43fa824314b608f40b287ed0eee1fac2618cd483e715b442283611109011e31a805b0e8e28fc31884db008e0eac127404780b607cc16280090382038c011838f07d6002431a805b0e8e07040f982c501c6008c1c7863109b628fc2678067008d07ce004863500b61d1c51f81c100f6012449480228207071c0e0802f0dfe306401983b314f637241608a3e8013016c3a386350012034c31788ff17f9034e51f8d0f0595002602d87470c6a034c00480a3947e01241654009801218bc5fe84a50ae90026069805b0c6a2d841048023020607cc4298a1f14660b0c163862f0012028c1fd41038e8e243c2b78b7f185e18bc27080490675034e08180d304130e4c1c2857081a7016c0818b6101a5040e31a83ed07820992069c6350046034c6a4889b02c21d9c1f540d380b6008c2d687470c5e138426d84d51436034c04dc09b08f9034e13283ec80b718d402d82bd05fe18c451f876b00920d5202dc635140a016a05bc5b50bfd016e12a824d0c6a016c51f84e105760c1c59a857506260c5c1b383e70ede0fac61c83fb01a6127425580931559016e5fe86351a9202dc2b582c900b616cc617865907060f9a05bc2570c6a35245fe82bf00b602dc4f182090066040c44a8d6510a62ac415985708413084c0d288650ae1016e15f86351a92136c1048bfd04aa093404d825f060e016a12fcbfd00ce0eac69282750206092c149409b8fea04643e3809b07562c341f14257860e2cd212ac635048a28fc5028bb31362133c692810304aa2cd412b81c105662d4212bc8dd0ae230445bf42558ad623745bf838507060fb2126c635140a00bc1848b35049a10f41b58d490756136c127424d8c6a30643d28d4911f6136c3978a69085a33aa125c0e305ed01462718050848323544fd423d93f61fa210fc70100d908663c287510f061cb44a785c4810302041f44217940603fa01ec4e317910006471823f007a0004539418d831a13ec652405982a20cc402c421180e6338a105c23d0d0907fe1808ba683f7110418541f598ba0fd2040c3bf00cd01fe3d5808100fe21d20d9c23714210666695876882d71644350411588da008408a83e7070605aa0c2c8d90451060e26185a1076d045e08b824104ed01461258050826b2d8c09a417f8c6a07fa0b9c32109d105be58283e907ce019c038833109b211a20a3c4db176504e60d98c64805700ac3704131880e13fa02dc033093a0fe416f86e307d20fac0fd81a4806b04c408c87ed00b61f443d380350be601ac3f28251028e05bc3f5825705b204e20b7c6350a7a09320a3c7a70fda) (q (ReplayFast.packedGroup 6 0x13240ed8142836318dc04285d507f1020e01981c5010506ae08483e883530e341e741a781a215b20d1c4d31249064e01180b5023d064606880e30241062e05e8120830302d4092417f95fa0d2c1e780330bd60fda06dc119023d024e049897281ab035406d802280230044143819282fb02e4076811e82db08c408c416596c61f0a06bc0dd07f100be421832f16c6210c5c6838f025234bc06b8153005d0576136827102b201e20abc53f029b13644ec41378a7e0564489818d0a1903be1988d1b0a02056c0fb400b805a002c05540cb81de032c019406789be1374033412f8fe20a943f7403b8076089a020c627008104b62bd8156813718dc04d4129882a11f205fc415017d049e20a836c824b10f43f34121886a1f9a08fc4390fcd046668787e68227118c3f3410988ce1f9a082c4330fcd02d605a87e6817302e43f3410388ca1f9a077c49b0fcd03b624987e681c712443f340dd891e1f9a06dc4610fcd035622e87e681a7116c3f340d186d21f9a065c4990fcd03061b587e6817b0d8c3f340b789ba18dc00683470a4902c614281b2815f0c040b6401f803e036a052c671039d028631b85e6813f14fc2f8409d80420d7204dc4dd18a1025e26d815c8107136c04140958c6e0ee202dc76d00b5024e1888c84805f0c3c0174007800e32b2045c00712f501ee003886a80f3001c1514077800e19d2036c0070fe501ae003867a80d3001c1504065800e0a7a031c0070ced0186003854a80bb001c2a2405b800e209a026c0070a9901260038548808f052c6c54041884610a407680408087003c3ce8228805300a45c64037800e2ebc3f94035999e08f2017c0631a4900a6421838f04222f5c43f8b7f1815009e00387ed0fe21fcc12488eb175e21043be81b515a10026003867500f1001e003802900121f444e28027005e0122013c009005e009c28784f50fce001c5f68043090629543c1809700b5009e01780430bba009c01780430ff225e2017c02f005200d43f68037004d00d600387bd005200243e8850f006a1fd409789c4806f14ec1cc402f80121f440038029138a01943fa806b0fca002403282030fe9009e0148037000f01a40038299005218d406e864900e6074400a81a9012a009c1398b6310e2011a003c007052e01340304007805e01b4003805d005200243e88679121609fc452809e80db00243e8823f0322001c02e806515b6010c45288e90fda05c454a400780da001c030406d800e017431a806d00ca04bc0458a450a8e024c3248261001d01b603680090fa20174485827f052e00bc45283c280db00a433c806d009a00ba036c297005d001e00381eb00d1001e00487d10052153c02e804300ee100c3f3848314aa1e0c3c0878512d21c243a8807b00ca1fc404a809703620f5c1ec83d3034606ac0d385c7030227cc39281d9078a029400380a100d9025e2008120812b18d455a8291171901ee31a82990052252a03bc05d13ba00bc2a3406d829a110c213405d80860174553406192f2010a02fcd5703a6320a02ec4f1081e010a029c1330c610136014863500c1010e01487e8805f01943fa806b0fca00a4017403780123682014c05f00d61f9431a80370ce6191c13f8028806f00243e8805f0c6a00dc021806d12ae22945f680ef119601743de40438c6a0344036403780da00243e88635006e22940c883c3018a134c0218c670f7900a6339890b0c6a09f40f4870100121f4402f823f05f6232c01488d5088211b43b2845f012a0cf43f680090fa208fc3f587910f4e130c0b8860b055900be00487d10632117c4e2402987d20f9c1da824e8017049433f400980161fac01780090016013403287f5199e00a44eb805307fe1fba029c0290fd90136017800915b6014c01480770fea013403d87ed0f7a047c3d3407b80161faa03bc00b0052236a029c00b001200bc097813700a602f43f3800915b61fd46678029016d014e0298635176e1ef2029c02f025e1fd40148034805f1f94005806b0fea017c004806515b61b4a005c00b00a61f9c01480090c6a01dc017805f00d611ac3ff87fd196a1ea440084ff025a25c2017c02f0016274a03bc00b0093032c05887f4805f01dc017863500921fd403d832d17fa294c4be863080ef18d42358036805f00bc00f807700f7247431a89570016014c014800900ca0a343f8402f805e01de3fa80498c6a255c035800b00521ff4115802900d61ff400487ff00a61fdc346402f8c6a255c0058a53005e135c4be402f91ae01340298869024e0b9c23d86608017002431a802f001a135c197876f00ee07ac4ab8a9d0a7a0054005804902520e2c46b86310c82142c11a807b013a0c1c279407b805200243de800d017e0424279807d05f212bc3c186f3012e09e2024c1eb00921fd203bc02f065e0fac3b784d70c6a2ecc5e04049805200d43de402f8c6a294c0178029001201246b88bf107d60fa403b801d08ce038c238829b0062073418482c680ef01246b8892900460ac40248d711252008c03b83eb061e2ff431a807b13fa05fa03dc029025e1fd447e81190f7901de024830f1ae2004c1f483eb125200bc5fe8029001218d42c18387080a0354318835d0ba2083427d81ad05390126014863508e500be014802f00922fdc498402f8c6a294a014c07b00d200240178ccf0fea026c2bb866108ee) (ReplayFast.packedGroup 6 0x1d8c46a8a190c421d8437788b50ed21d440dc849f07ba1614424844b04a6217c34a86df00ba021601d85f70b22071202ec70b0c721d8c3958761116a1da43478709027e2b5c0fc8b430c46189433e80d10d4100d601a87f0807b069c57f4035801600f401a80b100c614e418c808503620d2406585e300b902c603480a981ba033201ec7eb0fe2002c03480350f7a00f403180f9016215dc66784db0bb615bc2b68b09037602a207cc035001600f469840db821202aa066c0d303d102460488c36807b127c3de806907ba03a401e806b8c7226043b1872b11aa1d0c32987a71652041a01ec06901a6127c1ee8577199e163c2c6803d08762fb44cb80cd162d00f62ed81a7039e2d2c01e806b01b5037e0058d3081630f7431c89810ec61cac46a87430073194c01c82db081a2c5a01cc61316521eb201ac7eb0c72002c07480390f7a1d8c46a87f10a7202c4031823d006a15dc26d85db0c2e2c242b640b1893e01a41ee809704a61fba04bc5390cae18dc2ed8789012e072c6238afd17e20fe201cc7eb0f7a02c407487a71302113431c8763089623543a1869510be1d8437788b50ed21a3c38486e5027e2b5c0fc86230cfa1644483884b0072122459588f081631ef4074850f0c721d8437788b50f4e02c406f40e980161fd206fc58f0c721d8c46a86210b1a1a7437082250d32217c2bf87610dde22d43b4868f027e063c43c859102d2193c42584250912081a00cc0df1092161431c876311aa194c3b088b5145a1bbc3b487510df61cac206801881bf21242c286390ec6235432980cf0372112c0748849089618e43b088b5145a1bbc3b487510ec61c24395858503b6075c5cf89590bee188c31284c701e2037c352870d15e61b241ac88e104ee09ec3328a7881d318e43b086ef116a1d8c395885f0e0a1b1c11f82fb1516284408b81768033033c2c280f50c4a131426480f101be1aec36b87030e2e116400c81b705ba0bec07487aa813b0bec078809c81eb033c275837b03b62c5a076c23701e228b406fc84b038a0e741ed40d181ea0d6401c848b0855033616d8b15132d007e05a8a1f003d031626185a1017f16441db40bb8242030406d40b988261e5a055c0cb015502b60998a288157034408f80b90065029e090811f171e351202fc34700bd029631b80cd0239027650885d8810303741fa407b8c6e07d2038c5c1039d01ae076803280d32b44036400b80da101c3f2806d0016079a033c23b04150176116861880ab13841b0856c807f02f4092801f823202e4611400b814a01b400f846f00160fa41f38071007e2ac4429805513c20bbc0f28059160a13542b98899024e0f3c06e84b705e2047a02cc927172215ca01fc03f114a002c00386390ec21fc445a85870fdd00fe237801f07ce0c7c1f4800b000e00fc31c87630ec21cac45a8adf090201644eb81ee80b3019c6ab83111a9501562378ab1185e02040e48114807f0f9c0b7833109fa30c200fc0a500da11bc00f803f15860f9c02a8aa509aa1674582833101be008c0f285731132049a02ac3e700aa004c005806919961d8445a8059059a037c5e08bdd066a305c4f080bb00ba06bc3de823702cd016600583e7063e004c034864d156219845af800d06222b4c0b1862d0c6e01740d787bd151a03142408ce707ee02b416f403f801611bc01f8ac307ce0cc402c8c2f114a01aa02cc03f00162b0c5808059114a002c561806b814e12bc56f80cd0c6e120408e405988de0f9c1988b05056a2ff415f87c3034a05fa01fc00b000e11bc561805507ce00fc18f807b0cc20b3411b8b10807f27a407c401f801611bc56180dd1602047a005c00b134211dc5c683190016007c29a89a10b4611dc02c82ed05ca00fc561401f803e0c62029c63704b1007e00589a1003e002c17288a5134211dc02c805313ae0f9c18f84af0f061cb40f7405380162b0c31b826300a500c60928abd023d002e01889e30016169421f815108ee11e4081846f00d604440398203002a02744218b91124e0cd43148187178e021c31680fa813b091450d81c1013a02ac15f80bf024e08220c3c4e11846296444d83671989002e018815108ee11e44f1810308de01b40f9811100e6210c19a800b0fd218e445285a68017091468d800b01390446018846f063100c601886610b2e2ac403a843f158601aa018c11100da2e3410883e7158601d40e1801303e619841c88b5f03d6003418881f103da058c3168637011601740d6818719fa00c40168481035230ca108cac300ea235c33041d58ec61cac16884e880b3268417285b1066201640ea83ec82232e3418c403f84c60ae41f38185124e138c522856d0c6e0e842de8111007d083651f84cf04e108266118c1a803f19c400f400b801602fa102c185004507ce01b887f03e5080e175823883ef079c03641f38efa01b20f7c7eb025e13a20f5c5b90046278c1f480df0cc107a64a2812081a3034409041d98c6e0d320e9c62f09c613841b841d1817a15ca080c125024204044df4119816a073c3db8118839f0304270856c8397137c4d94083834e02f40e5812502420404041417593e605d4266868482eb27cc289851102ea0cfa0decb4b0379073651686670d5a19a20a2cafd0cae18dc0a241c58b9a0bf20dfca2d141e0bf433341a789b617940d341bd95fa149a0d9c4e909de))) (q (q (ReplayFast.packedGroup 6 0x18412e40158fd61fb407487d10c721d8c3b4876111aa1ce445a86ef05aa006c00a82fb047e22d43778a491422238c0788aee805f15dc6678c230c39009600381550296301c102401b806a00e420d8339047e0bec545800103c201fa00bc1130196062a008c251000f01b43de80e9000e004431c876311aa1fc400b87e5005e006c3e887610dde22d40198a2d0b220714025884b039a1fa41cb863703fa15dc2bd84090fde06f43c84017800e00443f88025000e005c01980110c721d8c00d87d10fe223543b086ef116a28b42c8804b009e1fa2019c06d03ee127c3de80e9007e021400387ed0fca0194019403f800e03a43de81f70022019c3f88a8311e2009424080d3070200fa042c0110fe1013e31b80d3009e294c182407d81ba03540c58192804b18e43b1876111aa22d43778a190c4228b42c8802480cb18e40dc87630ec2235445a86ef005e28b42c8884a809f037400880d3014a0fa2025ca19142a2c6c4258a8910bd00960dc80cd10c1000e31c8761116a07fc425870d0d4a1da439c89f3084a03343a887630e1204b4012844d132e031c0ba842900060d62019c8eb0b8e23c407986390ec6235450c8761116a1da439c87510f261a0c1808aef12aa0092017ca190f261a0c42f40258b8e28b4012402d82fa0644019402590be1a5c0424011800e004200ac8d5150a28340c14011815e00440fb80250096259c24b802d0a6218dc269810d010e05141fb8833011e005409180990c022f14070802f0971012e0578531034618dc269839500662aa40cd809516d205e4057853109a6012c2d483331539012e05785310126186a012c5310c6e134c32b8025092e0fe407b8bf1021e14c42698acd0192183a012c7c30a6218dc0d1819b072a195c269804b009e30fc1f483f90952078a008c06d15a21ef43f681f7013e02442f9802501d2019431c8761116a106c31c87610dde22d43b4868f002a039c3d3813d02e207fc5118bc3002201f42fe8790804b07dc05780250161027e3f6809f014e07dc05780b115a2015c06880bf8f4e02fc3f740d189aa308c0b0409f83ee027c058c4130f21027e0578ad1004b14fc01280b108da11c4197809e80bb104c02e40a7814e01b2064c4711121029e3de80a701d102460fb8091015e134c29880c901ba18dc4b380d701a61b8c08f40c98c6e0fc42ea80d6812301b40488ad0814f18e43b1801b0fa102460fb80af01a60fa406e80a7019204840688057171e11fc04883f6814f034c06e80a6804b00940ab830481a316dc06c860e8193034c06e8305014d03160848022817f066431c409f8a7e16dc04f814d12f902c6064876f13bd02be00b806c805f181425b400b801600ba03bc00b0251009e00580268013002c004406b801616fa034c00b06a5019e005807680c7002c031405d80161e82020c00b0fc500fe0698120802f005c3f5402b8c7223c44c087630832108200bc0170056299c00b87bd00161fd401f86390ec6235450a87e8807f18e43b188d509861cac01d87610dde22d43b48739018900f60898599007d005e015801711b6005c034803d0c721d8445a8763093e0f7402080d30f7a006c12987d10fde05f400f811f024a120407180c10cd600cc5fe80ea808318e43b088b50ed21ce426185a10ec61cac46a803b0dde1ef431080be807b00ac3f6403b8b1e194c0ed84ea807318e43b088b50ed21ce43b1803905ae105a01cc8d505aa130c2d083b7006b0bec5a34017801600ac3e780690016127c41884c30c721d8445a87690e721ccc01c85a10ec6005c41d8abf11d600d447840178152002c2f9854f1062130c31c8761116a1da439c85a10e661bbc3b186e50e56005c44b84ed16860df42c886890d4a1d14033803a802f002c2f9854f0e121cac41884c30276164434d86a5007a1afc2128017064a0dec3898a7500820ddc274403d8016050409d872b1062130c34486a50e8a10942c9871302e6019a01dc1df0b2500e600588310c721d8445a87690e7216843b18ce511e219a401ac0f30d4a2bbc11b89f301f900ae01a87bd00d201740748039031202bc015803b102a18e43b187690ec2235400d8751116a286450a87d916360f1c5da803d130225342288696807701a43de803500ba03a401c818907ba161442486390ec61da43b088d50ea222d43778a190ca60b6c0358613007501ae50c8585031201aa015c3dd19da002c2f98ccd0312212431c802b08a21d8c3b4876108a623543a888b5143200ee34e885f0dc200ec2fd84a3037d01ae64083db0bf617342e5803b02d61b72015c00b0be633340c488490c721d8c3b487610e5623543a888b50dde286466b80f5020e18941bc83db0bf617342e5803b01e200aa01cc06b007233b201ec5770b122184073803c807301ac3de803501d218e43b188d514321cac02e806907ba161401c884880d703a4034805d006a1ef41ee87eb093e161403540af8162017601a87bd00ba02bc67688490c72033422687630ed21d8446a8751116a1bbc50c885f01d902be06f805d80ba1faa042c1cd0bf1017602e8189006a03a406687bd0c721d8c46a8a190c421d8437788b50ed21d442c2885f0dbe021202ec0e9006a1ef4034805d006a03a406687bd0c721d8c46a8a190c421d8437788b503721ebc34a87c5015e03c435040cd8b12112c4c0405d8c72) (ReplayFast.packedGroup 6 0x12d2006cccf0012299431c89810ec61104395803515a9002e0008005006621b2002cad1001a002c4eb8ccf000a0024532801d104632a4015400d95a2002c4eb8ccf000a002453280a90012007402d400b80160024209806880172b4400080050066003403a8a1f0216006422083e907ce002c27180510392298401880fe801b000400680a300330014004807914ca00040198981132e15dc1668083140603fc2f48062801b00cc01e801f00be069403880ab03820312005c07d0046070402c400595a2002c0028963104a20840968822800b1fac0068009001600a44c084410c721d8c46a8653019e1cac1ee8189000a112c00c400591aa194c16684410002062401980ab000a06940e384c1115615d402381050175002e00680090016275c3f58037003b260431c844103a9001646a8653019e1cac275803b06f601bc343800502361c4a005c00d03120024000800b199600dc3b1872b11aa194c3f58981089a112c220801985a20222006c25b0fe20034007c009006d003600687ed0002333c0338001199e18e43b088b50ed21ce43b18577001200cc3c887eb0836163c2618019076e030c2268023132e0b3420887e9187e00940208001006600bc042862b042e0724007832b06c201544af831c8033122c181866a801b333c3f88001001200cc0168067007a007c02f8023058a013c08480e4801700cc033803d003e017c01181a501b500260748001001200745688009001a00040198049008a0fa41f58c3f088211b403580650bd2002c02c812e80171df44c04009944a002400580388013000400c80090efa18e43b188d5009218dc1f4807b03f500e60248001009a00e4030c113021201940138022809b00340048019009a01241f483eb016e044c19a4019944a0064006800100ee012400583e907d61df40308109088201fc4c0857700e5006600688da8023004400c4007815a001a044c0110365021e09b8006810b0834003408383a6001a040c15d000d002e0058006808f011c00340438086001a03fc18d000d01f60c2800680f7051c0034077836a001a022c045000d003e007800680eb160400340738bc2001a038c8dd000d01be008814280d7166c0034067832a001a032cd1b000d018e045800680bf2dfc00340579702001a027c075000d01260398006808309ac003403f84da001a019c245000d00c61348006805f099c003402782b6001a00ac159000d0036000800d002a0076568800700e6210c02b83310561005600a800d000e002c5124015800e0004122800d002a00bc2698531127200cc5668973007e054c01380d51a060074018818102d900ce00385950b6e0b8c05a806f048e211a017c0070002091400680150efa18e43b088b5005e009c01986690b8204c426a816100f900ce3be800105f21fb405f8007048a007c451807c805f00340318a25000e0004122801500e6210c5c680ef021216da00ac007052a056409c8032801b03a45688007002a1df431c876311aa003400080730072001c1228441180e0c2c170859b0a3a07040a780ff042e010c18d8088804f001c0698b8c803b001c122801f004d0036512800d002a001c039800107d2210c1c780771a360cd400e815e801b2894003801500c601cc0038001048a0fa41f5810902262e4419a8d1b004618c400684f90a3a18dc02486c0802b00540038001048a0114568402d800e09140ca801f01aa009e092802d017a067a00aca250013001c000824500110006000877d000200dc568800700e606d401380150fe207dc5c68843187e0024236831f047201ec1f787eb09022b2c3f74027914a00540134029851601a200ac8a5000207dc3be803701d22b440038045036a01cc5c688430c5a2d8c61f831107ea08bc11c8481092e12ac254802f13ed002601480068003000402086390ec2005431b82a68003013c31c800100be1fc2000c015001200040328a24809f002400a8531000e134c05081d8807f018c1074001800e002400a86390ec21bbc45a8763007e0ff404688a51aba295424580010fa100fe345804f007e002400a84370882001c5c683fc809f001c004804f00ce28ca027c007002a0024027804b065e059201fc007002a0024298803f0442008c033c0750355019600386370142020202fc2010fa1014e1fe80068097001c27b81dd018a0fb201ac3e7063e292c05c4009801200d44ca8ccf0e561fbc3f580b30fc900d60048ccf1302001c220801500a62e341f4804300be02b2004c06700ca18e43b188d5006a0fcc22084490096001c5c683e900120f9a033cad1000e00542ed806500e2019c2c08a1f00d5019e45285f30a9e18e43b088b5119a019a038c0070c6e176c26d8539012e249417481cb012a018c30c8b63001e06740cb826e80cf18e43b088b50dde005428780670fad01ae003863709b6014c2b781350256026a032c01500ca18e43b188d507e601c40358441000e18dc26d80530c6204d4060810080e318e43b088b5002a001c31b84db00a604d40388d5c80cb019400a4067847e0272032c0070c6e176c26d8a45026a026c04a80c10a7204ac446404b80961f4a027c4db0042044c041404b8402200201fc00709a624e201ccb8d000d00d605183f2806731ac003401580661fb400388a5002a1f4411f8d390f4e1aac42a4033914a009a00dc0070b02)) (q (ReplayFast.packedGroup 3 0x162c00181890035000600687e5000a13540048001006600440e3801300be0204501804f1465004e26a859f03a1004600080ab088226042bb80050012005c03087870095002e005800d87ba2b42005c005001200043f2800b00f200340f380750c790036010802700ad002e00a853f010e06842db804f00c90016002800780120172002c00912ce0014005800c800b062400383dd000a143c00480370fd600443f840078012259c0058ccf0012004c53286390ec6235432982cd000a00040198079000e00fa009c0050012000401981e7002614e431b865700ea010c012817b09be072c4998149035a2bf460386070c12) (ReplayFast.packedGroup 1 0x1b4003800f000a0024029800b00021fb43f7812d0fe10006568800100161fc431c8761116a2a34244848b09061da43a8876311aa001454187e90fda))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2442263 : (runProg 6 (evenMask 217) (s2442263,get4 s2442263 0) p2442263).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h32 h44 h52 h58 h59 h61 h63 h64 h91 h96 h100 h105 h107 h122 h125 h127
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u36 := (R (R (R Z4090 u32 32) u96 96) u100 100)
  have good : Claims4 f s2442263 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4119,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1126 7),(R u44 (R u36 Z2234 36) 44),Z2891⟩,⟨(R u27 Z480 27),(R u27 Z1377 27),Z2382,Z3319⟩,⟨(R u71 Z727 71),(R u63 (R u27 Z1552 27) 63),Z2583,Z3598⟩,⟨(R (R Z945 u67 67) u91 91),(R u70 Z1935 70),Z2760,Z3882⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4147,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1170,Z2289,Z2911⟩,⟨Z580,(R (R Z1424 u91 91) u96 96),(R u44 Z2436 44),Z3382⟩,⟨(R u1 Z811 1),(R u36 Z1696 36),Z2629,Z3756⟩,⟨Z987,(R u7 Z1974 7),Z2786,Z4030⟩⟩,⟨⟨(R u1 Z385 1),(R u57 (R u27 Z1231 27) 57),Z2329,Z3096⟩,⟨(R Z631 u69 69),Z1471,Z2488,Z3488⟩,⟨Z863,(R u36 Z1752 36),Z2688,Z3806⟩,⟨Z1039,(R u36 Z2017 36),Z2806,Z4054⟩⟩,⟨⟨(R Z443 u2 2),Z1298,Z2359,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u70 Z677 70),Z1512,(R u121 Z2531 121),Z3550⟩,⟨(R Z895 u66 66),Z1884,Z2730,Z3858⟩,⟨(R u70 Z1086 70),(R u44 Z2130 44),Z2838,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4133,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1139 71),(R u44 (R u36 Z2238 36) 44),Z2895⟩,⟨(R u107 Z513 107),(R u27 Z1384 27),(R u63 Z2396 63),Z3328⟩,⟨Z739,(R (R (R Z1585 u91 91) u96 96) u127 127),(R Z2591 u122 122),Z3620⟩,⟨Z951,(R u70 Z1944 70),Z2767,Z3886⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4151,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1190,(R Z2301 u61 61),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R Z601 u5 5),(R Z1450 u61 61),Z2463,Z3388⟩,⟨(R u65 Z828 65),Z1710,Z2643,Z3775⟩,⟨Z993,(R u71 Z1988 71),Z2791,Z4037⟩⟩,⟨⟨(R u65 Z399 65),(R u121 Z1252 121),Z2335,(R (R Z3102 u108 108) u122 122)⟩,⟨(R u6 Z642 6),(R Z1479 u125 125),(R u57 Z2497 57),Z3501⟩,⟨Z872,(R u107 Z1789 107),(R Z2697 u100 100),Z3824⟩,⟨Z1048,Z2045,Z2813,Z4058⟩⟩,⟨⟨Z453,Z1312,Z2363,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨(R u7 Z697 7),Z1517,(R (R Z2562 u52 52) u58 58),Z3568⟩,⟨(R u27 Z900 27),Z1892,Z2742,Z3862⟩,⟨(R u70 Z1095 70),(R (R (R Z2166 u105 105) u108 108) u122 122),(R Z2853 u127 127),(R (R Z4094 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z4137,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u71 Z1148 71),(R u44 Z2242 44),Z2902⟩,⟨Z554,Z1391,Z2410,Z3339⟩,⟨(R (R Z786 u72 72) u96 96),(R u65 Z1670 65),(R (R Z2615 u52 52) u59 59),Z3670⟩,⟨(R Z975 u52 52),(R u70 Z1950 70),Z2776,(R (R Z4019 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4156,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1210 u72 72) u96 96),Z2311,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩,⟨Z612,Z1455,Z2471,Z3415⟩,⟨(R u65 Z835 65),Z1736,Z2674,Z3783⟩,⟨Z1003,(R u71 Z1997 71),Z2796,Z4042⟩⟩,⟨⟨(R u65 Z411 65),Z1269,Z2343,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u70 Z661 70),Z1487,(R u57 Z2505 57),Z3512⟩,⟨Z878,(R u44 (R u36 Z1804 36) 44),Z2704,Z3829⟩,⟨(R u6 Z1063 6),(R (R Z2063 u72 72) u100 100),(R u63 Z2820 63),(R (R Z4077 u32 32) u96 96)⟩⟩,⟨⟨Z460,(R Z1320 u122 122),Z2368,Z3304⟩,⟨(R u7 Z704 7),(R Z1529 u96 96),Z2568,Z3574⟩,⟨(R u27 Z907 27),(R Z1902 u69 69),(R Z2750 u125 125),Z3873⟩,⟨(R u70 Z1102 70),(R u107 Z2214 107),(R Z2858 u127 127),(R (R Z4098 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z4142,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1155 71),Z2278,Z2907⟩,⟨(R Z575 u108 108),Z1417,(R u107 Z2419 107),Z3375⟩,⟨(R u1 Z798 1),(R u65 Z1682 65),(R Z2620 u59 59),Z3735⟩,⟨Z979,(R u7 Z1962 7),Z2782,Z4026⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4162,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1223 57),(R (R Z2325 u105 105) u125 125),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨Z622,Z1462,(R Z2484 u108 108),Z3441⟩,⟨Z847,(R Z1744 u66 66),Z2680,Z3789⟩,⟨Z1032,(R u71 Z2003 71),Z2802,Z4046⟩⟩,⟨⟨Z431,(R Z1292 u58 58),Z2351,Z3200⟩,⟨(R u70 Z670 70),Z1499,(R u121 Z2523 121),Z3521⟩,⟨Z886,(R Z1875 u5 5),(R Z2722 u61 61),Z3837⟩,⟨(R u6 Z1073 6),(R u57 Z2083 57),Z2829,Z4083⟩⟩,⟨⟨(R Z469 u66 66),(R (R u27 Z1345 27) u59 59),Z2374,(R (R Z3314 u96 96) u127 127)⟩,⟨(R u71 Z720 71),Z1534,Z2574,Z3589⟩,⟨Z925,(R u6 Z1920 6),Z2754,Z3877⟩,⟨(R u7 Z1118 7),(R (R u107 (R Z2219 u105 105) 107) u108 108),(R (R Z2884 u52 52) u64 64),Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4120,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1127 7),(R u44 Z2235 44),Z2892⟩,⟨(R (R Z496 u3 3) u43 43),(R u27 Z1378 27),(R u63 Z2385 63),Z3320⟩,⟨(R u71 Z729 71),(R u63 (R u27 Z1553 27) 63),Z2586,Z3599⟩,⟨(R (R Z948 u67 67) u91 91),(R u70 Z1938 70),Z2761,Z3883⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4148,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R (R Z1184 u8 8) u32 32),(R Z2297 u61 61),(R u57 Z2926 57)⟩,⟨Z590,(R (R Z1426 u91 91) u96 96),Z2437,Z3384⟩,⟨(R u65 Z821 65),Z1701,Z2639,Z3757⟩,⟨Z988,(R u7 Z1976 7),Z2787,Z4032⟩⟩,⟨⟨(R u1 Z386 1),(R u57 Z1234 57),Z2331,(R (R Z3099 u108 108) u122 122)⟩,⟨Z633,(R Z1476 u125 125),(R u57 Z2490 57),Z3491⟩,⟨(R Z866 u2 2),(R u107 Z1783 107),Z2691,Z3816⟩,⟨Z1041,(R u36 Z2023 36),Z2807,Z4055⟩⟩,⟨⟨Z448,Z1301,Z2360,(R Z3210 u122 122)⟩,⟨(R u70 Z679 70),Z1513,(R u121 Z2532 121),Z3563⟩,⟨(R Z896 u66 66),Z1886,Z2733,Z3859⟩,⟨(R u70 Z1089 70),(R Z2142 u58 58),Z2839,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4134,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1142 71),(R u44 Z2239 44),Z2896⟩,⟨(R (R Z521 u67 67) u91 91),(R u27 Z1385 27),(R u63 Z2398 63),Z3331⟩,⟨Z769,(R (R Z1586 u91 91) u127 127),(R Z2592 u122 122),Z3661⟩,⟨Z952,(R u70 Z1946 70),Z2768,Z4015⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4153,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1193,(R Z2302 u61 61),(R u121 Z2936 121)⟩,⟨(R Z602 u5 5),(R Z1451 u61 61),Z2464,Z3390⟩,⟨(R u65 Z830 65),Z1724,Z2644,Z3776⟩,⟨Z998,(R u71 Z1991 71),Z2792,Z4039⟩⟩,⟨⟨(R u65 Z402 65),(R u121 Z1260 121),Z2337,(R (R Z3104 u108 108) u122 122)⟩,⟨(R u6 Z650 6),(R Z1480 u125 125),(R u57 Z2499 57),Z3508⟩,⟨Z873,(R (R Z1795 u67 67) u100 100),(R Z2698 u100 100),Z3826⟩,⟨(R Z1051 u69 69),Z2051,(R u63 Z2814 63),Z4059⟩⟩,⟨⟨Z454,(R Z1317 u122 122),Z2365,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨(R u7 Z700 7),Z1525,(R (R Z2563 u52 52) u58 58),Z3569⟩,⟨Z902,Z1895,Z2745,Z3864⟩,⟨(R u70 Z1097 70),(R (R (R Z2167 u105 105) u108 108) u122 122),(R Z2854 u127 127),(R (R Z4095 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z4138,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,(R u71 Z1150 71),(R u44 (R u36 Z2243 36) 44),Z2903⟩,⟨Z556,Z1395,Z2412,Z3341⟩,⟨(R (R Z789 u72 72) u96 96),(R u65 Z1673 65),(R (R Z2616 u52 52) u59 59),Z3703⟩,⟨(R Z976 u52 52),(R u70 Z1951 70),Z2777,Z4021⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4158,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R (R Z1213 u72 72) u96 96),Z2317,(R u121 Z3027 121)⟩,⟨Z613,Z1456,Z2477,Z3417⟩,⟨(R u65 Z837 65),(R (R Z1741 u66 66) u100 100),Z2675,Z3784⟩,⟨Z1004,(R u71 Z1999 71),Z2797,Z4043⟩⟩,⟨⟨(R Z417 u105 105),Z1274,Z2345,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u70 Z664 70),Z1488,(R u121 Z2516 121),Z3515⟩,⟨Z880,(R u44 (R u36 Z1810 36) 44),Z2707,Z3830⟩,⟨(R u6 Z1065 6),(R u57 Z2070 57),(R u63 Z2821 63),Z4079⟩⟩,⟨⟨Z463,(R Z1321 u122 122),Z2369,Z3307⟩,⟨(R u7 Z706 7),(R Z1530 u96 96),Z2570,Z3575⟩,⟨(R u27 Z913 27),(R u6 Z1909 6),(R Z2751 u125 125),Z3874⟩,⟨(R u70 Z1103 70),(R u107 Z2215 107),Z2859,(R (R Z4099 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4143,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1156 71),Z2280,Z2908⟩,⟨(R Z577 u108 108),Z1421,(R u107 Z2421 107),Z3376⟩,⟨(R u1 Z800 1),(R u65 Z1685 65),Z2623,Z3743⟩,⟨Z981,(R u7 Z1967 7),Z2783,Z4027⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4163,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u57 Z1225 57),(R Z2326 u125 125),Z3083⟩,⟨Z625,Z1465,Z2485,Z3443⟩,⟨Z854,(R (R Z1745 u66 66) u100 100),Z2682,Z3792⟩,⟨Z1034,(R u71 Z2004 71),Z2803,Z4049⟩⟩,⟨⟨Z433,(R Z1293 u58 58),Z2356,(R (R Z3205 u122 122) u125 125)⟩,⟨(R u70 Z673 70),Z1500,(R u121 Z2525 121),Z3524⟩,⟨Z889,Z1879,(R Z2726 u61 61),Z3839⟩,⟨(R u6 Z1074 6),(R Z2086 u43 43),Z2833,Z4084⟩⟩,⟨⟨(R Z472 u66 66),(R (R u27 Z1346 27) u59 59),Z2377,(R (R Z3315 u96 96) u127 127)⟩,⟨(R u71 Z721 71),(R u63 (R u27 Z1547 27) 63),Z2577,Z3591⟩,⟨Z928,(R u6 Z1923 6),Z2755,Z3879⟩,⟨(R u7 Z1120 7),(R (R u107 (R Z2220 u105 105) 107) u108 108),(R (R Z2885 u52 52) u64 64),Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4121,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1129 7),(R u44 Z2236 44),Z2893⟩,⟨(R u107 Z504 107),(R u27 Z1379 27),(R u63 Z2390 63),Z3321⟩,⟨(R u71 Z730 71),(R (R (R Z1582 u91 91) u96 96) u127 127),(R Z2588 u122 122),Z3602⟩,⟨(R (R Z949 u67 67) u91 91),(R u70 Z1940 70),Z2764,Z3884⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4149,(R u7 Z295 7),(R u7 Z295 7)⟩,(R (R Z1187 u8 8) u32 32),(R Z2299 u61 61),(R u57 Z2927 57)⟩,⟨Z596,Z1428,(R u44 Z2440 44),Z3385⟩,⟨(R u65 Z824 65),(R u36 Z1705 36),Z2641,Z3762⟩,⟨Z990,(R u7 Z1977 7),Z2788,Z4034⟩⟩,⟨⟨Z391,(R u121 Z1249 121),Z2332,(R Z3100 u122 122)⟩,⟨(R u6 Z638 6),(R Z1477 u125 125),(R u57 Z2493 57),Z3495⟩,⟨(R Z868 u2 2),Z1784,(R Z2694 u100 100),Z3817⟩,⟨Z1043,Z2025,(R u63 Z2808 63),Z4056⟩⟩,⟨⟨Z450,Z1307,Z2361,(R u63 Z3231 63)⟩,⟨Z682,Z1514,Z2541,Z3564⟩,⟨(R Z897 u66 66),Z1889,Z2736,Z3860⟩,⟨(R u70 Z1091 70),Z2161,Z2844,(R (R Z4091 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4135,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1144 71),(R u44 (R u36 Z2240 36) 44),Z2897⟩,⟨Z527,Z1389,(R Z2404 u43 43),Z3333⟩,⟨Z772,(R u1 Z1647 1),(R Z2593 u122 122),Z3663⟩,⟨Z953,(R u70 Z1947 70),Z2770,Z4016⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4154,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1196,Z2304,(R u121 Z2938 121)⟩,⟨Z609,(R Z1453 u61 61),Z2465,Z3408⟩,⟨(R u65 Z832 65),Z1725,Z2645,Z3778⟩,⟨Z1000,(R u71 Z1993 71),Z2793,Z4040⟩⟩,⟨⟨(R u65 Z405 65),(R u121 Z1261 121),Z2339,Z3158⟩,⟨(R u6 Z651 6),Z1481,(R u57 Z2502 57),Z3509⟩,⟨Z875,(R u36 Z1800 36),(R Z2699 u100 100),Z3827⟩,⟨(R Z1053 u69 69),(R (R Z2059 u72 72) u100 100),(R u63 Z2815 63),Z4060⟩⟩,⟨⟨Z457,(R Z1318 u122 122),Z2366,Z3301⟩,⟨(R u7 Z701 7),Z1526,(R (R Z2565 u52 52) u58 58),Z3570⟩,⟨(R u27 Z903 27),(R Z1900 u69 69),(R Z2747 u125 125),Z3866⟩,⟨(R u70 Z1099 70),(R (R Z2168 u105 105) u122 122),(R Z2856 u127 127),(R (R Z4096 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z4140,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,(R u71 Z1152 71),Z2276,Z2904⟩,⟨Z559,Z1415,(R u107 Z2413 107),Z3372⟩,⟨(R (R Z790 u72 72) u96 96),(R u65 Z1676 65),(R (R Z2618 u52 52) u59 59),Z3710⟩,⟨(R Z977 u52 52),Z1952,Z2780,Z4024⟩⟩,⟨⟨⟨Z368,Z4159,Z368,Z368⟩,Z1216,(R (R Z2323 u105 105) u125 125),(R u121 (R u107 Z3028 107) 121)⟩,⟨Z616,Z1457,(R Z2482 u108 108),Z3424⟩,⟨Z840,(R (R Z1742 u66 66) u100 100),Z2677,Z3786⟩,⟨(R Z1025 u5 5),(R u71 Z2000 71),Z2800,Z4044⟩⟩,⟨⟨Z421,Z1277,Z2346,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u70 Z667 70),Z1490,(R u121 Z2519 121),Z3517⟩,⟨Z882,Z1852,Z2713,Z3833⟩,⟨(R u6 Z1067 6),(R u57 Z2072 57),(R u63 Z2823 63),Z4081⟩⟩,⟨⟨Z466,(R u27 Z1327 27),Z2371,(R (R Z3312 u96 96) u127 127)⟩,⟨(R u71 Z714 71),(R Z1531 u96 96),Z2571,Z3577⟩,⟨(R u27 Z916 27),(R u6 Z1914 6),(R Z2752 u125 125),Z3875⟩,⟨Z1105,(R (R u107 (R Z2217 u105 105) 107) u108 108),(R (R Z2880 u52 52) u64 64),(R (R Z4100 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4144,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1158,Z2281,Z2909⟩,⟨(R Z578 u108 108),(R (R Z1422 u91 91) u96 96),(R Z2432 u127 127),Z3378⟩,⟨(R u1 Z802 1),(R Z1687 u105 105),Z2625,Z3746⟩,⟨Z982,(R u7 Z1968 7),Z2784,Z4028⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4165,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1226 57),(R (R Z2327 u105 105) u125 125),Z3085⟩,⟨(R Z627 u69 69),Z1466,(R Z2486 u108 108),Z3445⟩,⟨Z856,Z1746,Z2684,Z3803⟩,⟨Z1035,Z2005,Z2804,(R (R Z4050 u32 32) u96 96)⟩⟩,⟨⟨Z437,(R Z1294 u58 58),Z2357,(R (R Z3206 u122 122) u125 125)⟩,⟨(R u70 Z674 70),(R Z1502 u32 32),(R u121 Z2528 121),Z3545⟩,⟨(R Z892 u66 66),Z1880,Z2727,Z3841⟩,⟨(R u6 Z1076 6),Z2117,Z2835,Z4085⟩⟩,⟨⟨Z474,(R (R u27 Z1348 27) u59 59),Z2379,Z3317⟩,⟨(R u71 Z723 71),(R u63 Z1549 63),Z2579,Z3593⟩,⟨Z931,(R u6 Z1924 6),Z2756,Z3880⟩,⟨(R u7 Z1122 7),(R (R u107 Z2221 107) u108 108),Z2887,Z4117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4132,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u7 Z1130 7),(R u44 (R u36 Z2237 36) 44),Z2894⟩,⟨(R u107 Z507 107),(R u27 Z1383 27),(R u63 Z2392 63),Z3327⟩,⟨(R u71 Z732 71),(R (R (R Z1583 u91 91) u96 96) u127 127),(R Z2589 u122 122),Z3613⟩,⟨(R (R Z950 u67 67) u91 91),(R u70 Z1941 70),Z2765,Z3885⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4150,(R u7 Z296 7),(R u7 Z296 7)⟩,(R (R Z1189 u8 8) u32 32),(R Z2300 u61 61),(R u57 Z2928 57)⟩,⟨Z599,Z1431,(R Z2459 u64 64),Z3386⟩,⟨(R u65 Z826 65),(R u36 Z1707 36),Z2642,Z3763⟩,⟨Z992,(R u7 Z1978 7),Z2790,(R (R Z4035 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z396 65),(R u121 Z1251 121),Z2333,(R (R Z3101 u108 108) u122 122)⟩,⟨(R u6 Z641 6),(R Z1478 u125 125),(R u57 Z2496 57),Z3500⟩,⟨(R Z870 u2 2),(R u107 Z1786 107),(R Z2696 u100 100),Z3823⟩,⟨Z1045,(R u36 Z2028 36),(R u63 Z2811 63),Z4057⟩⟩,⟨⟨Z451,Z1309,Z2362,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨Z686,Z1516,Z2548,Z3566⟩,⟨Z898,Z1890,Z2739,Z3861⟩,⟨(R u70 Z1093 70),(R (R (R Z2164 u105 105) u108 108) u122 122),Z2845,(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4136,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u71 Z1146 71),(R u44 (R u36 Z2241 36) 44),Z2899⟩,⟨(R u44 Z543 44),Z1390,(R u107 Z2409 107),Z3335⟩,⟨Z778,(R u1 Z1653 1),Z2594,Z3665⟩,⟨(R Z973 u52 52),(R u70 Z1949 70),Z2771,Z4018⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4155,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1202,Z2306,(R u121 Z2943 121)⟩,⟨Z610,(R Z1454 u61 61),Z2469,Z3412⟩,⟨(R u65 Z834 65),Z1727,Z2646,Z3780⟩,⟨Z1001,(R u71 Z1994 71),Z2794,Z4041⟩⟩,⟨⟨(R u65 Z408 65),(R Z1263 u91 91),Z2341,Z3178⟩,⟨(R u6 Z653 6),Z1486,(R u57 Z2503 57),Z3510⟩,⟨Z876,(R u36 Z1803 36),Z2700,Z3828⟩,⟨Z1057,(R (R Z2060 u72 72) u100 100),(R u63 Z2817 63),Z4061⟩⟩,⟨⟨Z459,(R Z1319 u122 122),Z2367,Z3302⟩,⟨(R u7 Z703 7),(R Z1528 u96 96),(R (R Z2567 u52 52) u58 58),Z3572⟩,⟨Z905,(R Z1901 u69 69),(R Z2748 u125 125),Z3868⟩,⟨(R u70 Z1100 70),(R (R Z2169 u108 108) u122 122),(R Z2857 u127 127),(R (R Z4097 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z4141,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1153 71),Z2277,Z2906⟩,⟨Z565,Z1416,(R u107 Z2415 107),Z3373⟩,⟨(R u1 Z795 1),(R u65 Z1679 65),(R (R Z2619 u52 52) u59 59),Z3733⟩,⟨Z978,Z1958,Z2781,Z4025⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4160,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 (R u27 Z1220 27) 57),(R Z2324 u105 105),(R u121 (R u107 Z3039 107) 121)⟩,⟨Z619,Z1460,(R Z2483 u108 108),Z3425⟩,⟨Z845,(R (R Z1743 u66 66) u100 100),Z2678,Z3787⟩,⟨(R Z1027 u5 5),(R u71 Z2002 71),Z2801,Z4045⟩⟩,⟨⟨Z424,(R Z1291 u58 58),Z2348,Z3198⟩,⟨(R u70 Z668 70),Z1491,(R u121 Z2522 121),Z3519⟩,⟨Z884,(R Z1874 u5 5),(R Z2721 u61 61),Z3835⟩,⟨(R u6 Z1071 6),(R u57 Z2081 57),(R u63 Z2824 63),Z4082⟩⟩,⟨⟨(R Z468 u66 66),(R (R u27 Z1344 27) u59 59),Z2372,(R (R Z3313 u96 96) u127 127)⟩,⟨(R u71 Z717 71),(R Z1533 u96 96),Z2573,Z3579⟩,⟨(R Z921 u3 3),(R u6 Z1915 6),Z2753,Z3876⟩,⟨(R u7 Z1116 7),(R (R u107 (R Z2218 u105 105) 107) u108 108),(R (R Z2881 u52 52) u64 64),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4145,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1163,Z2283,Z2910⟩,⟨(R Z579 u108 108),(R (R Z1423 u91 91) u96 96),Z2435,Z3380⟩,⟨(R u1 Z804 1),Z1693,Z2626,Z3749⟩,⟨Z986,(R u7 Z1971 7),Z2785,Z4029⟩⟩,⟨⟨(R u1 Z383 1),(R u57 (R u27 Z1229 27) 57),(R (R Z2328 u105 105) u125 125),Z3087⟩,⟨(R Z628 u69 69),Z1468,(R Z2487 u108 108),Z3446⟩,⟨Z860,(R u36 Z1749 36),Z2686,Z3805⟩,⟨Z1037,Z2011,Z2805,Z4052⟩⟩,⟨⟨Z440,Z1297,Z2358,(R (R Z3207 u122 122) u125 125)⟩,⟨(R u70 Z676 70),(R Z1505 u32 32),(R u121 Z2529 121),Z3546⟩,⟨(R Z894 u66 66),Z1883,Z2729,Z3854⟩,⟨(R u6 Z1077 6),Z2124,Z2836,Z4086⟩⟩,⟨⟨(R u27 Z477 27),Z1375,Z2381,Z3318⟩,⟨(R u71 Z726 71),(R u63 Z1550 63),Z2580,Z3596⟩,⟨Z937,(R u6 Z1925 6),Z2758,Z3881⟩,⟨(R u7 Z1124 7),(R u107 (R Z2222 u105 105) 107),Z2890,Z4118⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2442263 ok2442263)
