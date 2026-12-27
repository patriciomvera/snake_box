import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2458782 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1941713) (lf 155653) (lf 155653)) (node (lf 2886000675) (lf 3473789) (lf 2886000675) (lf 2886000675)) (lf 69823216705583) (lf 119311307448473)) (node (node (lf 385055) (lf 3482023) (lf 385055) (lf 385055)) (node (lf 6789194545579406164104) (lf 14630838362) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8412670170696942895236) (lf 105785658228184424664121374)) (node (node (lf 117110136348821) (lf 3309867) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040583343) (lf 136350717116456) (lf 16040583343) (lf 16040583343)) (lf 129207314800843) (lf 15504007363)) (node (node (lf 1286173) (lf 3408215) (lf 1286173) (lf 1286173)) (node (lf 101716906541208) (lf 139653412798566) (lf 101716906541208) (lf 101716906541208)) (lf 5839151123) (lf 13355938164705535475786))) (node (node (node (lf 873787397950718084) (lf 3080313) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528088969251) (lf 1089553) (lf 55528088969251) (lf 55528088969251)) (lf 1441185969645944864) (lf 1558297154224209946)) (node (node (lf 401425) (lf 3244303) (lf 401425) (lf 401425)) (node (lf 129205167022243) (lf 11275477032) (lf 129205167022243) (lf 129205167022243)) (lf 118210990497987) (lf 140202699579551)) (node (node (lf 118208171548823) (lf 3506487) (lf 118208171548823) (lf 118208171548823)) (node (lf 3557187603) (lf 119859250413626) (lf 3557187603) (lf 3557187603)) (lf 14027432133) (lf 15369789605)) (node (node (lf 14832345237) (lf 3408225) (lf 14832345237) (lf 14832345237)) (lf 105016045559963) (lf 186922681647172) (lf 1941613))) (node (node (node (lf 1237127) (lf 69826438225983) (lf 1237127) (lf 1237127)) (node (lf 125906229502117) (lf 14630469637) (lf 125906229502117) (lf 125906229502117)) (lf 14161584323) (lf 990912328639266970)) (node (node (lf 82814444134824463330082835) (lf 3424537) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7315365933) (lf 15302008932) (lf 7315365933) (lf 7315365933)) (lf 44535120437257) (lf 123710025212065)) (node (node (lf 101715631349911) (lf 3195205) (lf 101715631349911) (lf 101715631349911)) (node (lf 33538661720085) (lf 117661971955796) (lf 33538661720085) (lf 33538661720085)) (lf 7449731143) (lf 15504007367)) (node (node (lf 10805829783) (lf 3359083) (lf 10805829783) (lf 10805829783)) (lf 4094124061) (lf 990910679573102740) (lf 1957999))) (node (node (node (lf 630829) (lf 141304358969569) (lf 630829) (lf 630829)) (node (lf 783718705347707014) (lf 1187975) (lf 783718705347707014) (lf 783718705347707014)) (lf 55531042054213) (lf 53332690034767)) (node (node (lf 29139004497941) (lf 3195173) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228259887) (lf 123155503644696) (lf 4228259887) (lf 4228259887)) (lf 1663051) (lf 9445746396616225063072)) (node (node (lf 10404224882845128286226) (lf 3260747) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 846776247694688404) (lf 125358956118106) (lf 846776247694688404) (lf 846776247694688404)) (lf 12396576851988690042896) (lf 1876137)) (node (node (lf 6509830173) (lf 3506547) (lf 6509830173) (lf 6509830173)) (lf 851282596235411612) (lf 999917878962077846) (lf 16040911023)))) (node (node (node (node (lf 548883) (lf 2105521) (lf 548883) (lf 548883)) (node (lf 6644129827) (lf 3383707) (lf 6644129827) (lf 6644129827)) (lf 140200551866543) (lf 136904298930329)) (node (node (lf 1433745) (lf 3178761) (lf 1433745) (lf 1433745)) (node (lf 58827831894059) (lf 15301927012) (lf 58827831894059) (lf 58827831894059)) (lf 47833655337027) (lf 123710025195679)) (node (node (lf 7822230220957885309060) (lf 3244337) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3288719401) (lf 116560312827956) (lf 3288719401) (lf 3288719401)) (lf 1053962173398212802) (lf 8634112179769926238370)) (node (node (lf 2214830101) (lf 3539287) (lf 2214830101) (lf 2214830101)) (lf 1531963) (lf 14430150867) (lf 131407546245291))) (node (node (node (lf 303109) (lf 3080313) (lf 303109) (lf 303109)) (node (lf 55528357437477) (lf 11274616837) (lf 55528357437477) (lf 55528357437477)) (lf 175926021586976) (lf 122610379350219)) (node (node (lf 1450129) (lf 3490067) (lf 1450129) (lf 1450129)) (node (lf 1053944578930204834) (lf 12483436602) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 127007486173379) (lf 9371954918371161129118)) (node (node (lf 963857191877664902) (lf 3440955) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 3959840803) (lf 128655343566906) (lf 3959840803) (lf 3959840803)) (lf 15906480325) (lf 15906676901)) (node (node (lf 2214846491) (lf 3375461) (lf 2214846491) (lf 2214846491)) (lf 105015911276715) (lf 186922681532436) (lf 7315742765))) (node (node (node (lf 79790579942186610048679940) (lf 1720444884026638398) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8412526040113757855876) (lf 15301640197) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 15235342531) (lf 123709890977949)) (node (node (lf 14161191059) (lf 3162395) (lf 14161191059) (lf 14161191059)) (node (lf 12684992683) (lf 15704662122) (lf 12684992683) (lf 12684992683)) (lf 1477224663142137864) (lf 123710025113761)) (node (node (lf 119309428007061) (lf 3211591) (lf 119309428007061) (lf 119309428007061)) (node (lf 11363464594523139899412) (lf 126458065109076) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14966989007) (lf 1892581)) (node (node (lf 12819095707) (lf 3342701) (lf 12819095707) (lf 12819095707)) (lf 4094124085) (lf 52232641372183) (lf 69826438324303))) (node (node (node (lf 1679505) (lf 3162371) (lf 1679505) (lf 1679505)) (node (lf 1384489) (lf 11275395112) (lf 1384489) (lf 1384489)) (lf 97926681115943859833552900) (lf 69825498701911)) (node (node (lf 83417800140907063963435012) (lf 3211559) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449468971) (lf 136349643374616) (lf 7449468971) (lf 7449468971)) (lf 58829979639883) (lf 6778806339)) (node (node (lf 10404369013426501148690) (lf 3211601) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 3422871575) (lf 139652607492186) (lf 3422871575) (lf 3422871575)) (lf 15101206735) (lf 2039977)) (node (node (lf 123705863954589) (lf 3408249) (lf 123705863954589) (lf 123705863954589)) (lf 103915929829532) (lf 136903762043093) (lf 131407411994831)))) (node (node (node (node (lf 1335429) (lf 811059) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 3506559) (lf 11476983971) (lf 11476983971)) (lf 139650796044446) (lf 9150562459341049888920)) (node (node (lf 1695879) (lf 3178765) (lf 1695879) (lf 1695879)) (node (lf 102816082665643) (lf 15704580202) (lf 102816082665643) (lf 102816082665643)) (lf 56630687899719) (lf 140202833862863)) (node (node (lf 2080579607) (lf 3424565) (lf 2080579607) (lf 2080579607)) (node (lf 11879702701) (lf 125356405981236) (lf 11879702701) (lf 11879702701)) (lf 7315497035) (lf 55531981545509)) (node (node (lf 10805813403) (lf 3490139) (lf 10805813403) (lf 10805813403)) (lf 94902964506261946789871642) (lf 14698602707) (lf 131407411962027))) (node (node (node (lf 1351813) (lf 16711884985) (lf 1351813) (lf 1351813)) (node (lf 88255274378863047984037892) (lf 12482723845) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 5033730115) (lf 121510733373595)) (node (node (lf 1812111379) (lf 3227925) (lf 1812111379) (lf 1812111379)) (node (lf 3020251173) (lf 14228267092) (lf 3020251173) (lf 3020251173)) (lf 8486430125394151096454) (lf 193520556818512)) (node (node (lf 18143619768329) (lf 3408193) (lf 18143619768329) (lf 18143619768329)) (node (lf 12148170899) (lf 117661166649416) (lf 12148170899) (lf 12148170899)) (lf 5436465227) (lf 61029808365607)) (node (node (lf 2080595991) (lf 3506533) (lf 2080595991) (lf 2080595991)) (lf 855787295844221098) (lf 121510599237781) (lf 15906726117))) (node (node (node (lf 6198790635083801870468) (lf 141304358756543) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3154452519) (lf 15704342533) (lf 3154452519) (lf 3154452519)) (lf 1613893) (lf 123709890928797)) (node (node (lf 12013756563) (lf 3391773) (lf 12013756563) (lf 12013756563)) (node (lf 15906250925) (lf 17046839422) (lf 15906250925) (lf 15906250925)) (lf 14564270279) (lf 141302345474209)) (node (node (lf 7969822186296669536392) (lf 3408201) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 99517816152213) (lf 119861129461846) (lf 99517816152213) (lf 99517816152213)) (lf 16040714443) (lf 2040039)) (node (node (lf 14966841503) (lf 3285391) (lf 14966841503) (lf 14966841503)) (lf 4094074909) (lf 1540282755446259734) (lf 13503516619794991923246))) (node (node (node (lf 1417373) (lf 3227907) (lf 1417373) (lf 1417373)) (node (lf 1333088032240467976) (lf 12483354682) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 117111747289283) (lf 52232909938767)) (node (node (lf 99516071190675) (lf 3408169) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702699) (lf 109962437656616) (lf 11879702699) (lf 11879702699)) (lf 12175328519692063703115) (lf 6913024035)) (node (node (lf 120407060603027) (lf 3227987) (lf 120407060603027) (lf 120407060603027)) (node (lf 170428463464470) (lf 136354475212896) (lf 170428463464470) (lf 170428463464470)) (lf 8265082710607389065360) (lf 1925227)) (node (node (lf 1008894837821505680) (lf 3506553) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 516143) (lf 123709622509721) (lf 140203773452495)))) (node (node (node (node (lf 1597575) (lf 1859763) (lf 1597575) (lf 1597575)) (node (lf 15235113123) (lf 1089543) (lf 15235113123) (lf 15235113123)) (lf 4228358193) (lf 52232909905947)) (node (node (lf 927837191354318982) (lf 3293453) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167038635) (lf 17046757502) (lf 129205167038635) (lf 129205167038635)) (lf 56630687948871) (lf 122610245099679)) (node (node (lf 5838725143) (lf 3359031) (lf 5838725143) (lf 5838725143)) (node (lf 1466419) (lf 139650057355316) (lf 1466419) (lf 1466419)) (lf 14027432139) (lf 1603336999258325028)) (node (node (lf 10805813397) (lf 3277151) (lf 10805813397) (lf 10805813397)) (lf 11584825526706189451290) (lf 14698569875) (lf 1071986469458690218))) (node (node (node (lf 188423) (lf 3113020) (lf 188423) (lf 188423)) (node (lf 125905692565667) (lf 14227767301) (lf 125905692565667) (lf 125905692565667)) (lf 6644392003) (lf 120410684874907)) (node (node (lf 3422740499) (lf 3227927) (lf 3422740499) (lf 3422740499)) (node (lf 4094042157) (lf 14630920282) (lf 4094042157) (lf 4094042157)) (lf 1646665) (lf 193520556703776)) (node (node (lf 1261025489527685128) (lf 3391811) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1482805) (lf 126457259802696) (lf 1482805) (lf 1482805)) (lf 5302214727) (lf 1612349146651181094)) (node (node (lf 6375596055) (lf 3424615) (lf 6375596055) (lf 6375596055)) (lf 855786745484361882) (lf 8117540287063797563540) (lf 130307900350637))) (node (node (node (lf 368657) (lf 140754602934462) (lf 368657) (lf 368657)) (node (lf 6912598055) (lf 17046683653) (lf 6912598055) (lf 6912598055)) (lf 55530505150531) (lf 995415378645057692)) (node (node (lf 29138736029715) (lf 3244321) (lf 29138736029715) (lf 29138736029715)) (node (lf 8707709976289488486564) (lf 109961363914776) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14564270277) (lf 8302034753247350751392)) (node (node (lf 32437673631771) (lf 3539273) (lf 32437673631771) (lf 32437673631771)) (node (lf 103915996881045) (lf 128657222615126) (lf 103915996881045) (lf 103915996881045)) (lf 8781650092566125297862) (lf 16711999657)) (node (node (lf 53328528793625) (lf 3359091) (lf 53328528793625) (lf 53328528793625)) (lf 4094074925) (lf 122609976533143) (lf 16040943823))) (node (node (node (lf 253969) (lf 3326211) (lf 253969) (lf 253969)) (node (lf 11879653541) (lf 14228185172) (lf 11879653541) (lf 11879653541)) (lf 125908377215173) (lf 69825364451359)) (node (node (lf 117110136283283) (lf 3162411) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819226795) (lf 123156577386536) (lf 12819226795) (lf 12819226795)) (lf 129206375243971) (lf 15772459235)) (node (node (lf 120409073901723) (lf 3473749) (lf 120409073901723) (lf 120409073901723)) (node (lf 101716973658265) (lf 136354743648356) (lf 101716973658265) (lf 101716973658265)) (lf 5704933443) (lf 59930565173323)) (node (node (lf 2617548835) (lf 3375485) (lf 2617548835) (lf 2617548835)) (lf 8523341855) (lf 123709622493385) (lf 2105583))))) (node (node (node (node (node (lf 548869) (lf 1941681) (lf 548869) (lf 548869)) (node (lf 3422871587) (lf 3506557) (lf 3422871587) (lf 3422871587)) (lf 69823216705567) (lf 136903762026649)) (node (node (lf 647199) (lf 3514795) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 15033171975) (lf 1400875) (lf 1400875)) (lf 8412670172895966150788) (lf 123710025195735)) (node (node (lf 6641530511650192507012) (lf 3440941) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8781505959783715651750) (lf 139649252048936) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129207314768067) (lf 15504007331)) (node (node (lf 2214830107) (lf 3424599) (lf 2214830107) (lf 2214830107)) (node (lf 136351858458792) (lf 136355146301546) (lf 136351858458792) (lf 136351858458792)) (lf 6107586627) (lf 13355938164705535475754))) (node (node (node (lf 1089541) (lf 3080313) (lf 1089541) (lf 1089541)) (node (lf 29140078338083) (lf 1187973) (lf 29140078338083) (lf 29140078338083)) (lf 175926021685296) (lf 1558295504352788506)) (node (node (lf 663569) (lf 3260687) (lf 663569) (lf 663569)) (node (lf 837765199746654370) (lf 12080021521) (lf 837765199746654370) (lf 837765199746654370)) (lf 118211393167559) (lf 9371954918371161194702)) (node (node (lf 118208171532435) (lf 3522871) (lf 118208171532435) (lf 118208171532435)) (node (lf 483379) (lf 123157785346106) (lf 483379) (lf 483379)) (lf 14832771277) (lf 130307497681093)) (node (node (lf 14832607389) (lf 3440993) (lf 14832607389) (lf 14832607389)) (lf 103916399648939) (lf 186922681647124) (lf 7315742821))) (node (node (node (lf 1368199) (lf 210015244632158) (lf 1368199) (lf 1368199)) (node (lf 6641602578041397330052) (lf 14630821978) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 15235326147) (lf 999919527894007962)) (node (node (lf 10134659219) (lf 3473689) (lf 10134659219) (lf 10134659219)) (node (lf 90673421238059478307651620) (lf 15435874321) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1477224663142154308) (lf 123710025179345)) (node (node (lf 119307280507017) (lf 3227973) (lf 119307280507017) (lf 119307280507017)) (node (lf 1387141674136125476) (lf 119860995244116) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 7449862223) (lf 15504007335)) (node (node (lf 12819112095) (lf 3391851) (lf 12819112095) (lf 12819112095)) (lf 499771) (lf 1761367) (lf 69826438324327))) (node (node (node (lf 9887797121271134814212) (lf 17249067233) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1035920284480454790) (lf 10200743943) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 55531042086981) (lf 69825498701915)) (node (node (lf 46731190542357) (lf 3227941) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449485359) (lf 125354526933016) (lf 7449485359) (lf 7449485359)) (lf 50032947060803) (lf 1859683)) (node (node (lf 10404368998033204142098) (lf 3293515) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 846777897163456660) (lf 126458467762266) (lf 846777897163456660) (lf 846777897163456660)) (lf 12396644407632502292496) (lf 16711983305)) (node (node (lf 6509830169) (lf 3539315) (lf 6509830169) (lf 6509830169)) (lf 103916332548268) (lf 999917328870719638) (lf 17114718415)))) (node (node (node (node (lf 548899) (lf 1712305) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 3408255) (lf 11208532131) (lf 11208532131)) (lf 140200551866527) (lf 136903761928345)) (node (node (lf 1695889) (lf 3211529) (lf 1695889) (lf 1695889)) (node (lf 58827831861283) (lf 15435874311) (lf 58827831861283) (lf 58827831861283)) (lf 56629748359235) (lf 123710025162959)) (node (node (lf 1237015) (lf 3309873) (lf 1237015) (lf 1237015)) (node (lf 3288703017) (lf 117659824472116) (lf 3288703017) (lf 3288703017)) (lf 1679437) (lf 1876069)) (node (node (lf 4093911069) (lf 3359067) (lf 4093911069) (lf 4093911069)) (lf 34638710399019) (lf 14698586323) (lf 130307900334251))) (node (node (node (lf 565253) (lf 17249018073) (lf 565253) (lf 565253)) (node (lf 55528894308389) (lf 11275378728) (lf 55528894308389) (lf 55528894308389)) (lf 175925887369248) (lf 122610379350171)) (node (node (lf 1712273) (lf 3522835) (lf 1712273) (lf 1712273)) (node (lf 1053944579064422562) (lf 13422362641) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 127008023044291) (lf 9371954918370892693662)) (node (node (lf 963857191810515078) (lf 3522875) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3959840787) (lf 136351925076026) (lf 3959840787) (lf 3959840787)) (lf 15906611405) (lf 15369543845)) (node (node (lf 2214846487) (lf 3391845) (lf 2214846487) (lf 2214846487)) (lf 105015911276699) (lf 119311307530437) (lf 7315693645))) (node (node (node (lf 79791760533807327459983364) (lf 1720444884026638398) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1368103) (lf 15301910628) (lf 1368103) (lf 1368103)) (lf 14161633475) (lf 121510733455565)) (node (node (lf 10403111059) (lf 3195163) (lf 10403111059) (lf 10403111059)) (node (lf 15906218155) (lf 16643981329) (lf 15906218155) (lf 15906218155)) (lf 119310502125765) (lf 123709890961617)) (node (node (lf 6789122479188201341064) (lf 3227975) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1387141674136010772) (lf 128657088397396) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 16040730831) (lf 16711999717)) (node (node (lf 14966579355) (lf 3162479) (lf 14966579355) (lf 14966579355)) (lf 4094124077) (lf 1540282755446358086) (lf 69826438324271))) (node (node (node (lf 1286277) (lf 3187075) (lf 1286277) (lf 1286277)) (node (lf 26940786663461) (lf 12080021511) (lf 26940786663461) (lf 26940786663461)) (lf 112713432342723) (lf 53332690001951)) (node (node (lf 83418980732527781374738436) (lf 3227943) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228243495) (lf 139648178307096) (lf 4228243495) (lf 4228243495)) (lf 58829979607107) (lf 6778806307)) (node (node (lf 102815008792731) (lf 3244369) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228177943) (lf 125359358771296) (lf 4228177943) (lf 4228177943)) (lf 14027432137) (lf 1646761)) (node (node (lf 123705863954585) (lf 3424633) (lf 123705863954585) (lf 123705863954585)) (lf 1564735) (lf 119311441764505) (lf 131407411994799)))) (node (node (node (node (lf 1597573) (lf 679987) (lf 1597573) (lf 1597573)) (node (lf 12013854883) (lf 3539327) (lf 12013854883) (lf 12013854883)) (lf 1144019321196232862) (lf 9150593986187843141784)) (node (node (lf 1433759) (lf 3195149) (lf 1433759) (lf 1433759)) (node (lf 129204361732267) (lf 16643981319) (lf 129204361732267) (lf 129204361732267)) (lf 47834057990211) (lf 140202833862815)) (node (node (lf 47830836387863) (lf 3473717) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879702697) (lf 126455917625396) (lf 11879702697) (lf 11879702697)) (lf 5436448837) (lf 59930162274341)) (node (node (lf 10537361557) (lf 3162463) (lf 10537361557) (lf 10537361557)) (lf 11584834534455804051498) (lf 14430134467) (lf 131407411765419))) (node (node (node (lf 1613957) (lf 140754200232120) (lf 1613957) (lf 1613957)) (node (lf 95119098552483) (lf 12483338298) (lf 95119098552483) (lf 95119098552483)) (lf 5570601027) (lf 122610245066955)) (node (node (lf 3422724115) (lf 3277077) (lf 3422724115) (lf 3422724115)) (node (lf 4094009387) (lf 14362001425) (lf 4094009387) (lf 4094009387)) (lf 8486466154191170060422) (lf 193520556818464)) (node (node (lf 18143619751945) (lf 3440961) (lf 18143619751945) (lf 18143619751945)) (node (lf 12550824099) (lf 119860189937736) (lf 12550824099) (lf 12550824099)) (lf 5436465223) (lf 56631493189671)) (node (node (lf 4228112411) (lf 3539301) (lf 4228112411) (lf 4228112411)) (lf 855787295844221082) (lf 119311307415701) (lf 15906726093))) (node (node (node (lf 7379382255801213173892) (lf 140203773386943) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 56628003282983) (lf 15704563818) (lf 56628003282983) (lf 56628003282983)) (lf 46734143692867) (lf 1008927827197329612)) (node (node (lf 14161240211) (lf 3522847) (lf 14161240211) (lf 14161240211)) (node (lf 12684992677) (lf 92369177608216) (lf 12684992677) (lf 12684992677)) (lf 13490512009) (lf 123709622460577)) (node (node (lf 7969822190145161576584) (lf 3424585) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103916265447589) (lf 123159664394326) (lf 103916265447589) (lf 103916265447589)) (lf 14966972615) (lf 1892553)) (node (node (lf 8191210140627843104918) (lf 3309935) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 499765) (lf 12617996332616565440534) (lf 13503584176538449985582))) (node (node (node (lf 1679517) (lf 3252619) (lf 1679517) (lf 1679517)) (node (lf 1333091880732508168) (lf 13422362631) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 125907840311491) (lf 69825364451415)) (node (node (lf 117108257235091) (lf 3424553) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702695) (lf 116559507521576) (lf 11879702695) (lf 11879702695)) (lf 120410416455883) (lf 7181459523)) (node (node (lf 120409073885339) (lf 3375445) (lf 120409073885339) (lf 120409073885339)) (node (lf 170427658059798) (lf 139653010145376) (lf 170427658059798) (lf 170427658059798)) (lf 1728595) (lf 61030211084387)) (node (node (lf 1008894837821472912) (lf 3539321) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 516127) (lf 136903762043081) (lf 140203773452463)))) (node (node (node (node (lf 1335443) (lf 1728691) (lf 1335443) (lf 1335443)) (node (lf 8338730055520019054755) (lf 1106053) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4228358177) (lf 50033349713947)) (node (node (lf 1187857) (lf 3326221) (lf 1187857) (lf 1187857)) (node (lf 102816082649251) (lf 10200743953) (lf 102816082649251) (lf 102816082649251)) (lf 98530627489893313900199942) (lf 140202699612367)) (node (node (lf 84023517438318590189256710) (lf 3408183) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 434227) (lf 109963645616186) (lf 434227) (lf 434227)) (lf 13758980293) (lf 13134568224772871192612)) (node (node (lf 12684894365) (lf 3318163) (lf 12684894365) (lf 12684894365)) (lf 11584834533905444192282) (lf 8043744303020015894674) (lf 1071986469458493610))) (node (node (node (lf 319495) (lf 25502253116) (lf 319495) (lf 319495)) (node (lf 125906229436579) (lf 14228168788) (lf 125906229436579) (lf 125906229436579)) (lf 97322144410151951708749891) (lf 999920078253867210)) (node (node (lf 5570224147) (lf 3277079) (lf 5570224147) (lf 5570224147)) (node (lf 7315267629) (lf 15033171985) (lf 7315267629) (lf 7315267629)) (lf 44535120453701) (lf 123710025212121)) (node (node (lf 1261025489527668744) (lf 3457347) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 33538661834789) (lf 128656283091016) (lf 33538661834789) (lf 33538661834789)) (lf 6375989323) (lf 1612345298024710182)) (node (node (lf 6375858207) (lf 3457383) (lf 6375858207) (lf 6375858207)) (lf 1548349) (lf 990910679573217428) (lf 15906676941))) (node (node (node (lf 630801) (lf 1153061708313116862) (lf 630801) (lf 630801)) (node (lf 88859811084653856798556166) (lf 17046741118) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 55531042021443) (lf 1008927826794610844)) (node (node (lf 46730922074131) (lf 3277089) (lf 46730922074131) (lf 46730922074131)) (node (lf 1433647) (lf 116558433779736) (lf 1433647) (lf 1433647)) (lf 13490495625) (lf 9445746397716005191840)) (node (node (lf 50031738724379) (lf 3162443) (lf 50031738724379) (lf 50031738724379)) (node (lf 846777897163571364) (lf 136353804124246) (lf 846777897163571364) (lf 846777897163571364)) (lf 1712209) (lf 15503794345)) (node (node (lf 6509830175) (lf 3391859) (lf 6509830175) (lf 6509830175)) (lf 4094074909) (lf 999917878962176198) (lf 16040943791))) (node (node (node (lf 385041) (lf 3350935) (lf 385041) (lf 385041)) (node (lf 12416524453) (lf 14362001415) (lf 12416524453) (lf 12416524453)) (lf 125908377247941) (lf 69825364418639)) (node (node (lf 99516339658901) (lf 3195179) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452267) (lf 125355600674856) (lf 16040452267) (lf 16040452267)) (lf 129207314784459) (lf 15369789635)) (node (node (lf 120409073868947) (lf 3490133) (lf 120409073868947) (lf 120409073868947)) (node (lf 136901614280873) (lf 139653278580836) (lf 136901614280873) (lf 136901614280873)) (lf 5704933395) (lf 59930565173291)) (node (node (lf 2885984291) (lf 3391869) (lf 2885984291) (lf 2885984291)) (lf 4228341807) (lf 136904298930389) (lf 1958097))))) (node (node (node (node (node (lf 548871) (lf 17248919761) (lf 548871) (lf 548871)) (node (lf 6644097059) (lf 3539325) (lf 6644097059) (lf 6644097059)) (lf 8523341871) (lf 136904298930377)) (node (node (lf 9961593105864873607174) (lf 3547567) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827026571307) (lf 15033491552) (lf 58827026571307) (lf 58827026571307)) (lf 8412670172896167501956) (lf 123710025195727)) (node (node (lf 7822122132367603810436) (lf 3178801) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1450033) (lf 102266661453876) (lf 1450033) (lf 1450033)) (lf 981897982156300482) (lf 15772442819)) (node (node (lf 1946378261) (lf 3473751) (lf 1946378261) (lf 1946378261)) (node (lf 136351858458776) (lf 139653681234026) (lf 136351858458776) (lf 136351858458776)) (lf 6107586579) (lf 13355929156955920744490))) (node (node (node (lf 73733) (lf 3080313) (lf 73733) (lf 73733)) (node (lf 55528894275619) (lf 10200743941) (lf 55528894275619) (lf 55528894275619)) (lf 175926021685280) (lf 12765570287405265141786)) (node (node (lf 1187977) (lf 3293455) (lf 1187977) (lf 1187977)) (node (lf 1053937981860438178) (lf 12080783412) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 127008023060679) (lf 8265145767599913156766)) (node (node (lf 711652314142883974) (lf 3359035) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 417827) (lf 125356808634426) (lf 417827) (lf 417827)) (lf 15906513101) (lf 125909316706469)) (node (node (lf 8117414157133615939732) (lf 3490145) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399648923) (lf 1531270608053633044) (lf 59930565189677))) (node (node (node (lf 1630343) (lf 210015244632126) (lf 1630343) (lf 1630343)) (node (lf 8412490009117514285188) (lf 15033171973) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 13624729795) (lf 123709890978005)) (node (node (lf 10403094675) (lf 3490073) (lf 10403094675) (lf 10403094675)) (node (lf 11879686315) (lf 15436226662) (lf 11879686315) (lf 11879686315)) (lf 1477220814650114056) (lf 141302345490649)) (node (node (lf 119309428007063) (lf 3342661) (lf 119309428007063) (lf 119309428007063)) (node (lf 1387141674136125460) (lf 123159530176596) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 14027448523) (lf 15503777959)) (node (node (lf 14966595743) (lf 3457387) (lf 14966595743) (lf 14966595743)) (lf 33539064504365) (lf 52232641470487) (lf 61030076833871))) (node (node (node (lf 1286289) (lf 17249018081) (lf 1286289) (lf 1286289)) (node (lf 1035923583082487942) (lf 10201653272) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 97926090784102505085681668) (lf 53332690034719)) (node (node (lf 46732801155093) (lf 3309861) (lf 46732801155093) (lf 46732801155093)) (node (lf 3154468903) (lf 126454038577176) (lf 3154468903) (lf 3154468903)) (lf 58829979623499) (lf 6913040483)) (node (node (lf 10404369013426501156891) (lf 3342667) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4228276263) (lf 128657491050586) (lf 4228276263) (lf 4228276263)) (lf 14027448525) (lf 16711983273)) (node (node (lf 87046200935750735069642768) (lf 3252619) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 103916332548252) (lf 123709622509781) (lf 17114718383)))) (node (node (node (node (lf 9518817198302440767492) (lf 1153052362329948336) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476967587) (lf 3441023) (lf 11476967587) (lf 11476967587)) (lf 105015844126878) (lf 9150593986187843240136)) (node (node (lf 1302663) (lf 3227913) (lf 1302663) (lf 1302663)) (node (lf 10994520702001000833058) (lf 15436144742) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 47834058006599) (lf 140202833862871)) (node (node (lf 1677910035) (lf 3375413) (lf 1677910035) (lf 1677910035)) (node (lf 11215841098488869093392) (lf 119858847760436) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 5436448843) (lf 59930162520133)) (node (node (lf 4093878293) (lf 3391835) (lf 4093878293) (lf 4093878293)) (lf 33539064487963) (lf 14295916739) (lf 130307900137643))) (node (node (node (lf 1122437) (lf 17249018041) (lf 1122437) (lf 1122437)) (node (lf 55528894341157) (lf 12080021509) (lf 55528894341157) (lf 55528894341157)) (lf 1597507) (lf 121510733439179)) (node (node (lf 1204243) (lf 3178773) (lf 1204243) (lf 1204243)) (node (lf 1417261) (lf 13422960712) (lf 1417261) (lf 1417261)) (lf 127008023109831) (lf 9371950412022486253726)) (node (node (lf 1253401) (lf 3350935) (lf 1253401) (lf 1253401)) (node (lf 12550840499) (lf 139650460008506) (lf 12550840499) (lf 12550840499)) (lf 8707854109071898132676) (lf 1062975421309026468)) (node (node (lf 4228128799) (lf 3424613) (lf 4228128799) (lf 4228128799)) (lf 105015911211163) (lf 117112149942421) (lf 7315693613))) (node (node (node (lf 79791760605864921497911300) (lf 141304358887647) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 2751782947) (lf 15435874309) (lf 2751782947) (lf 2751782947)) (lf 15235375299) (lf 121510733455517)) (node (node (lf 12013723795) (lf 3244315) (lf 12013723795) (lf 12013723795)) (node (lf 11879686309) (lf 16644186232) (lf 11879686309) (lf 11879686309)) (lf 13490512069) (lf 141302345474265)) (node (node (lf 7969714099905612644488) (lf 3342663) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 101716973740197) (lf 136353669906516) (lf 101716973740197) (lf 101716973740197)) (lf 13893198023) (lf 15504023753)) (node (node (lf 12819095703) (lf 3211631) (lf 12819095703) (lf 12819095703)) (lf 4094124061) (lf 1540282755446358038) (lf 69826438291535))) (node (node (node (lf 1417349) (lf 3195139) (lf 1417349) (lf 1417349)) (node (lf 26940786663433) (lf 12080701492) (lf 26940786663433) (lf 26940786663433)) (lf 117111478853827) (lf 69825498701903)) (node (node (lf 83418980840616371454885892) (lf 3309863) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7449468967) (lf 98967321215016) (lf 7449468967) (lf 7449468967)) (lf 12175256455500821782594) (lf 7181492323)) (node (node (lf 120407194837147) (lf 3342673) (lf 120407194837147) (lf 120407194837147)) (node (lf 1396149972701069334) (lf 126458870415456) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 15101206733) (lf 16711753897)) (node (node (lf 123705863938201) (lf 3449251) (lf 123705863938201) (lf 123705863938201)) (lf 516155) (lf 123709622509769) (lf 140203773485263)))) (node (node (node (node (lf 1204359) (lf 203416228479026) (lf 1204359) (lf 1204359)) (node (lf 15235080355) (lf 57349) (lf 15235080355) (lf 15235080355)) (lf 139650795946142) (lf 9150593986187708924056)) (node (node (lf 1695903) (lf 3244301) (lf 1695903) (lf 1695903)) (node (lf 102815948431523) (lf 16644104312) (lf 102815948431523) (lf 102815948431523)) (lf 56630151012419) (lf 122610245099727)) (node (node (lf 5838675991) (lf 3506485) (lf 5838675991) (lf 5838675991)) (node (lf 11879686313) (lf 128654940913716) (lf 11879686313) (lf 11879686313)) (lf 7315529805) (lf 1603340847750594628)) (node (node (lf 12684861595) (lf 3211615) (lf 12684861595) (lf 12684861595)) (lf 11584834534455804051482) (lf 14430134419) (lf 129207851638955))) (node (node (node (lf 1105927) (lf 3113068) (lf 1105927) (lf 1105927)) (node (lf 99517145063587) (lf 13422362629) (lf 99517145063587) (lf 99517145063587)) (lf 6644342851) (lf 122610245066907)) (node (node (lf 5570207763) (lf 3162391) (lf 5570207763) (lf 5570207763)) (node (lf 7315234859) (lf 14362484822) (lf 7315234859) (lf 7315234859)) (lf 8486466157489772093574) (lf 1585320401457250336)) (node (node (lf 1261025489527685140) (lf 3522881) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12550824083) (lf 123158724870216) (lf 12550824083) (lf 12550824083)) (lf 6376005711) (lf 61029808136231)) (node (node (lf 6375596059) (lf 3359079) (lf 6375596059) (lf 6375596059)) (lf 855787295844155546) (lf 121510330671253) (lf 15906726061))) (node (node (node (lf 7379454313395251101828) (lf 140754603065566) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 6912548903) (lf 16643981317) (lf 6912548903) (lf 6912548903)) (lf 55530236715075) (lf 1008927827197329564)) (node (node (lf 7748434236364146507923) (lf 3178785) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15906218149) (lf 98966247473176) (lf 15906218149) (lf 15906218149)) (lf 119311039013061) (lf 141302345441441)) (node (node (lf 7969822190145161560200) (lf 3457353) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103916265447573) (lf 125358687682646) (lf 103916265447573) (lf 103916265447573)) (lf 16040714439) (lf 1892521)) (node (node (lf 1318945) (lf 3342703) (lf 1318945) (lf 1318945)) (lf 499757) (lf 122610110882003) (lf 16040943847))) (node (node (node (lf 1679533) (lf 3260675) (lf 1679533) (lf 1679533)) (node (lf 1333091880732491784) (lf 13422878792) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 125908377182403) (lf 52232909938719)) (node (node (lf 99516339626131) (lf 3457321) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819243183) (lf 117659019165736) (lf 12819243183) (lf 12819243183)) (lf 129206509478091) (lf 7181459491)) (node (node (lf 102815008776339) (lf 3391829) (lf 102815008776339) (lf 102815008776339)) (node (lf 170428463366166) (lf 126459138850916) (lf 170428463366166) (lf 170428463366166)) (lf 5839167571) (lf 61030211084363)) (node (node (lf 1008894837687255184) (lf 3187075) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 1040447) (lf 119311441666201) (lf 9372022478413690945710)))) (node (node (node (node (lf 1597587) (lf 15168323762) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 139269) (lf 1351717) (lf 1351717)) (lf 4228259873) (lf 1558297154224275530)) (node (node (lf 139273) (lf 3162383) (lf 139273) (lf 139273)) (node (lf 129204361715875) (lf 10201735192) (lf 129204361715875) (lf 129204361715875)) (lf 98531217785703672605851654) (lf 140202699612319)) (node (node (lf 87421443301523) (lf 3424567) (lf 87421443301523) (lf 87421443301523)) (node (lf 3959857203) (lf 116560715481146) (lf 3959857203) (lf 3959857203)) (lf 14832738507) (lf 1603340847750348836)) (node (node (lf 14832378013) (lf 3342687) (lf 14832378013) (lf 14832378013)) (lf 105016045559987) (lf 1744981) (lf 1062978719843958954))) (node (node (node (lf 581639) (lf 25502253116) (lf 581639) (lf 581639)) (node (lf 99517413531813) (lf 14362001413) (lf 99517413531813) (lf 99517413531813)) (lf 13356277955) (lf 999920078253867162)) (node (node (lf 3422773267) (lf 3375385) (lf 3422773267) (lf 3422773267)) (node (lf 4094009381) (lf 15033573472) (lf 4094009381) (lf 4094009381)) (lf 40136939708425) (lf 123710025212113)) (node (node (lf 88520954929301) (lf 3490115) (lf 88520954929301) (lf 88520954929301)) (node (lf 33538661834773) (lf 136352864600136) (lf 33538661834773) (lf 33538661834773)) (lf 7449731147) (lf 1612349146650951718)) (node (node (lf 86441664369572614550798358) (lf 3506535) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4094124085) (lf 972894631594852500) (lf 15906676909))) (node (node (node (lf 237573) (lf 140203706269886) (lf 237573) (lf 237573)) (node (lf 96218610196643) (lf 1187847) (lf 96218610196643) (lf 96218610196643)) (lf 46734412161093) (lf 1826911)) (node (node (lf 46731190509587) (lf 3326241) (lf 46731190509587) (lf 46731190509587)) (node (lf 3288719403) (lf 117657945423896) (lf 3288719403) (lf 3288719403)) (lf 14564335817) (lf 9445746397716005126304)) (node (node (lf 50031738740763) (lf 3195211) (lf 50031738740763) (lf 50031738740763)) (node (lf 846777897163571348) (lf 139652339056726) (lf 846777897163571348) (lf 846777897163571348)) (lf 53331750412361) (lf 2040037)) (node (node (lf 2214830105) (lf 3424627) (lf 2214830105) (lf 2214830105)) (lf 103916399665325) (lf 999917878962176150) (lf 17114718439))) (node (node (node (lf 647185) (lf 3416479) (lf 647185) (lf 647185)) (node (lf 11342749833) (lf 14362402902) (lf 11342749833) (lf 11342749833)) (lf 7822338331541218279556) (lf 69825364418591)) (node (node (lf 117108525703317) (lf 3244331) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226791) (lf 126455112319016) (lf 12819226791) (lf 12819226791)) (lf 120410416439491) (lf 15369789603)) (node (node (lf 837756402579759250) (lf 3539285) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 136901614280857) (lf 128658296356966) (lf 136901614280857) (lf 136901614280857)) (lf 6107619411) (lf 61030076801099)) (node (node (lf 3422855203) (lf 3416479) (lf 3422855203) (lf 3422855203)) (lf 4228341791) (lf 123709622493337) (lf 1958065))))) (node (node (node (node (node (lf 286739) (lf 2105553) (lf 286739) (lf 286739)) (node (lf 3422904355) (lf 3359103) (lf 3422904355) (lf 3422904355)) (lf 8523341855) (lf 123709622395033)) (node (node (lf 1302673) (lf 3383707) (lf 1302673) (lf 1302673)) (node (lf 58827831877675) (lf 15301640199) (lf 58827831877675) (lf 58827831877675)) (lf 1630279) (lf 140202833862875)) (node (node (lf 7822230220957683957892) (lf 3211569) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3288719405) (lf 109963242962996) (lf 3288719405) (lf 3288719405)) (lf 1053955576194228418) (lf 15772442787)) (node (node (lf 4093878299) (lf 3490135) (lf 4093878299) (lf 4093878299)) (node (lf 136351858360472) (lf 139654620758136) (lf 136351858360472) (lf 136351858360472)) (lf 102157552558725185994768402) (lf 13355938164155175485482))) (node (node (node (lf 172037) (lf 3080313) (lf 172037) (lf 172037)) (node (lf 29140078370853) (lf 10201636888) (lf 29140078370853) (lf 29140078370853)) (lf 1441185969645944864) (lf 122610379350227)) (node (node (lf 1319057) (lf 3326223) (lf 1319057) (lf 1319057)) (node (lf 1053944579064430763) (lf 12482723857) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 118211393151171) (lf 9371954918371161194654)) (node (node (lf 963853893275631750) (lf 3391803) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 417811) (lf 126456320278586) (lf 417811) (lf 417811)) (lf 14832738501) (lf 15906676933)) (node (node (lf 1302559) (lf 3514795) (lf 1302559) (lf 1302559)) (lf 103916399583387) (lf 1531270608053633044) (lf 7315742797))) (node (node (node (lf 40134926082057) (lf 210015244501054) (lf 40134926082057) (lf 40134926082057)) (node (lf 8412526037914533249156) (lf 15033475168) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 14161600707) (lf 123709890977997)) (node (node (lf 12013707411) (lf 3522841) (lf 12013707411) (lf 12013707411)) (node (lf 11611234469) (lf 15704342545) (lf 11611234469) (lf 11611234469)) (lf 1477224663142154248) (lf 123710025179297)) (node (node (lf 88520954912905) (lf 3162439) (lf 88520954912905) (lf 88520954912905)) (node (lf 1387137825643986964) (lf 125358553464916) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 14027448519) (lf 1071983720075411622)) (node (node (lf 10671579287) (lf 3309933) (lf 10671579287) (lf 10671579287)) (lf 33539064504349) (lf 47834326425623) (lf 61030076833839))) (node (node (node (lf 1417361) (lf 141304291852512) (lf 1417361) (lf 1417361)) (node (lf 1035923583015338118) (lf 11274616839) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 97926681079912863791333380) (lf 53332690001999)) (node (node (lf 46732801187861) (lf 3162407) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243499) (lf 128653061865496) (lf 4228243499) (lf 4228243499)) (lf 58829174300739) (lf 7181475939)) (node (node (lf 10404369013426366930962) (lf 3178833) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 4228276247) (lf 136354072559706) (lf 4228276247) (lf 4228276247)) (lf 14027448521) (lf 2040009)) (node (node (lf 88521357631641) (lf 3375481) (lf 88521357631641) (lf 88521357631641)) (lf 103916332482716) (lf 119311441764553) (lf 140203773485287)))) (node (node (node (node (lf 1204357) (lf 811091) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 3473791) (lf 15235063971) (lf 15235063971)) (lf 139650796044462) (lf 9150593986187843240088)) (node (node (lf 1433735) (lf 3260681) (lf 1433735) (lf 1433735)) (node (lf 10994736874783114616866) (lf 15704342535) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 56630151028807) (lf 123710025162911)) (node (node (lf 47830433718291) (lf 3391797) (lf 47830433718291) (lf 47830433718291)) (node (lf 97318524526761) (lf 123157382692916) (lf 97318524526761) (lf 97318524526761)) (lf 5167996997) (lf 59930162520101)) (node (node (lf 10478020867438799962132) (lf 3440987) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 34638576115739) (lf 14295916691) (lf 131407411962059))) (node (node (node (lf 1220741) (lf 141303956054201) (lf 1220741) (lf 1220741)) (node (lf 88253503491431971867082756) (lf 12080685108) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4765294659) (lf 121510733439131)) (node (node (lf 1543675923) (lf 3195157) (lf 1543675923) (lf 1543675923)) (node (lf 3288703019) (lf 14227767313) (lf 3288703019) (lf 3288703019)) (lf 7896134315035445444742) (lf 1843297)) (node (node (lf 18143619768341) (lf 3375425) (lf 18143619768341) (lf 18143619768341)) (node (lf 12148170915) (lf 116561655005256) (lf 12148170915) (lf 12148170915)) (lf 1695823) (lf 1892455)) (node (node (lf 6375612447) (lf 3457381) (lf 6375612447) (lf 6375612447)) (lf 102816351084699) (lf 121510599237829) (lf 13429720636300764741676))) (node (node (node (lf 110512261243017) (lf 141304358887615) (lf 110512261243017) (lf 110512261243017)) (node (lf 56627600613411) (lf 15436128358) (lf 56627600613411) (lf 56627600613411)) (lf 8338874188302428700867) (lf 123709890928845)) (node (node (lf 14161207443) (lf 3277083) (lf 14161207443) (lf 14161207443)) (node (lf 12685025453) (lf 17046683665) (lf 12685025453) (lf 12685025453)) (lf 14027399367) (lf 123709890961569)) (node (node (lf 7969822190145161576596) (lf 3375433) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101716973740181) (lf 139652204838996) (lf 101716973740181) (lf 101716973740181)) (lf 14966972619) (lf 15504023721)) (node (node (lf 14966579351) (lf 3244399) (lf 14966579351) (lf 14966579351)) (lf 4094074925) (lf 1540278906820018198) (lf 69826438291503))) (node (node (node (lf 1679493) (lf 3219847) (lf 1679493) (lf 1679493)) (node (lf 1333091880732508196) (lf 12482723847) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 125907571876035) (lf 69825498701855)) (node (node (lf 86321931657363) (lf 3375401) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449600047) (lf 102265856147496) (lf 7449600047) (lf 7449600047)) (lf 12175328513094859710530) (lf 6913024067)) (node (node (lf 102814874558611) (lf 3195219) (lf 102814874558611) (lf 102814874558611)) (node (lf 170428463464486) (lf 128657893703776) (lf 170428463464486) (lf 170428463464486)) (lf 15101206729) (lf 1117019166727536808)) (node (node (lf 725166411895472272) (lf 3473785) (lf 725166411895472272) (lf 725166411895472272)) (lf 8523341883) (lf 136904298930391) (lf 140203773485231)))) (node (node (node (node (lf 1335431) (lf 1859795) (lf 1335431) (lf 1335431)) (node (lf 12013887651) (lf 1105925) (lf 12013887651) (lf 12013887651)) (lf 1144019321196232862) (lf 1794139)) (node (node (lf 1695919) (lf 3260685) (lf 1695919) (lf 1695919)) (node (lf 129204227498147) (lf 17046683655) (lf 129204227498147) (lf 129204227498147)) (lf 56630687883331) (lf 140202699612375)) (node (node (lf 5838659603) (lf 3522869) (lf 5838659603) (lf 5838659603)) (node (lf 797232803100295312) (lf 136351522422836) (lf 797232803100295312) (lf 797232803100295312)) (lf 7315497029) (lf 1603340847750594596)) (node (node (lf 14832345243) (lf 3244383) (lf 14832345243) (lf 14832345243)) (lf 11584834534455803985946) (lf 14698569923) (lf 1071986469458690250))) (node (node (node (lf 73735) (lf 25502253116) (lf 73735) (lf 73735)) (node (lf 99517413499043) (lf 13422862408) (lf 99517413499043) (lf 99517413499043)) (lf 6644359235) (lf 122610245001371)) (node (node (lf 1812127763) (lf 3211543) (lf 1812127763) (lf 1812127763)) (node (lf 3288703013) (lf 14630469649) (lf 3288703013) (lf 3288703013)) (lf 8486466157489704943750) (lf 1585320401457250336)) (node (node (lf 1261021641035644936) (lf 3547567) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 837768498751226002) (lf 125357748158536) (lf 837768498751226002) (lf 837768498751226002)) (lf 7449747535) (lf 1612349146651181126)) (node (node (lf 4228112407) (lf 3408231) (lf 4228112407) (lf 4228112407)) (lf 846779546229620890) (lf 990910679573217476) (lf 130307900350669))) (node (node (node (lf 237585) (lf 140754603065534) (lf 237585) (lf 237585)) (node (lf 6912532515) (lf 16644087928) (lf 6912532515) (lf 6912532515)) (lf 46734412128323) (lf 1008927827197264028)) (node (node (lf 1220629) (lf 3211553) (lf 1220629) (lf 1220629)) (node (lf 15906349229) (lf 102264782405656) (lf 15906349229) (lf 15906349229)) (lf 14027399365) (lf 9445746397716005191888)) (node (node (lf 1269787) (lf 3490121) (lf 1269787) (lf 1269787)) (node (lf 101716973625493) (lf 126458199326806) (lf 101716973625493) (lf 101716973625493)) (lf 16040845519) (lf 16711999689)) (node (node (lf 2214846489) (lf 3482023) (lf 2214846489) (lf 2214846489)) (lf 499741) (lf 122609976631447) (lf 17114718443))) (node (node (node (lf 918828892453732484) (lf 3293443) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11342766245) (lf 14227767303) (lf 11342766245) (lf 11342766245)) (lf 117111747322053) (lf 69825364451407)) (node (node (lf 117108525670547) (lf 3522857) (lf 117108525670547) (lf 117108525670547)) (node (lf 11745452199) (lf 119858042454056) (lf 11745452199) (lf 11745452199)) (lf 120410282221763) (lf 15504023779)) (node (node (lf 120407194820755) (lf 3424597) (lf 120407194820755) (lf 120407194820755)) (node (lf 1396149972701069334) (lf 128658162139236) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 6107603027) (lf 61030211084331)) (node (node (lf 1335331) (lf 3219847) (lf 1335331) (lf 1335331)) (lf 8523341871) (lf 136903762043033) (lf 1958125)))) (node (node (node (node (lf 1597603) (lf 2039929) (lf 1597603) (lf 1597603)) (node (lf 29139809902627) (lf 1187845) (lf 29139809902627) (lf 29139809902627)) (lf 4094042145) (lf 1558297154224275482)) (node (node (lf 270353) (lf 3211535) (lf 270353) (lf 270353)) (node (lf 129205167055019) (lf 11274616849) (lf 129205167055019) (lf 129205167055019)) (lf 98531217821735768159698950) (lf 140202699579599)) (node (node (lf 118207768879251) (lf 3473719) (lf 118207768879251) (lf 118207768879251)) (node (lf 3557187619) (lf 117660227125306) (lf 3557187619) (lf 3557187619)) (lf 15906480331) (lf 15369789637)) (node (node (lf 12684861589) (lf 3375457) (lf 12684861589) (lf 12684861589)) (lf 105016045559979) (lf 46734814781461) (lf 1071985919098699946))) (node (node (node (lf 1122439) (lf 2089087) (lf 1122439) (lf 1122439)) (node (lf 125906229469349) (lf 14362386518) (lf 125906229469349) (lf 125906229469349)) (lf 13624713411) (lf 999920078253801626)) (node (node (lf 5570256915) (lf 3408153) (lf 5570256915) (lf 5570256915)) (node (lf 7315234853) (lf 15301640209) (lf 7315234853) (lf 7315234853)) (lf 44535120453641) (lf 141302345490653)) (node (node (lf 101715094462613) (lf 3178821) (lf 101715094462613) (lf 101715094462613)) (node (lf 29140480991253) (lf 139651399532616) (lf 29140480991253) (lf 29140480991253)) (lf 6375989319) (lf 13208364209366475784230)) (node (node (lf 10805829787) (lf 3539303) (lf 10805829787) (lf 10805829787)) (lf 4094124077) (lf 990909030104334484) (lf 1067481769849749676))) (node (node (node (lf 368669) (lf 17249067257) (lf 368669) (lf 368669)) (node (lf 127005338427555) (lf 1105937) (lf 127005338427555) (lf 127005338427555)) (lf 55530505183301) (lf 53332690034775)) (node (node (lf 46732801122323) (lf 3178789) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288719399) (lf 119856968712216) (lf 3288719399) (lf 3288719399)) (lf 7969930299079227113608) (lf 9445746397715736690848)) (node (node (lf 50031738707987) (lf 3244363) (lf 50031738707987) (lf 50031738707987)) (node (lf 828761849185206420) (lf 123159932829786) (lf 828761849185206420) (lf 828761849185206420)) (lf 53331750395977) (lf 1876169)) (node (node (lf 53328528777241) (lf 3473779) (lf 53328528777241) (lf 53328528777241)) (lf 103916399665309) (lf 972895731106496662) (lf 16040911055))) (node (node (node (lf 385031) (lf 3449251) (lf 385031) (lf 385031)) (node (lf 12416589993) (lf 14630469639) (lf 12416589993) (lf 12416589993)) (lf 8412634141899923931268) (lf 105784551419033653416149022)) (node (node (lf 117110136316053) (lf 3260715) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452263) (lf 128654135607336) (lf 16040452263) (lf 16040452263)) (lf 129206509461699) (lf 15772475619)) (node (node (lf 981871590655615122) (lf 3359063) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 136901614182553) (lf 136354877866086) (lf 136901614182553) (lf 136901614182553)) (lf 5839151171) (lf 61030076801067)) (node (node (lf 6644080675) (lf 3441021) (lf 6644080675) (lf 6644080675)) (lf 8523341883) (lf 136903762026697) (lf 2105581))))))
set_option maxRecDepth 524288 in
private def p2458782 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x32fa487c9fd121d33762d28c330ae6290466dc6830bb933664fe89aa99af27c466ac9a7118930964238a35184a2842000c00114792fd65fa882299a71f0c39f4cd192322824497405d8eae0172667c87f13d523264fa88c8990f0eec2124bf593d627b449940038ea21da40018a4c80bb29343b6800384aa28a2000c003021600ac0138025027622f445f88c5110e21f44418919140e25d44f88c8707d600044128a5500ba2964423836f0cba204c669405d87d60dbc50f8a170056009c409832300b9232e0e8841480bb16945188a3917ea1a7c6054001918221fc49988bd110e281c0d883eb143e285c02e8a1d00022854212842907860b7c5188161119621bc44f80850a5e2fd452c8ccd908e150c4224c87918a220c4f888bf10fa25d445e8887140e24640ab810b0056009c6678cd119aa230443f8933117e21f44878a1f142e00a40138ccd069628b421283ed14620cb442b885907720bec6434cd1821600ac0138cd119ab29641fa884706de209432e881314aa334e2d28c0b14713346412885f14a9333e1b588c110fe24cc0ab8425199b0eec1e983c3145a28c4665c32d076533260428163113e331e4fb88ca998b209462e88469987172c2a088429983221c5038846800704540014cbf84e228a265ec02b004e32da65dc7e30ad2203265cc47b00ed32de2ba85a4996b0f0c41c4cb3922609c4658c88111e932be40a890d141227625ccc6950a02190a267c4710b6d000e0018b99147a07540858a1703c629141fa8a590ea2133a5ccc003173228f2656c7dd10ad2e6652a81b102162e62655c839191f27a4631c9fd13f5308e43e89fb10712e660ea8029004e078c20d8a45104a27a443e890f069628b40ab805d143a000450a83f507da0fc452c8a3102c20cb463188cb0a5e2e62001ca3d191e2954001810b184532a62f48832899f17bc430868d0dbe17742f085930a8e133c2584c338056009c6194ca78bde3296432883298471da45148c23005600a4013802504e223bc478888710fa24644da897506de2044409873b0b4a121c51c85e9194716242ef4ca197562432647ca3d0006042c6474c9f8cc6211a64ec58903c6291442385e5193719742ee4c998b12179464bc68d0bb932560148025192721cc1384c2d985a23d2648c6990bc5323e645881303c629144128c8d8056009c4f389e9110e21f450389750b4a28e42c485e50bba1974346884714b1322e1b78c8998522462643c69f0d420262642c5890bca177263ec58b18f9320e503884499032fbc1a34c7f8a06190a63ec6450c7931ee44f87cf0109245e442891698f31f7442a4c778b4a31d64ba8c7390fa315e4f488248007000c5148c570ed22952638c88312f531be24385de98db16944d7c9af13ae25e2635c97b18d3269c48a4c6793fa25d2632cbdb1225315e62b8a2898c7287c50b868d17ea0ee40e9885d05f60262630cc2f0989315e3aa8a4d18b2315a62fc84518bb279c62dca09140d31663728c5098af1d845244c558e6e314e60b89e698a300ac0148c4f8e3231365f88826989720641ad4c498d2e178a623c48f0e6d3116372871898872554616c9d713dd30864228c1f9852281a475c9e511d5000e08a8002924b221c492494b8052009c1a34873985a23d2001c2550006308c52a4003821606c41288255149a28f46108a35183e287401580250006285404288a110e6252c414849f13e2309626289579106255a610c02b0052009c61084a513d230c443e8a3912ea26ac2d2880f0e323092620c4990b96150c39b4c3f930627b45064c3d8d1e1b7a61dc9e5129530863ab8c2098731bb440a4c378922131261ac57d0ce212642e54c338aee1692618c5890bce177a60fcc1f185f2554616c881185727bc4134c29910e309e4f38826984b1d345244bef904e2fbc4874c238ea2293260fc02b004a307a610c82914a9307e26285330991307646788ff93a223fa60dc31d07920d0a60cc31b04aa0d1c39d890d182f28244da4c1588c21c62609c6e50e2d30460d186570a3a14ac3ce4c0f90c218244194c0d8aee2052605c5890bd21772600c55518013026150879e980f1f543cf4c058dce1e8c3c04c038dce1e8c5d18781138327e450489c098030c0404c4bff90be21525fec70300412fee28f82cb00ed2fe614d83b897ef206c1d2863c97eb102c204809897e71f8c42a4bf193562fbe4fe89e897db046408b8be497d70dbc39c8be9923e2f9e4eb89ba97cb095c12c8b9b973600325f1c0d70b452f8610e872c97bf102c350885c97bb05ec31e4bdb910226ba5ecc11506e12f5e23085a097ab09541b74bd38b9a168c5e3cbc712fd2f4643e890f06892f3e37f881c979b21b40064bcb8fae1e5a5e4c87d12ea168a5e3c88712e52f16396876504852eb6006822d17592f0e199833500412f063cc879f05ae147c03b4bbf8bea177a5dec7d70f312eee44f8bb980c62ede437889290d321a40064bb58e0a140c3ce4bb38e0a1c1c0104bb181ce2ebe0068bad80c621a44fa88909757282448c4ba9913a27d44b34ba78a021a6c31d4ba587fe21125d1c3d3106d2e8625285da973f118459a4b9d89fa113a5cdc08510da27dc44f4b9990de2e5e44f8084972b20d45c9c87f13fd2e464ec8a0913cd2e3e221843f0f2d2e3640d858d0b1e03fc0108b8b846a0d7a5c4c0ff0b79) (ReplayFast.packedGroup 6 0xfcc2144d9393f636463d18834985330a44da4cb781ca32da6c7c1e30d6d36361de84249b17078c09c4d899122018a435c65d0cc621aa6c3c3d31b0b35d441c4b95972a27aa6c1c5751b0303942d14d7f88c21c526bec86315a121ae31d8ab890d321ac4344d7b8922172a6bbcd7713e135e60728a031aef31c42d14d759ac627fa6b9c0e5068935c62308d6f8e2a35b65ca89ac9ad7118438a8d69935e16825ccc5911731356604287d1114a266c4e94d53850e0a2c30f861d02b6057c27584e5175d353e632871692b727d44ad43e5887e146c24143e387ca01c41f14d418b1618f268ec839194727e44438a0717493256066812498a3149c23e4c2f96d617bc5aa49ab8a4e120a4aac047027523d630386de829f00045128023142e287c0a78c2f00aa042c0018a29146a328c51e8d511472327451680ff1356052c0ea8029004a209c4f7888111ea00ac4aa84c5090e30dc5268271049627ac43f893313ce221c503836b1a9e10943a383bb10320d724d5c00318a2053c5148c2f146a328c51e8c9d145a00a4012882713de220447a827500562554264855b186e293418289e910fa26ac4f38887140e00045128d4f101a32546b44ca3800630bc51a8001144a042c0158027004a20a44f389e913de221c43e8881140e25d44aa84c5090e318451c85a5186615cc5208d530bc531862f58ca2985f000c0a78a290052009441389ef110223d413882550ea629325c6c2551925053e0a78a3d0ed628d40018c2f1ad5053e0008a251ab2000c0a78d1c8d831974698414f98c2053c51c810b19b62904619897510fa27a44128002829f0004512837918c2042c50b802301fe2e340a785bb0d821772630cd391a82000c51c876b021600ac0138c610bbe15cc63b4d419ada0004512810b143e285c01180ff171a053c2dd8d410bb935b60018001144a0de468e4d698f421c745244c61946a121c6304d63999e2082630c02b004a31826aec9d712a930be6178c3698a3000c6288d1d993a28b264ac029004a0de4514827104aa1d245264c5180060004512802b004a347441489e913de21f4440897512aa357465e8a390c0228d461b84c5149a121c3a487f90eaa29245148c51192a1b8c12587469abb357468ec0031ac628e468e8d5198ea32f268ec003105227a443e89751a3a27ac43f89a313ce221c5038d509ac7000c0008a250216287c50b802301fe358c51e882313d627bc43f88811346255468e8151029e35a426d8a3500aa30dc6b5c755149935a60ea85bd0b82162c3688a41148a359e32f86b29a3b000c41189ef110225540008a25005600941bc8a291a3a3254526824b0ff21d243a98a49146a314426286e31acb121c3a34d638002289407f810b143e285c01185890bbe17742de85bb099a154c21e85270d7e12c423f874f00aa05346a0c19d1a8135861ff8cf89abf29443d18a48986f00ac0128c369abb00045128a3d1ab317ac6ac8a389ab70b8c2144d59800620944f4887d12ea347a6abcc6713d135561dd88389aa3042c0158027147a354451c85a5186615cc52085dd1aa71a5c32e8d3114b135460008a25021603fc2c4814f0b7617740ea86c10cba1acc5224d4f8f821f7452c8d4d87ea21126a5c37d1065352665e8a3c9a8f20d46a2cc5b13f1350e3eb8bfe9a8307140f84d3f93fe20d269ec9fd11e134ee3348d308007000c52a4d39945a00a4013831b068e34de488887f1a6b27fc699c3d3107134c61fa88469a5f19a467c8d2d987e172a695c9ed130534a65e385ca9a4f28244bf4d25982e26a2691c7510eba343e6918a4c80071da45148029004a000c3a8875d04e229346878a489a47340c5244001822a0002690c4910e6d345e2c5881c99bf1be440e4c9d8052009c18d8c80991b14d466f4a1d8e5a16d41b040018216000452a81111439264e4fa8992943b28f40158027004a20944f489f110fa220c4ba88c50276078c5228a1d14b2326468b4a1d804a009c41289f11106231409d81e3148a27a443e897513ce221c5038919147a0fd46468c9d102628e46198a1c9a3f00ac01385a89a3b095464a4a1d943a28541fa8845108e0dbc2a1867f05da229e4ce887b810a21ec4534001822a000268dc3c9072934462be865f0c3d341e40c879899bb05ec3214cdb8b22336a65fc1e3027501764ba89fd1341000651e805d0001309640985a480bb17bc52285e91a2228e2000c10b000228f402e8a390ece28d46888a4519ba00ac012897312ea221c43e898b12a2131424385e10bbe197434185731a0d017601380250b12302c2ef865d00ba2204461813b03c6291464c8a5907ea309202ec5890bbe121c015802511ea25542628a3500ba32fa612c4871849346621e84b0984b00ac01287671849345e2d48a389a2b1f344214d1386360d1a688c02b004e00940f1813b117e21f44ba85a899bb00ac0138cdc9a1f33dc6814d0d8f7601da47bc88511ed23ce4f688f29a17316c4d44d099a0220e2683c61f148134166368c149a0700ac0148c44800304540004d019726244267fcb9312ed33f6372873699f71b9439d4cf98cd2211a67bccd911e133d634f8cf38fe22152678c8c519df220c4f8882499db0bf404c4ceb90fe268a674c97b1072220c5014ce78cee1f244254ce5921e24c2671c66d19c31adc66fc537108532fe01480250eda)) (q (ReplayFast.packedGroup 6 0x221e74286b28d771aec728808b010e221c35f885110be1a94566862b104a27a443e89fb1cd539fe4f48e7990fa27ec69948879ca22ad435d80ab015239fc5668887136b3a0c40648878f821f743eb8e57158a2b2441389e713d2221c43e89b513f61cdc41a84911cf13a0e3d08df29cff3a0c3e087dd0fae395c5628ac91cfe3a1e3b48aa09d0b349c4cf4e7f84aa1d7439c8ac1136a1e8c73f4e83815602a440687510eba1da43b387a1158a2b045508aad04aa1b94248873b1d0326d473fc88713f220d273ec76b154139ee56487d7101939e63d18aad1cdf1d7c5604e578fba1f5c56286ed15911aee72886bb0116021c35586450d5939467378e5115a21aec32e8e57159a02ac054882313ce27a4443887d140e27ec42188350f821e844064e578b1217a472b85df090e38ac6988a0d10fe26e43b4875115422b1473bc6e51b79395e2f485890eba1d9c72b8d4b154a34c473ac3d31ccd39ce41c822b1ce3281448b83429cdf394432e808b010e1afc354862b1cdb2b440448087082a34c4503888713f239ae41c83bb07a60f0c5528ccb155139a607f81549ccf351441c4e65904a2b32731c8351cc335144214e5f83c60f4c72ec6b31072396e63189a09cb31bb439b4e57810e29840348a23024a0074061847f0b7931be0858c6e9cab0c6c1a14e07890e381a726c0d71c99394e07c83609ca30194034868d0d2e195a727c38301fe0e1a726c4510b79392e70c881c9c9308ac6094e47903a11242584e45910e281c1fa88489c871e441dc4e418bee352a71fcc1f108538f61d98aa89c771e8438a4e398b42305c4b94e3783c61aca71ac0e5068d38ce12a87389c6326a4717c88713b20c6c40a4e2d941a24764f6891c9c571d745604e29941a389e4f689b89c4b08ac1a18c651829388e5088c710b41387e0728d779aee209a3bec98b13b2281c30e881510861384371877d0f821e5c5644def8dfe1e5a440c65d1bd91aee35d806900ca196c34186588d77197404580871c3e2b4435586bb110237ba70fc06900ca196c34386589c37261c4d389209c33006c00e87089aaf26044fe89da978f15d424884610b962f1c2d04bfd94c2288c3808bfc99d737fc54e4bd3904a355c6fe488383c620943598ceb13d52206034806511021afc32d488190662f4c55a8ab10cba029c0528881154a386454e814d06fe035c550831b15622ad470d8ac104560d1c48a888312f637f270dc5750ec61d2c5568ac5092234a66948dfc9c3322047008aa4910315d41be837b153a2a8408a85cd12fe2614443888112e626ec70c8aad0eba2f5c5604e19815602943b1875715822b1437282550b421cec228848709bd38062ba80e51c012f4e03480650cb6042c5588ab50aea19745e98e1b15992f4e558865d0d7e3864552810b156a15d470f8a9d01ca2f4a70fcaa502162ac455a8575014e02940438a6102560c6c00d80c3019603340aa837f1542387c4908883130e173270fc08900ce0dcc1b8825507d60fd41f68ac515a22aa442b83b90fce0a9270cc0a7014a021c5308e191c3e2b340948e2186fa055270fc10b156a38762ba8e1b99de173270cc10b156a035c2ba8bd29c2f349c4f34e159bfe384e4c3811507da0c8c441892106e138067008dfc9c23035c072835d1549383e2ba8dfe9c1b0c6c1a24cef99de261a700ce0112e5382e2308d69182937de4158c7315921b9c3d187171352221c4da87671bee2ab2704c5750b41381e3e087369c03221c7004e058f8221524c1c98310fe380e5068d3a9c0325fc6ffc1150b9937e66268c149bb7376c6fc4dfd8aea168a6fdca07110e267c3594df995921b9c6398d6d0e2d37de03480670e161efc56486e7015602a440687510f8237d66908ac49be72e544124df190fa36ba5c8c8151722209a6f7cacd1bdb20946f5c9e71bd3221c5038d309bcf141c3214de587de327a6f1c0c30bc5378662687169bb71e8c5644dd9942624d62128885910a24d26ebc2551541371e3e187369b2719a44214c73959208746c9887d117e246c4988c73159a375c3b48aa104562a946e3832d06be0d6c06b83bb1bb62ad43d18de11bb22a726f0c6030c162ac4556857508c216946eeccff1075371e3738769154208ac5528aa91b8e035c6ed8ab51bba2a74301860b15622ab42ba84610b4a25cc6efc88713b236aa6eecaa11552371c06b8ddb156a376608a8dd89bb717bc2f985f7157a2ab454e895583c625526e3c21d014e02941af836306320eec1f6837106de042c135814b08422a740f18dc7157a17bc55a4dd9826e04d402381e3155a181455e4dd798e620c45664b93972626b2639cc731b253756248873a9ba71f0c39c4dd184d6108a6e7c45f0e29373622a84890989372e2bf88689b93197431d4dc78632371608a8dc387da0dc26e0c4510b7d36fe3d188369b7b095439d4dbb9b222b226dcc5790af62eba641c3f5190536de19783310041246648c8a09117936d63738db38f461c526d8ca5d143e026c06d80e3175d36be4fd88349b5b0eec41b4dab864620526d4c36f123a369e43f8a0d108936961fa8374979b173c25e813691d30034474886d93ee21b2437c86f08b62f326d1c1e117772eec0424da1822a173a6cfc2bd056e10aa6cec11506e5366e18d83709b331e1c3c1851109d9364e6c98ac89b2f1f0c6a64d9583b6) (ReplayFast.packedGroup 6 0x25fe504897f0b9d36de5118a611b6d3be667f85a092ef27b44bb4ef78fce2152771c669134b078c35989a5134e284469849ad93da26b276cc835190727e45048c829d8f261c4d38a1110853a362d0881306e123064f688c097873b8c50749bb978626ec5668ab500ca01a42f485ef0cb52f0e55a838f0b221aec2ee810b1db22a947638bc315520fb476a4bc3871e1aec55a85910bba042c2ed8a2314c22f0c222864307563a345688ee187ea3b52763c38f13762b3435d8ab50b22177476385db14c2022c770811f103a2ff4224876709613b862c885dd010e288c530808b00d2049406185bd0b22177400e85db103a3b8437c84cd08fd3b661c78ec70c8a2af44dd8acd0d762ad42c885dd0112021c530808b00d23a2454e8125192a032c77b8ad1103a3b84321878f1db13bde2c885dd0196022c0348ef907d60ffc77b8aa89df316442ee80cb021620fc0448087011601a420a81e31dee2aa41e18323084a33441b84ef79d360ee440e8ee98f2a190a763c6bb13762b3405580a700ca01a4763865a9dab0c6c7748d3292a727b44a949bb93762ad243fc5e710fd391e04480671446298476a49bb93762b447238825015602a44f489eb13fa27b44fd8a0d106a1e844068ef58f823532779c0ab01521e8440687d50e923bd45644e479c8e20944f489fd13f63bcc41a4ef58f462b02779c7a1071e16440448067144629843a48ac10f462b243fc86ff1d7d391e4dd8ad107ea391a778c18b0d653bae37687c31c65391e723810b1dd53bbe1b08aa49dd72b144dd8ad1071e164435d808900ce01945118a61011601a42f185dd0d9a209432d89e913d6179c4fe89ed096227ec5068449106a21143d087c10f863afc5644e479376207c1c785910d76219c36685db1aea3bac5548d33154a0cb47238eed99120dd2723cac514c2022c12a8aa10ed6391a775ccb506463ba64ff891d06e1248e49b892298ab31544104ee78f823b961fa8c209d7f20743cb87990a06085c75f4c558dca3152771cbe70e6d3b7e08585e293773b7c1c785910d7602ac053808714c2022c03488630dbe21542f887c10fba395c3eb8ac5104227bc4eb89bb0e6e121c77185e29dbf0e3c2c886bb010e0194530808b00d2196c41089ef13ae26ec76f87c10fba395c3eb8ac50e6e121c75285e30bd63b8e0928ee1803a032c6f34edf8d763b7641089e913fa27ec42a8edb996a21f45544ed990ba215443e840c9daf1e541dc4ed584322ecc1524e8d8d763a3442c4ed3810e0194768c0d102f93b3e00e84ab024a178a766ca2314c236dc40e4ecb81960eca764c1e30d710e3e0328069071e196274ac4910b961cdc71ecbe71309375e5068d30936b1da46eb48c59c52210a1c7c6bb015626d4053806500d2195c36f8ab9118a2ad44328acd104627a44fe886313f62b4441a88390f420eec1c748c58b121aec05589b5014e019403486570dbe1df435d89b500ca01a432b88c5158202ac05386df1572297404d8a1f104627a44f589fd13da218c4fd8a0d15a234cc41a8839196a2a943d687ab0f460f5c554806315920cb444889f507ea227442288470a8619e404287cf179e2b12462c9b500ca01a432b86591c7a1aec7648acd1d2a1aec3a48acd0b12298404585db0bba042c462875f096123162c4843d094216f455680d701fe2a7441189f1134e231409b80471d4132ae1dd8caa9d9302ac0538ec790ca1b7a762c7c110893b0e1968cde9d83218c36f4e3d8d7602ac4da80a700ca01a432b86df1c7a35f26d7c9fd0f4236ba71ecab5157219cc41f857d1a62282c4fe898d0c3e055c736477d90ca2b321c7c6730afa27a44f589e713fa27b4504898d141a1df430f88470632055c1f5838f1c79375e6eb87389d7f2f0c1514ebd86622072752c5890bb531a64f789d7137638ca4dac06500d23a944da8ab50bca19624bdc97b18d20d1275dc4611d7331d42d049b59d4a019403489b5159a17ec32c4eb78036007c2cd49b580ca01a44da86589d6b1b9c38b4eb386d61cf2753c37117da0dba450c8a1010926d655c8ea70ce62b4475286cd0bf226d2756c7c10fba37d672b8df4936b2ab405580a91d5a26d2758c1151d5f12442e74ead8f821f7472b8ac51d571244754cc5510413a9e4128ab90afa279c504897f1d4a019403486590bfa33aa752c06500d2195a751c57d0cbe37fa750c76115413a7e3e0880c9d3b32241b84a1d934e269243ec06900ca21f4431865690ff16245d0487d90c63a341f586bb14c201a40328a23157a196c2c58a1d103a0c645e1832d07562a9432183d3087e20e44fd89ff10fa21fc49889e9122210941a281e301ae2a742de86031cc92876746884f0d762ffc566882510320194034865b14c2288c4f4887d13f63a74564883510721e8c1dd8ac1143a1bf437d83b702f6008274ec9e910fa27ec40c858b0d7629845118bb302f6190c3ca8d55076d3a6e00e817b1bcd3a5e26f8aac9d1b217c74686bb00d2019456688630cb63a5c74cc7d710b93a5e50e83b1065a3a566c38aa4943b2b240448067054a086410b820d104a27a443e89fb106a34cc3d087a3154a28745604e9393821e0a748c35d06c208fc1c34e8f9036140c5da83af0c853a3642f83bb1d1736145664e89814e02941be86031cd13a162be8dfe9cd715cc40e4d3d9a7a27ea728c1e31bfe))) (q (q (ReplayFast.packedGroup 6 0x258a44bc9d1112d21e64e8887890eb274443a496193a22582447c9d1111d22a64f288a890e3279443848e393ca238a45cc9e5117122c64f288b0911b2794446458793ee161a4aec9f712b923ee4fb88fa91c327dc47048af93ee22ba47cc9f511f1239e4fa88e6916b27d445a48d393da234a4b7c9fd1e3d22964fe88a4831f27f40c7493d93fa2632493c9fd124d234650488d0926f28244c541bd926e06f2060c937018124ae49b892a918f24dc46348a3934e228a44dc9a7113524ee4d389909273269c4c3443b93ae10ea40ac9e31029240e4f0881491a7277440a48d193b22052455c9df1029161e4b78586915325c42c3443b927610ea452c9390875228e49e843a8587240c16141bd91a606f20c7c8d1031d030645580c0913722a40604085914a021244bc8a30109018e44d8062912b22540314879912e018a006c879001921de43b800c90eb21d4006487190e20032604c70718113bfe3728efe97db00e45f64be580762f927d2c82516e1034e06880d29d9f00647674e9b8b323a6a795c6e51e55334e3768cd2823700e408d4c078dfe301a186c0a10619079604f81e481d7009c07540ed804e03b2117c029045d08c6014823084b700ec12d449b807a126a24fc03d093d127601e849c88cf00ac233446580561192025c0250095012601280488ac7028c2b1456181461582026c025009903a601380e89a33011468c4c51806631424d5c033135532560208c94896f011425b44af808a12ba259c045096512d602284b48963011425844818066120202ac03f00a915c60558570820700bc0814105805e0412083c02f020d0c5e054831683df029c0f741f3814e07ca028c03f00a107d605381f480a700fc0294c01808a3002092c041024904a60208128824f0104093426580860992130c04304c104ae020812a88fb00cc23e4109805e0422124c031049107c605381f084c7010c13142678086099a241c033090511fe019847e890b00cc242424580620912123c031048d090e01882429ec300bc7b04f018a363c021f2c03307c93e8e0f184249f43068c32d8f9f80ea0fa27cec5010c753e6e280879c987312b43a349db93fa276c61c4f99983e33e27cbc5010ab127164eb89c49f1b3e344124f959aea36fa7c9cc1f1b253e463c6864093870d0c488c9ed1221227e4fe89c291273df43e48085113e27dc44988350f521e9c0314f8f85220c0a7c6c9fb13d13e2e0e583b29f1315f45a04f878f661ed403b4f85895a156244ec89d01093e0e16582a49e8712447a14f818d1a21627bfc4911cb111a626384c9085e11a27bec3db10713dee17782ed06dd3de62038f778cde211a44cc063133622627bac6731ee715f42e54f71901e1c527b7c81b07653db641c8c6313013dae08583729ed31b945a3486d90da00325dbc063176e241a683cd070761250e4f289429ecf0b8416f836e9ecb0a7c1d84f6387760ec24a0c96913ee25027b0c0c50326041a7afc21304220ec27aec8190df21bf47adc2a507613d6608a8ada93f727f44fd88369eaf0b1c1d84f558f8221727a9c2570de21ce27a8c7c310852ea65d480849e9f198c71f4f4d85420ec2765c3351d953d2e34b885c9e93164440e4f439e861cda7a3c4ff089d3d162be8b429e87203c2e74f41941a210a79fc3b9076206545e04e4b8f421e62686c7bd1a19034e0698e4a9e7b021444e8904928f27d44a349b993da26e439c4f3b86460ffc1ca4411839a0744605440f8822024c2074f3989223cde4108e170ba13cd64ff89a31de220e2799c4070cfa211a6d3cda713713cc617d82a49e5f198c4414f2d8cce1adc29985ca9e57208c629873a9e530d7c1ad819f02093c9e1e18b289ad71b946b54f2586463c8e1f6836e9e430c6440e4f1f93b6205278ec4bb0d612fae3768bea99db010c6764f1b8fca3c6620488569e2f00bc01985bc9e2b15dc5eb4f138456382a788c5910c793c3e2c485e90b7530362308c0d0e2a2f6c4ef4f0d84563c0c7244f0b952a0262784c1cd0bc53c1e31e863f0896141a6d5c6e50dce2df26abcdab1aae37fa782ccf704e122764fa889c9e0731941a14f01887e141a77fc7371a4a1c5277ec8151aae172a76ec02f006616fa448cac511222b444ba8acd0d761f7476e4891958a25d45668ac113760e3c4488abd0c8a2ac42ba8eb908c227ae3a98aac912325d45668ac11376026c50f8669104227a44f589fd13da27ec4d18a0d107220d435886b31b2633e40c582c10f461eac64682ef00c61f4444889cb93ea272a75fc227079e0c7c1a14df7863a0d0a5d9c5a1135e1c624bac38f12ea191455e89bb0ea22b1435d8bb30c0617fc54e8aad092220ac3ae8ac10dca37dc75f8d4315a219a471b4ebf934626844f689fd137227ec39b87c11d7d3bee18d8bd897670e3c4ba8645157a1d444dd86bb0eba2b0456286e50ece2ab42488bb30e6e26dc4dc89fd13da27ec5068d9315a22ffc3eb8dba9d7f02ac054880d1d2f1e8441a4bb3958a1f045ff8ad10f862b24334858b0112019c5118a6117663afc3d088351cdb27e4503ca09140e34ea5d9c76717fe162c5118a6100d22ecc382847f0b7a03147364e878156029424384911d2d25d64dd87510d7602ac053806500d22ac432d88650dbe18243028a9d155a2b142ba84911c5611842d0897513fa254426280471d0d) (ReplayFast.packedGroup 6 0x211c336866f108a0f2418e892507260ba41ca8a03143a27fc488897718c6185c68f90b121222a7c5338897172e233c0b180e70692168c0fd9092a12325dc85888470cde21141748cf912220c746fb83c7078a0d1410f80e5214e424485450a58cde34cc4ff8ccf214a209458050b3863a0f1c1a280df02c542c62bd80df0b45429669989ff12ee347c5018a1d13f2316c6678911063a0f244128df7078e0f141a28a931596087c06f90a4a15f2f9c45550ad8dca3892661c67b198542ae2a085ca9a5b19ec6968d14a15329ec55990a4a14f2a6c53190a588ae41f6336907ca147038c09d50a1913a2e5c8498d770b42118c22d8d8901ba21b284fc753160d4276230909ba1263ae284cc6eb0dd221b284bc6f70df22db484ac7c316dd424e2bc857b10d9115e44e88a110e2115c6c450918b2217dc847c91b14160dc44238c9b8216326a846c0e701be362444a8869111a093c0258270a11715d45ae5089813a028413a508788c216844078c14a10b0b8c176826ea10720944f48c67113a22846c4845710e242062bd80df1aed115e2bc84570b4141fe66789289ff30dc47bd8ff9023541f664686b0983b058c60e828ea0f71d7452550798dce2d6283bc4610b5141d62bc86f311a533960728fa319ca0d12839c707052e1e62838c5750b9941be08a8ad2a0db15d446943c7863a0f1c835c0e7068941a600c80150085419e1a28185072941963c185110f0d418e37c87b90e59418602384c8a0bf08ac5f78df6a0bb08ac38e505b85d2332282cc54f1e0137965878de51619415e4b38560a0ab1f2c42243c5863a0f12829c3470b3f203c2cf8718a0a33574461504f8af215ec434504d8cba042c605504b8b0a21c2824c42f093d411e5618a8b177539361158cd9121e1c647268346a08b1f0c5d250438b0625ba820c253049e2e6a81fc3bd068940f60f086b2927f076444e893ea0771f0c71f50398abe1ac281bc82316fd0f161e29035844e0d0a819c5850b0605745cd4d539252263c6a98392a0630fbc7ef502f910a284a814cfaf07fe0954814502d923a3f7a815c55d177540a67168fdea04f09547ef502587fe0dc2811c58d08ea113a810c40308022eea80fcbef14c94076075901b90ea22ca80cca0d202f0c8c469501582be2eba809c0eb068940464588894a01f274c3e8500d8146027c35b500b863625ba7fdcb6b16aa197c5b04ab99572006400a801713150036233800d128910de21b85330b46168406f84bb0a263fea804c90d14c9401e18e896ea00b20945b3500390e22332800c1ab016e060c0b04fff88b612727fac6e50dd63fd27fec53d172d3fee233893f128e21a4378849c9ff322e44504ff792de282a7f9c6eb0dd21b9401e85a11bfa118406f8ff29feb00f429c8ff3893a00344a64ff188c616827f7c4ef10e2257a7f6c6e512dd3fae32f8b1e9fd32c3432f8b0a9fcf2d145a1865f16813f962be85cc9fc720944f38c5b1f5d3f867f08fe316be19cc5a94fe38cc619a45a84fe196e62d7432f8b689fbf0c8c1b74fdd85261e6a7edc5bd087a177a7ecc69f0d4200627ebc3ed0786108a7eac2a11e7d3f4e4f0899b1f2a27727e8c1150ba13f3e0e5817e9f9b343403b847b0e593f2e17d82ff04353f2612f87469f8f0a847c387989f8b3e1c3cb4fc3812e153c7e0c79f14120a8a7dfc0450082177a7dec1cf02513eee2a984b69ba71bb46e94fb59f6a3ee65c287a316f53ede0e5817c9f6b2e147d88b7a9bb7376c5604db39b5636ca7d9c9dd13363ec637387149f5f0ffc4234e7796f62c0c73b8b809f5b024c35546a78e0e0cbc40e46a38d4e02543514fab812202343554fa98ff21ffc3cb4fa78b1a1c1440e4f1f839e04aa767c32f103a083c1ad4a9986ba0d8c197824480ab029402a4337801e004419b4a95822a2b7a548c01f042e14143cf4a8d9512195c2db4a898b7a06842db4a858662163c40e4a818116021c3524a618d76192c5304a5f80360cc452f4a7d80e605f253cc031005e0d8a53ac04500861d1a538c6e504aa29b64b7873b0b8f171c1b94a698e5a27f610689fc94cb08ac60d4a618c521934504807694bf03e4529c35f06ba0b4c1224a4383562272511c22b0685286e1f68422942f140c2274a098f2e0b2c3cf49fd858e090a4fbcb8f0df211ec282879693eb08a460949ed8b263b3a010ca3f0041279651d89e493c7291c4f149e194ae27824efca5b13bd277652989dc93b328dc4ec49d7945e275a4e8ca2713a1269e52789a69337292c4cd4991945626424c6ca331319262e521898a8133288c04c49879446261a4b8ca2112e100fe016803e806b286401a492d804624b202ac02d00a90146016805080a700b4029404b813a012a024c09d0091013604e804c809700dc0254049806e0122026c0370099026650d80988033006404c4017802e026200ac0150131008653e802093cb29e401049e3950a00824f0ca950041277e54c802093bb2a4401049d994ea00824ebca6d004127465328020934f2a34010499b951200824c8ca6900412636538802093172a04010498794c200824b8ca5f0041023e0478020811b02340104045808a0082021c043004100fe01f8020806b00d4010492d942e0082048c09100410106020802080c724b4031400d925a003246ec92d11b902164cd808490ef266c43b49639336)) (q (ReplayFast.packedGroup 6 0x475e1d982c907710b9617282010519475666583b705f23e0a8e9c3d3045647328e8c3d703ba10aa8e7c37123660fcc44e51cd935a244438b91cb90220d0a8e4c1c503dd471e8bb8714a38b2af400b801513c5470e375831f11a52eb61128baca3830f643d68836a37f1bac18f896ea37b00f45dc91b698d70f241a28c6b0b4546ee0e38124a3731c0438189dca36f14fc8dac1bb172d46ce1b882eb06e546c62bf84890b9d46be06c8321068946b61e98911135a0d2c1a180e101b2204418f87170e321eac3d68455175d32e62dd85bd034632e28d5c7290e5614b27e0c8191f8146a600b80190081469e33b8d14a34b15fc43651a3805e00cc2e051a18bbe154c68c519f814602742648aaaa33b19dc421519b8ce62d528ccc5770c3d465e0fd82b1051d431e06f90c6a32b24a450683930eee21128c9c9f9126e18728c8c92b1409463e6388902a31b15d4579518b9e1e16f43279189899a10f423f5185a30a2e5a8c3c58b0c8a16ea828d05120c1229e453867ea30b42644685183888a153425751819c4e34ac8af517f8c9e11fa8becc6b0b4945ee2488b2ea2f3035c2d2517797b622aa8bac22b04e145ce05380ab13761b728b8d08904562afa8b7c45d098545ae8b580a701561aec370516d8b1216ea8b5c0a701561b7a8b4c03d0072173a8b3c88900954596031896c9333225c5cb89990cfe15dc5dc916388ba16828b0c5f90c8a162c8644ba18bda2e82878c3ef21e2211a8afc49122bb1cdc40785caa2b70f3441c515993463cd481c8d88a2af0b8c1768272a2ab0afc41b51538f5220da8a8c1e30851453e378824f0e7145362db914b887e452628d847ea28f440c2df4e5b9cb61ad28a2cd3714c9450e5dc81db06122e5a8a0c5dd0216370a89fc88d112944f60f180eaa27715dc2d051398912448a89bc5890bce16da89ac0af023544ce2f585baa2630b84139512f87920c746b9cd371ae544b60858ed4a257318c48d51298e5a1d8c23e4d019a020d12893c5890b163f825e1c7cd091e2f0c68a512588f216f2891c57f0b9544866998e5b0d61447e3d68d88a23b15d42e5511b808e41842638453093d446649b899ea22f1b9446951159f6e1902883d1070c75444e5c186e716f144461de8fa2a21f1c1c40e510d82b6187a6b2c24b1ac9442e02384c4a213072c06a510783961902882c4e10f2d440e0c980c5020544060c985bea1ff249c4985049808e131c82484c8a0b70c741a283950726037c0da905aa1fb121c26350fb904a03944f4890f207d439602484c69bcb0a0c3cc4005800a2c6487290f11bc9439687890e4a1f30f2c41b82b5072543ce2ae848d098d43960028b1921e62c3c8728ad521ef32d4502888521d143d63d689f4a04b0c8c81250e987de43b2872cb0f07fe3ebc5d28d6121ca2c2c63190e8a1e700148708b16a1cb20e441a83cb079a4392878d097141543be28c8570a1db0f0c7d150eb88ba1322874c5910bee0c8c84750e7954a005400c801713ad4396587866d0cde2a8c5358a2d21ca2e5c5dc87ab0eba2c42872c7cf21c71d4458950e1904a42e64f4909798c632d2833d08708c21eac1108db90b41001684b800521722be457b83ef20cd42e68708d372172361c5b850e1800a0fbc8338e7f104a2d9c69b906714ca1d745b050df8b1216f286cc19d02a9419e33190bc9f4b143435840059f4a00145b9861707da34dc83350d590f2233c1b890b3836202dc0b15067a0ce0c741e483451a6627fc4fc8a05123a249444283951f4602c407588ad11920dc40d88162999306ec3338b9691ff157426140058c2e00141f78abb15060c741e48d8716e234cc4ff89f91222249462d8345072a21144238ccd030a02c485981b519911dfe5f78344800b3e9430b83ef000a1dfa466c01713211dfe85e906714ce2a7c18e83c90cde19b469989ff13f224444928c5b068a0e541c988450162416a1e2c01713c1001630b831d0792419c86c8d3313fe27e4488892518b637dc1e2834514ca0e541c98cf9108a211c10f80b105d219bc0b188cd119e22c447f80eb051e1f0c3bf88d31152001486a8abf0e962b0a86ec91b21b7249c1ca5067863a0f2483350d98c2e0c741e48d3313fe27e44888ccf124a316c6fb83c5068a0e541c98cf9108a211c10f80b105d219bc0b188cd119e22c447f80eb051e1dfc46988a9000a43544128acaa1af209454950679efa27fc4fc8911124a419a86ac66d0cde0c741e48d3313fe27e4488892518b60d141ca8393108a036482d50d39b0e2d32868c0af0b021732867c00701d543363e18b7ea197157435b4001804e00940008136a19311e42db50c79bee0f14862c21f175d430e2c080b70b99430623a85b6a17f233c0b14fa59f4a425e84b8b02a17706b435950979a6627fc6678911104a29945c390918eba2dea7d2c3ef21222be47d29097217642f673a8846a1770c741e481b5072a24a448890b994ca42de3ae8b6aa12f3e9484b90b3216b39d442250b38f9e42a63a88b6ca12f2aec5418617212e39d466650a59192362284bc3c9112e233c699831d13fe27e4488892521660e527d2caf9063a0f245b8905f16d63e944f489e718c6249c62d8837072621143d0877705061f0484b879916dd424618e83c91a6627e44928c5b0726211442382e921224292853c77f051d424669989f918b6) (q (ReplayFast.packedGroup 6 0x27842e18915144e0c6c017802d2532166c9518a5b07ea4a82951c339066e01b403580130022003c34392a307d60fb442e898d07d20ecc1d8817901314a960ea814ca5472454513831b005e00b4950c82513ce27cc5d5888506e2042c0a681d5253f0f4c212529980260044007929913c136361f68d8c81330bec04c87ed05494a6641289f3110a279c5d58915144e0ce4036806b005e00b41f483d3253a4a640a6529d8b860c6c19b80130022003c085812b038e0dc40e683ed25370ecc4c65299922a289c19b806d00d6004c008800f03aa07ac21283eb07da0fd44c68a5b07660ec40bf868710ba216417d86d1054a3e7404c507b922a289c2fe8915144e170c94983d30636004c008800f1b0e295c684834306fe2644115907aa52700bc016800f02a205548f2c1c1025546be22d88709f9f211c66688a6922b003c0098011122a48fa6b9c3e90765245618d80130022003c672891513c933961e98d72922b33941f983f107a6245452391a324f217fc51f8a371f9e34d2865c66721953f3e08a831b144228640118911123a34ac8d7834306e646c40fc886d19922e5c2468fd099cb003c008801307a6245452381e30636339421289e5126649e448e8bd9147d2f367e7809905f60ee24bdc7d7054924569498a3f022a0c6c1e9897b0bf6181451d8a3701ca15d48f28345121a24546938cd5179925ee007801100260f4c036806b06720fa49498a3f022a0c6c19b802f12f627948c38ed507d60fb41fa898d14b60ecc4308fcf10b1360e4198769070125ee072897b1b054a4e2f78f17252628ea94bc3d3063635ca94acd3706894a4e1e9921b8636486a8d1c06b006600bc03785bd2346162c32b5291826e24641b9517d845645f2680cd01106d4a3e1308746a51b1f2444e528b880e0dc4944c1b9108d4a1e3d58834a50b02c40b05283880e04441b84e17904a385c2e752818682167a93fc58b0b7d49f633188470c3e0fac93dc157076549e62f48f178b123c5a93bc6e51df949d621884eca4e735541d9527192460dca635c57718d549be6bd89a6a17719ac85d526d82321732935ce171bfd49a62f185e70961499e34e863aa4cb1cdc39e86ef17d931ae0728c6aa4c735541b0526191a2279a927c0130022003c2bb8575249d497e2f58124a4bb0fac7bbc65d10b9100e2018f76a4b710a40c58422a4b3144c7045257a4aa10940c48dfca4ab06346fe52538bea1772928c3a30545493e0108697131549363438858a4971fcc04c5249880a491e7bd8844a42b0a7c3cc4337866e48544f4524587ea0dba921cc63106a4906633896f0e1a168219bc0130022003c19b882513c148fe6c389e0a47b2fbc1a1523b8456378291cc1d103960ed290ec10b03aa052a904c1e314f32fd42124337a43a28bc196833714f201b403583e69467413c46f822e866f4874517832d14660fb40098011001e0dec4c8837d13a20cdc9048a3b105a1d9c3ae8751146e292c4d3804708c248de37282551fbe246c48f8cd9196235745f3871504e6132439c87a1060a156c74f521598c6485291ac06b005e00b40aa8151024207c2919c6e90dd621a28bec461182a0d1c407917ca46325ec2d4522f86fe20ca90fc25504dd48761e983372412487451d4f039e06417290cc6dd10561b6219bc011001e004c90c89d7066e48c490f8a3aa4371d7490d8a4aa43348bc90c8a26a45f0cdc9188a3b10ca48ba918c81b0bf63c5a917c319147e04541968a3324620fb41b8892300260044007837b132215d440a922f14961d8c3a58a3723ea269a917c0130022003c91786e513b21d5c5275231866e28fc18c88330bf6181451d8a3720f648be2ba920b0dca1244916c90312723682915c37d144d48a60aa8151038207c2913c05d0d65488e3b389d89dbb025c2064337947e291c76e806b00de195c40d865b1e2e17fc009800f0022180c4e8875d106220ac3a887691496004c0078011134e1b9451b84910632264419b8a5b0cd23bf42bf85810cd21b942488a211432008c5e19223134627fc5068f350d6640e441a8843108e07643d6922585de2eea911ca211432008c6958e270ba2488639d811320810cde036806b24421a6c34e80991e360f9c53c8336a443206c009806f17fe350c42c87e50fc6141c04c81c90c85482e3a88a4e9dbb206c76e8a3b001e00440098a47147e482c513921913ae487e1e9921da0f60c6490dc0130022003c3a887690ece269c4c890ad146d4866036806b065a0df41f38a78a42f039c906c46308b62eba905c57500260044007811503c648344be8a051b0232d49055215802600440078cb5131a0cb4909cd3313ad484646889f8a41f153c320520d8632004c008800f118e248c09a837101ca0fb4905ca2f065a2632904c81b0bd23c5a363c1f503de1b1c903c1c310b148160e281f0a4071eb41ea883ca2db17948b64eb5845a3ad23dcc7b90f6e01da900c2550dde0dcc8ffc11710e147f607f835ca3f701cc03887bea3f30eec1b051f78b9e38f671e873aa3eb095408a8491008e36844c289891962231c4918273027210741ba51f3892e12645cd51f18aee36028f7c1730c8147b67048b4ea3d70f4c4fd51e991a6479e4ff8836a3cb15d4072897b0b49478e4b7891aa3c30c3421551df822a2baa5e8cbd1123547761f68b2ca3b70c6c8ecc3d30689) (ReplayFast.packedGroup 6 0x293c42e924b0fe61f9c0bc82a50771059650c802302ca1bc421a886c82cb3d5439f40c1863600cc51f8223148e20944f4890f20d615d44f38bab254227cc6938c6714422864011837320e2173c32f8cc90cce331c450816518760304704842f17ca1272060c0df018122be0198a3f0446291c0098011001e278441289e717564a846938915144e0c6c5108a190c0228dc1f083f11d3a22bc0038581022e0dcc2e685cf0cce124447588a0915f20944f9888513e228744f4890f144228644578cc9172e157435848af8b3a288450c88af2026432c79e909ca027078420d9012a13b22bc2ce909d01d6476284ec05f07a2478274ec00f002600441f083f1006628fc1118a4713c220944f38bab254227c450e8d27122a289c19c8a21143200bc016826907063a746648b97091a432c90e85d09d3b0ce41348383001e004c008806f131a0f841f58223122a289c19b806d00d600bc0168e9d0216052c840c1f1200706fc6b94e9d801e004c00883e107d600cc51f89e1104a279c6938bab063628640118373236209541268a4f10da16042e6865d1bef1f7442e43e18446291c0098011001e278441289f3110a279c5d58915144e0c6c19c806b005e00b41b8810b111e0f841348383029637460ea81f1038606fc643488f87a2078453c43e18b3a0f4c0198a3f0636088c523882513ce2eac1b88117254227cc44289ef1aba27a44878915144228641a2888f084501be0198a3f0446291c48a8a270636288450c80130022003c1f683bd00de27941f086030c02278451b882514f227a44f789e713e607840ed890f1aba2eac4428df7068a3f7c1b88423015e09ac447cf6701d622b4459889d111e012487943e1801e004c008806f13ca088c8d1406f87da00cc51f8915144e0c6c017802d00260044007859d0aea374494983e114ae0dfc4c88ed500de042c9528d8c87c30ce4036806b07120f841de83ed006628fc48a8a27005e00b44128a7913ce07545d5929d029937469538915144e00cc51f8e7f104a295c3058a3707da0c6c7ef8371022e15d41de8a211432008c69989ff13f228144bb891111a6249444292571c1237dc102839308ba114c470c2b1175d00ce48a8a27002600440078dd1122a289c11180330242024c035802f005a004c008800f029a075490281c3037e238452d885d243636344c6897b866e01b4008897b0771321e19b80130022003c2128d8d07764a6a470c915144e088c01981211d3a28ec523800f00260044035802d005e053490285dd0b22262c2b981d5034e0c6c50c802307ea198c6988a0d1416284c488891d11a624f4442906b06e20dbc102861d2332363421c80b7200605822ebc885190d02662f590de806700cc52d83f5044601ac0f883d310723b54502888511c100ce48a8a27044601ac0f880990bae003c009801106360cdc40e86e3006617dc2f589e114762094927926080670cdc48a8a27044601ac0f880990bae2074019802f0b7a28ec04c924f0636420469a45d7805e00b42ea85d70299420637188d29d3b17ac78b492f8a7e1cda470c223148e10940ed84230b862454513831b06722864017802d00260044011800f021605340a585f70bea17ac1c189e1146e28ec1348825210227a44f3811b121e2eac45b834306de238415b81f9213a08c204cc22300d607c448a8a27067201b40098011001e0fa404c892f1ba317dc91f492f84462454513831b005e00b40098011001e48d40a6810b125e3a744f0492f87a6245451380130022003c1bf89911a660c6c4ff8a051222247444283431ba20db2111c06d00d60ce41f4892f14b6003c0098011044600843468915144e4aa404c912ca4971fc49254099866e01b40098011001e0fac1f6898d0762026442e52a98be200bc01681eb02420532896c00f0022004c48a8a270446008489683d30be200bc016814d03aa109490dce79126124be007801100260f4c48a8a27044600842f8831b14422864017802d07ea4a9c1b8810b029a07542128933125e244462d8345108a333494580af1ff123ae475825aa2530c0420a4bcd866e01ac0098011001e0fac1f6885910ae263434886930d0e2f3283dc29f08120ee2111c3d3044641ec90d8a3a80df0f4c009806f006224cc498891111a6318c1a186e3174608ac3d0912914954a9e1e98c23123543ae1e983f50636283450990bd92222474442834306de09ac2cd48d98ce642f22cdc3d30845088e83d8a3b0d5e2454513831b0026004400789e10b36181c51b882713d2279c4f9890f1756221483592a104460fc47b3842903ca235c46c888d21d54a8618d83f302320dc2111c31b20f628ec0098011001e278448a8a270b36181c41389e9121e41ac4f38d2713de357451b857514422864111888b172e12342e585cf0a6a045c26184c708ba114c02492a125470f4c1a152a19442286401190c5844e4312111c31b20f628ec0098011001e278448a8a270b36181c41389e9121e41ac4f38d2713de357451b85751442286401190eb1112223444e848d0b96173c29a811709861174229889510da0f3c1118342a0d70f4483550eb904e27a463383d3104e27a44f7890f1aba0d141a180df1442286401192a110da087c111804921d54a862298e08a53319ec24685caa48f0fd418d9246a1d72ee492c90ea8b3741ec0098011001e))))) (q (q (q (ReplayFast.packedGroup 6 0x21743fc8858943335d45d1433798c624c2111c2eb04450b7e10181f90685088e16f842280670c9c2bd896e806314cc2b1402f83c6220c011c6b90a6a1582009c453175d003e0198a2f066e00bc01891f9001d00463d08f8c801f004c008800f004636144f0406f82ca1092011c033145e0cdc017803106be20c4011406b8d222152016cc671c11008e0198a2f066e00bc018806f14b60fd40118a4706be0d841dd883913fe28146678885104a109452b81e32455008e0198a2f066e00bc0188361077601bc52d83f5001e0044009802d064a0c9c4088a211432008c41c89ff13f228147138ccf18b622144128ccd108a211c212842314ae0b8c32e81af03aa21943a8806b172e1b7c4d3886d0ade1cec2458a3680df00cc5178337005e004c008800f006201bc4f291a31e2e0d7c1b08a3f077620e44ff891d199e209452b822306fa01ac4e88a27822a0dd2037c033145e0cdc0178031144e498c5238033145e0cdc01780130022003c01889ff140a25dc48e8ccf110a209452b886104460d846a5806b077627441ba842502160454097806e944f003c0098011006628bc19b802f006228ac4ff8a03140a333c50e8885104a295c1af836106fa0eec4e881e3084a1acc1f58a26945700cc5178337005e00c4931491588b61682016c033145e0cdc017803106c20eec41c8915006628bc0078013002200b419b802f0062291c1af83f514b60fac4ff8a03199e28744128a5706fa27440f186b3144f1974503c85f10b1245601683f514b6218c01683f5179a296a474c36107c30eec6c2422387ea296c4308bcc805b00cc5178337005e004c008800f006200b448d891f123a248c66c8c6717ce24cc4f9882514ae0d7c1b0837b06fa0eec4c889d1084a108c184830b03ae07740358751134e1d7452586e50e760f8411189e487c3288450c80230e761ce42a08b971772118c622822121261682111c013001e00443a889a724f228fc2489222805b00b40198a2f066e00bc0188361077605966118930805b0dbc016806b14ad030680880e8805b0dc40858033145e0cdc017802d00260044007803106c20eec21281d5029a20a44e889e9022a04bc0f18c6700423c5c51d806f948e003c0098011004201b466d898a80db15dc2d1406b806628bc19b802f00260044007803106be0dec4c88255241500ce0368a5b07ea01ac0198a07142622140b24033806628fc1118a4700da23a452d406b806628fc1118a4700da296c33483f5122a289c18d8a21143200bc016802300de0f844128a570c06182c51d8a370aea01ac48d8921123a319c4878939143a24cc506925720e24a6481c849d1092042c08c8bb902962e5c0ea8d5a80d70c6c1118915144e01bc0368a5b01820fd4035802f005a0dc4085814b03aa07c40df8a07142622146434a07844600cc51f806d14b634ec52343e180da296c1118a4700660f8451f497b92ee3822474c91d1c0522be41283e1940e279a060c3e103862454513802d005e073406043e1844600cc48a8a2700d600bc016800f03e204ac060c14d029601be060806f146d03060198a3f0446291c0368a5b0cd20fd448a8a2706360ce40098011001e182c30089e1070628ec412857513ce1d6c62d8bab1a4e269c424836f0e6a172a037c06d14b60fd40198223122a289c25c806f14560dfc1f0860c80df0ce41348831070501b60198223122a289c19c802f005a004c008800f00de263406088e900da102c0958a4e80db22bc19c8223001e004c008806f131a03044748915144e00bc016897b029a01b40a5497b915e024c0078013002201bc4c680331e3e071c4bd885c80db0cdc036806b105e21640e58d72915f22bc49089390672088c0078013002201bc4c680c111d200cc51f8915144e00bc016812b029a052c301860b105e28ec51b885710b215d4925865d24dd22be19c8223001e004c008806f131a03044748915144e00bc01688af149f0534418814a915f00cc4578a3e91d30cdc036806b03e2070c80140c1801e004c008806f131a088c48a8a2706720cdc036806b005e00b44f0882513ce27cc5d58885018205941f588e921020532474c00f002600444f08033147e20944f38bab115f0ce4036806b07d24a720b2c223122a289c18d806b005e00b41b8810b1ba20532060c033147e088c52380130022003c4f0882513e228744f38d2717562454513831b067222bc51d80c104d20e0c474816507e223ae128836e82cb0c6c0198a3f0446291c41289e9121e0f3c83589e717564a844f88a1d18ce003c009801100de26345108a1900462e5c8418bb9000e093492c836f06e6059435848e98aea00bc01686671e5a487483843cf879e40d2060c0130022003c4f0882513e622144f38bab063603041f88f670b350306515831b006628fc1118a470026004400789e1104a27a448788af147641ac4f38bab254227cc44280c106e20dbc08b849d11d207e495148e98aea20944f38d271442286401190830cce172c8f9849311d2096a24ec3cf068610d615b8422818300cc11188af0c1a12e418d8a3f148e004c008800f13c220944f48a3b0aea279c5d592a11a4e01bc4c68a211432008c060811706d605942e5875b134e47cc378896e82cb0fac41289ef17ce27a463383371442286403680130022003c32e865f0b9233244c58e0902ca) (ReplayFast.packedGroup 6 0x336438a87190f4608ac5648aa50e0e03e44c3486b90d638aa985cdf113014bc6713873690d74bc44ba86e30112021c04580690e161d44562886b0bd217fc98a8ab5155a035c6ed84910e0e1c144c380f921ce1da4550822b183121ae558886b0ece2ab2435c6e3262e4bc441586e3015602a44359319101921ae3b48aa125e220ac2308751158a25d43718a5d0136287c3e087d70f1e2b4498d8abd1ae221ac3d68843178e4c2c5068ab512ee17dc2d4906701c62a7298dc9750156029c2f786dd156a19742ba8e94a6331e846b8531795921e8c6b85315902e17fc98385bea5e3205c4ba92f1156216dc98a871f15814c5640b897525e22ac42db844300d21c2c989c76708fd4c2619b8424a5e34c244ba88170dc6022c3ae8ac110be21943b38ad1157a2ab49788751158a2f1c6b88ab50f462b243838705130e12c42ef811f134a2a72988c1e31bf54c3e2218482a5e3205c05580a70112021c04580690cba4bc436c8ab5157a176c2ee866310d6112455c85070c7a1c1c065898690d7205c435530d82f61902984c75d15824c245688975102e1b8c05580a900d21d443b38ac5155a4c1c2db8ab11ae21e8440687c107ea26d66d389b4a61726a460b89b4a61325d440b80690eba1d9c5608aad260e16dc55886e31ae239ee05580a90f421e8c73d5307888611fa982ccd913014c0e22192a8a60316dc55852ff8bde45aa97ec323215d45ce55a868d22e54bee4b7891b17b14be62be8ff7149d033e06780cd10394bd61b292f515a14bde2e180a7014a0224043808b0aea35dc06b814d021604ac2e68a4b019e032c32e863d15714bd6431916a86cb0d94562874906ca22449788deca5e72e5c1ea8bb8a183163486052f18156029c32e86690db22af2977c15302aa030c0954e878aea3ae21b2ce87104227bc4f38be706ca3a843af8aac9d43349c62d8a5d0136287c2488d7b0ba2457440785810afe1f34423873b036e4104750436595820d949748abc9d0f20844f38c1718b619a455e80870112022c3398ab9014e197405586d90c8a2ac42ba867b0cfa297404d8a1f10423ae44f4845118ce318c74385a3106a20e40c6851705822ee45cb87cf0e7a4bb61758844a5d718ec55c52e98cd2297404d8a1f104227a44f389f1199e318c62d8a1d1e6a20d46c98f6719f21eb43d587cf21762eea360c0ff0b750d9641080ab014e279c62d83650d821b621b2c9e918c6319c39785c30156029404d8a1f01160e3c41a86450f421e8c5588ac90aea168c2d0836508a211843e08aad09be12dc22484450f2d4b9e2288e869a9f08ac6a78a64a5cb0cb41d845c79026171a8a4cb8f22914b8e5968eeb165143fe00e810494370fb41918a1b21fe0e4a970c2a10f394b7e196835b25bb0f741ef8076a5b710243f7885ca443305c693915d0b9617443e6880f0afe1604910515d982e349c8ae470f857e0cfc0318d8912de272438781ff0f5e1bcc43452d992762842969c58925a54b5e37e872ca5ab166434c81770c794b4e2f485b6a5a314ac0d18076a097160c82552cf865a47f2966c19102fd4b2e49e861d2332211c29e81b301620614177889711422e5c467887121320584194896ea59326b448891cb0e314b1e2b785f90dad373e3d58dcea58b40e435886b30aba062c5dd52c38c8a45b2960c845199a28ac1718b96a57f1d54130471d805600a438e52bd80660c9443852bb80c627243d752b981f204040bf520f8b16483c6a0405d81ce40f402e8dfc92c313bc4b088cea56f2a7400b8019002a274293bc31b24ed4ad618d836ea5674ac41b7837104aa045457252b196ae409c58f52af89b23142956c35f01923ca2891c42f224546a60448087011615cc2c585cb0cbe2ae2007c00f23511ee600787b89973003c65c5069801e41a27e6c00f1f993f1e0078fc69fab003c7ea408f801e023a7d5c00f1f553f160078fc494c3003c530408d801e0232020c00f0081024600780908087003c0214fbf801e3efa022c00f008929d60078a749a1b003c6864f3f801e3cfa7c3c00f1f0d3ca60078f2897f7003c5fd4bc5801e2f1203bc00f00ed2f060078bc0a557068c0cb83b4a55314a423f52a58ce6210a951c60102994a7628d8504a4a30b24928529b858e0a8a94cc19702fd4a4e18d923ca36b14d48da527988c22762937c6ff0e8d49861ae836106f60912927c6690d612eb6231845b17590d964f489ef13ce319c6318be718b620d441c8845031a0b042d085171132271c3d7924310220d9439c523f8dca48749059235247d492e2e7853f0b99482e60989f5241548fe8208b9704de0aec5dc523584a6421439c522b835e04d290ec229241708845d751e1822a04d28ecc57501ca31b28d1cd37183545f637f87eb242944b63f388569e7b011c8308031098931b62308c6d1e7943ce24890df8afa197c2e5509d8962178a840c1130cea41c281ac30b045209ba809c4612215321e0238c86a0230ef418e8f0ca0070f5c41c4f678cf6345274ec57d1d393cf6115917d10223052796c7c310893c5e22a86e90e313a7633985cc9ba3078c09a4d73991a158a664c7c10f31321e24584c4979b33944098d8094b7218c42c4a5787f22eea527c673108d292e2be865f0b99291e2308e08947f15d42e74a3b8c7628de2ab8796945f1fb434d885c945706b40d788469443)) (q (ReplayFast.packedGroup 6 0x27bc4f380e518ce318c6588aa50b4220e441a845108ba114c160872d1b62087411f8aa1008e09c4102820311a14b9e52e809b0112021c50f808b0cba1a3434192e715a14ba64dd8ab514ba02ac053809b0112021c50f808b22d61b748b985ed0cba1a0c5688aad25cf2ae42bb88251aee27a44f380e318ce318c49e8c5b0b4220e441a91990c3a210c423845d244b0b040d9853d244949a61e18836a4c7206c2ca810506c142361ea8422a0170cb41b04f6187ea2f6276dc5030c7539f618d90e69b7702ac05386d90d060d9455a489183ee261a435c3231b851c3e22484b08d770aec21144b7a26e12da060c86b159a35d438786fd0df6261c06086bb071e01a404586f91d364c6a387c86b159a03044dd88910e1e2ac42ba8ac100d2019432d8eb908c22ab498780ab014a170c045882113d2318c6c88ac90e0a12dc26f8607153a387c5528c670b46035c6dd881900ce20e441a83bb0e260d84991824491231cbc37b88908e1f03041c78645157a21ac56686bb011601a4562870f15821be437d86fd130e3a6c723d0e115511c3e4358acd018226ec974882115a227a4631870f106931d60bd83b68e1f030476d8e7a818321ac5668c4d00d2205c0608c75156216dc72393071582110c228870f0dc60224043808b0e321c543d18ac90e0e261c07c90e7045639f2723c817211a16da63ac70f01ae391c4358acd102e0224043808b00d23d8437c86fb0a0e18ec55c8c7500d93d8638780d710d62b346bb886b159a1c3c723859d1582358c4ff88170112021c0458577106a2ae43d1863d1592498c7b04bad8f461c5a387c70f153a391c06088170b762ac44358acd0112021c0458069175a2ad42ba88251aee27a40728c6718c62a942d08dbb24d24b9c37c900b0a0e4baa973c0c1156249a4560846124c62ab43a98708a4d3114405580a50df6112456084df17fb11845564bad90d62b3462b8e470182205c2ed84490bba1c3c54e85bb15620224043808b18ce318c6dd8987019618f455c8577201620d46c08ac10f462a949318ac88e1f391c05380c1102e16ec558886b159a02940a6810b0e1e2ff4562882513d2318c5d68ab50bb611244c38dbb8dfa1c1c6dd8ac0975b21ac566882513d2319c2ba8e1725ce3822387ce47014e02ac06086d9157a21ac566811f156a33bc97b40c19c8e205c0448087011601a438786f90df61bf428389870c762ae45d68ab524d22a740608ab101e642342df40c18afa1bec37e8987015a1be4564886b159a1bdc562809b143e20946bb89e918ce318c4ed8e09107220d428b9255067a1ea40605319916203a2934c0870112022c40b8e4700d21c3c37c86fb0a0e18ec55c8bad156a15f44358acd0dee2b1437e898700ce0a94564881900ca209480589e91562276c84685bf018a03e4873831d15520fa41db508d88f24c625d6c0870112022c40b8e4700d21c3c37c86fb0a0e18ec55c886b159a1bdc37e898710322eb454e8825201627a45588c630bce12c42f1883901860eec2df872506c240fe69990e6a01715dc4358acd103220946bb89e901ae03946318aa510720eec39083608e1f391c4358acd0112021c0458ac1263a1bfc3838705158a261c41080ad13d2319c631890f2642439c8058ab1250e1c3c55a8bad153a03940368ab9264a2aa418e903e975b205c2fa811f21391c3e4358acd104227a46338dfd01ca21ac566882113d2319c63191c11bfa039c2ba89ef1962297404d8a1f0e1e118422d8bad26464234550470f81ce33643718a5d0136287c38a870f0e31402e0458089010e4c84873931d0e0e4c9c4358acd104227a438289871c8e205c2df80c50186350455c926920162ad2934c7050dfe205c934500b8dc615f4805532780d24c9a990c86b159a4c7441089e918ce1c143838987102e01a499092630b7e4c9e26c9306a4c71c143838987158221ac566882113d2319c9908c631032019c5589327048a498a993c86b159a20844f48c672642318c40c9323043a498a992c81717b94c8e4358acd104227a466c86e3182a1dac55653219c8e205c04480870116035c06280f90c7a2ac40368ab8a63f093c438531d958221ac56686e3159231cc3d18de0a63301a438f93069c8f391c568886b262b22045664e4790d62b3441089e918c63a5c7234f5d81e6184a723c86b159a4c5498c8abd263a21447238ac50dfe1bdc5648ac11d971e8c6f94e4790d62b3425c865d0e5e208444189e9153a318c65a8aa9107221ac40c80a7014a022403383bb07a63d741d983b1154a1dbc7238379018a3b2c0a5531d90d62b3405580a90112019c40687d710a62b2441089e918c620d441c87a307762b047ae931b996a2aa298cc65d0dc602ac0548089010e022c346868710c62ad455c880d0afa1f043ee8e9515894c564358acd262a2ab43a98ac50ed62a843af8ac10cba205c98d8abd26322ac42db860111062a7298dc86b159a218c73d8df2a63321ac566865d0dc6026c0448087143e022c41089e913de279c4f88cd918ce2f9c6938a1d21ea1ac4359931915721a5c55a85751bfa4964620818922cb45942b0531990d62b3441089f1143a1ac44f4893d18c6333c04d8a1f0aee20d479a8eb90c3a145c5dc8531262f25a42b05315888611444358acd102e1b8c034871f15824c3c23f876b09b22a842dd882113d2) (ReplayFast.packedGroup 6 0x44445049b58ea226d45624db780ca0e3c55083f5011220fc04384151afa2a946db8ac90dce386c4228a0b18c6227c41b878307760f0c14192e51551386e41f8167015602a43e087c3101a2b143a888669b6f021c044808b02ce2af46ad8ab9071e2a846be8aa500ca0fd441f80c1015602a44dc880d0f2e219c28187510ece36dc5628aad103a1b946b8858b15610196385806700d21e843df80651b7737cc5664065871e2a843d08d7d154a059c55e83f51372021c044808b1ab62ae406087510ece2b1455686e51ae22ac42c580651d9935f6115831b07a639c45d149b98f821f544228ac5141a1b9412a89b880cb25d40608065003a140c31d879f0c823edc1d7881c871f0e3c3b48acc9ab7351c4dd438f82ce2af41c7882513ce316c4f48cd914ba026c50f8755158a1b943e687cf0ed62ab46e78f79113a36141ea83d71b1127de043806513ee006c150817c93ef0224033898702f60a8a4ddc6631a611df622284b0871f1da47728acc86cb19a45ec8e1b1fa1059e4dd877d02ce2ac41b28aad0bf20e3c05380ab13ed0d966ad8acd06ca391a5dbcbb70619356e43289ba86cb26ec6be89bb06ca1df2675c65d1c7d0d9677289bb0efa0e3c05580a706ca27de36c865d25ea33ac6f68ad086cb26ec6be8167156217f454e85e5156a20944f38d271756316c1b28ac90f961f2452e809b07ea3ccc6ad8b9686cb26ec4328acd10c62b440b38ab1071e0224043882313d2318c4fb87a1174620dc55283bb065a0d9455a85e522da10546dd92b9076527de3e089f702ce2ac46d884b901821e5c8a48eef0bca0d9455a4eef871e059c98049f793762194566886315a2059c55887c11b620e3c04587b106ca2ad42f28dbb13ee16da1b2c9bb10c62b444328acd02ce2ac452e809b06ca17f454e882513ce316c5d58d2707ea3ccc08a8ccd1ab60dd41768b969ccb15f43398d7a9c2305ec6a04db1811601a42c5858f0b1a141460489869ab7297450f811523620dc4192832710d926ee05580a7071e1b744dd868715a2059c558916b0bf64c524ddc167156245ac2f28ab5010e02240458ab90afa02ac053838f0dba17ec56685fd153a19749358820871f059c5588645071d081642381b70b99059e0b389bb0be2181c55a8aad0aea38444f48c632006319c8b18e1113e622140b389bb0be22ad42ba820515a2279c6618c5b1b6204b43578a5d0136287c77790e510f22ee444e88db244a07946ad88449c23384473250e587aa297404d89e913ce318c62d8cc3106e22743d683f7158221143a487cf15893bbe0b38e11159a36c409686af0136287c46a8d891caf07941ea88251f1a27cc15d8885085526ee1028ad11c222b3405580a706ca26ec36c865d1a62384460f8acc9b63081456883f91c222b346d88cc49c23059c304886522d536c61028ad102ce0224043808b0cfa19e455a89bb157217c46dd420590c60812675c0ab014e2ad44dd868d0db1222644490e48e97187441a84e10f421e5a102d17302ce45ac3048acd0c0e2ab42ba8205158a1d2475d8ac0840b059c8b58607155a18245669173040a02a4055880d0f4215d46b58ac10f621ca45648c5718ce318c4ed85a310760c6406b833d07763bba102c16722d6181c55691730922182456687c11cae3aa20b3cceb1cca059c8b582050aea2a7405580a712ea181436e8aad0cba1d2c4c08dfe8e9715d46338c630b46168441c883508c2117422983bb05822b046d8874b10622b1470884910de20c6477e4ceb82ce02ac0538ceb0cba1b744ba816713d2318c102857518ce2a742d089e71a4e04542e7842f0b46038c8b585c30b3a026c50f8611097220e441a85170582018c6d88945064a4bfe921846699d7279c69382050aea33aa97bc4912442253a975c59710392f4607283d306362f447b0468190f6267434052e9822619f42e650ab8a8642aa661cd2718b6330a5eec59917b9489652e809b07ee0fe45cb41bd84760d820b3d225040a15d454e85c30b3a026c50f886510c62b345688365104a18446bb89e913ce27cc06d80e318ce318c62d85a1107220d465a8517058221e45dc88cf02ce06f4974875315894ba652e809b1ece2e5c973c3f70f9e21120dec1130cfa28ac1fc81bca44b35f410286730aea4b9c560877d14ba026c50f9224a5cf08140538617071e02ac2e1808b010e20fc35686d90b3a21943af8610840b2ad41028acd10ca4bfa769ccff00d9081654e820515822ad452e809b0112021c50f808b1da61974346868315a22ae42bb9225904a35dc4f489e718ce316c2d0884308b64b2a769d2e913762ad405580a70112021c04586d90bda2ab4230882913d227bc4f38c6718c6357462d886315a220d43d587ad1b0e3b4c6fc922522762ae2912cab5014e26ec05586d90bda2ab42308c670f561eb43d18ac90b2218f431d850320ee318c357809b143e038c031889912da23946b99061045e07dc4c3817b26353b4e40786e90dd636c42d24205953a26ec55a8a5d0156029c04d8089010e287c04582050bda1b6432e868d0d062b4455c8577104a35dc4f489e701c6319c631893d18b6168441c88352332187442188470a1e4892102c205155922462818890840b2a74043808901163a0c55a92e7040a2ae42c889bb1b0e2a94060863d103a0cb476942058aee03044128d7713d2))) (q (q (ReplayFast.packedGroup 6 0x21c045881d06321d843a48aa1158a09541b783ed15520cb481f40a9903e059c55e8e8b015602a443e8ad110ce20344bac7c11f2521f60178ac1104227bc4f38be71a4e3ab43a48ac5092227dc43e89750e7527de0178ac10ec22a843a48255158925d60178ac11d161d2456280a50972059c55e80c10112021c0458069101e1bb46bd8ac90cba197c5c78799157227dc23e487d92ea3a2c05580a9104227a44f78c6317ce32d4554887d101a3bcc3e08df49d1311042c4847c9b470eec9494acd86662072552c1db1b452a762c4881c94bb20e435982c1143f28ac96249878f521e9c5dd4351808e09d2052c02f158202943ae8acc814b00bc5608749014a2ad45628491005e2b0406087611d162a841a8872d043a20a412a8a5d143e27bc4f38cb117ce2eac693873b0e7a203c40886ed0de242ac84287d32402273a1a8c167157a00bc5608669105227bc4f38be71d410d362e88c3f19f102960178ac10eba2b343a48ac50ec22a847448aa5153a095405240a790224912052c02f15820304745872d0476261c052810b104e279c5d58f2106e502960178ac101823a2c396823b130e029c052881d06a20d340a54a9d805e2b040608e8b0e5a08745668a9d171b011c5c650678036040a745c7a112e93a260178ac10eba3a2a659c047196638d2032c065159938ae1e48d009bd339e44c04dbb8cda34526b8c0ff1a270de41af4c739bd227e25cac3c9106d2ac61e18f8c948f0fd495a42b9857a0ae4137497580ca36ea033d271137d0196715802f80ca2b44033885f005d22463728d70805f2244033802f153a0224043808b172a439c3a887690ece2b145508aad1c9226c463889750c0617dc5588a47156925d60338751158a1b943b38aad112225d46b88ab092eb22440458089010e2e5487380670ed22a843a88ac51c9226cc48b822b0ece25d4385806921ca035c6894b959122019c0178a9d1d12352c55885f70c162ad455685751ad62e52448c89118e52e563a88ac49123019c032885f15a1026e106824480cf2b34833882913d249ac5ca8dbb0f5a1eac3d18ac901823ea4566882913d2026c63187f90ffe1e643858067107232d41dd8aa905420cb412283608137318c633802f153a297404d8089010e287c04580d701fe03c455890030b4601b46c4904f11222ae2935cc6318ce33640178a9d20ce1d543b58379158a2ab43728839196a0eec55492cf15623054230821d0b5246a606b8362a0cf0224043808b21ce3a2e1e98e8aa06b2e8c8734f7185421e625cacacd105231cc5ca4ecd81fe0d82624c591189112de6338cd91ee100be25b8c731ada00ba73dc65d1a8531ce0328e7b15a127ae19192b2896f00bc5ed89ef00ca2b44410885f159900be4f58ac50dca01945688167157a12dc639885f159a20844f98885005e2aa4540c3ed21d900be017806515a212dc4f58ac50dca31cc42f8acd1bc21e8c56480c11d9a2a945408f77865a2072766c3d3252531ce0328ad11cf61c5a25bc06515a200bc25b8a8102ce2af40f187d701820224043808b18e6207476690e707a6059c55e8ba31406281450e8885084a0fac7bb86b29503059c55e8089010e022c2c4858b156a2a0455c865f1a86220c5664ecd82ce2af40f1832d15520f0c1f69309106d31ce0328ad1096e1f5c01780c10112019c04580690f421e643cb8c73154a3b34282801f1f4e0cb41514ecd8182162c2818ecc98e701945688e7b10be2b340b38abd104227cc44289e918c61eac3d681e30136287c11583d31efa31ca6d8c1e307a6362e212842b05c20c32639c42508562ee41708907061912de5648c73096e1e8c4ba8dba896f2b243d1802f13d62b14372870b015602940458d8b155a40d425b87149b172b243d1870b005e27ac56286e50e2a11446d88589156a12448d4898117fb318c6c844b788a212dc26f402f956227ac56286e500ca2b44017885f1cf61d9c5fe8714805f2ac40b38abd13d604b40328ad10182026c50f808b159a20844f489f118ce318c50e8d9115921f5c6f987a10f5a1eac3cb88830cba400c5dc8969005e12e4230877d0c2a168470485730bb62ad24f5cd8b13d5261e2ca8593130d3dc67b885a0a06b16342368db09bb70c6c1b94db19bb616da4fbc9f71a81362e6c587551541362e0328ad10ea22b3441489f119aa27bc65889e918c6319c66c8167157a078c3ee8d8b008e40d409d827104562a948338ab1196a36445548ac9065a36c45e7506794ba026c50f80e320ce20d26c5c167157a1d4c556824b018249ac3a384870eaa1d445508acd049a0944023882713de27c46ae8cd5098e13142ae84551b16297404d8a1f022204345cd51a982ce2af42c491a915694b9637581f90e2d49ae03287dd15a148963e79173908a0bac4dc516b843a3782872c5c10b76163423f4eef803a040a738c57511a1391e733884485770aec160842a9c37145435c4db785720c324dcc6e50e7126d63d186e71b7e1c5c1dd821d06b50e3e1fa86e504aa369c39c4065871e2a841fa8167157a20fc05580a90112021c04580651b6e1e8c56489b9101a219c41589750ea220b43b38ac5155a1b9412a89b50f9a1f3c70d8a0d137634ec6988ab9156a19742c8863b0efa176a70dc3f514ba029c052809b143e2474713924506ea1cec19283270216122c0a98871153a) (ReplayFast.packedGroup 6 0x6449dd881b102e086c17e85ab002d4ece1508b591e5a4ef293ec5890b162d442c7858d0042206c40b83b107663d7c14d82a1041a065c0b5819116b2005c93e8b530b56155c9d945ab8ad216aa9d9c65d0aa6210c3a387c316ad16ae40b86d90dba16ac3ff872ca4fb206c2b9927c9b4716247b18b55104a27a449e858f0b1a00842c58b51103615cc6d183e1277201dc9d983b107660a6c0ab816b002e1f8c42e865d0c3d4ece2c48f6316aa368c40d858b0b1e163401083e1277201dc41289e9121e279c1f593b32777087411d808716154ece5d585890b1e1634010881b0ae6205c9d982a116b24eec585831b11a21bb49dec74916ad4eee40d810106c14ece1db821b0326092c9dd4da38b12163c2c680210b16206c40b807300ea3f3410e820d04764ecc6d18b0aa7770d8495a8b0aa77301c414a93b387620edc205817ea763236c0f253a789ca2eea7b1c5891ec62d742c593b3104a279c62d89e918c6163c40d883907764e9c1db83b103920fac0bf92cd108a211c03987c10cba449c9d885890b1e1634010858b102e30243cc85050ad21ffc36e4f63a76620944f48c630b12163c2c6802110364ee43f187e51f92005c41b840b1ec54ee640b8d9116b24ede74b8798a76b0d6c7278360a76720944f48c630b12163c2c6802105424ec66c88b589d271b9c6df87a31d2535664228ccd1ab11aee16086ba886b0af421a53af864a093492253ad852a0ec29d5c3ad26b54ea63ec87db00294b4696887050e0e2642968c7970f3a0bec3ec88cc805f00bc96852df805e4b7a3dcc02f0f7132e60178cb89f9b00bc7e64fc7805e3f1a7eac02f1fa93f160178fc4802f00bc00b4015805e005200cc02f00313f660178fd89a1b00bc6864f3f805e3cfa7c3c02f1f0d2fee0178bfa80a300bc0284053805e014a600c02f180101de0178076978300bc5e053a7876e0ec494cc1c925314e962ba8b90a74715e42bd8be49917095464553a1845a304c1608342a73f1b9438a539d805e19343258076a737206c2c6858f06be08d4020539981fe066c0ce91fd103616ea0acc89502b222825d6c6e717594e5e4318f80a72b1c0c38089e0a7271bec37e89e0a7230b541b043c5805e00641e24f0b805e1a6c34e8f0a9d7f21b475f8bb8a71f1e8c4484fbd902e14a429585be8bb317647de538d982e2eac6de938b90220dca9c4c25516d94e1e017868d1f0221542058c010bb617842ca8124a5bb00bc96e538585a6068c1f3538385ae0b541b14337a1d20cdc93453818d6240f48b2537f8e021c0c4c8537d8bb6178c2fa8124919b00bc00c88cca6f715449bcc5910c86312431d9377832e47ca9bad3730bba16242ca8104a6e7030c0924f8b88120ec417d885c9e0b07447c5493f9e0a3112234c469127e1ada9b8c48f0aba131a64bc5ef192d4dbe2dd85bf0bf211fa9b6c02f0c9e194403b536b9f2622529b4ce2913714d9e3258640a6cb1e743cb82fb05454d8e0178017002a00644c6535d8f2e4d743cd536187da3a9a9afc02f0fae3f143cd885726bb1c1c9adc2f90545442640c8817039e44229acc54d088a14129abc01f09fe0a929aac02f09f601dc324816d0c794d4e19a833313ad4d463f9885ca3e7071c8f9534f8db6201436c534d833207ba9a5c46109854d260c68bb8a68f05cc1db53458946176a9a1c7c31629406e80d80e8a683239c46f533f84aa095c117533d9f2625ba942c6230c3a06d4942533b8d222fca99cc24b13714cde345868f21cd048e091808ca66b073406a53338cd22f1c2ba8a0d141628444bb8d2b18c628747048dfd0b9620d441c924f08c6063424c87ad22c94cc62a290ee823b0474046532f800a2c12996cc7310694cae1628316a65302f40b0532785061e0a992cba51a8a49a2991c5ef0bb54c862308efe9cc339846c8531d8cfa211c0db85d2a63712443e18efea62b49a46a28faea6131f0c1c7530388c24c062488efea5eb15d46b552e1864649aa95ec32316094a6e28e8506a4e3197c358526f8aea49ae9088834a4c72c941158aeea4a3073420652278c8618ec0cb817ca43b01c432d51f3819605f27f9c02f10b23fcc42a51bb95aa2a04582400f805e005400751b996922c4c5e68ae4a36f15e41128bb0a36b0a6c1d8506987ca190c31d81970a4e196a823c1e3244e36026e8c0e51ba141060cf83e8a04715d477e88150932125c4918ea69feb1a7c3f688549fe707346004ce599ca2b4a7edc2ff00cb00bc0324fc98f461f5c5ac4437901e10da7e1c5751fe53ad62c492629b671dc46d947a58f4a3ad232ac02f032601da329c65300e619527c9c81125793c86014921c9de700f48f94ead80764102635c31d18d52a4640c8a909d4316347ed4e8b949a411a744c4391fe939be2ab8fc29b8f1bb46e34df5814646d2676c03d236d2b463818fc895931c1c9704ac58fce49ba560c6fb20451df62a6877c8e471c8c9814abd842e494255ac20d25352ab606591ba95531bfc8dc4aa1805e005c00a8019134d27de01780150032005c53a487d81e603520b3c02f19d9019600b9068805f0194556802f1cdd0306463897c8157342472a40a993fe20e2052c3eb1089022e19189da8113204c9224069803608ec794406580d20192043c3d31ca901a60548ab5104227a463189e7175601a425c80a51d1200bc56080c10112)) (q (ReplayFast.packedGroup 6 0x11ec3cc8f010c76005c20782f5060221443438571101953360e881c91a815326a3e94c8a05f40bc87454cb940249a2a64c093222a162c00d94c909b216eca54942ea993024c88a801f003611fc039817d285d531e17a830128e551f638394bca22b514400f911528fa1bf439594c5002e05e40e8863f1e0213eca3f54c586660bf4a61c29b043552c6204840b002d51f688a9451003e11441f28481099a51f43a9876703a2005c20483eb159252ec32e9487998a521aa3ecac906660fac31f863b02f20eb440b801702ce0c04204821b15a208743b3947ca95b2bec5ba8b771e5a38a47755115803e006ca5688170e3e120c1f28073222a18eaa56d45129621d7ca5654c190522caaa5fcc8b15a552f618082f90f3152d65818b8119162e1aa56d4512962135c266801f08a2120c1f294af00e652b400b83010f2e52d45688767043a0faca3ed4612976313ca3e54bba9162e1aa3ed47d16f552e64d48bdb18b627bc42394b790462e1aa5ac01b02fa18fc00b94b385ea0c04428880ca963007c240847d0dfa1cac039851b295b52b4a57c1d1039218faa56c01b002e059c0be82f90c82206c10d54ab812e104aa54c19302f937565ae8b811baa2cfaa28d451294f025c04a840ca94b13642dd4d1b863a346a109c74704262072a51c6ed0e7152865b68b2716264444572549f96961bb45a45389a7122be2a4ec5910bb5526e58f8575163952064108b82a8ff1d7c23e54638d3618faa28c0970666514490783ad28fe1bf439587610e92518aa3fc01f29021d9c23f851b28fd526659f8b03170a2dec5ae8b8115d612446d98255022a4e344d45497935a389ca499495a8c2523aa49cb7716aa2dd459b94918922371aa47c7191b662c541158afea9035144a40946ca91b34d458a548b97062de45bf8f2d1a1636caa44cb87290f20845f88fb4a8fb5184a3e9485189e43368668b82a90b2ddc3e18b74a903483c0b9858b012a007c34d944d09e615342a2847f09b2136c3b585db2902520e43186d6a90301dc0f885bb1c9e4bbc881823725bd517e5c38eb9169d5146a40946d0ebe1a6c3f1945f28a151e6a3c8b18a903007c1f2947fa89a51b2a3ec845141a26b4667871928f720845bc544d8d361f8ca265479970e2c0c5bd94778456313aa3ac31728e7219c406547196da2dfc4578b56a8df2e1c5818b7b1f7248ec58c546d812e025420a546b84aa4f0aa34c37b06b55166a2c8b54a8cf2db43348b56a8cb1c0c40e546384ca086aa30cdab16ee1bb45ba51eda3da2d72a2fc6fd06663d22a2ecb5b0cd22dc2a2dc6e7247551663348b6aa8af0d6c1b08379020951563738c4ea8a70c6c64554518e561bf4199801f08fa146c290863f0ab20eb425987450435513e48d89e910422ba477d8b5aa89b18ec2c5848309021484266855889ab1354290847ca89705cc0cf83b6a69b19142fc856f230e4d3436c5449a7f62a8400a91c5078a266c4968971006a20844f489ef13ce318c5f38c5b106a20e46668f79244a1eac1608bbaa88f01cca2154458a561e5aa21c07709f63f12a20c32d0f321ecc7c39347a5ba4d1aa1fc1cd038e0ee2a1ec1c7019604aaa1dc4910aea130c4ab8902985330a44dc5439866a0ee276dc5971db550de1fd83fd172d50d644f89b6a867205c37b85df0bba154c38741d983b21acc0dc8138a863094c3e38738a7f7005c9fd51b7982a42c42d491b70b4150be2c5920f1e021902a16d3dd06c150ae2df80d70efd50a63ec87db001d509e40682f1058a1d8418b54259c1216842bb8b50a84705e46a048f58ade23d2a10c32b11a1507e3f3885ca83b207419783310089506e06b8154a83320641af54178b5650562f586c0a82708f41b1541181fe026280ac15b2029503e1e48b95281b46441ca540b91920582a04c7e510b94d162f39344a80f16f45448102a7bf006425393dea80b140c3cb53fda7f24ff2a01c7030e8e1f7c3f08016a80312ac3a353ff85ea20329fec1d10aae0c049fdc0150032277a9fcc55703a20c0400b53f790d2114c07653f5886a0c2c13a50a383ba428a9f9c8e311294fc62819364a7df12ac256801500894fb600c8015002e00829f5c9f70e82205c2f14165878605948764031898a00c426453e980ee11ec2db53e7966e36fc59d4cd7808e20a466b8136a7cb011c64953e38bfa4db42dd53e180aa18340a853df9fb2164c2f146d580aa05440a586d50c194d563449354a7bb0cc419789dea7b715d477e528d8f964a328b7d25922dd3a563e186ed1d294f662ba8e16a7af03ec1ae53d590121ffc16c53d39e1e4b4c0cf852900ed4f3e9e7863ca7a3162c6a093cf8c7605cc27d8076a6830f4c111842306861274135825b268208c29e6c3f50e6242d29e5c91d11a61bbc75353c98b2e16644d353c78bd23a928e4c6e123921b5a9e2c39b072e0ca419583cd07962eba9e1c7c3118a374a9e0cde5072532be53286e5195d4efe11d872ca77b32d458f45ab8b1216ac9ddd0e1163d4ee61f68392a7670a7400b4f638e8e1d342574da38fe6215a2d5c82513d2243c49e89e718b616247b18b551b4616ac1dd8c22a4fb201c36d45ab8b122d742c7858d0042162c40d88170b5649f41d8820d052a3f3293ec3eb27660edc0e4817e8b5716245ae858f0b1a008440d807124fa0fac423865d224e4db49d983b70392) (q (ReplayFast.packedGroup 6 0x1d9c1e29557189a5542aabd2c72a8155564ef808f01220fac3e0876718420f12aa9d1151a2e29f45ee8edb011e0244a668d41074201149e882990086162c31d8451158a2a843728bbd0f1e2154aa88bdb13de209c6a189e0aaa31c6410e93d4a95f29f468b911507d60f94a57930d29665524aa588530aae006432e84810ece54f2aa5c7970f36205c1d68640aa930c045c7808ea96718ec31f8817075a1e7253eca7d296611d488a94cd1a2e1c7ca5e95491cde0facaa5954f8eba553600a953eaa9752cca668d1714fa1c7ca5e91152a9239bc42888530d0e1e64a7f82a3058a2032aa4d4bd1a823e740be807126b61e643eb8412a967345c53e871f297a4454aa481d11cde0064a5955499a2e29f438f91151db652ce3af91489f3b16647ce8014a683072404685990c794526a94934108f929f6a5991151a2e29f4a668413222a345c53e94cd2966162c5d38019002a266c0b38045158a2a8437283eb08a2551442988510d0e53fc8a484d92a82551e3b389e0aa8300648e28015189e20844f98885101a1dac18289910456439c360915113a145268a4954108fd55162c5863b0c7a452ca7394a4a967445468b8a7d299a162c1808edd2292136426b85bb29ce3504a59840eaa872de458b871919b2513a53ec3e5295e3b7453e94ef0c7639bc2ab930f2a8301d49ae4a7d87ca29f400c86410906205c9a0c07526c93b761808fdd26b9345e68b8edd0e3e4d042c594f9285d54fe4ef865d198a27829a0cd170eba4d02a9dce291e594d0688a8d170e563b74a9d9340aa7b278466289deaa2b2f74a83863aa6831c2c39593412a2a1052a9dc09705f20bd4a708f01261a190404783a102e611cca915539802a153c986c599261954de4ef89e5004227744ec8e95134d4d06a8a845108124d0434d95358d2e3c2c00c80152a674fb4a98ce8713c94d06204951507d611445ee950729e218ec31f8019078a15cc40d83a113ca277441089e913ce27cc63b890f1756221406b836121ce0c6c1e992b513b60b7c9a0552f8662394aa90cb3b15fe2df45ac952115cd54b67968b27063a0f248ca8b948eef1ddc1c9552b8bc6176c2fb8aac9d2b15d474a52e3964e4b8c57755298a3610fc23e55278a3610fca3f52b1a5622bd276ecedd081d54965958b17063a0e52a91c2d900ed5486248910aaa3f2e1c5c18b3d16b62dfca8ecf2d092238a46e340018002289276ecedd10a6545434d868729fe21449ff840caa37526c58f8dff15ad54662b985970b32545e4f28eb913c1545604a8f01295d544ea8a9513169a2cac5c18b5b16fe2c5c18e85751fef1bb47fb8f2caa2b2d3c5968b8516ba2e0458c8b87063a1bb49d255139042279c6678c5b2a1b211469a93429dbb445476e85970b325384046840c9dbb18f431d81c91dba3c02a7dc81d0c7a18ec06895069ad31974a864d179ad253ec88a942f02f6541c1d594cd08a2544c20a808f0886345aa89c58b0c761024a78801913ba266c37387a30e2a2f6c4f7881d0e1220843a88f0aaa2317a47df550d88a253aaa83cf01087e0242931d26316094d0e9a18b12a6372de45c18b3d16b62dfc3d1931aa6032dec5ae8b3f1f724c045c05503899a540aa7dcd69299a53ec209830105ea541c04b950d2a1e50bca739186aa1f1b0c362880caa1b53fc355880d10ce3c3ca85d4e7285d54265928b7b16d62b8c817d02f1f5d541e6b4858b012e5416780863aaa0710f4257545b8f46516aa7ed4ff101a20ac43354fb9ad2162ca1781c929ce53f434d885310a21a1ca7f93ff003200540be807329f554061bc835ca9ff135c2908570a9fb35a4a1781c929ce162c31d851b087e53eea52847ea8a320243b5824707c60b627d9c759251d35a688a8d6928a23ecc1f287670902165c221864129f30eac40e54f7862e20327d9cfb307d61144a7683e508a22f7431d8597090227844ee899b0ea653d641094f397e236ca7d9c3e5295e1144a788019002a12044ee899b0f463ecc5ed89ef10421d9c1e254519ad20f9488a94e10c8205ec1d59451011d538e48e8d9aa8a3110c40e4d69a22a538c1f294af28a2104c1f294f108a229f46b454f18d3618eca77c5970b3202426b4d4630c8218fc00c801502ce205c2b9885313ca27744cd87471ad236ca53ec019002a29f424154ed8cba53aea448847141a282c6678c6310422de4a74cd911705538e1f2911529c2538c31d54e7818a52a2a72c715238e2f6ca65949aa9c70bd418094c5101a214420754e18b2e166404754d196f62d3c59f8b811f722242a64c481090a007453e54c589ae148424254878a422032a3ec07300ea0f9aa28c4cd087a120288ad451222a533400b94c9298a51f4a4354c58dfa1caca625487a992514488a94cd002e1024a1783a10b163c0431d865d06660bd418083eb08a2521ca3294d129bf1da4a6c54dd935a1c52a6dc3d316215366a6b8847295a28344d69494a9af2dec58c8b0317023ee4a69c31b07a63c32a68c01f29a2534aa6ac23705b1534e3b3880d0a4211faa68c82d1d9d521ea6491150b165144780863b0cba533400b840907d61144a4394bb2973209ca5c89e719823ed2a43d4c928a24454a6680170e065314204858b1e0218ec228821d0cba0faca4394cf96f22e1c5c188471a162eb2a64d451222a533400b82f90602162ca6486fd08f2) (ReplayFast.packedGroup 6 0xccc7df5079a0f22d52abfcb7d28a62bfaabdcf2d0f4e553e3e58e8aa96b2c6418d94b4992b212cabd84132afe1cac38f8645192a4e742c588672956105404a817903a25614aa754ab812e52aaac5c9e919b25252ac4caad0bc155fe425852708fe1d4c26b8c952af64e742da86450b16104c228886727fe55fc20a81cd02f20744aa894bf103a5614ac3c333048d52fe40c8707297d561614c881d0f321ff41ce55838f3a1e6428087c1108a4feaabfd39d065a4b749fe821d058e08dc1db817b133627844d38f9b8dca313a64acf9b0ec23252abec697293a300442a4c958826212c628957b08163e6c38f847900aa191432681f10b6a149c39593fd0706055464a858b07d655fc209882913d2318c38f881d1a664d4a64ac58b0d2e2a7464a85dc9f37212cabd86450826193420581f108124e742da8c510a4e0fac228918908fe136ca4e957d05a60b1c3b58f9b065a0d741db8387287a4a8aabed49d081610241f593fd1f353e5e34d87ed1f2d3e6e3a9876b07060554abe82991f361f5c3cd85012b0300548738aa1119a514c4f0557daafa55fe5ad8b1715d2045476a557d904227a466c949516ea2beca298b10a93b1a5ca4e53fd865a4ff2abdc84b2af3558c4d55577839a003a1cec3a9073a0b62957c01f222a39bc0e8801898a316bc95744138826103a20bcd93163d104e20984170e3e212cab2875d18a146461e191911a65559631488530f2d314620984171096445462886452ac548266998b1698a3212c209911518a2105cab284790b6a16bcabb87610826105c38f94bd07d60154904838324a20542abbc84b08264454ab2858b082e1c7c20994bd2aea103288ac597222955d640e86a706620232628c413082e1c7ca5e884b0b22207488a8c510b5e4e742ee81cd019a3e6c0205115803a140c88a4c5198a24abc266949caae7001459644138826103aab8c6850d7e1af49ff8018a8f3192403b4413882651e40e8868710a21a6c00c94aba9fe4ffa209c4170eba55c442595650c8a51e40e894ab2ae2212cab2864528f21a54a7f81d1082555c642595650c8a51e434d94ff10a207449ff840caad70cbc1988fbeaa6b023ca9a5567969655ac5a7523196562c5c1e49230a8f3559c2cb843f28f2212aab7cb4d16562e0c5ad8b7f162e15d470486ed063a463a918cb4d16562ba458b80e5063a48c2ab6c9ff13f2333c62d8821108a2e1aab5cf2d169155a60d081a306c1559e42584170e3e5594395939d0c9a162caa8840d012e0be417a8f0105b2190c1f18a8502f9559620b884b2ac71d7c6285561963a526c75c544f9072409c4ff4d178aae006220bcd171096105c3148edd289d531e9318c4ea89f07442064417882e103a7cdc297002e1c1c7cd5191a3220e4a904d44f16462b5c5958b0507a64822a27c3c310723614631944f162d52fe06a808c882f212c68b94c709ae136c26c84170a4e11443eb8b8f0906162c32285b5273a41cc3eb8bff0ea61dac1f59561081a49440e181c9029a0e1c04680d514be0c64813893313fe5284aaf8823297e279c5d58bd9256155863b587530fae0fac17c82f5297a203437188190e0e514481389ff10720eec1b0821d2aba1c645ed89ef1046557e65a8b2aaabb32d45925027923a333c4118b2b1602409c5bf54c78a4e557424244179096149c8c48591082e1a5ca6344179a2e212caaf81d10c523b7420b555f8b22212c2939189298f531c26c85daa98f16442938485229619342d79548a95752ac3554413a98e104a9ffc30127fd345e68b840eaabb162c8a5947908fd55262f091f30c85345e4258d170c8a149c228954903a22144429869b29fe55749ff80192625557634d885310a207449ff955b9e16556600c8017002a27744cd87a3189a3ec2aabc6e30e8e5182aa4cd170b16212caa4801d087e4452aa4cd170b165544425852708fe552420655558f46532c5ed8db2aaa302540e4954f9e02190aaa4c84b1a2e19342c5809701263c04321817d0ea6034a68bc84b07ca53144d5801d0b2e29f43218d17081d551e5a38e8716f155064d88bdb18e227bca66c821169a38245ad54af8646471aa3cc01d222b29f43214d1783a22144429869b27fe006253ec197039205f2425c3eb222a345c53e884b0e3e1caca5e947908ea5334a5795412a720244aa75541a7a2350414c83a10f3254463fe82d8a95f162ca5788530f320ea440e54af8b1635041d58cdea8f3212c3af947903a229f468b884b0e3e52f4a57911507d654a4aa585570032553aa57c84b0e3e29f468b947910a6552c3cc86330752337aa3cca7d1a2e212ca9394b2a7fb4b741b0484baa8252bca668a7d2aa251e4a9c8d17222a0fac425846d0ece54fa425d4cd2a7219742c583eb2296552c32087c10aae4ff41d680190f3a2764aa686e30dfe2a844258a0d1c4e3484a8893ecaa8352bca668a7d2aa251e4a9c858b1a2e4454228885110a61a5c34d8687171e552ca81816729fe452c56284d91542266c372954713360facaa05479aaa2197453e8d17222a0fac228830108120be4a5e95492a961b8c40c817b09f6452c1db92dd0ece1daca3c8b87162e2c04aa9d0eb1a6151e641389e718b6211ca3c5551a95e53342c58a7d1a2e44541f584511db62f749e88d410c76023c4cd809105320e848a584d909ae554caaa87990dc6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18f40c980c523e606fc0a99575020548c6aa287431f2e1d4c26b84d911fe56dc23b92310b7556de049848307ca01d431d868928e955163a18f970ea655143e087db27521f6400b88cd15420f144cd8255185155163a18f970ea623fc26684d9073a56dc23b85bb2a8a578432e85012bc6579c38387952bb25684131807706220c0aadbc45109060f94039863b0c821e5c7db865d02ae3b448f986e30e0e02b42ef95dd2ba64af46988a0d1416234cadb949aabd700145958e3f165948c622892310cba1a24af18f9b800a2cac59292631f362c9aaf4cbf11889579e3cc95e32766579414995a0abcb01dc15180f7011d578e08080f900ee41cc4ef898d1fc62782af0c63b2ba219027cbd14b0ede1f546f748ff8e8623fc293918908fe135c7cb87d713564e7483995910b6a56ac34e8a610c5220643cd8fdd058e0b24aebc3612b4156ae1ce8a20ab4300544669363078a439ca63d01f1335514695e882913d2279c66c8bab1b862c949318c45164d48c631e95450caa031483fd073011923fe47f84d90ed60e743a195a10fae215c83f881906323ea43cc83e5042e16ec0639266a0ff0e743a18a210d3a1f5c42b88ff0ed6568426c84d72b561334a4e84db103a1b8c38395d9240a57841c192ef20fe11dc2dd807729ce51443ca8640a0ff11441f2879b0c820a0c0ab9231104a27a449392bd20fe575ca6355e1abba16ec36080f913a2278c4c689e12bbf078c1e183ed14f1577624183e500ea51f432082452bb7539c1b055d980e6120c2dd810101ee4af4933c9a7132226344f08d1787da322a47fc39d0e8656843eb8451229611fc24095b30ede1e5c3cd864124ce01cc32e86870d2e1b8c40c828302ae3edca7380ad0b76184ca3e9501257a345c52a8a9315962cac59e8b7116fe2d6c24883ed2bae3bf4494857f123a254c47f8ea69a2f20844f489ef13ce333c66c890f124e3574693919f257a345caebc3ed0735345e95e8a3114de2c9458d8b1f16462c145938d17274244e412b95c990d2456295ec31b257956863a986ff225a452c7d4474388a21d0cad085730b1616442cc89ab09061204a6283e509b21d4c3b595c8abab2c9ca338fe2ab9f2d645b795af19f15726a30807500e6575432e95c916562de45c187a3295d5726ae495ceabab18fc0be8095012606fc3fa86d928e9574e5678a59152e2dec5968b8717022c0c5a7832304aa209c4f489ef13ce33644b78be717561c642bc8e7713720dbc110886d0a8250daae8c1cb29cd573ea308b7b165a2d747da8fb917022c0c19189a904aa471c60b8bab2b9b171c39d55a18e865684ae5c4511a171974a4495c916562de45c187a31f5e342c7d855c9a9d6208c4f48cd92b79571e35580970aae51d2ae2c82118ee27a42ba8cd916aa36cc5ac55c3a97620844f489e719b2316c42395bd87fe56f28f2c15514be47940a855c196f62e147da8b931b2156fe26c84d70dad56f65928db5165156ee5958b7917062c0458b86e70f46353aadccb251652498c3738718ab6f249c1e18f3aab4b0fbc592534d8d8218ecad2934cab6b0fbc59355a18e8656cc3a9876b08a2212c4ff89f9135a389c6678c5b1f6a4b8cad09485174956ce8a5847f0a4e18eaad8c82713de279c5f38c5b17564b8c69883ef28ce4ac467c8f2d16dd56be1f78b28a9772cac1ff94baab3b0e1c1ae474388a21d0c2c5859109021d4cace4743873a1d0aaadc69b0d3a556aad6c01502f956ae34388630dae56a632289aa8e871d0c228947b909627fc4d68ccf2b4251eaad3c63b2a8a569604a8f00ab4726b466795a19b665202acfc7090432005c10a87e510ae2024181507f964a2de4588831d0786208483f8398ab3b55448dd958796f22d1c7438b54aaa32e0ca2acf271b0946ee3d18db317b627bca6594c09a2f2cac5928b1b163e2c9c2488f2a8e871d4c3ee914b08fe120442b885d00e601d49b388090d3a1a6c0be8ed10036005415483030e86207264ac22b28a9212eaae88391b223c9a2a5c91d199e20a47ef8b2a882746ec587439d992a1d742098c952b0e165c221884b2b3a4e7468b9551087a10fc2a584150ed20bd440e94ed0739152e20495932a862ffc2a58018ab3b325442585272b2f1d9c242558d8d0a1562ac3cc951096149c98955718b164f1cac685dea9db0cb4ac353138eba4c4aa55c2f905ea0b6264ad4ed0e56104c64a85971a2e554421e843f1096149ca55864900ee55c42cb8643075a0e8416c880b2b2d52aea76884b0a4e104c64a843f087a165c68b955108ea52ac2cb84092b2600642a485690c86065c32d4d17888610fc2cb879d297a2e3c1d6864303a2345aaa1c4090d360062a76cc95088610fc209884b29da4e74acc884b29da11442098c95087e10f4322864d0b6a16bc9ce846d0b2e5544aa194ab90ce52ac20a55438b2e00741f58409293a564c00c81f10256202c403854919e6190c3b79461075a0e8416c821d04fa08f40a695431ac6313c4ff959b9a662c42accc2990f3953b62098c95087e110c2cb94ed29f353e43215597a7aa0b649ff87fd2b2b156400c54ed8826325421f843d298a564c221845103a253b4a5e8b8f0fb20062a76c3eb29d9564e204840b00321a6c3f18558992b212c2938c952b231d843b5847eab1f2d643348b6eab1b1a54007555183a25542ac2c81d066a) (ReplayFast.packedGroup 6 0x2e92b06d5d52a5216446e49545ac1a2c9caa295e2ac1b40ecafacb2911fe2bfaaeac4512a52544c5c3957327ba58aaa89c5910d0618eaa7dd60d104d220626d875f018e1d2436195d50d86136c3a48761018e1d7c8ae94fb11024574a7d882913de2f9c97183ef2a2553ee5958b8316022dfc5a68b5b06463bac3768575215d220606386c309b61d7c3a4876122ba0a9c23e95290e561c7ca3e888129f618fc2cc95f4a2bb2cb45c28b811606422c19182550dda4574455562d96522dbc8748ae6ac572d3c41089e918ce318c2d4961710715756aea9629aa1e2e1aaead6271042279c62d95cf082e1f0caea5627a1c22cb2755c6ed1d55314e3e18c531a4158961f78b1aac4717f4360561b8c7e586c0be5621ac3e40dc4108b83167a2d3474a8b5aac3f27a44f38c6718b6210cb0e87c316ae38245a4561d96b238245a555db908e576cad7561b8b3218eaaedc7c32b69542e2a984b09887310c83052c3aa164b0aa7dc82313ce316c698865d0c7e576c19794faac2f0eec780c0d706c1032e0658040854f136c3b08749018e1b0c04a8f010ebe1c7c3959617054d58664118c5325c5585e2c59106ac2b2e1c5c28b8110421bb44f7915d97ce3752153c0951e0245742588c910126114423e8075054e0994b0a808d02ee18fc32e96132a1e20844f789e717ce316c7d792e2ac2b086c40d9106992316446485613a116517a8aec1cf22b95796a2e8b86aa47364c591550f96560ffca8f515d838e18fa845d08b169d452645488a08d87457426d871f2292162c51d80c70e561b0a8aec4db0e3e45242c58a3b08f6031c39595eb29fe1d843a4809304ca57ac2c591070ebe219cb0887c10ffa1e4ca878d410cba1a648ae550f82ee548c04683e3065e086a361c6c329fe584c43396108d87162c51d96130f321e3ca8796151a821b0c2dd95e526c60fbcaa646c38d8a1b0cb085615abf23f3414995acaa1f162c51d878f0f324fec4ef95e505e20a4c2dd950f1f9a05c46a056138f821f6c9d4936327f60f1460f8ba4ac23509c3cc515da2ba105c5068d2b1c4e333c4108b3d16fe457c5ad515d970e20848ae89e6882f2e9420b8b22abd71a246a09231037e56de3fc87fb0db9452626d87610e921d7c063872b0e3e1144a94847d22921e5c3ce8fa90a421f043ec93b3042e441cb0785730b22517cadb80052be657aaa91d23102da1e4ca91560f8d1218fc0df86dcac0b03f49f14a3b8a0228ea47fc32311fd28de2808a36abe72c8c3348b1ea2bb38fc5c08b5d167e12448ae55aba7c60e1a9dcc5010d0a18ea933c63d0c821a6c78041b387320e4c0d98162a1972db46908b34870b014c1c282809d7f2d5c6ff8ae4818f1d0c06342e787320e54173828e92972c2c7048b088e871a74ad540c7873a57cc2c580c70d0e18ec34388630e861f5c42d454b929628b2068c49122ba279a063c0d109b61c7c3eb8799050657cc2c58ba70f1e11e43b080550e921cac1ce8451103a28847a583190cba499c05680c70662033400a85bb07060b6cae9861302963f340ea81811d7e2cac5808b7f162e09541f68d8d0a9624ca75fc82913d227bc4f389f1121e249c6ae8bab1a4e28748cf95fd277228c45378b1b15de2c8c58291392072432c9508ebf172d4ee61e193b881a3136caf984790b1650bca7385bb0e3e0e74b02869701a2184ab06c9ef2c172f9c6de56098706052a068c76100aa1d24a73881d1da203440c8943d0296581e18c8383065e499ab02c58b2ba1580e5958b83167a2c045bf8b5b06461bb424883ed1b7a0e5449589beac0312446de55fd963e0fb495855f582fa01cc0c8847d09b2135c36c55f389b60e74af995fd145e57d2affc3c5002e3ae44f255fd8b2215cc51084510ebe1d2432e95fd16562e0c59e8b7f16b6124437683231df957f641089e71a4e3ae4afdcb49168235ec59755f980e205c404782a2abef403455d55f58e3e1d7c3eb878f229154d634d95348e873c043a1869b10b557ce26d871f0ebe54a423e864100e63b4440e53f3a7e608baaf8c9f715a229d2af7c0c3008157b61c38a52abcb579c27d878f0f320a4caf255e78f2e0bec3ce55e39f5e2c9aaeec7ef1fb957661a28b10abaf08cc10d55d38fde0a4c3cc55d190ba1d0c31d55bf86ba09ec1b055a78aea471a7cdd5a7285e57442dd47438aa23c0226dc74308a2136c40b85731036162c4d5848309020f9403a87530ed61e5c3ce8fa926ca1f5c3ec820d27663e6c34495be9f371f047cd945f2b6f51f41b080d72b6e2cac63b8b1cab6f2e94aa2c3ef204e2832a7ec3c9073151462ef80c31f7d23fe1ff8c8a8f1f1c1c9d9879889b723fc3a1845109b6149c4d585b5273a56a423f959109ae1d4ca7e94510f8255143c795751f355516aa2808d02ee190c32e81cf2bd60cc406a55458e0e0a5c3ce5451a9fa219c918880d058a0b341678799103252fc1b0810b000a514459554fd90ce53f43ed93a90fb2005c4c690e113c153f6839880d058a0b3418882cf0f321e6c40c85012bad136e47f874309b656443b5807300ea146c24095b30c8257848838fb700364ea43cd82a30b76025c189950f29f941fe88384fb012648c46a081cf0d12035483f9474a46305b40bb907f00ed136e47f87431f2e136c26c954524621f0488383e50f1e16ec72795b70cba1a24aba95eaab6f)) (q (ReplayFast.packedGroup 6 0x544ca4089e113b227444c880212c2b045466b54818d0a5202629c58b0b761d0c07c86c118a6452c3b780532b66441ca89865d0d0a3724ad4c9e113b227444d380212af3045479c4dc9865a08d400b829b04ba0c4c1d883550501314e2c585bb01f2040419684d708ee520c96e807707620a6414a89e113ba54544d389df0cba40ea3a1c0f90202162c196847b25ba01dc1d88299052a27844ee95150cba1a1c4ef8e3f0f861d244d34149aaf21d0c26c84810e92031c196874309b2120438f8f4902921d7430641498e861364240872b018e0e74ad4930d065a052441886091e5105261ce80c72b52544c986874309b2120423e80730e5601d438f84d508a23724a9b814913c227644d3802113ba314c4ef4149865a544c30881492c6e1b14b0a414986c205241ad4c5390421bb462946c58d0a1b14b2b56158776544c196863f074e086c12596151b0a592aa9bc68714413726b1b9513261a0cb456496390f3a27844f28091004254dc2ba865d18ee18fc06b83a706c11d0e6e484810ece372424087530e8557164f48c672c39520619687032c911d0e6e484830a16031ca628481073a56a4986832d08a257143b595ff15921d0ca4085910c76441c32e8695002e0a6c1d883bb2ca75224ae396532cab36cc5c98dbeaca736145c155c796f2521471f548188a24c34241850b2bfe2b2403a94811592594cb2a88172b8e18eab2acac92ca6219c228958729120cb4b2b809728ea155cb2a9068acaf005ca618fcb05e62032b29c09501262fe63fa94748e8737241ce80c72b52114498684830a1612043b595ff15920cb4a26874317f2567c7bb5641ab0e550438c55ff93c227944c889a7011e266c01a89710122023437288212bfe27a462785790af6319c6318f210b52063441c55c59b92031ca628481073a56a498684512a261daca4196412b8a5224b299646a9035184986832d043a091410683b10776571438c8bdb13de28046df9480a9eb53d44ee5653ac9e15d4b2956558ae6594ea458eb92c8d59469128bbaac9f2d5c57a930916b1591e5a48af326122d2aa45c3f529155716a308a49157e2de45ba8b4715f62dec4cd8b5516ee5714a4281f7104227bc71f93a517ce19f405994311de6371ab20cac913c227947438020ac6f05e4344863eab8b2de4ae28b469b931d743a48dc8a987530c00b55378f2e579c3e083c51c7e4fea6e4c72b0e3e031c1ce95a9261a0cb4228875f0ec211f403980750a425914a9b8dc92c6e164431d86952c821fd47e5808eac83219ca139475101a59040475637ac265884af29467104227a44f38c6718b6365cb0e4dc9a61a510c56487c113c2277c71f95191b9154de063832d073a56a4986872b0ebe11f403996450a4201d43b0871f08a2544cb2396370cba1a1434495372c93005c14d83b90c6a2072b1bd5130c761b642b981d52c92035cb1b95d52c96208463b89ef16922bccb26cbe71dd55926196836107765754b24964b87ea547ab24c3f514f1591e98694431f52579c56487c10fb21b5cb0783c519d6277ab22c7430e3e031c986839d08a22fe440e564185e6086a5fcc5732a32288434d863517f257faa41c687290558e63eb9442ac6f2e0c63b8b4aab530cb428d83e525ba1cac1d88ccb27fa05ec32a8299052a541a069d5a52959031e06387512b52031cb1b858b2c6658e43b39313229601cc03a85272c8217a431d8641220e3edc355801b01a6025c3ec96449f5b025c7d6562dac5a105cae78d310f86519ab22c2a30f3559062c595e10b7558b65068a13135a389c44292e32c5a36ccb2055a9818e58dc2fd91872c6656a42c587672c87452caf0564187fe52b2b1fce3315d958e61ce80c72c6e58ccb1c563d96ea2bf45328b12ac772e4c38a56398b161d9c989885f1442452c039936710ae1a7434d87e52b5944ae8958cb4ac6f031cb1996358ece1202b19c75d018d58c61b0835b06fa0412b0cc81b0c82441c768524d90c2493226dd06115e5031e26d8749018d58366e98b82ac0f32d4ad8c9ff2ac72474830554f93d2318c961552da1764b12a87cca31969513e25885e09d572cd45a98b6d1d562dba063c4db018e2cac3b083c307da513a830c2551e49031e06384db2ac616d43958761104227a46318d5520c24b0e41c83c31a662c12830c36106c63ab61989606910352747a5855509611b0e1e183d316090a9e756873a818f031c26d84510d860a9c3af87490ec222042c5950f258654b4b1584510b16543c961952d0b865834a0b95b1164e2df459c8afd16da2b9441083ff064627a44f789e718c6249c6ae8c5b1756456c87c9061174a4a2c666855f2a9d58360029618ab6311442c5950f258654b4afa87c3104227bc4f38be718b62e94971552d8b862b3c52c8a97165a2e1c5c08b03167e2dcc002941704aa0c8c4108aeb191627a44f7804727ca0ff41fd8c63196235749b8827309922e5c8ad82b70abe2ee2a87d5d52a5a56c4a87552dabaa543caea96312c4620a44f489ef13ce333c6318be718b64b8cb068b7d16260ffca96560dac1a57d2b18d5d5104227bc4f38d5d17ce2eaca9092e32c1a2d5c572962f822a4092b06c82113ce316c82255d5970e2e145c08b03167e2d7437694fb892253ea440c4db0ec21d243af86c3018e1cac44095d52c1a58ae5958b8316022dfc3e18eeb1c52) (ReplayFast.packedGroup 6 0xec47af89fd052a0864a6180770d2a11dcac3961f2b4620844ff94e8ab535184a37865d08a20eecae395372caa2e0aa9ac6352a42031c81d8333234a518419d8149073a1144ad992650ed60a541d883bb2a6a51baa9bc82913d23364a30948f2b8d54d6a56965528e15486063833b207646940a4839d2a42499c0b9833308a2556c3f2829b07620fa41888303042a2072a90c33b073a574298fcb832caa2de281dc6350676031ca8a865d20b24c344f089a713ba40ec063833b234a545482c930d011e1144aad51a58e3e4c7c8d255178d0a51caa81c65d0d2a5884b0954f582e60fa298fc0c706762b32932c63b0c7a146c0b98076a34b1cac38f86350676031c0a484512a2a197482c930d0c82441c4f089d7134e27740b987610ebe26444ec91a5207740ec4ef51a593c21bb44b8892d006a197434b8687063600844f18825092254d44f789f1199e3bf47e68be7143a3cd42c0857f055a1cec81c931f112918d631a87491f2f1d4c3aa8f969aa31974a9c90e727f6554c466463586761d2406387532b66452c88381490eaa4c34932863508fe01d412483331aa21a5429781f70cba142c228948929d6469458a8ac7151e2944a388407080a0f6c1ec8bbaa34b53d452a8a9315962d6c58b8b790636101c20287a30dce471c5cb8581234953d641089e913de38fc66c8c631aba467c6da84070f9629245438893162151c65c18b77162a2bfca26c22b252518d62288634a4cb1d4c8a5930d08a251343ee86972a06556c568808e9eaf154c2ab87469aa31c0ca61825f002d32de14a821a8677162c19d96350eba0cea64acb8116062cfc5ae91f515d518d64f089d71336264464a89dc86d709dc181433b8c6a162c1b584810906142c1f28599018e11443b5833b159257fa19dc36b0c6a162c0a484810ed616442b9845128c2561cb209495135226c44688c712c3a252c19d96548c6b162c1b5875309010dae3a4836a89ab354451c436b8b160dac26c95290b2216642b988170292114426a89e113ae2764496897127920084248882713d227bc4f3831b1aba2f9c69389db098635ec75789dd0a6a1e5c3e0926489ab031c0a4872b06d613642c584d52a521644259847d00ea01cc1ce8ac90ec216442c5860d2a6e58dc40d881707d23d7ca61958d0f825754772964a86d71d2439585990b22162c2b98817029211443af847d2a5201cc0838f570c6a278401f89e513ae276402093c900421244413831b13d227bc4f38c6713b62f9c6938cb713ba3abc4e88797029a1f040ea873d07a60dac53c4635818e162ca94847d0a4201d40398591096605241ce83e92c6e206c40b83b31ebe18d4a6186d70ff256327abc5990b1615cc22895170b22162c3af95290ae6031c2288ac91eae584ca3896212bca20844f489e718ce316cb0e87c31d56364c75c8b409eaf162c3af952910365912440c1e315c91b1615083b88293031c1ce832d02921b1429385b5273a4b747ab93fc8d8b05242c580c7065a1b147e9888109b216cc418847f06be207403a820f0ed20912440c6c50ea205242c585bb01f21b04a7a80c70d8a3f4c1ce8767229611fcad99367110256a4a908faaab531a542588aad0bbd54863628451018e05242c58fd30d820e743b395b30cba452c4408ac90ed20cb4a4c8f7704320ec41dd94ad2c9e595497bcac7151e2cec5be8a5115ce2bfc97b9520a95b0fd4a5648818cba162c88385bb01f21b0419688810d36207437195a913b2269c4e880210e1212447e8898517ce36f43b492d0ab532b24acf54f582921b142fd91870202162cb1180c71fa61d9c23f852110ca47227e9c32d0e871c7c40e46c5818e05242c5832d073a11443a184d90b66314c8a5847f2b664d9c98680750a421b14a7a8bcf2b52023c15283b107763f4aad4c58b065a5192abcc2351a2553d632e832d0ede53d4a309579043a08d44f08c4f133555e63b7865d06be344c13f86130d2e51cca4487c11c7e522aa7ac32d1592278402280411336269c3728c4f043a0d8468983a70c261e6c62494cf8f8252e671f89de8d8b05242c5874309b2031c2d98c532b6611fc290914b220e0cb4228962329ea1a1c3aa8f97291257b4343865d0e061b1410e94b907ea533aa5cc3f5297153d61ce81490b16031c3a184d90b66314c19685e52c46452c98695b30d0a197488384510ede54dc40e8cd71592005c10a821929120c4cb25830329031f0471f4cd78cba56a2629c72b148711ec9fe4743818e05242c5839d08a216ec08080f90e861d24629914b220e1d547cb8f770e064e540478a4298a70cb4228847725ba01dc1d88ccb052a0a64148817913c2290e04895588e871d0c0a4858b0b7603e408080d70d82031c1ce84511486314c28d8477220e18ec32e8cd713c227446e493719f7e3eaa6e4c9a70122023c4ec88812af24fb266bc0c70292162c228839d0d8216ec08080f90e86035c5218c530a3618ec32e847700a61dbc8838dc91592513434a94891bda592a629c32d25ba01dc1d8829505322784a7a899a9487162c196871f0e5611e423d87611f9a4b7415683b1052a0a644f089d9006a24b44b889e32a2a27444d3899113ba197441486ed008e335c4f789f1199e35745f38cd522b24dc4a188a4302751d0e0a4858b0b7603e406b86c1018e0e743a18c530ea61d548a595b3220e))) (q (q (ReplayFast.packedGroup 6 0x1d9c3ae865d08861144a7594c50dc2182440e832d29320fd4a6c54eb90ca1d443b4801f0bf611c4370807704c6202c3fd8f8e85530a6c21f8597055218eaa2ed4eb16562e0c5bc945d2a8b1e8c98a54eb904227a44f38cd918b6573caa294eb1b6a5162aa2cdb52b49521e59d8aff27ca2b9a93ed27d0db1342e16c93d510161b72179c443087a1a5434c94ff05e60062187d08b1af50aa6685869b0536165c21f91070032007c221833b061e00743208fb700e20aa41ce94872a8946ee8dd9550aa8b1144a9f8b2b17062de43d194cb17b63ec2a9fc8212a6b27a4a90cc63109554461f68b24a90f1f9400f87490ec2215c40494869a17114414d830f087e110c19d95111a15545659683c329d1544632e87490ec253cea799503965a43845c354f3aa8a533e8788b2aa8df576c4215059961208ac57942f38fc220341798746957b51bc59d430f8536165c21f864102e6110c19d90590d2e1a1c883869b00322af421e801d073a11443f29205061e1d4c3aa874704960bdca1e94cf103a1834ac3805506320cb4083814d29e62e0c59e8b4d16022c5c37383d31c4953ce41092d12b89533e3aa8cad087e165c3208173088611c403b950308d54b4641089e913ce33645d58db516aa2b8c58881151bb511aea6793d4861f2af432e844308a251841879641043a4b44235958729e62e0c5bf8b3d271e2d32a79c82129e651da968c07705220c44a8182d8861f2af43f2844308da11c43b78077061e4b44a81c3a510392af6239807705221cac55e54f5a5ba0ec2a67d4ed076152e600c948784c60c0aa40c3d3268551de59d8cef28df2d2c5be8b59289b15d46bd53ad9622595458a52d185220dac16c5059853610fc221833b0b2e1904883865d08a24164a4483f529d541fe178907ea4cb54dca4551b58a92155c406507f85220beca438076a0b305cc2cb84510e5611bc23a874908e601dca81801905222af618882d9074a1d0a51dce3f10862e0c59e8b7f16b6101e50686ed1c4e348219dc597220e28ecaf3801885370a6c19d84071579335e42f8f1a880f101c063814906760a6c66b90590c8205cc7cf931299af101c14d833b018e0e7466b951524ca0ccc9d64cd788a24164986910719ae1a6c34b907f066646d400b507f93ba00843ae87670ea2217c4cd89d9134e215c3d184910f823bfa66bd0590cba335c19983b11f97086440e4d518f8e2eea66bc7510ed24c344ee89df134e51ac4c8440785360cec2038abd8c76146c9894407873a031c7d58abd05360cec063875d0ece452c32083a70f361f5c2034bf7875e1e7255ec39d018e3d3414d84070c6b217c26bc7d710ad101e14d875d018e1d9c8a5930d0ed20524048808f067656cc8838d5085370e74063829b17ee3eac32e833b157a101cac8851b261a19044f083a70f361f043eb94b8880f2af41ce80c705362fdc7d584070c6a0cec0a4876f09ae335a7d5cac90c6e1b1266bc3bb19ae3b5c98689e113ae2644a26899a9daf206431b8ed699af11447e5851b07ca335c7e586370cba46941dc8299053e1e4c03b819f1fb641fca9c4abd880e2fdc32e829b0c6a0cec063839d08a23d3455e95910ed6146c986910713c224b44b8808f134e27644cd8091104627bc4f38d5d18b6349c69889df0d2e1a1c9f689e309223ce489c8f2b098615745f64f4d86663d3255ec40717ee0a6c0638149073a114455e86e310320ec41d98f050f2a05ec96889e113ae51dc4cd4abd8c6a101c5fb829b018e05241ce8451157a335e65b8fda957b197422894810c6e0ecc19a8fda880f1d84395871f17ee0a6c31a833b018e05241ce8abd0ebe101c19982a11ebe086a203ca3b28de12c432e94810a3618dca9483b3076a0cd49a9829913c2010401a892d12e2269c4c889df13b220a403b953f04aa101c2028ccf1c7e1f3444e8cd70d0631844f189d122b2089c9f24cd79f56581466b5481a61a1e5ca6789e0a8df19743eb869d0d2e32dc3c7802113c2269c4c889d9092220844f789e717ce349c6de880f1af52af638f8bf705360cec063839d157a3f2c31b86c50cba337c8d2c335074627844ef94810f313f2e32083a70f392af619d871f1476031c3eb869d196e1e643c7808f157a337a362c3330d8932de34e833502f641eca9c4bf7867618ec28d9591196e052414d80c706764f3c14c863d02f218ec2808635073a11445fb83b11a0e53b4a884bf797ba2fdc1698fdb0e0e3f547e580169fb727844eb899b134e2644414822b2bd132de063829b06764f3c14c871f0f321caca88829b018e0cec31d85010c7a05e49e782990e3e1e647ed872b17ba2fdc65b89e11052279c62d808f0e3e1e643eb89df07ea560a12ec25d060540ee57e87c315fd0a6e19d80c72a6a4164883865d0c6a548481d833303ee46941ce845128de1daca7a83b10536005c34a8685291253ac98d88212b4654b6a30882113d227bc4f389f119b235745f38c5b143a467ca4988430e2a313c6d982ef0f5a00a45478b59167654b45b754f5a8de564403a8149018e0ceca9a905929ea1902ad1c9e913de279c6678c631aba2f9c6938837233e524c3d187ad151e2df45288b5916762dbc79c91391af6456405d8868a9d32decb2a8b84a8df54848d28149018e0ceca9a90590c8205cc883865d0c6a40ec1999461073a11443b7946f2b52) (ReplayFast.packedGroup 6 0x162c1548527073a114406381492b223884ae08e7102f63f6c199829507620eec98f95371052562ca2c4e718c8654c48eb83352a0d38869ce82991c42206438391d702f63f6a51bc29b0b5e162c1ce871f0ec211d40638a370e863886322939d0f3a18c4a9891d7076a0cd48d2802113c619a44ef4a3788ea1d849ce85af0b160a643a1cfab066a1d0a35ec75d2b2d0bce164879c85530aa414d862b0c52189c32e8527073a11443ae87670ed21d449899189260e121402a801d0b5e19342da939d0c8a1af417986992ae23a8440e95e7146e39c409292051c4139c6a7595c0946f0a4419683b529ae0eeca5688392caa4eb44ff8aff04564b2235ec85f29bd0bce14d82a90eba149c3b384850c8a4e742da864d0b5e4c4c00e876900aa1d44315839d08a20bcc35e8f1f240a252e0a694d88d7b19748eb832d20fe5702179c29b05521d742938767090a19149ce85b50b5e1da402a930726261d44314865d08a22e3c5da8a371f521f0414c86ab039e07140a682f316f62cfc5c08b03165a47745758047246d0bce20b8a0d142224746958e27143a57f444086bd05e5220658d8af120c22ce235ed15f11021aca179d0f116450aa614d852705e61af432d81a328fe18ac32e839d08a2252c34b82a9090a57043a9876b2b86332c9324e0197062dfc5bc8d698f863982154c6bd12961a54a7f947f0d2e0aa4a76829b0a4e0bcc32d81a30c5619741ce87610e9253cc34b83b505e20beca39494b8536149c17986bd0cb6068c0ce81a128fe0aa4315839d08a2252c24287530ed6561caa091bb199652524a5c01d08a21cac23787610e92183402a894b1ad20d8c78f814d070d35a6ab78a3b9aea4b0a4a5c0550c1a19749fe8f1f070605444a58b17169a2d6c7008ae8929720844f48c6718c634cc4a546bd8536149c32480770d7a1afc15494c928fe1144188880d0f8228ec6b486870cba57044219521141535a6179829b0a4e28ec242876b0552532435f86bd0c9201dc188880d0fc20beca3f86870d0618ac1ce845123ae0ed41ee8e7094770a6c293864900ee0aa4a6483110d7e1af4406876108de1f843e0947f0d0e1a0c32e8a3b2ba90bcea3f829b05e60aa423a939d088610f41ce84511ad2556c3f2831125a20b24181824b2a7e2cac42583ed205a27fa968c31128f61d1c17b82d92a7e08745c18b7910962e4c5d64d6988ea572a179c39d053618ac9ce86450b5e0aa423a947f087a19742288d69293a53b414883b50776594c43382f29ad30e7414d862b273a475c19682a908ea19142da864d0b5e11b4a3f801d08a23c7c6b4955b0fca0c44148920506060ed412583bb25a21d546c2931ea5a30154a38814d25a22c5c5bc8b010f4636fc8e989fe9ad30aa414d864508da11d4a3f8443087a007c32e8451291235a4a6680932a061d54a7d5503a9124c6ca968d84a9f71dbc13087470f8238fc5c18e6116f1533614d8645273a1aaca6682cf10ce46d2a66c5570a920a6c1ce862b273a0ed41629516a8ff0aa4221829b0c5211445c78a372bce1f04a76801928fe1a7432e9613108628344bb8ccf299951fe154829b0c52110caf38a3700321a745da939d053253b42368b8f0f8219743ea8c51aa0634c471f8a0d167a2dfc8c08b5a85530a6c1ce80c70552149c628947f09053146293862b18a2189c9ce86452a62475c19a959108a23eaca7d553186660a541dc54fb811e556c9b84fab88f21d0c3a48333134e27744f08fbf1322276437689aba9f60082154c29b073a031c62886290c4e11447d582a910320cd43ce89e11f7e0a64010939d2a610aa6315862707721d0c14c939d13550a6e14d82a9087e165c31d55a390ca583aac1c6030d8155462fd927caa2b04145295301a8c24c02a76c6950d320062a64c6850d120062980c9ad1c4e1c54a494fb79f6e3ec458a4fb79f62417457f46c996762bfc5ac8b151696476457342a9853610fc221833b26021b2415487670ed21d443ae865d0b2e007c00e845129921214039807528fa58647db824524ce5344b1894eba8de001450689ad2b7153261ce829b087e0aa4221833b0d924c043a887690eba1144a6486030bd220aca6c94df8d361a7442b87e500315366b169514a9930aa414d8597087e110c19d93010eba3e6a980c2a90eba1d9c980829b0b2e10fc88394e908860cec3a8865d08a253447bb83f529bd4c0614d82a90b2e10fc88394e908860cec3a887690ece1d7422894c90c0617a49809498a9930a6c21f85970c8205cc238807708860aa488394e906761d443b487670eba10f422894c926025362a74c69b19ae0062a6cd4990d82535aa64d571103a0c44148948f874a53b416c53018ea21da43b3875d0cba3ddc83fd4971bad1b2614d843f08861a2434280192bce0aa4364843f0b2e1a243b3875d20fe5324320507f8eba17ec7cd46e195ea3bac5ab46c985361a2434280190552219421f85970c8205cc83f839d249a110caf387510eba518434187690ece197400f84510dc21b24980848500ea07bca47832d06fa0ec452983bb01ae53a4a5696472c9e15d42d2897318b6349c468884706ce41c2a47c3e9076239c6a6b9461063252b4a4796472c9e39c44d4530190ca11442388077062220343e081ef2c464c04a4b8f408dc310fc2cb864102e649343a886830d121a1400c88650ed2)) (q (ReplayFast.packedGroup 6 0x543272cc39d0b2218f40bc875f2a261df45ee85e30bb617c40924db5a96a36d472c882313d2279c4f98c6318b6221442293430d762e8a6dad4b51b6a39665bf8b0117062c5c8758f2c9b6b52d441189e913ce27cc6318c5b110a2114666934320064a7cabf8ba3145655ea2dac2d307d111be4eb89a713c2514c4c8439d818e1d843af86470c9201dc237839d25ba0cb412083610e5a035c37d86fd0b6a0faca8f882313d2279c6338c5b2ace37f45ae8b571e5a2d622dacccb02f65754b25802117a627921ced1bb055227fc41c8a0d073a5752154cccf055220a45bf8491167911be3af86470c9201dc2c8846f25ba0cb4120881d06c21bec37e95ef0bc61df466e804488df031c3b0875f0c8e192403b85b5090e1df415489ff141a20e46da83eb08dd36d63668487055227fc41c83bb1f1e28342c8864302f60ec440c83330e5a01141319313059a129c14d83030f820e7472c8b80873b0fd41ce46cd8b22190c0bd829505220114253829a8553389c667882905522e1a2dac5910c8e192403b8761018e176c2f186cd0d9617c42da81cd27fe10522dac5b510321cb455689fd146f0b4c1da45b5955a475a241c6fb0dfa0102237c39d07cb34cc58c439da9022112154cb7f1b8e2e0a063c13d0ea20aa41ce8a21018d0a6e2cb801902f2190a063c13d05520a6c1f28483018e3e5c29391890b2e10fc321819723e600740be8c9108a211bc322945d2911120e241858b055204f414d852707ca46242d785db0c8a0e749ce85b51fb611447cb8755291228dc5808b7116b62c5c8758d3a946f20844f489e719b2318c62d8a371b6a3e3a51bd4591a61120e1f2829b0a4e04f4237c75309090f963a4813c81a7034c5bd414996923a1c5ab413d82920a6c29386bd029211bc14d85270906165c00e848509b253141f282a920d2190c324813d146e05f40df8ec0946f0e7414d8527029211bc2418597055241a48c4813d07ca190c0bc8a3710c600644a5c7e510b504f614d8527029211bc2418597055241a432483e50c86007424284d9298a4c3c8c48451027a05f4aa481bf0dbe3ea4ae092d1297504f60a4829b0a4e11bc242876b027a4c3c1f284830b2e0aa4834864900ee56642289489291652b4b238e872c9d23d61e98b16827b0a6c293814908de4c3c1f284830b2e0aa4834864900ee566424284d923120e7422885e10b2e190c556801f0ed65224131948b295a252c3fc88f5027a3f6cac5882888df11bc14d852702921af298dc3ef23b941fe5948b2d1b2e2c9a395c0552c1111f641087c318bd11be23e9633087e0aa421e907f26f2165c321801d0536065c0be80930292149c32d807702ae11bc00f872b073a11443b08ea110c60aac42d87fd05b20eec98d547f95ea2d5c5ac947b84aa528a98dd2d12c0541fe23e9633087e165c154864305360524237843d08a24c6c5c787c120fe4b44a1ecb872a1e2caa98dc64308a241fcb1492d1a1c2558283fc19723e6178a7e9d07f16b132568458c949f574b7419696308e3f0f1400b953288fb0aa41ce875d1442052414d85270ebe11f42cb8fd302920a6c293875f2a520aa423e85970c86065c32d86af0e3e01dcacc8179087a007c3b0872b073a114430b8fab0b86098c4a587c10ffa4c6c41c83bb05b24b449d6cd3316254c6e4ff89f9199e316c6a694b6a5a34c4c156842d05060a44968852f00314c4e4db8be718c627bc4149208a5a34b445c38b011dd62e0a968c82913d227bc6338c63113e357441c8f8f0dda528c83287370f0e13b44af895b1876469424d8967233e00c42d4802524cb06346c451a584aa2bca7c7cd331629252e2cb864302f2252c7108f8f00313eae0a4871f0ebe54a414d8527055211f42cb8643032e01dcacc872b08a23eac3e091bb234a2dfc7438b48a34b46944db8be718ce27bc4148e09169946ee5ad8d871615469683f8f7f167a3a1c597507f97063a1c5a54fab82920a6c29382a90b2e190c0cb865b00ee05e421e839d1296388400c829106060b6412583bb107227fc7138ccf10522dfcb068b869c4315a4ac6494b90160c44aca414985520e74510814905520a6c293875d23124f1c989801d0ece1da402a914b0c8a4e742da864d0b5e162c1ce84510c8638847d591f302fa06fc4a54fab80aa05e4a1e81f1029a3f6c7d594989fb74ff419682c729e93eaea56964f292e41fc4ff86691b222dba710c1490eba1d9c8a5858b0552190c0ab829b0a4e46249e3876900aa4c1c9898645273a16d432685af171e2ed4af395990f821f6414182c9058e00648f981bf029a3eac1b083191fb638845068a0b123a389cafe8881234a318c816955ca34b2bf45c083f5256540b63728d209c43105c7104fdb907227e462d8925082e0e645964fabaae64b0c6a284169d431f5c5c74a378fc6216c403855882930e740a482a914411d0e376873a82930a6c2d7858b0552149c0a487432312176a3a1c14905364e742d7858b05521c7c23c876108ea031c51b95990e85314602280410bc128de3be85da82930a6c51b8645273a16d42938451029211b462894612b824c6c41089e913de279c6318be718b6212c41a94930f46313c5b78b59043a364c69993fd26853146221843f171e56643e08c512bca209c4f489e718c6316c20b8e71907238861e18b2c82930a6c51b8645273a) (q (ReplayFast.packedGroup 6 0x166404650378df22314196830f1542006400a93ed12e226444ec8035092220844f489ef13ce319c6ae8c5b1a4e3d9c66f85730b1635ec98e903713ca19a43e087cf22de47143cb944310f611a431c83df12da35cc2638047256e07b407d81a4a2a71644761509d8aea3aba154c2a9054d317e1f587c118bd40de4f78be71d57095439e48c58fb64852454d4bd1ec911a6323947885531d84063882113ce316c15444338efa178a203c019001e4272187c5010fb21e5a154c6f90e5a27f477a8798854f0a9c3af8b3f0ec22e1415480c7061e57542ce8b810dda2c0c5c38a9714b22b3c32e870b0c2e170c34186950d322dcc9fd82db104227a44f789e713e232c46ae8be71756287481c82551b7a528c2a0848b0f8210cca088aeb008e11a4139855b060a51ca187cb871702197441089e71a4e101c1878b5c880f2e0458186ed170e20844f78be7286227c450e89e918c62a5c52c8acf0cba1a0c5b98839106a1acc3d481db25890a9e154865d0ebe1d8406384071d56231432e90370b160a9c5618a8b149a2bf459c8b57104227a44f389f118c6316c50e915316da22a485d51538b161914b1191530b7d40de19c865d054e2b0c5458b7d16922d5c81b89e913ce319c6318c5b1a4e210c4239071036e4a344569393025a37f441c818d015e03a29c9cb570aea3afa755c407055219743af87611d5623165bf8b3d17062d6c3e188c51efd3aae32e8821054e27a44f38ac3151629345be8b1318c6316c4218eab108d454e06b961515c9452632285b6854f20844f789e717ce316c6938843108e34543e18ac714a22cec5ac8aff2272124479c82a71af52ea61ec915294bb1ea441a44078ec21d7c154865d0d06297441089e913ce27c46678c6318b628744218847080e0bbc3e487c316722db479a883520721acc3d481db1d1529765bf8b0128d62e0a50fc3d9107122a6423884305de4e7441c86b3055a287a203c84710860bbcafb8a8f14a22cec5b78a5d10690aa63af8761018e0aa420395d517022c0c5c286ed170e20844f78be72862279c5d589e9167e162c2ce86170b8609546de8487091e122c2199411296e2baca408be127c910ce5c08b0304aa2a5c5678b19296a0c6c6ed89db036e02ec8a4440797520aa42c5875f0ec2031c2198407296e42ec9ce82410e5a1bec37e89a713ba1f0c4549392a17716dc2df80ff0c2522a69ce82410e5a1bec37e89d90042278c411866901a1101e4548b7f167a2e0c5ad8b710f86101c6c948a9904227a44f38c6318b622a45618a8b149a2df458994671982210c755c7cb07f2224a454c82113ce349c62d89ef17ce162c755863b09c222a45638a5116762d6457f8b6f19f219a42488f671e7235ec89c82a7836e203c2c082a6915320844f4889f0dda1f0c3c087a911513aae41089f1143a279c62d89e918c6333c9ce8835055a22a45638a8f14a22cec5ac8b6f19f219a475590bb1ece45645fcc7cf113922a641089e718b627bc5f389e918c61f0c6e38dd31e5a1e9c755884305d62acc51e8b0b1efa46f2219c2a90b161d7c0638433296e2fe49e18d410c7616fc454948aa96f0cb42c5801b02f62f7407c8f970c96526612093fca787162c5fc8d410c7616fc3be94810e5a090411d865509ee269a5fcc32d0b16192c9ce92dd04820d8439685b1293122a63af82a9018e10cca088761105222a459d8aff15ce09549f2821d0e5a1bec37e89dd17ba03e432593fc9153279c62d89ef17ce10cc19682a90b16371c796848707d622a400d817b17ba475c7cb48a98552031c5d4858b0ec252043968241273a350431d817317f110ce3af82a90b862ea42ce87610c2e3b045498acb16fe2c0459e8b83162e2dc4376831b04aa3bac9e189b7137a26fc336866f12de255c4918ddb06de02ec20288a1117222a408d8433190d526624185dca913475c9ce4ba98552162c3af8761018e1abc3228c7d17ba18ec2db85bf0bfa179406b9103291652245678a9717022e145818b3f16ba2bac3768491008e209c4f789f11aba2f9c66a84c7098a1cdca1881370a6e144c0898ba90ac5522e9c9872d048208ec32a84f713c152261968761103a20a437d86fd13de269c4ee964d13214c4e27e8090a43b13f400c4e9580ea487223ecaf91dd62dba154c75f0ec24c4caea82a926261d7c23e8b7f169a2cf45c18b5b2bca3a52a43c02128bb19a44f1447d8ec21d7c989847c9e633cc4a134eab9b263aaa989c2a90ebe1d84063859128ba2f7431d863d0efa05cc9898bf90e5a520624185e297f3090411d807709e613dc28c808f17f151762c882a90ec24c4c196881d0df61bf439095690cb601d47cb817b090601142f15313a3e62e1c987cd87163147ce7608b7f16022e0c9898eea9f2f190c28e92dd1cb3332c1db82f9054932ce43888fc930f2dfc5a68b01167a2c5c574831b04aa32ca1cecaff04aa521a154c39d17ba1d7c3b08e5905520cb4aea80c7130e4e4c40e872d0b2e08ec4f049878ec21d7c23ec3f51aea11f459c8b7d16922d5c81b8575200627a44f389f31bda319c62d8cc3110a19f48b188450f963a2c1ea86bb1f1911f623e8b3b16b22bfc2488827191627bc408960a855357547608a5515262b2c5bf8b4d167a2e0c58b951f16b615d41fc83f7055212444ff8d2d2006261c5d14ec19052279c62d8ccf07ea) (ReplayFast.packedGroup 6 0x1cb412082a704761d849b2850325263af447f91f313213af69e48ebd134d45be2c5810122dd4b8e0b8863ca52726348f9c5991d79152e15389ab0f621d842a591f28ac721ec4b68562a3e72c5c595831d07921be41f79027199324a45068393108a0a0c664454b854e26ac3d887611b6a152a8cac1b9232947ae1e4831d072546ee1e9877ea3732284898c6f124012f8612991308a9720a44f38c5b17c2152c5934be18df246e45d2454ba57a20a44f4890f0a96279c5d589ef17ce1be45378aa715de2c1412a8c8b06e610145f091b98f8229a43cc4be19c7e1ce48a7873d19da1bbc43680af17c20d1a8cac1af0271158e26284c70a26158a4d5c2a70ec226ac8ca8b2ca35707745dd519597022c0c5c38d178646345a832c58b0c8a588a4d5c2a70ec226aa822c3cb079a0e2c83290209e63142c03b49abac5620844f489ef13ce333c6318be718b64b8c4d58f3116fa0c8c1ff83c3232a20da798ceeb2be936d6393813c93572bf48228afe8f77055ca924729876e1e3498686411036165c1db83b305420faca9e446fa79e18fc40d878d076d0a9e15387290f621d843af87bb1a1a11bc4d593fd25be03ec1c349ab8cba1e846da8987104637b44f491eb1631261e1fa8b8688df05cc3d0846f065a4b74ab48ccb0c7a0fac2c88df32a3d21369ce8d4088df1e848f98b8714322c6211cca210ebe1bf437d88190dc61d8434b823902f60ecc1dd846e8dab12446bd873b0aea4692237cd8516fe2c0459e8b5b107212444ff8e271b7908e634e869b04710e7637e86fb102e1b8c3af8761073a0fac2da869b08dd16d62058409002a50fa237c09102f6190c3be846f0b6a2dfc5808b170c5f51ac69945b5904e361c4f78b1315da2c2c5f38565191511be624810b08de3b5458b446f904e361c4f38b1315da2eac12a8374873b1d7c3b08a210d361a7437d8819073a05ec8eb83b307d201cc0d1850726190e7637e86fb0473023c12140d188de1d7c3b082a7018e1cb4068823b04721024205839d0a8b54e45ee439da626090a11cc0c70e5a034411d8241065a11bc153823925ba1514403852d073a18bc1dc439da5ba13cc11d817b02f20e9c1ce4545854e15141dc82a51e62538428c86408a8b05ec0bc83a726260e763af876104c6090c3f2808f060613dc40591aa8487006455083c5119a003c4ee89d9008a1bb462489aa84730cb431783b081a3031c396821d08de1d7c3b082a713fa0344121801b066608e42a285b502e6512c1dc8851081620746a083830ae6164409586d5130e0e7441091bb13d227bc6338be723721bb44ed856586362c1cb008aec8a8b090c00d89fd0aca10241d0943f062e518c3f185451019159619983b902e616d211cc333018e15941db880702e6207403b86390a5903463b089fd043a1d7c15382cd05a608e463a8263262650fc51b8a2101a2072c42683032726439c78583d3252550fe1f58409081650fa989d31329e150fe55083c5287e2332068c9fd18ea28dc51081cb0cba46d434b8f1b10ae2a841e2801927da1f0441380d113b151ae12a89ff123a4ad2a29c69b17e532eea3583b288df1d7c3b082a7018e1cb465d87f908de0cb4120823b273a52e41ac835328a651e4204840b103a15cc2cb85910b324f24a7789d90082264401086d523ea4adaa3cc32d077218ac42e439d873a2df2a29c32d0c5f0a94a70881c88df218c3b089fd08de090c9ce83331f4218bc1db446f8ec227f443182d304723a54a3c8c750b160fac4288409081611bc40e8019075613f43214cbb818e1cb43b082a728a632ec120823b29724b742918f3128f610242058317206e1f8c406547ba9760a9a65dc761054e27f465d8243273a11a4a5a4cbb8ec227f415382cd05a608e4a458cbb28f231d4204840b0789514e063872d0ec20a9ca298241047652e496e85230a3a3cc441089ef17ce52ec204840b062e20343e08c010fc6564c550801513ba51ec4c854bb865a51ac1dc54b9865a3964317c62f1039514e3b082a713fa514ca458243273a52d67d0856586660edc1d88173081252c403b83170fc61594406548b8ec227f415382cd05a608e474a8c7528f20fac204840b08de00643f184fd101a151c5605479946e51ae3158a20a8a71d844fe868708d20b341698c7514420fac204840b19762334550943fa8a6439a949d29313ad4f0e12a8eeb06362fa49224cc198b63304a338f2d2b1d31d619a8c74a727090c16689fd146e05e4a5c531da97a074481b52159a8e21128b7d39d0b7d3e5e196817b1f2e2f728a9c4a1089d1b6e0bd8bdd23ae0ecc321939d08d2068c313c51d0cb5137623482a98dba137436d42a7818e1d8415382a90df20c3c46293fb22de1be418788c527f605e431386c52429189e1f594b485530a9c37c88c5061e1d840639153055240dc0bc81d10d8a4c741968ccb23ae189a98ec1d1242b1cb451bc9fd146e090a313c3df25ba510c27d87fb0a5a189c40e5153854e1be4462830f0ebe1d8406382a9206e454c8b7c32d0e5a08ec8b751538df20c3c46290370e5a05e437c821d13fa2ed43ce915309f6090c03b921506661b14a2593d1287e070c3958986a42b27f48a9824300ee0ccc0d183b6a2a70b4c11c83b7066a278281bc01507890aa615386f90ebe1d8406382a90e5a090411d832d22a640dc8b7ccdf0b2e))))) (q (q (q (ReplayFast.packedGroup 6 0x52a2ab8c9ef17ce53b43728e5713d233646818c63213632d4a928b22aadf4b7419683eb1ffd55864f48c632a1b333c1fa8e11818e0a9c3b78ec100be19740a388450f825174a868edb1c224f448398d3513ad54369ce82990f3220646aa9546a8bb197496e832d2a8e3b6c70893d1226e41cca2e950caa8f4e7414c95470f35051e2c585f90c8a31f4963927d27723b6c3ff87f9032206fc063814703de1e3c2dc80f30089017e02f8decaab7005446655498a661cdaaa3c631076d54f635986b1145622744b3856108c6145438a553989f615ac29655379a2a408442354f1a2b64082a3ac0c506c14216a3a880d05e21e6a7ffc3b3076205cca8f4eab976a27924e6cc6321364d320c5c8450f9e2e5c44e8bb9120a0c3492d413393e228744f48cd903c6386c35c8513273d017e02f82a71d821dbc25c8eab15862a2c5268afd169220844f489ef13ce27c40998c6718c632c462d8a1d16da20d4336866f10721eac3d6818b139a36e6842884505c20bac13749cd84421c4c2d48eb9031a36e20c5ca8b158622740c58e8a932b1ecc06393488267279c5d58c5b13d2318c66c86af169229345458ac30ee212e430b9003240604cc2e183f5108a33344e680811ef619fc4088fff132927364f38bab18b627a466c88a70fa24a2c4e688111fff53cc5dc413393d2318c9018b49200627cc44289e718b627bc6588c67149a2a2c5618b570cf619f42ba94f1177253fc46b894906120fdc214884503ca0bb41398133026231dc7ff93d8a9e32d2423181489d57017c7558a2914ce2a7ca788af92a672084a98c9e913de279c631909b17ce316c41a92250f5a5492a78caf30d5e2a7c5338a290c2e06be41189e718b627bc5f3922513e622144f4909b18c6400c9018c6911322ee4666890b172e0c340d784289d57208475594f100bd062e4b3818b2a5b158435c4a178e0a285aa78c9f1143a53c4051809f0d722aeaa78c9e919b243d484d89ef17ce53b43728e571a06279c5d58c5b18c6319c30b9525168a31a4a7855258cda19bc5cb900317713aae41082a70ede017c4f78cb12a423aaaa76c2530f9e26e2a3dc9f3110a27a466c947a9d5753b475555218142027412a8272a9db27a44f38c5b13de2f9c9128cd921ea1abc30b8c69199a27a466c90f50dca27bc5f38e571a06279c5d58c6729d9547e14c8076aa1b0a648398bb500414d263d984fb0c8e14b2755c9e92136279c62d89ef17ce489466c90f51a061b9475589e718b6333455789ef17ce395c9a48b410cfa2e5c5dc950393d2318c80153498cba5432755c6e513de2f9c4208eab0e6d426e63192869d572abc4f48cd921ea340c63190032379395e01e803b0e7531a637289e919b253cc4f38c5b13de2f9c9128d0318c6319c42081bb13721cdc01d853f06ef53fc453405f854e3b043b78b7500be2bea030d0611649017e41089e718b62d1c5438abf149227a44f789e718ce318c5f38bab18d2203c973805f16d619b43378835107216842d18b970582145c9a4405fa5ce1bc4377880f0c2e01841bb805e8e630fdc42243778a863aaa030c811037606e4422873106ed017e3578b47150e2afc52484b9114e228444b951f128621c446d805f00c2119c63b80db1cad31a64f78be713d2318c5a38a87157e29243b884b92a062dac334866d0cde20d441c82c118d21f3c04288a1172e271c61d87af29ea145c84d55038c2e292455f8a87168e1abca8188450f9e33344f9888513d25484185951ea11b13ec296430b86164232a90c65d16aa54362f6950caa3f318c6338b47150e2afc52494ff2a8e545e28b8834aa0727bc5f389e918ce21040dd914f0e721cdc129853f19da229c8498ef312de02cc6fe4eab8a7e3aaa760cec11bd945262c585f9229138ee2288e3b027953ae163809aa69b400c52b4ec1a9d62df41538b771d8251849a6876ea8f71aec4fa534d904227a44f38c5b15fe51ec32e934d16de19a45ac89ef17ce2bfca819516a69b162c9a6551795fe179ca86c9e7175627bc5f382550e760dd4243810b0bc1540e4208e32a9ff19f45cb94fb177153b66458255064a53b2a7dd255107151ee66c8b4b13de2f9c91289e7175643d46338a51151e2b1ca3d94f1999a53c2a7ac00b049e126c39d54f388c61eac38a54f184aa4ebca76c37503724282a3dcb4b14a22a3c563884128f553ae15394b91d962dd2a6fc53b24e953665fe89e8a99b336463189b4a69b17e4322934d0b6d53261e88424a97706fc0c881eea97320a44f38c5b1b2d52d61728786a9171914963547b9046279c62d89ef17ce27a46338e3f0e6e453c422853f03764282a3cc22b175951ae7198afa828f162c63e856f0bf21914963927d0ffe06fc0c880c703de137c0a385b8a8c720e46c894daa89717942db543f821604e29eecb270f862ca29e4c0f924fd4e4e5d28b1ca5270c8c68d8dc3036202dc5f2523d812a1a2478351f3938a283a7a1c60117113ace37787369713162c5c44cc98bc613442ee49ab832e190a47fc9e918c6333c1e48b950f4233222a5c4911d663d0a153c2a71b6a26ac37c87b10a9623fc396824104764d9428193dd13be3af62cc881c91ff2e1c3d88db516322cb41e4831d0df21cb410e923c8a9726ac3d886f9054e36d42a5872d048208ec9b2850311fe47cc4f048ff9b6a152c4d587b10df2) (ReplayFast.packedGroup 6 0x319c32e83a726920a8414f92132892196c27d864302f6275c4f289e313b225c4336866f1bf248948e082252141484e2cc9212a89306840b986430a02484c99ac3350db64cd400a5349904227bc5f386e51cae27a466c8d030cba0e9ca2493490cb551260c0817303464aac1db8c7507d62064199830f118a0234a24427f80be1dac32e8c5f104227a466c8c6718c627bc5f39281074e09fc5ee93cf102e164493c82a1290d49e699c84fb0f390e9e3828503061e231414d427f865a017c3b58c5f104227bc5f386e51cae27a466c8d030cba319c631928124f21ff413c827f29a64d1c03984fb2886205c1ad83a70c854d1e03b92dd03420d8a762c32d26720ec427d83eb1d8a1e6a93cc05f0ed6317c41089ef17ce1b9472b89e919b2340c32e8c6718c64a04a6982a1268e166493c89e4a68f0a7c1508c5f10ce017c3b5882113de2f9c3728e5713d23364681865d18ce318c940959709f6148c321880d0fb24d1aacbc0772b2e54660b98642a4f3166493c9518ab2f14043c995958ae251caa69c65d26724d2627d8ac90f361e743ec87db268e205c321534782f605e48e289712a614ce6196934700ed4a0674a81471db62f7499c8b3916922c4c23085a110724a042d453398532484c383833320e6575c3e0933898bf031c32e805f0ed62ec4a698821269211a403b8edb17ba4f3c0b989a7102e317a9a4cb491672118418a8299176a20844f48c670b42203c9a454d3818e2ec432e805f0ed61b9426e94d308d201dc76d8bdd279e05cc40b85730b2220844f489ef13ce33646338c6317ce316c6818e5718be275c4b889e50042470484d9225198653fa62fc2a10d8a317c3cc54d38dca0c54a6955918e0e08cc199907304361f041258c28ab1f1c1c4628016a9a70a645da94d28c5b205c3169598a9a74d24a02cd8716114d261f082d918ea08741198df913b1137606384dd176315b49a444dd89ba09e413f92de828f0f7418a81468d6b00d44968971035e279226ec32d2a1a4b740a3807708d205cc76d83b705420be49a08414828f0a6411e82d880bf017c0a383c596fe0f14580414780be501402f81470ffe1e8458082a716f22dfc3b787b51f0e1ecc26e94a529a62c5a26ec2a70ede2dfc5bc8b012b1e06043d086e515962a4c52a84b9169a13745b88835296631344ff89f914062ee47138c5b143a25a4a768d150d691376153876f16fe2de4580958f02e611a426e86830e522c5c1158c4d11ea2ec2394c32d25ba1ca2ac7c17303021e843728acb1526295432e884d169a13745b8866d0cde20d4a598c4d13fe2ee471394ed172d13760b9846909ba066c237558d92d24c720a3c05f028e50165808b7f054e2de49848b82a0533f544f087052809051e0a39028ab1716440bd83350db62e641dc8699053e00527eac70706663f5235acb970ac228ac35a5029854e017c0554bb1969a1b945658a9314aa2d6c2ba90290dca34d448892c92386234c1a5845b06422ec2ab5c3350db502ae5808b79162e08ac47a80aaa05353cc5c988389c230fdc9a6414780be0a9c0638b7916fe2c043b781471e8645245748b7120522cac708902ea8bb1f3424c87369c2345242c5865d2bca179c70891372ad616f49ce80f918a21c1c14b823720e6086c3ed8264a05351eca8683eb2052211c5088a1d22922dc47a190859c6e2ba2814d47b229251743e0838e828f017c1538b7916fe051c3b74ec18ac21ac20a3cb4d16023b040a390291655051e5808c4d0dca12e4196814716e252ccac5950d00ea13ec2b590850f821f643ed8843206e282c0bc8c6324e542164339084ab172b2c5498a5507d6211c5068a0b1422389c6318a1d29da400c0318bb912da4c743e6838ea63b2e5c2b081db0d69051e2b7899525ba54340a386890d0a40dc98e829f0e0e1c1463a89e09d83031c32e8ec109f615ac4ca95e50b22384432181572afe2cac1f783c3196a543c4fc87c1124a1e6c1418396aaff2b240bd89e09d8319746268b4d018e1b945658a9314aa3b045b895e50cda19bc2c88e112966562c1e280a5aa1a55fc052558b989a28345058e2718c653b4a92557f95962a4c52a87c10f9e2e5c5dc818100ee196c8398bdd13c152ce3d58d6d29e53b0632e81470789313687a8b9324050f16b038b2a828f4b74a86832d028e2f7476d94b313c2140438382a1118a0edc0bc83c4828f11a414c8bb518ea0edc4f086311591017e153876f1d82017c0a38c4d0f421ed47c394a514322c429e8d39d27a131361538147189a55c66c38b10a2a70a5ca6a4e118e0a140c8a94c4d854e051c760805f189a031c3b78f43104227cc44289e718b627a46318ccf15c62daca3d90e9164a54341f58e11108d52969ce858b22de0404a524147828e37b2ab0d16f00ed543619692dd1ffd313606382a722921dba0a3c2a70ede3b0402f947b0b1619740a38c4d28ce179ca8687b5273a213432a85baaa1b0a9c3b78ec100be51ec626950d2a674384593550d854e1dbc760805f28f620844f48c6313ce316ca86547b8f6613ec2b584770c9614b2626cec100be1974a3d87b5273a213432a8c4d0dca38ec93f547b854e1dbc760805f0cba051ca3d8af9153e299c5149532a8f7307c41082a70ede3b0402f865d028e55841fa89f3110a51ecab8957b813e028421454a99a823b6c9e4927f2462)) (q (ReplayFast.packedGroup 6 0x205c4f086c50542521c0e195b70f31137658b805f0ed62cf41538b7908c22dfc3728acb152629541568d3313fe26b44bb8dcf236d02960c58b4d00be1dac59e82a716f22dfc05287a111210296196805f0ed6062c59e82a716f22d342308b7f0dca52cc44887ad014a283450589ad12ee318c60a85a910720874b0b41478f6a051a119c66d0cde456ca788d8917f22112103c29918ea08cc4f041e9976201dc0f492e313c1029632e83a709ba2dc4af2866d0cde164405284fb035f55fc321418b854e017c3b58617040e518447d81af040e0a9c02f818b104131a61ee823d065a0d6a0c5d46113d2336471d8c690316536485f418b93ce316c4f48c631e2227a46318b29031641fe3d683cb106d3c463d1926920fd062e4f38c5b13de2f9c4f48c63158e2a3c5288b7d1652426c912818b1e2219b4337915b1775062e13490650c8a49fc06b818a98d327a45fe8c69273a42fc4f48c6304d249fc06b80ff2406062a634c9e917fa31a485fc9e9208b318c7c74c6980ea0ab44f48c6304d208f49fe80d701fe36440c5c9f3110a27c466a89e718b627a45638a8f14a22df41fa8ae7213633340c581b9245506be10382a728c2017c3b58617035e23ee5248abf150e2dd4a428b3716ee20844f489ef13ce318c44f8be718b6374c6e38f2d05d614fc2458ced11f6257441a88390f521e9c82284ed296906be103805f04d2209c4f48c6918c6319c0d78f111b22347c5638a8f2a622df2788d4d916dd06be35789e90c2e06ba634d4d9169523fe5ee8071065a0f7411e945686ef024428341af98c636445638a8f14a22df40d78b4a840f3a0c103427f88d21b5c36e81ed03223c443084207840e09fc1538e0683d31dac11a832f290e07a40b6927d0c7a1644a7f420786ee031c32e83cd040d1ad6409857b146607e40fd89b910821f3c1cd8393112e061c85f43cd8b164e74426863b09f6195493f4207904209fc1bb805f0ed609a44f489ef13ce318c5f38c5b040e1ad441c883505820f3235ad3f1018e19745d8846900ee4b8c0c086af13ce316c4f78be713d2197430b8c690d6a1c1ca43816d0c7a15cc2c89355063a234447f86e52b694d566318c6719b22c4c5838b09154628b4535935516151ad635786b498d3279c62d89ef17ce27a46318617163a2c145188a6f154e2c9c4c691c121364894a438d8918d2069c666889c840f0ddc13f805f040e42e49dc54878e0e0c3cac8801684f70684ab4827b06b946a610e91a8a7e3007c38293f0a7732c8c5188a6f154e54c459342078672031c32e876b04d21abc5d8846900ee3b6ca43820725c7166497142078cba11a476d80c7176201dc3b58207277256543fc87fb0dae1b740f68610ab2b1c1c187832f046a1dac3c781e924fa53fe30880fb1a254ee64f38c5b13de2f9c4f48c6318ce33644f289a7006a27644b8892d00424d5623086e52136489433d8c4f273e0afca7f4207830211a476d89e718b627a44938c630ee21644a8993b90c7a4d540ab83ef24d20f0c9018ba50f560e5c1ca87c105d2081c147878f120225c44968898ab231f6c3c754878302279c62d89ef17ce27a46318c6719b2197430b8b1b163a28c45378aa7164e1184372909b244a313c9cf82bf18d2226466688e529fe08bc58f81f70b224b8c4c6437784fe0a9c1bb8e07904227a4631955c8b3f1c14281844f1c0e3f121bbc2a70cba09fc1bb94d3055a017ca43882113d227bc4f38c6317ce316c1e6c839106a1eaca97866d0cde167c69983cd16262a8c5168a6b2ca1167e518859eaa5f34cc587459f960a29bc553859f164d521e11e882113d2318c6aa952f0b160c5403880c7290e1c14281844f1f8a121c3e08c552891534e2c580750c8a31f476d95eb29ce4dba1bbc27f0cba0ddc41089e918c63a5476d805f062a01d43b594870b3218f431d81770a024ea4aca54879aaa317c119c233052e0b6235ac6b5134d0dde13f8a3b1aea0ddaa3ac7050a0628221bbc61700be1dac13f82ad0d5e08f418a8d5528ea0b643828293061e0ddc00c5475847a1abc18a82ad0cba185c6aa82d9052e0a4c62f85992426190c280801506ef069ca2483771041512665a8b2686ef0ddc65a8b1c86ef4a044f78be70dca395c4f38c5b244a27a466c8d031aba319c41a87ab08c2467c1bb8c6919994a0665a8b1aa4270cc4a3a4c5f996a263213fce8304fd11be0b9846908de066c36e427f854e09fc02f882113d2279c6318c5b18be566a762c4fb1591317e32e83a7028e1374a2c88390b220eec9e78ec505420a7c4cd817b0c862e6499a834189f6068403b427f8cba017c3b5827f06824f440a38c5f2143361c5894c5f8cba4f4414c95910cba4f440a38315053201d4156858b074e317c0bd83350db631d432182d30a02219c2b893ff266a03cc133838498bf278c4eb8035125a25c4336866f104227a44f789e718c6426c5f38c5b0b3f3df4b2843418b1619741d3864518fa4ee45ee93cf02f2051cac78d8713ad09fe02f876b104227a466c8c6718c609fc59c8b4908c220e42d085a90776035c2cf821d0682402c589427f80be1dac153865d18be20844f48cd918ce318c4f78be72502279c62d83a704fe42849e794490542484aa24c81b102e1e643ce87c10c7221149a4c3eb0771428641089ef17ce1b9472b89e919b2340c4f38c5b18c6) (q (ReplayFast.packedGroup 6 0x389c67d913917da1742519c987108d27365f6873a8e531914a89914b0e5126e636287f702f2521a4cac707054230241998fc70f32140403887a127a2304c34c821d02ce530a47dc58b0a06167c0b9864d0c811e960528dec8e5319142c5944a8d6b028c04e8ab30922131a26ec13d229647bc7c341df828e077a119c58b0b6d077e9ce950d267201dc1d6916f0e5204f20a4c771014a0a9c02f876b0c2e052452a8a9315962dfc5bc8b3d169a1b945e181df162e08cc4c08a0b1086211c3e084dd1f5e2caa26ec3eb169a2cf4448944d0f422d6cac59028846711843728cd918c63054a7991c11efa08946c4889512b6413c278896f064221c424588a483bf2d34a67876b167a077c4c08a0b1086211c3e083eb2a1a1ecc814944d2b162d6a0efc1470ed62cf43728bc308c233646338c63182a53cc38a821d057e1e840ef8a0d142234ac50e944d16b608cc5b888390d6616a41dd80d706c6078c1bc8ae884671a0c47d41df95962a4c52a8843108e1f3c9a641498ee20294153805f0ed6052426e81df04661dc426e86b50f4a5012457c22505cd1e963728bc308c237e4410802913d227bc4f38cd918ce318c84d8d5d17ce316c6bf919f1cae211c3d6833f29e22c1235aca3514e62aac58d8b07104227a44f38c632136316c83f8f7d2a6d13765618a4d16722dd45a48b13104227a44f789e719b2319c6318d5d18b647047be8843108e0bbc1c28d8913961f442a0853726950e166e7880f22c5077e3b581df166e2d1c41089e913ce318c62d8d271086211c3e083eb1faa51345aa958b13361c142818e970f2d077e372876b104227a44f789e718c635745f38c5b244a345442381df1cae0e146998b08870b336468186e508c237e46bf919f057e273219fcf7d044a362482788d104bb0cfc2d241df960e2aac5398a3518c647044e6414982920294153823303be20844f38c5b2bc508ce7f18b2483bf052405286e504662f0c12e882113d227bc4f389f119b2318c84d8be718b6287468192251cae211cafb81df163a0d2683f94f083bf211c66c86e503be35fa12ec2330292029402f876b03160d2403b8181183e1b945e18843108e1f3c12e8faf1639097637284611bf2208401489e913de336484d8d5d17ce35fc8cf8e570f5a408412e4349983e0ab43728bc31086211c3e78faf04bb28c45378aa7104227344f442338292029402f876b1fc62c6a0c5c56d1329052602f8147014a0a9c3b5823303162ce45a484611042279c62d8843108e1f041f58fd52a1a01cca218705134e562c0a442339042279c62d8843108e1f041f58fd52a1a01cc3d99443018e1c145d8899b16d6562c4578b5483170294372818b1786097441089e913de279c4f88ccf19b2318c84d8c5b143a211c5f3884305de57dc6818e5704662d1479a920314ad097641089e913ce336462d8e3b108e2ec4ab742338dca2f0c6fc8821005227a44f789e719b22f9c62d8d7f244a395c42381df8f5a27320c5c05f014a1dac4108b2f155629cc37289e913de279c4f88cd917ce316c50e8e3b244a345442383eb2a1a2ec4a9e8b34814b0a9c0c58b79014a077c5c141e98f4a2e4c8e041df96fe1f0c5fe8a0b130e2112052c18b054e2de45bf86e50cba017c052858b03be2c5c0f48b2b063a08cc9ce884d1db618ec0ab84fb0a0201dc0b68171206e27843ed8313053a0974a4383eb0f42503a119cb2b162e0a9c5bc8b7f0dca017c3b58b3d0cba1ed4a69920913fe26b46e789f9124a27fc4888b710cde19b4156877116fe2b2c5498a5509ba0c741e483ff1a3a3cec8f587cf030a02141a48901232d07a658b865d0ed64f443da8315018e0e9c10383bb05a60c6c4c38d3529c6244448e88d30b8a0d1495a8b5b01ae092c04c838483bf02942c5865d00be1dac15381df273a3b6c31d95b309f655820efc18b00be197405281e916560a9c5bc8b7f0dca1dac59e8acb1526295415687b5062a534c0638b712bca19b4337941115d208cc4ff8a03135a28746e784dd03be328c35c87c10ab651ca26ecd89204222743e7956c84674a1c8ad866f0cda2b2c5498a5504663624506889d1c4e1f3c12c89b883d3051c9e840a583160a9c5bc8b7f0dca017c3b58b3d169a118405281e9162e13748e087ad2c75137652a8a9315962cac18e86e509ba27fc4d6897711a6373c60a857b0af20894438889501ce41da26ecb2b04ff0f2441c41e9831602945958b4d00be1dac59e82a716f22dfc5658a9314aa19741348617067213745b8827f0316185c02f8269054e29545498acb16fe2de43b58b3d169a0294595833909ba2dc432e86b527e207a226ec4610dca52cc44887ad146608cc4ff89f9135a25dc713892509b928ce23086e5141a282c4d689771c4e249c26e41e9818e11a40f446b58316029415683391656017c3b58b3d054e2de45a6846116fe1b945658a9314aa09a430b955f13fe27e44d689771c4e24946e784dd982a1684519857903f207ec4dc88410a864f140da86b4814b062c5a6805f0ed62cf41538b7916fe2b2c5498a550cba029458b8bf916e2137413fc7ff10021ed413f8f8689bb137447d4bf988c21b94336866f296622445fc87ad13fe26b44bb91b697f31b948e08f7d1b1222743e78bf9136e282c8b94bf988c2336463391b691f70e9c0638bb108d201dc9e78bdd02e6) (ReplayFast.packedGroup 6 0x1ff627d935e8ad71dac74a805f0ffa15ac93c8073070e4d1a93cc8070ed6014474a80c700be1f5cb1c865b102e1c1c38284fb0f3648ac5108f4b1f76183e30784de9d5b1dac8f7805f24f23ab2971ccb516453ab674a93f10fae4b8c0d081a315324c743cc809b1d5a0d8298ec8190e0e0914ab452e39d2a4fc43eb96390cb60f9c40c870709f609143cd836105464b56078808ea4f3017c8f7876b104227a474a87fd24f215ae19695691d2a1f5c32d856b1e3653da93ccc630ed647bc74a87fd065a017c3eb95692c72196c40b870709f61e6c9158d55197531668068c5921ea31049c0522b90a24eac3214c518d2e17d4628811f199147be02f91df90c646de3eb919f8d0e21528b9d5e124fd37666ec8f2ca0d7204c835515f853231d2877c8130b45433e07e91869f2305cc7c89338a053385c24b8be506e53c4650493d09bab4e0c9ce4cdd8542086a26ec19903360d720d9ccb515ad017e02f8b87104227a463181b31ce10a9e05a80ea8367017c1538b7b03661974788876b167e40a45c38b73104227a45c086e519b2219c71d89e71a4e27bc5f3890f18c6333c54b8a59159e337458c83d3238213745ae8dd51af644e416f85812b9113761e98dbf170a1a5434c93fb06261f6c14f84dd217f2034877879a99bb2dec32e876b167e2e1c41089e913e228743728cd91b9e42fc2c590cf21764e740a38cdca19f2dec32e8b3f170e2dcc41089e913e228743728cd91b9e42fca08888315d542fe6318c67170e2dcc52c8acf169e40f42308e791106480c44a945f0b5222c4829c57b01d12fb63e28beca0533c4402f81b30ed62cfc5c0868316ba2e1c32e82a716f61b948148f39104227a44f38cd91a4e38ec6bd85731026422c8298b1907a650aa829cb5d2c46477a788c05f20a62cb478880a9878602a282fcbe71ced414e153876f0972017c58181b30cba2dec5c086e5170e3c4441189a313fe27a44f78cd917ce38ec87a905316e6417c4418aeb1e860f9282fc65d0dca29645678b4f29e640f43588bb912d2158429b9548a0a72e1c41189e71a4e27a48a486850d124fec3418b5d160619745a7908b20e2172c24b905f031642fc96e9052a17f39e458c505f96f61b9466c94f3152e29645678fb9200625bc05c920aa0a70cb40c5829f076e4ce431b8173176140a6342868927f618a4324846917623372805c6010d8136c66c4904f284221a247cc7b31d891ff6122820f041a49e2313cd89177222744b481db2a590f368308b02867f1b946c48bb9247e251c4348969263a19aca7a42e7852a08dc9ea41b39e2227fc6aa8f1113fe24cc494805f054e2dec5c086e5170e2964567862720162cb41e192691b7e1e847dc87ab0f5a06cc2ce8d4102ae0cfc5b9915b1b1222545dc88f91162241c1e68b1920be0c743bf8db1219e0b9a1e6c58b0c7613ec6a08edb018e52a43fe879324fe4f2432a94d513bd0cfe06394d3079906ce153805f16f63c444ff8b2d24d21eb43d583c312522e043728b87152e29645678617169e400c6c488951192238c814876f167e09a42308df9104227a44f38c6703660cfc11741b3800e0ca40fd81b2a0531dac68b8b02a0170a9c02f8b7b17021b9478889ff0c4e33745ee8edb13be0a841998f4d076e07240b98f87290d189e5bd8b8719ba32d43138b2c9e23017c6b18b8699bb2e1c7dc8df28c4f189c3d08f87034220844f48e791bc22c6410e900a8c4f3c441d38627290e40a44ef850129de3372313c1790c4e213414c8c75076e0ccc4ef462782f220844f48e7916320cb466583b7039a0a844ef859901aa190c0d08626a053521c9fd89df053e31d2788c64908d23e1c7888299074e1f643ed8c7527f6277c0bc902186660eda788c299074e41cc63a89de9d2f0bc44064c658e32319472a4e0185f20eca6ccc31d11a11ca659e86450b162de45bf86e50c761ca42708b5b0f0250d47bf4d9592460dd26b4c2910761328e48d836e97f300648e24bb19f0e1f6c7ee4a3399b2243c829896e9373386419a881c932b569479648fb85ca366243ec30d1b291e960f180e884672cc43348b34814b028c04f86b880bf0a9c052805f0f4a3802103cd691675077e15e8836829312449ce82ad1f5e28345058a111a56389c6318a1d22be174441c86b30f9e06ac962405f8f4a017c05294ce80bf1e94519805f0ed62cf40528b7f054e2de43728bc315962a4c52a81490b1608cc5068a0b135a34ac7138c631c76373c47d820703be2d6c85d915f1af644e458b87cf0b023df48e088951b1221c444e81f7034e27842a28fad17b9077e0a487a516fe0a9c5bc86e50466283471389ad1c7623ec0ef958b13c226e45d841df80be0a9c0a487a50466282c6318b7f16f21b945068e27135a38ec47d820703be1f643ed903703a2508a0efc3eb00be0a9c0a487a50466282c6318b7f16f21b945068e27135a38ec47d820714661dac052899513c205ec5ee92d5261a2e64aa684fb0ae20c4c0ef9473162e13763d08ba2840f4e7441c87b5062a0eec103423394661e940a4858b014a017c3b582a71086211c3e083eb176205ec19a956b2b16475c7d6939d0a8a13740e7887d0c2608ca5d8cfd50b1640a44f087b51f0e140c9ce91ee9467017c3b587a5167a2dfc15381490e522d6c24880a516f21b945e18acb14aa28cc5068a579a56)))) (q (q (ReplayFast.packedGroup 6 0xd84198860f1f81014e07f80f900a6317c140834f1f4d1c7e04d876f28f61c7c3fed4a500ed1c7e02f809b0ede031c41389e918c651ec3eb90730e3e27443fe885710aa514cab2869d142d27467a1914928f6162c3eb85bf279252a4af0865d0a06274444189e28ffb017c3eb9073018e1ff45178a210d3a298450bc6290e0a5774474c01518bd1ff63b78f4300be214488a8c5f070e297a38fd0731e860cb4a8692dd0532457caa383eb0812102c5da9313119a44dc41389a70042274408a825513ce2eac1ba4313802a0064189460f8a06317a26dc40b04f22154a29865d2a860054189d3ed15422794a2689d881373a0c04d42c98d664b8a13cc69710a909de3fe80768297165c50b409b829647bc02f87d704f20b2403893f104ee0c3c3cc809b0ed612c441089e913ce27cc6318d27110a0c4c30a949d05460cbc11a94870d3a28841f584db168a2c748768ada89b720844f48c63277a319c6fe80d711d10a8e62f80f505450c4e03893f101f60a8c1979578854701c415195f918be5384198863d01aa197434b810b277a41c42e8917b1691026e02f87d704ee1e6413c82c900e24fc404d8313104227a463184db00360cbc1c38f2889b7317c1988a7086271dbc25c82c900e2017c3eb82770f3209e49f88073029647bc07d84db290e1a740f39231034a18f41dd85911442208c1f589e717560c4c41189e918c64ef44f9888513e228744f38d2713de2f9c6588c6719b24b44a24955d107a1c4c37287ad0e3d136e07d8071054657e4a70808f0c7a0cc432e869701aa042c41089e913ce318c5d58d27277a41c4189cb4909b62c7213bc279059201c49f8814b23de017c3eb881710321c1c5d3860f0ed620844f48c6318be03d40b8863d0c82035434e86970f2a005418990bf10a20c0c13b8eab0251183e307882113d2318c62f8a7181ea57b2307c071048a1dbc02f80fb18a20d842b58195104218f406a89e913de279c32e810b17ce2eac69395fd20e217345a38b4915e6204c53842c984f2052c063805f059201dc27d908d100e4d7a164c05f059220844f48c6304f2052c3eb90731b92205c382860f174e317c11e83151a2e288434e80150526355416c4d17904227a46318c5f1a2e0054756c3e1295537263eb90732425183e3b784b900a2017c3eb9073055a47bc41089e904f2052c06386e3102e2064382860f07d6318c62f80ad104e0e1c81389ef13ce27c4529893319622f9c5d58d27018a18f432e86972a3657f46e484db1691183e02f8a2110ae3d2c7dd88070c1d345e34e9340859309e40a5805f1a2e20844f48c63059258e403b83e7102e206427d95e12a010b263eb9073047a3aac18787990f2e574c1648eac9d570de4382941901e2317a68bc2791d562d2458e8d1715e53aae02f87d7018e052c3b7953900ee41cc1568279104227a46318eab24270c3c3cc87972ba60b241638ead8a06317c2cc9213002a1a7431e4eab80be47bc3b7882113e622144f88a1d13ce349c5d589ef17ce32c44f48c6318ce336425c86e3102e1c14628856b015a57f465e85751b920fac51094492aba4b8c32e8c4129e657dc9c04dc98aea45a46338cbd143a318c66c92d12892557438f94f308b61c4cabd8cb524ae482c577471f8aea45a465e94492aba4b8c62094f32af632d492b8627246a2bba2b5d0e1131909e60a5805f0fae0cb413c8073030201c40b9950d267241ec1f5840b2a960a842a285010a0627944d38035125a25c44cd8041008a20843728c4913d227bc4f380210e3e318c5f38bab1a4e15d4231845b2406310444a8f931d4d09e6196814b00be09ec0a383dd22be09e4082959c84f7031c3eb807709f64234aa5880710ad09e60a580c700be1f5c3b7953900ee4b74839829922be3aac02f91ef0ede20844f9888513e228744f38d2713de2f9c65889e918ce336425c832d02961f5c03a907305320f748af8fff28822ed498989e3134e00d4496897113360234047899107d61b8c40b8c5129e61c7c9f68c8b1c66116c2ba925718b20c9c2a1866b247d052e8f7805f029615ac3b7882113d2318c65a8b1d1b9209ec30a82789b930cb4039819703464b547ff907b061e1b6e20594b10db509ee74a87d72c7209ec38387051e36215ca2989e50816005236dc019002a279213dc32d1d2a1f5cb1c865b102e1c1c38284fb13ca1e6c91580f102f61b6c06a829f145e1a74007414ba3de3a5402f87d70ad61dbc41089e918ce052c30a8dc927e23ab40d192d50f324c74197827aa63b068c151808f066209ea96ac1a3103209ea756ce951042279c69389e918c61f5c32d84fb26ba28847a5865d196a546a6e4c32d04f2068c13d42799d2a1f5cb1c865b102e1c1c38284fb0f360a7c13c840b275648ac32194530cba4adc44191c484f358e43828707145e288432e869d256e00546e4414b9d2a0de413c93f11d5a06840d1819d06c608d413e81550296183493cc11f00813ab674a93f106f21f5cb1c865b07ce206438384fb06b654043cd92d5156909e619682790342068ca804279865a0de474a87d72c72196c40b87070e0a13ec291879b04f2344c1ad80d701e20e7c6fe8f4b004109e613c827d101a48ac5108f4b0d3a481430692ee8ad747bc74a805f0fae1dac756856b24f206840d1931d0f32026c1c38362a4f33a5402f865b24f2) (ReplayFast.packedGroup 6 0x2ddc5be8ac714a22dbc5a58aff16b253cc2ba90f504aa316439d85c906ea400c1f891bc9d8b16445ef8f4b1992102400784a326fa006c755cbdd1aa33a547cb4a5f865a1dac3fc87ff018e218c2c588271e8627a44f8838719b2318c66a8a5f1aa23ba406b8eab136a3b12774d27f14a60d7c11b939c9aa32f7c0928cc891ff050c3b58021042b085441489e918c62ff4acd4215962a0f4ca38414380be0d3c3fc87ff018e2024431802128c21dbc6a88de70286209c47f89e913de279c66c8c6718c62f9c10a8ee91b223b5e6938b75166e2d1c5aa84910aea4274140c73b06d2234210ac59117be3d2c31e863b08120eb420384f32671050e02f858b21762f742c88bdf1e9618f431d840907561df40298407103a176c0929313028a050c10782150501379e0108de710413726029925f0bb5354602f87f910c60d3c01094611b92209c74a89e913de279c66c8c6718c62f9c6938ed706723ba47c88d9114922afc5438b75166e2d1c5b5958716aa345c41c900308ba34843358667106a0b046a84f919756318c6338f4b07d636445248abf150e2dd459b8b471072400c019883505821e9c6c4889511623e44409904f1f3b095c1b74f9191a235dc2d0832527ed3ba6196833916ee2b1c5478a5116962cec90194f32006118441c8d89112a587475c85a90776413c458859117be15ec0fb80e91f163e5c72c89dd025a2ab49ef4ed79dae2ff48224ed79cf22c426e4c76f0ffe031c3fc805f10c60d3c010939d0c96372441389e913e2318c66a8de7047a31a49fe837901ae3aac6c88ec596d62d5426d8ae29d571c7c5ac4de793d2318c7c794d92b353726325939d0c9a1dbc02f8bdf1e960fac2048dc9282208f49fe8ddf8b624dd26e4c58b080e14bc156882313d2279c4f98cd918c62eac442946328c22ddc5be8b15158e2a3c5288b6f16764a7c6e792b504b22a926ccc59104f23324a298a210fca55da68bcb75168e51345aa4cbb965e2cc45838cb78aea3662655cb27163e2c6ca4d8d7a993b025404b87e3081a216a628d5ad0032379a363c5910d2e09e4a298a210fca288c20342a98ade1a1c15494830c0e514c363807303223c1a5dbc6870b223e0413c8a232afa514c3f285ed080d01860308afa94471a5c0e681c900a6190a4d3cb6f11062b9a466c5751bbd1dfe8308afa8e3f2dbc57384db83c64782219d195008e0c321a7c0212a7d014e66484328043017c01087ff09b63c6c3eb87a100a620844f48c6310aa1a6c34e9034862b00549b190e7298e233213dc58b0c7a539c2df402184f6014c02f87d70e3e09e426d834f0ed60c5419d88550cba1a743438cb7290e20844ec897113ae278c4d38035133624b401089e913ce27c41e9831b0dca33644878d27143a0d0c3bf93a11b9e44e4112903d21a22eba18ac7d70c8a4e74325860f062a20321b5c08f06d601dc07b927e86d72024511829306d516e6a3d858b011e288c03b817101ee16e40d2860103e5288e14993d4942f1a7434d939d0c522984aee87052b41223e91894e724fd1c7e0298a3b00be218c13d80530fae0d3c134876b0e3e197434e869710a2521c41089e913de279c4f88ccf18c6243c5f38d27143a57dc4478cb7067627644eb89e3134e00d44cd892d004212446bd83d30636470437291390e7616041a181f92b91223e9ce862b053229c238fc8630b161f5c9e892db074e0ab483982990f321e6c74c86e30a020fac20591c51042439c550840727da005444789e913de279c4f98c9d07a627644b8899b19b22f9c5d588851a42373c95a842305da2eda1a7c27b0b16014c02f8829069e27a49ce93cf121e32dc19d869d290e275c4cd899107a6288a307c5b50d3615c213bc07300ea09da2dac7d710a909ee13d84db80a628ea19dc7050a060cea13dc5b50ed6014c02f87d704f620844f38d2710ae1f5c204840b290e136a13dc7d710c620844f4860f142e3f54628827b02e629c414f8a210d361a7465b80190e3d31463eb8fd51f42341c14f8a210d361a7400c80150e3d285e431840908162144a4383a7142e151438f4a179f421c7c2cc833513a32074474c81702f63ba463a471f9cf2275a307c7d705321e643cd8501013610242058e7921cd16d6029882913d2318c9618053105227a4631890f0c1e017c3eb88e904f605cc50b871f0d3616d402f8a170e3e32dc34e869b0fae274442883bb14e20a7c00c90e7119a266c511c31b144529c63cc88190771285ea43840b0d89274602f87d70e3e1a6c34e88511a0e0a7c81f48e980be1f5c2348fa111d2514c2dac5b510ad23a602f87d711d201cc27d8ec52c721e6c40b8819245632ea474c05f00ee05cc4748a210e3e102ca4348e990a218a47ff88191f511c7e02f8a210b6a1404a7786428c1f017c1a787d720e6091c1f1860f28a6215442b869d29560064474460f80be477c74a834f07c61f5c839824727aa0a4c307869b0d3a0064ad0460f9db6288462f93411f390d3e02f87d720e60a645da87990f36140404d83eb0812102cac0409b9dae2882029c05f0fae026c2c580530ffe3e1c3da87b30c9a099ca528f910e46452c23f879f003e4d6c42b40538136031c38f882100a6099e038916e80a71dac063858b00be014c03a84fb0c9609ec8b9405380ee0c540a387d713d2318c655823d20e60b64149826700a6)) (q (ReplayFast.packedGroup 6 0x1b9459583c3107227e43fc82b11e960d3e4668b5a85632d3459583c3107227fc48e8acb152629541f58247167a1dac53642478dca20e44ff89ad29e627e4492897708c2305444885a10b521eb44098579072a0e4c0c281fb1b6105660108b2b07862dfc5bc86e500be091cb2a8dbf13fe27e448e8d2b1c4e2494158846b16b605642dc885b0f82348439c8b3d04aa1dac58041599c4e34ac48e8b2b20c22c040ac865d0b3d0566713891d135a0562158c24700422de459583c31b7e27fc4d68bad13f224947138d2b123a59545bf86e500be1fe41a78f4b056216e632e8a6d0b3f2d6c5658a550ed62cf42488f7f08aa33ec5f685d085631fe47a58b5b043a247459583c3152629541f6832320c2234c1ca83930afe16040ab828305620a2c43b884d27aa23941f18339045d0d3e123802116f22cac1e18dbf13fe26b4502888513f22494713891d1222318cb2a845116e22dfc02f83eb10a20d3c0ac876f1602299458b8f43111d05665ad83eb175a11442c58b2b07861dac59e84911efe117c22a8cfb0f8e1f140ac8d4121761eea0acc3eb16560f0c5658a9314aa4e74156832325260e5499f88e302b10d3e02f885107d6162c38f8b2a848f0084595805f17061f5c12385b5069e215a1b5c3c318c6249c93483930f4237921a7c02100be3c2c34d865d08d62d6c3eb8b7116f22dfc5658a9314aa0bd417c9097123624c44c089a1136e4184580876b167a42fc2488d7b22721e847c3903919f61604a65818104ae2f6c4348fd718260adc6c4424780be00845c187d70b162dfc5bc86e50ffe031c2e389b7069e1a7434b88511e16521c1b5876f28f6091c13387fd0b3e577404786292791091e3ff869d290e031c3eb83e3048e285c19d85b886d72d6c40487ff0ed62cf42488cfb04960c0c149939d27e20daa1a7c05f00422e0c74c802116e22e0c3ff805f16f2171c4da89b71236031c40387d716562dfc1a789cd14db418458049cd970644549ce907313c22d6c063858b0dca1dac59e8491205a33ec17689cd047a0cc407c8d130c2616f21a7c33b211a0d3a4e6cb2b162e0c741f58b83152629549ce911524124644156907313c227fc10080ad11a60a3c2bf8cb2936b24c4063805f0fae162c0108b2b1e960fac38fc71f162e5044447d0ed15d11c7e498891b22220c7457485eb2281171e84b8b2a86d7201c3ff80c7211a162c3b590bb07c60daa1a7c88f1a810aa6191896e8287279c5d589ef17ce27a412a832314d90086010946100be050c235834f0b8e1c7c4da8a49157e2a1c5ba8b4716aa20849d289e913de279c6318be720063b5c3b582a915f611a412a8835055a1cec3d3849726d526d6765871e90fb2b0c35a8aaa8e3f017c0a1834f08d60084a308b7716fa2b1c5478a5116962d6441089e919b2318ca79871f16761dac57f90f51fa6116c801936b27491c7e2ba8eba8b8f1c7c2e3876b097220844f88a1d13de2f9c4f48c63004251847658a49157e2a1c5ba8afb16d651aca1887c5107220d480182c11f211c7e2e3876b09720d3c02f8143104211ac0108ee88b8f0d3c02f81431042279c4f78be708d60084a308ed70042017c0a1846b069e2084a6c8c58869f379c0a1834f00be162c2e386870c8a31f4a4596230c7605e40b9876f03de1b7440087fb0a32216c96e8077075a08f468545c780be050c1a78de7065a11ac01094610e3e21f432e89cd0ed620844f489ef13ce27c45f38bab1a4e2874afb89b514922dd457d8b5504aa50c439d85c713b61734192832718d1273641089e913de279c4f88c6317ce349c50e8d912bee29244e68b7490fb1c7c02f8143069e379c196846b0042518443e876b104226d44f489ef13ce292455f8b7515f62d545f38bab28620954719873b0f82171c42d89db07d60c94193837518d3046477949b5904227a466c8c631c763d0c1c389b490fb1dbc134882113d227bc4f98c6317ce22146c88a49157e2a1c5ba8b3716d62d547bf87c70f8a540c43e49a7a29618ea43ec839106a0b043d38bb9120e21f45cb471f80be050c6f3846b069e0084a308b7716fa2b1c5478a5116de2d6441089e913e2336466a8e3b0e3e12e43b58f4315fe269c573866b0cce078c4f48cd921ea27cc44289f1143a04cc35c856112ce25a444e8bb90612474238fcb590b161dbc85d939d0c9608f463493fd06f2035c38f4d17802e00644cd4c5996ee2d2c363cb3b08c23f4a235c6971b321b1a0a1c34f0042518402f88630286197434b8de708d620844f489ef13ce27c46318be71a4e2874afb8d1709721dac62c8d9114922a1c5ba8afb168e2dacac38b55286215d480186b1107220d462085130582189a62cc82113e228744f38d2713de2f9c4f48cd928c22ddc5be8b6f16962bfc5ac94f30aea316268bc82113ce349c4f48c6328ee364452fcd17166d11ae196805f10a21a5c34e869b0ffe031c40388630b162074acf844d003218ac85d852d0ed61ff496e829108d518ae3159488939b2cdc5aa8d21092244e479c87c5139923fe00e85068287017c3fc8863069e0084a30814309721dac47f8a5f104e27a44f789e713e2318c6588be71a4e28747628ee929b2292455f8a8716ea2bec5a38b6b16aa51aca1882550aea20e441a90ab0572400c7c8c7a70c4d3ba64f88a1d13ce349c5d589ef17ce27a46318cd928c2) (q (ReplayFast.packedGroup 6 0x20844f789e717ce349c189859f157a090c06887f71e32005c00c93ed002a2a842b589d886271d7c3d8809b2b1e0c4a151c05f0d0e1a5c34e869b0ebe1d846da858b0546167c12180d10f7a34349ce8a8924fe03f4309424380be1d7c3b086fd1e36090a2cfc05f0ffe214411c80d0861f0084029830f00be1d7c3b0859f0daa1c7c390c72101a21fdc42a47218e3e017c3af87610df61bf478d863304851c7e02f875f0ec21ffc06886fb0dfa08e431984090487005412146d580be00843b0875f00a60c3c2cf9453073b0c3c02f87ff10c6034440b86fb0dfa0e7475580908b3f1be43eb87b125b60e9c3cc82930542167c31993ed002a2a844108971006a27644c8892d13ca124412a89ef13ce15d49ec8be71756349c6bd81b91b7a1cf440886f124023dec2a188a08c67102c046860f8b3255aa2cfc59117be101a187c05f0c1e0c3c3af876101a21bf41ce82390b3e52dc204840b0485183e3de8d0d02e621322cfc05f061e1bec37e839d296e0242187c6f90fae1ec43cc829927a10a4e37c830e80a7017c029868700421d7c34b865d0ec236d4149859f0c6609de37c87d70f6209dc30796108b3f1a1c34b882113d2318c2c5869b096a28ec85d82670b3e18a4686872d10722b0440c86fd0776394c62f42a38b161a1c34b86f90fae1ec43cc8a610e3d0a4e02f805300421d7c34b865d0ec236d43ff87f905260a8c319c82128ee27a44f789e718c62f9c6939281277a51242b5c6ed0da90a8e010858b00be36d43b0875f00a61ffc3438697104227a4631954f0b3e1cb441c881907764ed2149c6870d2e1a7434d86f90f321e5c3c785030c6618a438f88210ad627a44f3801518c6349c1499639054629a238fd0bb14d1014e02f805314411a060df94e68b3f09049ce90ba80a7017c01080531b6a056423583eb0ebe1d8441089e913de279c6318be7175622042cf92b08b8f06e4340459f907251247938e051efd0cfe28e864285572c748d28fde82b31f5c3d8813c80a7017c0108db50ec21ffc43187f902b21d7c09e83eb1476171c155809705b620844f48c632502279c69389ef17ce357463392e3289220e441a82c11e4e1e9c3768e57067e0eec41089e7175627a463185910c761c7c029881d02160c641b842ab82b200846da87610ffe1fe43af813d104227a4631928113de357415593bd10fa20844f78be71aba27a46318c67289220e441a8491186e0b0479387a70dda3dfc72b859e8b8f056402f80211b6a1d843ff88630ff21d7c09e8a3b104227a4631928113ce349c4f78be71aba319c9719449107220d41608f270f4e1bb472b85c7012e0b6c390833fa77a21f42488d21186e1b5439d87c50cd60cfc8d24721877620844f38bab13d2318c1f585910e3e207418c833114fa0dc4321810b00a51c7e40c86fb0dfa1c843878c5f1bc60d822e3c0210ebe056441089ef17ce1bb472b89e918c64a046ae8c670ec20aac9de887d0922348461b859f8e761f1c3e2840d234a069c19fd25517750aae02f8591144610320acc0211b6a08a49ce87ff02b228ec1208eac82b300846da82290ffe1fe409e8d7502b108a66a0927f0392539a0acc7ff273a4b0c41c824107761cb49ea86fd055504f637c94bd0f322ad439640218042017c0ac82291e16026c5c1840905b61a5c5ad86870cba2dfc5bc859f065a2ff445f85c70b160cfc09e85290f7e4b746b445c7934226043d18b7116b61b945658a55169a15d46c88bc720e2172c359926b13fe2cf405c81ab135a1dac7798bad04422c022cfcb7917061e8c5bf8b1711ea2e8c98f89ff1a56389c8e9859f1601026e04d87ff1e35026e14f87e50812231404d879a8b6b0cd4315422980be08a4510433f80422e0c5b8815916f216d418d8b17067e42ec7a1927f15d2035c26d45b580422e0c5bc8b7f0dca16d46c884990f8a4bc44ff45b58f462dfc3728acb14aa16d46c8926b07e627fc2bf858117ca247471395cc8453008402f81590812102c81b822928a516e63d1926a869f140413d89ab174d0cfe5ad8645273a36445b883dd13fe26b44608bad043a0d8406b80ff09b62ba2173c5011e2108a602f802102b2102420590370fc614bc1f58b7f16f21b945658a9314aa1ffc4318b7105ce2d340d78b830f46364444889ff1406281459e89ad12ee23cc48e8e27143a22143b594f3175a36cc580822908b60954724943106ea0dbc58b80b91d8a0cfc92b8b5a835f0c3c40b81ae85cf1ffc063805f100e00840ac8409081640dc1f58b7916fe162c0d78b83069e2d6c2dc831906362c5c133881d0b8e1c24173939d00ee13cc31d42e787ba0b9a2e3c44d0892564a2dcc409081640dc3ff858b035e2e0c29783eb0b6b1e8c3728acb152629546c8926b13fe15fc48e8ea6869f162c2978b7f268a2cf41a7864d0c9636444ff8a05135a244448e8885175a36cc10e84550b722c5c18d85b48b734ff4a088dde8b6b2b2c52a8b1711ea3b5495a8425068a02bc0d58be4869f162c5ee863b0efa37220d7c501074e06ba13dcf87061d05660108b2b16fe2de4372805f02b2218c5db8b5b04f62d342ba83230563234c054427b80be0564431868700422de42c5864518fa522c2da863b1706452c3d187290f82216c0e4827a82b3008459583c316fe2de4372805f02b22d3441c89f9056211ac1a742b1969a) (ReplayFast.packedGroup 6 0x1d9c0a48bed0eba1da4372899514c22c74a4d8b1b24c6382a530c6e50ed21d9c5308af1197640245834a618ed229841e186e5157a15d495e88d313fe4b0a55ecaf516160c747124a6195e64514584499580420524372876717da1da402a8995163e2bbc58e949b163609548fa849108c247dc39d8ad7021626dc1be860902a2319c8bc499580421da40a4876717da1b944ca8b2f166222042ba82a912352656372899515ea2acc53d8b4108c20c8c121906129ca122c48d87ab19b2318c0198c1520063c824cac6e510ca124455e887712aa2b4c191922c92ab1244372824290ef18246a5482b88c232da1f3c46104160c6446889a912e630548d485a4841711841ae835b01ae087468240438416010a0a4c0210ece05241f388770dca1da453083ef10560f0c4ca8955157b15d44d54a61846643c24cac3c307de223c4aaca3d156629ec1238b40911f12446974877963e2c7458d8c59164520ae57c8b53168a12442ba888e896f38a46de445fa31a2bd21f3c0210eba034c6a187690ece105c41885f7066e00145188aa714de2c6c582926315ae4b0c8d689fe866f164435383370efa190c31d81971d2a3e1c1f3824518964d9220bc591176e177219bc5910d4e41a42f1952b029621dc31e95ef09f63a5432d81a315310526010875d0ed22bec59295b12ab9034e01087690eba1d9ca3084b701a620ac3ff8865018e05245938afd16ea2db45c08b7d16721e8c1e18d4f24d259545898a0508c222145a490e917122b920a4c0d30ffe031c0108865105612dc3ae94610ed21d9c4ca858b0b7a035c0a48b03167e2cb45bd8b851f722dcc6c8901113fe2c644608b8912aa2baa0a4c149109627e462d95cf0f86105a0a4d3c7090e212c4ff8e271b8e3142069c4b700421d743b48a611966034c5938afd16ea2db45c08b7d0f460524a339544829317a40a48b13079208ac5ca91cd13fd05266a5833715c9034e65984b700421d74a3087690ece034c0a48b851f72081c5ae8b2d167e12445678a9714b22c0c73b8c37064626dc5f3845f08aa22ac66c8c630b02456c90542078b16302c55e93c6829300843b3875d0ed212dc5308cb301a6162ca308cdb040e342c5948a51151e2b1c5ac8b6f0cd22f0c0a480052b062d64334849115fe2b1c5478a5115ce4bdc910845f135227e487a834922b633e46c48a0d1a56389c2e894ed02262272685c0210ece29843ae8769096e32cc069946119b6081c3d187c3264a342a103c233040d342e58f8d2117ce283ca914cdba78e121c62887a31d02371a659c0210eba1d9c4ca8b7516fa2d2459c87a308c229f66c88b931f612656010875d096e1d9ca688a7d28c2212c4ff89f9135a389c62d8d231cae26546598b3b2c4a3cb2659ccb316522b1c79395af048d26564ca8b76996f011c1ff92369967118463ec7a31ada36ca62cc669178d29860108a610b1619142fd86d70b6e20040634a6180421d743b38a61164e2dd45be8b4916721184aaa4a7d963a2d2c5a38b4f119a31f2530c0210eba12dca3087690ece29842c89323090e29f40698c5916762cfc58d89cd18fb1e8c9924c5981a651846288461186d3146594824315fd30de3d18db31dfe26a43e18c171ced29f658e824315e529865308a7c983b1184a4a4a7d96622d645a08b5514461184a3f8d251b6529b60e68a69803a0492340c58b0c8a31f42fd95510d0216ea530d46114da45745308a7d1a4226dc5f38cd92b7a304c2ba846114d222aa609c3ff16392fb62f7859119b62ede2ed8abd8efa21da536c5c328c245745308a6d14fb2bc459d8b2f163615d497e8eea94db369c6904a6986462c92530c8cd139a4f743e185750922223c57f4a2396ba1f0c5ac4a17a8c234844db8be719b2283c422956708c23ed2504d3431631273659d87c3167d2706a428b7a919b2d2c3e18b4e896f00843b4875d0ece217c42c846b28a621543e087e50fee031c25b858b0452192c3268c510392190c27089c1139a2c7c466947e93832c9c5ba8b7d0f4630144e09268939b51844da89ff109526d648e8e27136923364db89bf113e248c3908c050efd12de010885f10aa11ac3b4875d0ece1f0425b88cd28c22734409832316522c7458d8b250f4635aa466d461164e23345be44b78f822cc45a08b5528fe3f2423084b7136d27364e685751356526a4e6c8ab102a2f9c49189b59a4222024d5cb2f061e2bca472c4910f464c82466cb7516922d5c59c87a308c20c8cad3488f864642bc6de48778c764ddc32147fd86460f0c93483ed28191ef68368b5a8f770904396472995fa2bfc3768af315ea32dc576472196fa418457f471f80e6141a2cfcb6f03c62b9a26dcb23163e136c56b439d8846109416e81a918390a8e58886e5162508e62aa937a835f1404504415386464d82068c1c3039a054a02fc4fb2889014e039852b2c35008602f80210ebe014c5bf8b3d0b3e06bc32e86971e160a8c5ad840901362d34a26823901a236bc4c041af80be00842cf8053035e1c7c39086f90fae1ec41ce471f8042014c02f859f28a606be02f87ff0ff206bc38f86f9073b4b6c1d38799206e0a8431941af8ffe06bc1ce46d58dda0c3a2cfc053165600843b08b01196a27fc2b5c91d062741845bf430f8922090e8308be91b79014e01087610ebe017c029830f0cba1a6c34e86970546))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a4c5658a550cba0fb4811424781521974123868709e21ca459386e51ad22c72394c6870cba1ca48788b808e53197434387290dca35a63b390910eba56945aa8b37108e32ee61f944c914b4f3492244f18152091c343865d09e22d245ab8b271ad22e02278c0a9048e1a1c34286890cba32ec58f949b26c62cb458e861705b62a9c5188a6f0ece2c6c248944d27b634b44c08d2b063e0c846338a0d22c6211c7a883f910f62e5c4b2886d09e2114c45248e18aea240c4b78939141651344704cbb8152091c343865d0e5247442ba831d120625bc49c8a0b289a1d9c470cfaf167d091e054824711c22d5c5a4865d16da29344078d3313fe44845db89771a56172c2998fc291c3238419c8e0511c20ce43b48004976f203c19c92c31bce44844ff802b12ee34ac21b85ca91c3463c34e869b101e19744708e53163d238637686e5197648043ae8b6b16aa0ce41e183eb0de21bbc3728811101e1b8ca308a8714922afca5e8bb70f4201746f38d012346144c4704cbb90be005400c801713ba32ec4cd518f8d3a1a6c37286e3293e2d1c8f791df2401091e1238b57164e463c5a44cff99fe20d2904c49113b147be00a801923dd480642f87e510ad276600a8019002e27628f7c01713c9407672a8345044a4072123c2470151479637c91df8f6252f255ecb31077a2af28ecc2cf1019091e19c8247163e526c58e8e051ca7197442f831b1ca6475465d8b24a3ab2f1c8e2c7671635091e32e8247238a463c8e8d0f116b9471632e8729a1e22d3a123c729238a217c3eb885719760fac1e18f390aea2acc6998a3d14f62d544ff824712222cc4532876d08bd471642f8cb319771d8c13b4cb38ed21d9c65947298eba1ca25cac57f092e3bf2394c31d0672212c4ff89f91222247471388d3172a15d45ac8b550f46299444887290eda2cc25cac92506722abc5a08a3916962d1c532857f0e521db465d8491205a33ec3e28b94a353362443480df0689464646790b2a31f15d479c518d81ce168a470c02911c145e62bb9178a2e7009c8b948938f96224a7cdc58b1f354236382908ca2f715dc3115009805e402267ac7e704f21bfc8968cf510aa1a840b3874713ee0be43cf94bd0a3e4d62470c32311c145e601392caa0b7150c82d5173a01a4e028b7d00d2589457638e920a9f373e6c2db514982f64cd28a0c0a1258110de01e84368acb20442b2446f80e211ba88ac31d232143a638594949a5b12646964e59865a3962109c7030425433e00793eaa18f09549c650af865a47521a7c69b069d3f6e03a8fdaa13b1c14957508d902e52fa836c333298541163769430a07f1a5c9bc4e2b863a38aa6e1c31b1b8540d62fe90ce976301c45d8502f902e5202813c31d29f9406688a8edaa0230744aa1500985ae4f4a803c58926893ffe2e194169fa7162c9b34fc78e0e3f1a7e4c3892635377e3418dde9f83143ca6f4fbb812e4d5a7c8c50f24e93dfe19693529eb306fc9664f43887e4a72017c2d7005d3ce618e8d949e4f027c050842a9e3319ac788c1db0d653bfe49c88a30b96199c278484987ee1f3c4244ef98f8e0964a514ee98cd23d42213c30d084d0a4e3d882929daf51844b74ec59eb22d02756cb7315d64774581895521d93aae8308af89b9716046e54e6d8dda234236acae715b21b545694d13847e344a729cb291a661bb49084bb7863a4b0c8908ed513fe199c5db4e3b9b6232d2702cb23163e2cb473692c29bcf3be49614de5a94e21726f1c1a5038607ca6efc5910bde177499188611fe53726230965491c349a44fc892507860fb43fe8393016223826e2c3231b8936d65ab8b1315fa2b948ec8b389b6328144428a809b5f0c8c8f190609b3340945824d9591a634d26b4c5751f5e401c5054d379a661b9490842d385a601da697c5751a4b40647d74d1792d61582082c0c503260412685c3c3048d2f8e18c881317c60d72682c6e508c2312a66dcb6b16e62be49848b6e996f4ccc69d4cb3963a2d1c5a086e5135531665898b0916222c2c97a8b069897463c2d04c37a8fe2fa49584beda15e34825dbc5c527952e561f69292936b00544cd46818b2218f431d877d2a5512de71389b528fd105e2c586450bf616da034c32f00d10d962308b3e866f0b341678360840f1184a574149864649ba069c0151a2d02a601087670eba1da402a80d31a8602a45938afd17020524340820728ce001453095e307fe0c8c506891d25650526054814900421d743b48b13164e34dcb1e414980421d740548b750ece2ce45a4846102922fb45ab82339c1233fca2441498152034c01087690eba1d9c11980211a862e04593946721e102a601080d31a86052459687690152558c5814233882e20c419b414981a600846a187670ed201543ae81490d02081c1198b2528b20014530950884671da43ae87670dca08cc58f8aef16362c8c2488669096e34c2119c055000a29845ca8365166a08cc8178ad8972b2d4c57a8add21d22556668906086cb0fbc248895515a62be4191836494c303fc1be860323c926567168374829300843b3814917da1d743b4899514922a1c59b8abf168e2c9457d8b550aea2984588831d079234d44bb891111a6458c1a283c70dde431a530c75d168e2d542ba8767166e12443b48afb10ca0ffc12a8a6110ee2b8a530cda1022a36544c449958042) (ReplayFast.packedGroup 6 0x109c5ac8a23048e2d546418d90848f15145a08b5d084e2d645ab86ed14f62acc51e881f001a091c19683f51e5a28345058977123a389c6318033106a20e480187a70f520eec44a8d89126a2bd412a93af19a621c4827842f0b4124d611f9468884f15145ae8b5316ae2d0453d8ab3147a091c40f800d0eba2d543728729084e2bd4626838f04aa52cc3e687cf11f22834505891d18c6491480188130e42225247cc3f51ef234c45cb9525177228140f083d71269109e1fa8b5716aa1b945a08b5314f62acc51e832d04d2051c2138835265a27fc4fc866f0cda247462d88450f9e2284390881327464912390c97711a616841938325235d109e37287ab0f5a109c5068a0b12ee318c019883920060eec44a926101ae1c842d388d308b63e4a390c91d102615e443882572489109e1fa8845199a3de469887cf2a4a2e5c0428a051772242c44281e107ae109a2a2c81f001a1d742a287690e422d1c36d9647169d1c863b4875d0a8a518440f800d11f2335c42f94531ad2005400b8aa10032034caad8bf913ba25c449687a304aa1c846c848f98ed21d741238545103e00341968ce90aea518466d88f906fa364c65b926f106a27fc4fc89ad12ee34ac62d8e091fe237f48b4845b016634ec5678b0315d6038c8ae4cb78f463ee45288ac7196d364e5bd945923a22b8a674cb7517022df4a3387a3265923e6a3088f919d220d44ff89ad12ee37f406b835f043a1c5a674c57528c2468c7dc48f98aea51845b58b7b1382463c6c9472193fe280c9378e27143a0c9c19290450e421cea416c32710e115163ae881f001a091c19687290a8a026c36d885f1a861f5c5db945310ae197434e89b5002a2a845e392228e530cb438382a123c251043ec801702f20edc47c92dc8a8b091c3ae881f001a0cb475e872911d23eb440f800d048e0cb43ae8ebd0ed21ca488493a911d205ec20a80150a8a475c1d98549005e0c5c1dd880d245620b46748a52a21323a41968f05245a4422474c17b102e23a48ef864299d3035c6744ebd848e207c006832d1d7a484a694c5751a5148b606b83bb19d248ae5a28b4f1cce34ea674cce91bf9484e40f800d048e0cb43ae8728a4170eec73351e18fb60a7ca204729976e0f344ef808f011a1ca202fc05f00ed477e27d92dc8c671a7431951d58df20cb411d8cdca3a315d472851a39a76463e1958a0aa2e7335c42f94531ad24fb2891c3eb2243217c42b50238f3e53bc915500da3ae0a92759c4971d653f0e50e924e9ca7335c42f94531ad24ada702c3f11de5229618d88a51355379e66b885f28a6439c6b4c69d1a5f102c42c42478eba091a5e6d1a5148d1b6e66b885f28a61b6c8f7869d10b1285e20581790d8a285a4dac4092962102c00c89b4942f024c34e86330537140c14d486f8a061e7a36dc4090db50f3628087d9176e30240484247848e0f345518a2d16262c2c5848b0f162232dc58c43cd848e285c1e6886f156629ec5ab8b5316aa34cc37289ff13f225dc48e8c5b179a0c6c1fa89ab1ef20dc44228ccd01763fe2437c3cd048e285c43794591a6627fc695876714bd21be2ba8d2f16da34cc4ff89f912ee470c62d8cc31c1242c467c846107ee21ba697c57519671b944d54be3908e210c1f587c11fa90f3612383cc976f1c149754a1797022dec372908b135734cc4ff831b11a5091e40f800d19ae217ca2982470cba1a74a748015154247bc00b93ed13362f1c48cc76713b1091e42f8cd710b2102c12390e684f71404a8c827a90df19a42ba8d3313fe280c4bb8d2b143a3fc47048cbd22d24034437958c91c32d045a48b47119a2cbc1fa8a168e53005455091ef0032005c5fc93ed133624b44b88cb68b73140c150808c879b2d045a28b4f1cea34ea123c85f19ae21646a194b10816518400a91ef00324fb418d899b13ba15d42dc414982921d740548b1d0cba2c9c59291d5163d05263ae814901521a1c5c0865d21e1052605486870cba05245ae8faf141a24743b4906115e9052605486870cba05243728728829332cc05486870cba15d4697832312de1da448d83cc801b05245ad824716fe2dc45958b4d001a197405444f183c6371448c91e0848f05245a68b2b196a27fc19187bc846726dc6de41498292203c1238b5716922db459380a90cba32d411989ff140628143b489771a5628744428afd07da37f42e586b106163c7492c853322e5091e27882470291003637886ef0dca203c1e1883913fe280c4bb8d2b143a382465e8dfd289a45a483886b1015e496400642478152197412386e50eba1ca68788b7a848f1da43ae86e510221b8ca308afb2a221f5c830836b123505261238149164e2d5c5a48b6d015219741944149829213c658f8b1d015219743b3875d16362f1c5924149829213c2195cc6718c625bc6aa8be2865315d465a89ff140625dc69588d3143a32f47048dfd22d2448c1958329207a1acc43481e3115a03a2390cf191de5052605481490cba1d9c8e8832311c10526054869d0d361da40a487670ed21d745aa8afb061e2cda0a4c85f0ece1c843eb8857081a0bd417c90bf0f4222440a48b308e431c2c42589ff123a1c849c7888089e32d043b487671355091e12380a909e21a1c595865d21e22e1a278c24716fe13c43728b4d16b602a432e8bb716e113c61238b4d16b62cac0548b7f063a)) (q (ReplayFast.packedGroup 6 0x41e3b4875d01123dbc685845f082a070c0e68179012a0fac02a856d1002388432484690d963e0c74d89a511c252b40838461029a525c6da89ff141a488a7c1c2990f321b8c40c908d076e035c1dd897b13a22c224bdcec51d56118441c89d113fe25ec5854eab96aa3aac5884ec596622c1c755c575135538860bc8bdd2c6e48f431e85b9102e1e62369cd0b0112219436f880d0c121e8423789a511c252b44488db488bf02243ae87691ede117c3e08ead1a163b143ec86cf934a2384a568461183a26a44d88c1718e23824a3f445f81121d743b48f6f0c1e219468586cf0da60c5c168880b059e3ca416283190666341c1da89a511c2316422f94ad08c21e8ca4b948c8d9f1da40bc86cf062e0b3c16283b49a172e045a78b3f16f62c6458183d3063642b2369c0890da6156c2b480d327da27648f78aa121ce1b94230831b28751b4e0448f6f0c1e219440687a108de269447091fb19d21b4c1d883b506320ccc22f8c599a16182436b445fa8c218c462c8eab1c42121c1fa90b5290a307423089a9238e305c22f85751b7a2d5a755d55b00323aac55046d39f062fec00f801709663882237c46f1f0d1b3e3b4875d01123dbc307886502f20a6ca6b89a511c23e3c1c0812703a620cc36986cf2b46203428f923c9f1f022414d81790c1207ac93e81d308d2042c8eb831907ea3eb4a6d8f8f06e13eb61fa8e4706e252147c7c91b19b230727b7c65d0d0a1a2406993ed13b247bc5e38aa09e530c5c16282cf07613b16aad80d3071e2a82756c09505361fd2755d3c313b938067628ee09aa31ec437c88c49a171b74a5d81ef0c7a066c7b74c7d9a5631f2672c6f905321ee43ce4c7d96962df4a268b3a9827243472a4acd88d24f3a4f1ca2b0849274618d92948537091c0bc860f0d8a0232123c093012a0a6a044c2470112217c23548e9919a2d222cfca51151e2b1c5dd42c994922a1c55f8bba8083011402085e281130224054865d048e167c3b4875d0591175e7168d3085931d9c02a85d71a622834505891d18c62204a2488e90bee0df46988a11143a282c6318a0d123a25dc4e8955d059211840ea941b0b51277e7568b2c93a3304c15548e99a62283448e8a11143a282c63186810bb317640d946819d562c8a2ecc1e30591175e59691dd17022d3c52c8a97159e2cfc6858b7a8b3f0224054865d0ed255cc002932f2aa62bba044c7670111120e2c8832d103a443c022817b11d21a642ec801501aa0d541e6447dac8e2d1a224c6fd15990f3670083b6823f17742ed811f0942120c5668fbe841f211c9058c7481131da412385910d020cb440e8089079a083c5c08b7316062cfc57594d103c6011c37d85d704aa197435989a3134223044798c63027609c441c80d7043a0eeca16420f879a022412387690d021644196881d0b3e11f4123859113720cb440e8ebd08921c2410788311e511126226844924dd26966728b368b3f175c23ec65d1a6228345088e27143a167c23e8b6c8b3f269435981e30b3e3bac57245d78dfa1bec1238d51008a40ba1e6c089048e1da43408591065a2074371875d221e2edc1e6865d0d2a1a642eb8b81169e2cfc4ef8b7b18fa4fea2ebc9d1168a2b6c8f789e503c60fd4698829f1426175c63a49d193a2278c5b683f515ca4c4442349e39f1e2a0c55d8ae127122be45b589e31a62011c23080ad141a24fc4d689771182254c1c290a3190e3c827c7c9a51a6209545068a1112ee24747138a1d248a36f44098f1d0b4131f644893a9053e1e8463a91df0f3526964d28ad293a32cd44d28ad88113091c3b486810b220cb440e86e30bee0df43ae89d129a252b4b2394ad19ca11840448c7d16f90226a568ce519b62244a5987a30f5a29445478ac715fe3eb412a87cd0f9e23e45068a0b123a02241954ce5967227341c78af093a30cb42c8910f176e0f3452980f126e11a063b4868116062c641e98b81167e2d3c18d90ad21211a063b4868113a233943b483f51f1e2c4c5768a09162a09544228e291ba53e3e94b8ae515a64f0c5734ce596922d2c57993c3161127463b4868113a219746988a0d1416389c6318f8f1a662c4c7758aec93a31da434082470bee16442ed85dd090e042c3ae923724be27e458990c715d91a063b4875d25261a0451c8aaf14ee2d1c56d8b2f161241648d68d348d03091c3ae8591253619743408fa124aa33945898b0713a222443d083a699cb0c6c94b83d319ca2b948568ad8a527091c3ae8591221e1da4949865d25362bccaa98b08a5370fd4698932d141a282c50989ad1c4e318c4428d33200655ec5358b1315da2c441518b070f5600cc6de8c1509163c82949c2470bee164434085db0bba3a543be811f024250a402086430e0a05cca2152818f462c5293acc73107149be2c8952b0c850f361968bb70b221a9c40e88e9079a023c0468406a4bf0c6c1e9925987ea308c84749d1a21e3dfc4e889d6a21f0ccc887525595c64a5c5885237906a48b66998f8f0f462c42915cad915ce4e3c5714ebd8b22176c2ee877d1d79488e7968f8ea4270fd41b84d51848e16446a88680a35f0a941da51a38c864a6c31e518fa87e178a884d53b1b8d3eb65be838f15fd3af655686429b2716442ed877d0c7533a616b83e8996f14a42424545a9d60ec2213c6e50415091e40f800d0a8a45cc2a28b5716ba) (ReplayFast.packedGroup 6 0x518413c869d10b20fac61b84b7109509e655092b713b24fb49b1955b0646019a0a5cbff10ae1a7420641038d9e0b6c3b38f1b0fca48045ff82790cba1d743b494610206180c6a58f9b0c9615c49ff87a102962bf45938b751a9e2c4a0a5d461258627fc50189ad123a254c6958e270dba2874afe85810295040e36787671e361f9413c920105ea1da43ae946117fe19741f580930b16040c40e871f0fea1e848fd8ed10d9a035c36a880a91c32dac5718b2509e22d52405cae516da2d5c2788b268dab1b5458f8add09b649a236ac80b0daa2b5a405c31909b649a457780671635136e4ff8a051182247444284db21da1a023fac58b101a031c2b885bf0a32578238fc2db0fe9040e3b4875d05b6386436981030e3e1fd6325857127fe1e84a30884b13fe280c50289ad123a254c6958e27143a2214afe814b096e160457287f516d91606440871508aa1c7424886811cae314467d8d7b0f8a4b942c0887d0ba21acc43881ab114112de4ff8a051c4e12dc44290cb15ca1fd65408b268e3f162c2db85bf2bc220c4226808f0a0e51f476741039c320fac081864b0ae24ffc3d09461258627fc5018a05135a24746958e27143a2214440814b082652848748e490d023c7457a8fd115a5040e2c585bf2bc2040c226871e8dbb518448884b70db758f459346d38e46031a367c58b0c8a105c34395048d9b162c933927e80cf124412a811500ce36f2319c7eb0f3d12160bc840b0d3a024c04a86330c1e165c196863d090a3a548d746cb803e005c25787f315a11b2620493508d7b024c04683350c1d18fea7583b68c5b399c421460fa01a0ee22b2cb5d16323bec575454585321ed43cc44a98ea2022219fc17b067e2f72242cfa11e0e11be0398f9e884f14043f48c08852b0a541db433f867e3a6a1d3c4a917390bee00c80170081041e18d8b1081131d9c04481070d0e02a443088550f82493420584091bbe1d7436d94531a8645cc4ec94b10032034c00a8aa111ca2772168c37d181d0526321817b0756052440e4141939a2ce2083c089020e1a0c05486830b2217bc2ee932310ca1d9c4198d930efa1d743b484690c861b3475e81410dbe15a4400880b0e1e523c40e42cf83861b7a083c767020d09264d68fb0841f0f3463a8333011d052637d86fd0121041e04481070291062e141830282972d5459b8b752c022bea084c6c916ed041e04488650eba1da4083809302960cb408487db05f60c041d883bb25ba15b43238c590cba0922084c0890eba1da40a5832d020e0b6c08483eb05f2062c107856d10024b7499c82ad295608741689461295a26944708c15135226c45ed8c5b1a4e31c44ab8a01108e593c66685750cfa400c8b48cbd10fa458c5dd420f8112041c0a5875d0ed2219408482f903160cb49ff87a123f6083c32e8249059e0eec168cb81169e422c59f8b7b192a0df421342cfa95a269447084612602375a107c2f9065a083c63a83cd2c620b5423486d70dba1824a5d420fa5ba0e84017851f0c7d062e8f0872903161c1496e8c75011d042604b84b50112083c1dd92dd0ada0b3c32e8109049309245a78b3f16f637245c24249a95a269447084612c9e34c4b2a8c7d1419083e1968ccb076205cc0bd94eb2c61052e08387690eba052c3e087db0d9e342a0a5c1070ed202243ae814b0cba0b441f582fd05f2342c4238a0d141626b448e8c63049211bc10783a71349083e04980970f1e2ed4107808e88df2d245e68b088493342c04b84b50f4220dc1dd94db18ea09244d28c1d11c109260c584850491117e4238d45106d0b460a5865d020e025c25a876901121d740848d0b134a238469883a71419042614f818b05a21af4538817b02110b463d98f87090a05cca1c81088297041c3b480890eba219422f83eb05f2342c23794c51002052c4d288e1295a0e9c16887a32919052e2ad8097096a024c3c7814b0f32538404786e3103205ec63a83bb0a8a2d2458492a7179915167628eab12f6118406b80d5021620e477089ff16262c2c7138565287511be68583eb27fe1e8423789a505a2238222fc107012e12d43b480890eba183c16794c50212342c4d288e1074e27fc91b43a7935a389c60e9492859f024c4328c5908d20a44188880d060600bc16742d1a8c23aac2309497141a27fc5d18a0910890926049809702961ed404782490e0e41b2167cf5f04c504267ea814b011d041e3b4875d011221947b78107065a04243fd82cf082a183c62c86470c924b742a28faa859f1fdc06387fb012a3ab425a87f503861ca40c5814b24324b74046915f08d10426044875d0ed2041c7b781090ada15a440082cf082a005400c801727da276455093fb2a1a0fd4a8e89dc859f4b7419681791c420edc324846929d60a6474d963082130cb44328109059e10543078f2918b22034323864908d20b547d542cf865a219404a82cf0386486436f86470c9211a430488311d363eac11b9514859f05e41968f291996475c1dc880d07be11a45fd963682131ca40c5846f25ba543440683a7082a0c5c8af808c820f02243ae8f6f10ca117c08387fb0fee105404a81c30fea486436f82470c9211a430481090c5a443c8a4808c820f117c044875d0ed23dbc43284151a1605e40e1810724321b7c36984690c120b4416782c5076e20643cc89a511c252b4364938f1b69))) (q (q (ReplayFast.packedGroup 6 0x1a7434d86cb29c21d5440580431296255c34b865d257a0e0c0f8810911fe2de458890fb15c523fe37388ff157a2c2a47fc575274a355c57441f180aa1a5c021860d0d3a1a6c97781f103220664039819d27c2190447f8f1e92af2cac5948b251636498c3738df892972d3458e8b471612407c579480b8812252c1c18957021249543d18df31015255e02a860d25de07c40c8819903364f844ab83b292972d345a58b4712962c224bdc575123a34ac469836f223a1b8c6b24957819a3c7a0c5c3050315110e22184808e4f2db45a28b35289a2d4a081c7270c85010e021810312a71d4c010494b8f462862472caa322e22a7a404c02f27211d0604a8501244d1c9e2a6844523451b7611d92d68da71bdc40e46b78a261ac2318c7010e06023a2e2ca17206d16d676d863b0c7a13ec0b68f872461141e120906289e71bbc5ca437798c654ba1a7c40912950b9e24384bf231d0a5e20c921e84531f94204885c842b20845f8939e8087010c081802082fb2df45ac8b3b2c022bfa021c749008605f437f858b0d2e507c10a90190fce040cad982290c9a4e747c3907300822a143aa8a3b16f22c045959145162d08a6114941e842b1f9c37f86970d920b9c5ef90ce82fb1d2402186970b161f747a5817d01261d541bb417d808605f43ee8215052e1a5c36e42978c960a5c38087410a0e40fa14bcf4b02ce193434b858b0e8e12ac8d18ed1153908560be80430fba3d2c34b858b0c76452c114417d80861f7408186970b161b245ef90cf095a178c2ed85eb155a4dcc31e884d0c961c7c3aa821482ef05dc8d1404382fa1f9c37f80430b1613cca0f885520320d3c2578ac502ce0bf43aa87ff03921e64426829704c113ce0be87e70dfe1a6c34e8291062b1f9c37f83150a0612bc562816705ee44b41d0c7ff0f310c5637f86331f520be4896417d8e9205f2156c727018d05f60be80430206162c3ee8a210eaa21543ff80c704524e741568315081a0dde04a81c92346190c00f8701088a4a3a18ac7dd10aa218c51083eb062a54fc5ad8b8316f2238459586e71b220c8c4ff926b123a17141b8417d8e92040c343869b0d3a1b2c32e804302fa4e7415683151e161b3c369431585b654d44108a5515262b2c59e8b5b17062dc45bc86e7109627fc50189ad143a373c35986b11e320784815417d8eaa1a6c34e86cb0d0e010c081858b06ee3c2c367801502fa42ec18a437787420ddc95480c686ef1a6c34e86cb0742023c081868700860ddc7cd43a182061a1c3aa869d0086162c00e817d21760e84add417d818e50bc8fd817c874320844f48c630086212a1bbcf5d24fd010e02186ff0fce026c14882e7283e102c4fb42918d361a744fb40438206162c3ee87490eaa0a443648a2110aa102c43187ff018e010c9ce864b074e13cc38183a10c620ddc2da8215842a202a2dac0f90e3d0e863a086e3100e1d24321855902f60e841d680d3206e2aa49ea87a322d513ce3ee82911442102c36487550b1627dc279854d0e8e084c13044f3852228842c594f8874f1c041d3801880871ffc06387490eaa162c31d863d17ba42ec90e817307420eb40218703272a2aa49bf899b28b6275a021d21d13ee29d42a684f3280601dc02193d485231d24081858b0d361a7436586b7273a18a414885b51e161b4e00a80d31d9627722dac4090b6a023a148c7dd0e0240443678cad05220c443ff8303018e1d1422746b78d3a1a6c36586870eaa1d243ee81030b161adc25788091e16005403289f701a6556c4ee95570da61e8c91d90bb13ad2026081858b1e36023c3ff833502f64c3406383cd0a0e42ec23746b78d0e1d543a487dd020640443678cad10121ffc063858b21761c0432e881d24fe0c6406b88e50c6e11143a3824b05ee1adc1da88e107762084a38942b13d22c446318dbe91cb1c0422786410e8a0ebc181480b97062de458088e10dce364440589fe91c32e0c3d18b788d6f238441289e913de279c66c8c63121e32c45d588e50d6e3edc8dd8b07162a2bb4260836f1b7e106413948e5a9b6576235bc82913e228748dd8b0f0d6e279c5d589e918c62c541b7841b1b7d238658b88f51a01202e4d68ccf0e2e20a41158b168feb0fb456b41038ea2040a391c1e108491c7e19693fd07ba0b1c1db46dd8fe2379236ac7dd17fd040e42f81028d9f1a6c34e80188d9b0f4c4e845818dca12da26dc3ed26c511ae07985bc84ef180c2c586c101fe0df46ea8603018e2e22133c3c313f6246a0a5d14b0b021e6a081c76902061f5c42b83eb1a861a74235876728a6162c02a814b19ae45cc4ec8aa12ab6124412a826721ce4ad448f8be70eba33ec4da4267aab60cb440e8cdf0dc6298425b92b68297040c6a186870ece09dc3eb885707d611aca29858b02960be417a90bf0f421ed47c3939d0b02099c2db85bf01ae180c40588e10dca136c9348b1f15de2c6c25b8ad689b727fc26d89ad15a6392456a4581a2961c8c3cf4103a8a6040a13cc603245d040e081858b08d609e4301922f1a961d742c08d691bce26e45508019002e556c069831b07a627743d18f0c8b0311ac13c86030eba352c91787670206052c05487c10d3a1b7469a90e684f31d9c08182791ad245cc7298aa10032005400b89d913ba1bb425b87692ab512de033881323e909e63b4875d0206052c3e087670d9e) (ReplayFast.packedGroup 6 0x10c19f82fb02f2121400f91a2801b026c02182dd035e037400687e710aa054c16e81af0136010c06e800d283e40643f388550212199a0a9c5010dfe3ea206ec0dd05ba06bca538a2e81bb06bc04d80a90e92010c0d782dd0ee2042441f86170d3a4eeca99869702a61a5c06e8575104a27a44f389f318ce249c5d58d27110a32f447f880b062a0c8c1f68f232af6495c1b8825904ae2e5c08b8cc7055e115a06ecb23146229bc5539363164a20940d389e913ce27c47438c631a4e28742319203101639e42e383f1172e2ee406e903c8d3b06bc16e81090136507c3f388552032199a1b5c82506460dac4f445c78aea28c45378aa7164a20944f489e713e635dc6338bab110a171c70446678dfe1f9c3a987550ffe12bc3cc8ac5084f084413041539042279c5d58b6d16461a6c0a9832304b20dba0d7c09b02120b74010941f0fce1bfc205885513ee140421381af20450b7e44a8d8910e2226c08b91b285bb008404d810900860b745ad869d12362e0c5a68df707d60b7c19c866716560f0c65a89ff13f225dc4928dfd16b62a4c52a8dc506460e541c99075030a02c4145901a8ccf026c6fb83eb00860b745ad8b71169a042434e89a11e3224c430b840b206e14bc3a48b830aea2b2c5498a5516f223846c886e713fe28043908977138a257c4508e0924ae3fc47c88895050a1e1216fc04305ba2d345b88b171a6627fc4bb90b116b615d48c6891111ea026c084869d13423c64498891b15962a4c52a87dd10ba0fac18d92b512f6127416f82230cce115a34ec043169a319c6318dfd1a6620e441a8cb501ae2c5c1dd88e116560cb41b0869d047640dca7786d300410b7616e80208d8f2c741f686ca8d3b05e420583b28b8f495c2e342dd8d3a0b745ac882513d2318c6c8874916a90b7602189cd01361f7442e83eb10421b1c4f489e713e6319c5d58885197a0b74563961d1bfa39e492b85c70e922dda2e3cc6318ce15d47f8920308b621e444a88b31f260dc45ec811701d10b764e68749104227a46338cbd13e622144f88a1d13ce2eac631809b0fba21741f586170b8e38248018d91107237f478c88351b0e26d455f83d50f4e14bc0318879112a0b244b288b31f221dcc16e88110de61bd48ff91b285bb27cc44289e9113e00cc3c380e905ba45423b9c77305c60c9c3d28428939b20944f48c630e92010c5a58d91168d0b1e16382a4937308fc1bc835a92af1cfc1b784971f25202e24c880a8ee71dcc9d2494b86364e9247fc03d007228fc53d489b913a21a408b924a9017199c88e46cf87da2ca2363c03d00724f6453d4229967a11845bc4201968a2e7c5b541098136010c08480890fe62ffa084c22901360424a048409165632d44fc892507860c045ad885507d60c8c1ca81570d9e164420482fd0602024c04b91a3040202a2335c01d0cd508a611486c702124eec04d87ef1e962154367c0a90dfe1ffca5e46c78452026c36380a88d9728e45578b1d16960f0c412832313d2279ca818f8d124e2eac3d387a921aa0e52363c2290d3b1d24a9f469b87da2c8a335c4a126f90426084809b045202a2157d0b3055d03762ba882113d2318c34d80dd2ab90e46191924281bb20844f48c671c12116c23184611bfa15d44f38d2722d219ac3338cbd13e228745d589ef17ce318c65a9203154e189c43d88a101ba25947c9839120511a6e5918b6b0dca0aa234bd0e11639171e5fe8b6a8453026c11443158cd649b2084c0430b86024c04b809b26a21b243f982fd0402042418a9535104a2d345958b8316f223842ba86e725c10c56049809706290e4633586e50aea172408b873b17ca116c77f41538aea20844f38d2722d227a46338cbd175627bc5f38b6d15762c8c5b581530dca172c9ec8c410b8d0abe1df8423055e0e42148c3bf1771080600e87010e8e165c222922682131bdc7b1409b808612a4010809b1e16010c34d869d23de005c3678015008a019456287530fba276414886f701a61184aac409b80861a5c365865d0212026c006861704010e7643889ce84031dc410086c7277508065a08b1d07860fb441283232a0627a44f389f318c6249c5d58d27110a43e41c983951fbe0804861839c82a700f45b68499092e054a365c1090d3a1a6c34b83158ea60c52084c04309520422363c82513d227c43638c63143a5124afb849918ce32f401e8c6305b64b8c70488390d6e40f478c92f2821300843a4895302111b1e4f489e718c6349c88e93bc8213010c08486c72a7e2de2363c6c72a7e18da363cb4d16962c745a383c31f2918de59e88e108c229f45c14631969a2d2c7ca8b468213102434b87550212010c32e880b0c622de45aa8b6b166e15d44138eb913ce27c46938a1d1e3a4472318c0430cba1a5c08487550812202c36386970c623b2c5ad46318086197434b81090d361d54204880b1e361a7436587e50ffe031c3188b3d11c21184aa08fb08c6315d419694e10cba20844f489e718c6349c838911d0216121c318817b01aa332c06b83bb18ee11849f34631a9c218c40478747089e0bdc31b83b890172d3451c8aaf14ee2d145a08b4b168e2cbc57988250dce1e8c4f489e713e2333c7c68de119b2349c79a83bb057a08846e791391996456479081571b96434408b8327113504264a9810883e32caca4d8b1f19de172a084c0430d2e)) (q (ReplayFast.packedGroup 6 0x7f44b983270742305c49b8d431b7a1974247848b1fde187260ec017003200544f2875101122ae43ae899b15421da4aad93fb0aee1b942308019002e00544b8892d006a0e3c6b585a11a0a1f343d5897312f225dc1938c5b182e2f6c65889ff1a6236f48018679091648fa607c5771c4626ea600c5e917f716247df46f38afe1bcc4b74bf19a62326c4354ba78b7a149c7874b9f8bda12942f04ab7a2f2210a0f7c6d70dbe06740f749c98b5616ea365c4e90f8a1e02179c02f03461c14293843f05e601da363c58d08ea16fc017872c867b2adc0068ace8013318c6338577107220d42d082c1031a145c6c4887900c622cc4a289c9173e0024074833d0d8e1b2c4b74009801202cc97f4b9f98ce15dc2d08517127a118422987af0d8e03a405980b112de1de48bd46c798ce168428b90b10d8e21a25cec009016245ec8cc8b958a7613ba5c4c5890c06055413b94110d822b462938656957b47348f34a958bf6461a548c0710cad29d637f8f7694e3198c8784a3f9b6249a21e0c28907250a461e08290805b00b44c04a2f865e5192018c96d0061285e184842893f7198c6fd89ba93ef2d1410085a08c7f065c31f49e18cd233e461f911c840f2d545989079040d2776845800d12bd275e633942493a30edc1d881c92251257e4af85c71681273e1fa91dc939b2d843d18b6492f72a545a8495f8b8e3d124abcadd1c6e2d4a47fcfc91fbd226e8eb904107651dce3b993728fe70f3420a47a5961e0fd46cd429586660a523bdc5e90b1246846054773812a073c68c93c6818716242de940701860074605950b0bbd11ae301858f08d51d06245848f17351b2e91986f30f5d1b1e8df831f0f5e1aae37a896e8d4b108c212830923551a760e786668d2f17645a646879032206c22746818dca3782333c6a5001a1aaa31bc69f0bb517662d185c78aee15d45a845c5816606345d742fb96d215f417d415582020df4301939902a916d640784b68ae315dc5b444858bba04840a9436987a64a521b2c32d06ba4b7c08082d500ed0bee35785c31fc23942158c21710322a443cc851f0f3d08e61e983f51a6634d485e8a04835b00345904109965638ac58b40dd835a06ac1b84053969e0d945bd404384522d32006c043001a1a1c029810901ba46dc006410981ba514c08441af93b6328a084c2fb02120034343903701ba08e40d78f8084730bec084903701ba35a4595832300862d345ad8575170608e45bf86ed05610bee17d800d0d0e037464e80dd0212003434383690b223e040d7815286d30beca2a82fb01ba08e49dd800d0d0e216402186170d8e15c43e083eb0aea20944f489ef13ce27cc6338c6317ce2eac6938885197a45a4abd84850b6a1bb41b489da8b6b318ca244571a33e003211cc0dd04710bee06e8109001a1a1c6b485710b223e0417d88548ae315c406e81091ad2514c1d045718212037411c8d6928a6010c55093ed23de006400a80170dda15d44b8892d006a20949d289e906360c9c6338c63200612144588f93092e385c08a80e91bf912168018835074f1e9c3d4889486d315d47c98957092e0da470b43a18032005400b89dc86d71dec1c9434f83ca10a217dc15318021544abe8c490c8617c45564239801a1a1c63c41499f020c0442a41098212003434380dd01521fcc42a410981ba0034343834e81bb218c006409b8ebe15c2006c09b001a010c029c6d501110036006809b0292042417d80dd00a640dc11c8c49039a0daa029c5910086025451787ed0a022e645d3874102e23a5432d805326b908e608482fb206e08e40a48b7101ba2cac006859101361f5c2da8e99213a32d42588a05067e2214157ca8115d108e60a482fb01ba2cac006809b283e1f9c37f8cf507d632d41e1832313f224941c982830741052606e800d013608e415740dd85f604241d380dd0526171206ec3a7001a052406e43a785f6003408483a70b8a1fb42808b99145e30240b9817b075a199c4f043a785f62de40218b4d001a164404d88e101ba02542e383a716fe224459e866b26fa006c24243a78136042400682fb00862d345bc80dd0b8e02542c89069074e121400d937d0c6d171e5bc84a30c6d13f60bc91a285f7026c00682fb04720bec2e38293001a171c17d81498bb2164404d8149089213f424245c785f600342e387ed0a022e645178c0902e605ec1d680910ccf3e1c5da45d98fc63d2a2e3c021008600342c8809b20d20bec04a8109095a1fc41d38213090b042404d804301222f7474a82a51f2e3e8463a42398472529c7a5436b8fae3d2a17dc2af05f61be404d8109001a16440a98a171d3240640e68c49283a28ea17dc2af0fae010c0068591013604240a982af1d32072431e864309f6196c0c08a17203212140e68c4909620cfc41295330972121c1b585c705f50dae006809b0b2204240a982af1d32073402181c90c7a190c27d865b034242341f5836a8b8f27c466a800113d2318c0d98a1d164629bc5538b250bb204cc79592030a860bb43134485855e026c084800d0b22054c50b8043283e1bfc80c81cd038607243a985dd0c8618f430a84fb0cb60684aba87550e550cfe090925285f72c9462a8b2685bb1a045b642af81360abc06e80a8855f00342c8809b0212054c6fb81af8b2207340e481031891054e00a82fa81bb00342c881090136) (q (ReplayFast.packedGroup 6 0x187441d82090872144415a9014925b2c9c6e28ae48f5f1bfc7e2477986462c7a39ec5f921911956431868d10b5189e2bb926a8be7293c61f8e9c8a97149c0d186568a7f24dc4fc45298ef21872007c6a10d3e003a26dc0390076376a177c84305de211a20ccaf714ca2d82030c91d11a61b940304407a94e215c2ab885887fb14a42db43a18bba17cc387414988c22b62032c57d1ca101162c985dc8083025c28240358b6e16ec294865480330cb40bf83cd082a332a00bc68d029100562c0903700ca00d49fd801700320054022800f15421d244cd882713d2318c5628d91074100d60078aa10b0240dc00b8019002a011441289e718b635343e08035155257c201ac581206e20944f38c5b002a005c00c800f15420fd4423865d1a9a1f0486793ed0cfa0104aad950313e6221418589e919b225c44968035251a36243a48753133627643738dce87f71e9c41a439d808e158a007c581206e0104aad803f27f620a44f38bab18b627bc5f389e918ce005c00c8015008a25c44968035001e09541fa93af06ea49144088813064e34c40db88450e7619742e481b90f9e4fb45cb85e110da122c21789d90bce16844f242b984aa40c20dbcd150f9a14fc39e40d39026203c7198841191500fe007800d1572160481b8019002e005441389e9007e15f49f6857713ca32645fc804518621cbc2b984070cba318444192b6807f160481b8c2b0032005c00a803f13361b944b78cd9107e0104aad892d006a32c45f380d3175a311437282551c660c9c192923519f61504217839d0fa5034e00c8017002a160401f899b0dca003455c896f0636439c18c8cd90082556c87a8c6318ce25c44968035043a088406989e51aaa4ed2069c06d29e6168422d87130b8a20ea01fc581206e005c00c8015104227a46318c5f002e006400a803f13ca003455c8581206e20844f48c631072319c036818d106a0b0449689710aee3ae428b8899138e36244648895127a1c2c01a8389250a10c47c989db0f5d00fe069803f01a601042c0801913160eec0db83d3043a439c7bf93b4836f0f5c020955b04aa160481b882513de32c415c89f1143a2f9c4f48c630032005c00a8971125a00d413782710612106420f8c8b10c620445fc8e330e7620d435c85411c3612fc31340d38032005400b898d0b0240dc41289f1143a279c5d589e918c6003455c872f0082556c0228971125a00d400782551fbe0ff41fd80d327da16ac64c8c31080e2fe44ec865d10720f2c8b740d393ce2eac12a8fdf07f60ff41918d27186a46e40a1403f81a600fa0a9c9e7175609544f78be70e7220441b9836f036e1bbc39e914f1a4e32c42a58115022e3bcc434916717c1034e37c800d00321ec43eb87990f2e141428c9426807f0104aad82550b0240dc41289ef17ce00341d086ed0e76262c1dd80410b0240dc00c8017002a00fc00783d321ce2fec7bf93b5048239647ac92b925320d741c38fff254648249f6404180821d8406940418b0240dc41289e918c620d40a98581206e209402093fb001a2ae4a818015002e00646c389f3110a279c5d589ef17ce27a4134804512e224b401a80650f561aec3d188951b120e845628aa109b60c947ce44db8dca272c471893d045e412c627896f064e21a421784310e761cdc30e82590a861f4a0a9c04127f6003455c8581206e006400b801512e224b401a83eb104a27a46338c63127a054c4f285771072400c6c38c5f106a16841dd83d521ce145c6658d8907e20fcc0ab889d233214ec8bd41538b0240dc02093fb09b64fb400b8019002a01140078c990b5631845fc8153256e197444144db89b6160481b882513d2318c02093fb001a0fac1f883f3159a34cc5fdc019002e00548738f7f0c1e05fc03883df1eb52b362c0903700824fec41289e71a4e27a449e8c63001a2ae42be8017003200540228971125a00d40328ac5154230d444e8d3321ce262c1dd83d507ae332c6c481571333188c2888834931716046c2903680830fd441f8415183a27a46318019002e005462f8c1d199e006400b80151a6a439ca818bfb0eaa2a843e789e718b6211c32e87c1186e0e846008bf9028e0104527898b159a543440b9446808330744f38c5b108e197466689e918c6319c6008bf9002e006400a804512e224b401a800f27da1dac2f0804113b217942c889e5157220d441c86790582266261bcc1d13ce316c1fa8f2d0eaa2a8260ec581104a40da600c581206e209400c8017002a37ac32e86690cc64fb44c5859102a52fee2c08c21206d2fa618e8cae93230dcc1ba8327064a381248cce9d0ce63b1a2c0c9190b0230da25bc4b7101e47d22c0c015002e006460e8c0127da264495b87692ab616043a88aa093231c2c4c893fb183a006400b80150c062fec9f68be910ca2fe469d8769002a005c00c8c1d0c062fec4c893fb007e556c53090eb21cd2fa63a88aa10dca005400b8019183a180c5fd93ed0ea22a84248899127f60fd413c8d4b2ab6439c12a8dbd17d24ad24c8c991186f1d7406949918ea22a8400a801700321c2c3728c370ed2264261bc7511542005400b8019183a30049f68491001a2ae42be803f04d212dc6de92b7136e298473e896e983b006400b8015125a00d44f2875d133611843a8876915420224aad86e5157215dc60e8d6b1766168468287a30f56) (ReplayFast.packedGroup 6 0x5547348c51038211ac368812b14c20cc423d91fd05a60d7a368c5890da23902235cc5106fa180c73481c108d650440954e4d86361b947264e6784aa45d272fc9091b1539663728255107227fc50289ad1c4e221487a8e3319f61094211854103c2450a729d2a7256931a63728a4f25f228341928327123a389c1ba8c6919f50d2e90b834a975f187c30e818508622eba71ec9af20b9304e18d822b11a2304a71ac603106534261e9831b1ce51b461be85f70d822e243688e68868734241a149c39a6a0f4c4e14ddb81fe48a261ecb6d212a2dca5c5cf511b8e197424393c68b330fd458c41778b1605dc3219507280d05de2cc801d012a05da3f5c37b17151b5e20580148bab0edc1e682a485fb0bf413241eb8ed238d42c48e3d0baa17dc2b988650eba07ac5768cb315f507ae12a85910e5e1fac2c985950ae607ac58c8b1105460fd41c78c390f824d0c5828fc71faa3024039946d0a0907ae39787eb0ae60c6c6ed86d70fb21fec0f58c3c8daf15cc39787eb0636376c2c986d709623864090868f0bc11b5e2b9872f0fd60c6c6ed85950d1651b436b8fd51b25376e12a872f28c225bc48d924529ad1b5e39787eb0b1216442c98ddb0bc212c42a380970aaa1b7c36b81ed0cb201d429594f69bb709540858ddb1b62388c5bd47eb8b261fac34680170962005409085e09c7b2d1459a8b0f15f20c6c1e990ad216d38d63b490a921c638d43a88afc9c6b162443287510eba2d2459c8b7507a611841158e2318ca2e04a3087d71c571a3442a4e23863608e2618ced31a6517566fb85d50b1216540fb85910ae6258c6188ae1168a2d7c6bccd3301ca3b4a618c1f712c630c456d8b4f1316397a618c1f712c630c45758d791a6530c60fb89631862198c94b8ade986307dc4b18c311c561d747114e2b92e625dc49b89ff0c3a4b0c5d184e10f422b243ae923692c72a8c5358a2d15aa2c345878b09160e2c643318963134626844bb8c6300260f5441c4e239b0216840a48ae29bef17bc5e4c76907023292503d0a3179222fa36acadf15b2303457145d58ae616542c885890daa281c42f8e212962360c2ea8d431bee2b945b18b49162631ac5934e218d3e2fca503ce210d3e281a6fbd2bd258627fc4fc89771cda37da710ca070d42480400a4e198b2a4ecc4174e058fda1fbc00a46d590be1d641c088330baa1b526fbcdf7169537ee3318f509bef2b9c5b291f11629379e27493a69bcb44b477b81d1080e199a6f0c8c10271377e2488e3d1af537766828b069317262c5a14dd796c215dc5a34dd595ee15dc57940679026203c2be8b3315ee2b7c0338b629b932bc457a8d7b15f936d62308c0e9b63247c5f38cb11236336437282551b7a08ac8ba84bd18892fa65aa8b1f16162bd45f48b569b272cdc5838b1b15e22fa459c482b96d22d845998af715be2c845a1882b16c535a65868577161135965278b0a9aaf2bfc578949115e9035606a808c9aab005433387e517fd35460e888568ae315c45a74d4f96ae19cc5b146dba3362d82030d2bd1222018436d49639c6e2c3a146c53b051a24044b180850cf23f026a2caff0f462bea685c4750e5905260a48ada995f2c2c7f48669001a2c62651ce291c65326e07d90d8992b4b6430e4693865e0cc404640f581ea0232348c6910d2531fe2ab866698fb16547bb4c7986fa4f5a349c6930029083e10783cd042e0cd619a808c8fb704e409d80af01d91f663ec87db002911664368459177131c619683b698730c8c8f18fde8fd30c6c3134483902e1e642a8879c87431fa461c4019865a00641d086ff103a16242ca85b90542041463c835c80330cb404b829f079a0ec41808aad00320d841ae882f221e2074241824505aa1c142f480751fba12a4282482f902e164c2c8851f8f321e7c28f85048907025c196910f103a177c12282d50e0a120c03a85051fb9006619683cd053e0ec45568409012603140c98105003216242f48fa718161a0c887937087430cb41d0835b06ba53ac1d883b7039231c400a43a1865a31e4a7582a106c2165440e8705011a57bc06283b3105e00540e883a1011d20be04a84150d3e3fd441785dc98f30ec41db8c4903922ab400a869f0fda3fd441785dd0bc2205c63ac54d0f3d31c60628193020a05fc2f4869526e916562ca85930119317e42a88571e36074400a4c598a4e16f262ac0fd034616ea628c60306fa03fc0a8425d935a25dc469825d182931261db83b1039210524b0cf190d6205842988960986f42948004c31961a2d7c8238ade9857102c2048014983b1a8400a4c01897a16a25fdcd6b185d2fe63318e6281ef03dc0464be1863638d25eecedb17ba0232566cd3117022c0c8308b2c957334ac4bb895f0bb257ea554ced31069004e2bb806d0b42458c07180db0025165e2cb8c7e8b730a8481042938df20a4c3d88d510a8a1e5c3cc8015288616e42cc8bdd03424522200c7cf08022112550d1931069279637790428fd7218c99d425f802a097c9d987eb060527669b693e8938f040432885ba933700541308f5685ab0b54122498d90364ab24c5c663168923fe6ee806c894b16642cb808c8123178c2ee84a50c29023e0e88f08811b0234048808f0029099e13388fe8fc305b432047df8fc21f7c00a497195da095479542b5972e426c5dc42099252263c4ff83950726))))) (q (q (q (ReplayFast.packedGroup 6 0x3edc7dc8de91a62273432e8591192212ac27e4ce39f5a3dbc0d3882513e622144f88a1d13ce316c7cf8a8103c63e847db8fb907ea338ca818429108a0b8c7c14fb78fba2f7a7d6c82513ce316c4f4893d18c634ec7dc800d139a197c2be8d87109620e430f8f59065a102c1dd927a9e6b00247af4de98cc6279c4f88ccf18b6287479a907d1f3e3de46f44fab8aee3aea7d0cb290f462c927cfc7ab0f4e2dda7cdc65d002a1a7c4238fb89f2f1a2c34780149bd30bbc7c14c5d904a317495245cb8afa37a42e54f958d321a5400a4f6396ea1e8c5be4f5b90be0012729c97711a60c940094345903e1da46a28b7504aa0d12305c3f51ca50d16470860b16ea2afc5248a8716ee3d6c4878f6306fe0df4a6d8d451eb2041c0438345295a276c10f80d71f7215cc00689cd1bae15f48258b55074e16f42dd81810a4e462432b8f8f8d1a3a927adc8e11eb63d8e47087691f293d6e4db891b16ea51841bf837d28d63d643e089c122464ad2305cb7528c22ddc3d387a9157e2a1c30485f70c06182c7c08f6f1ebe02247ae8f8f0aea12444e68f5b1ec634a44c089850166319c49e8be71c1218745d7877504061cfa7cac8e11f2a02246eb8b7528c2351412a94ad1f72217c41986090bee182c7fd8f6f1bbe3d727cac7511c6a217c3b494ad1f713e4e00286a09f1f19a47fd800d1f711aae19286aa9f033e045b54f839f062ddc3d6859e9f071ea43d182c89f031e8c5b74f7f8f461eb45638ed116f9081633e82049edf2d643d18b549ec7257c625890308c224e47ad4f5f96961e8c5a34f5d96761e8c59b4f5b9ff6297a7acd28116213d2e57387a315c53d16348885a9e5327fc4fc8ccf18b620944238b670cc62dc20e3cf29038e006a794c0cb038e0072791c5e5095a176a552c6b10d6614545524f1f816a44f268ac52708fd24be68a87cd125d3c363a78020991f20846478f7c9e170c6c9454f098f9a311a783c67907f2211a6f2c7cf25da30a267accf51bc93bee10e83428d431d443504e038d4e02326f0c4511bc2163423f80730a4247226f0c047138e16ec8e480d70ab6414409b410f8c063bba060c10f01b61694060813694af2f544088e328d431d7435048878df60232350c7691bc22b5c52b888716462bbc3508b271c062c7c3b384b71635380e430868d19323fcc9e34de194ae221c5918b2515de0b446f0488795de295c3508b2510be221c3018d4b1bc33424582488794ae003459086a10ece2c6c5778b2715ae078c0238887163e16242f48de10cba1acc4d188c1027204ec08580d70ef616f26f0cd431816212c0858de113fd221e32f888721e5295e3b48a5716462bbc3b38b27164a1a842fd8f07163e2cb43728b1b092236f44de89391cca2c842c59187082e1914b214a579e0e2c9452b8b1b0eda2bbc7018b2704aa2c7c596866914622a9c48e8e2729da3bec9d78119022e3bcc67d4a579e0e2c7c5968669164e2c943728a31154e12445e18a571c072cb47838e03163d3c1e3b48aef0d422c9c59282551e0e19749e38c0b090e042c67d89bf1246273c1ba4f07964e095435085e90b122cb45928efb0216177c2438cfb17ce283c6984efb964e095459689cf195726546984c7b86ea413469846a1964e022459086a1165a2c9458e85770dca28c45538a6f1df620d480192030f5622545dc8721141a469c6988d4d0cf231ea350c767164a02245908b1d10be2c6c2308577164e35ac2d087a10f4625cc5948d27126e350c3eb865d10ae187465584e11dba1a82399c8110e660dca519c225146646fa77fc68d0bb506b63368661035a2cb25cec54305c622720d4ca310aee168c41c818d0b4220d428b8aa705823624464861f016205840d486b31346333ca6085770b421d9c58d84610eba2c924a0c46712821582041c5770c3e18745ce8161010613ba77dcb1d0aee27fc4bb85a108c24712350c69f0d424d8a770c0d701a93b6e41289e918c6545c7434ed3a0060fec6c48e11251a2112768d09b2ca13b3e3378a2b0d650026633800900d93b2e19080df068d28ce407881314653b1634888589d7f426438b8715044a11621e0c32310e221b4450943707813af62fe85bb218203ca756c4870cba3a92755c4bb0b413a6e07c881c9d1f1b946ef4baf804e2eba1e3c3c720b5281e0718a06934b20fc4d24c518b8631422e2c0270b890d36334834c85f73b8c17d4d2f8b2634ba365c6ed0d9519ae2c9866a8d7b05d435e4def8b2a514210dc32f04350b4e2c582d28fd70cbc3f547af8faa1eba2c7ce8f066905fe3f38dee81f316340bf408d81f202320b7c16f011905d60ba808c81df03bc04640f381e60232078c0f1011905ee0bd808c819b033404640c9819202320bfc58f01190316062808c815b02b4046401d803a05fa093c01d024d006e00d817e824b006c0924e7d8f62120a739c5e10bbe1a8434f8e189cdb15dc22e8eb883370cd466f4191833606442dc4e6981ae01b2697cfd90bb5003e0078d2f0b01033e0678126997703f4301814c98a33afc2e68d7b022a2b6210dc23b04352a16430885910ae1fbc3484a61950a3e9c046417182e20232235c57519850cd6199833482a727bc4f3815317ce2eac69390c71b7a04644078811226242ac7bd88a0866319cc65d8a4e84671bb44ed823285a703f432685ba825703fc1be860300aa) (ReplayFast.packedGroup 6 0x319c14b8c3728c23e7c0f18ec91106157432e86651f06269c1738eab0b123d7a14bc07f068a238461b94611f3e15cc35a8297104227a44f789f118c62f9c66a8a1d0d9e3ee400689cd0aee3d7c2f285eb1f023d2c76488830cc2078c41c865d0cca0f5c1738f83134f1cec17687368eeb0fe44f146b580fe0d144708c3728c2357c7b788210afa27a44f789e7139a318c6ae8be718b6003435a8e571a423ee44e08f091e661eb48018ed08d9f0d14470807f104e27cc44289e71756316c4f78be7102630dca308f9f07ea3c246cb928b2492540c35d859e886730dc03f834511c2518441489ef17ce3c2472b89f3110a27c466a89e718b627a46af8f9f158e2ddc5dc8ed11bca241c1fc81d7108e10cc2144297902601fc1a288e1186e51846af882713d227bc4f38d8517ce316c5d583d71cae0a5c4e6800d1f72365c497928b1efe2dda14bc34511c236141e98f59104e27a4631884b065a204c2bb8f5f0d9e0f4c7ac83bb068a238441389ef196230dc8fe80ff06f20d846a2821d052e322a367c07f28c230dc1a288e1104e27bc5f38e5713d2318c4258d8507ae0b044f88a1d13ce2eac62d8d5f1f3e3d2c3678fb90eea3e0443193868eeb204c2b981e30d66029432e86611b12177408591ce8d9f16142c188131b2e49144979283158e2f921a2c9a71ede0d142f487690ee90d1663789cd134e3dbc61b87691a8a1dd42c4834510262a3c1eb92591f72003c350906107da056c86e4345934e3dbc1a28c371a8a09547a5807f28c2321c60c83d703ba1b3c0078fb907ea01ba547c775068a3d2c6a2804700fe31bc4e689a71ede30dca3088130b0616145478fb9001e1a841f6824302ca121c7c78f80951f30dc6a2825500fe3e7ca5692450f46247c5478ac7196232ae7908270990f30dc6a28255068a3d2c63789cd134e3dbc03f94611f3e30645bb87ad0d9e003c7dc838f07ea1f3c3e6859f0cf2044465546cf8d421b3c61c4c198eea01fc6a28c6f139a269c7b78c3728c2357c3d18a87157e52b47dc800f0d42544483083c30646090c48e8ead1aa5003e42f8cd71c42003a3bac3451e9635140238c3718de273403f94611abe3e7c7af8577140e30645bb8a87157e1ea41d38d891226114c3ba933d136d1dd663789cd1ebe30dc6af8577068a3d2c7cf8d45008e281c60c8abf00fe51845438b770f52394c4c78dbd1c66411424787751f0618740da86229227244c6254c198f461eb42308d05151e2b1c6c489138b420c94193897910d23574643434598de27344d38f6f097201fc1a285f712263d643b48d4b0256217c4328f5f1f7236d47c04913986e01fc1a289a71ede17dca308de908a211843898f5f010e16243b485bd1226351406b8cb1183212f47334de987a601fc1a2946118ca08ac6f44c6f8f4201fc0448ef11f0200347dc8c371dbe36ec6af8f9f07ea31bc796884512662a3c56387cf0d7623e2778c0c7082d3b7e5068c6f8ed200347dc83f51c4e247461b89a71ede01fc04485e90b2251846a282551b7a31bc1ba49a7897230dc03f946109223bc44e6800d1f720fd44d38a0d1c4e3b7a4d3c00d1f7201fc044858b1a76211c7c0865d082e19144d34ef1986e124403f94610afa3bc47c088650ed235146de84b7136e3d2c4b7831b10ee3d6279ac3f5149d3bc661b849100fe518486f898517ce3b7e6de8de98ed235120d5c65f13d2279c4f88c631a4e287441c82c10355307634f8c1c835724f42be85cd1de21acc052896f0c3e06ac05c8d89071a502a6e3c7a91ea23cb48de8dc69ae701fca308c371cae357c7cf8f831efe41145bb4ce3a6da4b1a61bcf6300ff01fc3a888e080ff053c03f8fb90fba3e04a9f8c1f90c623ae78d869110a901fe03f88e7aa06209203fcc1f00fd04c6186842880ff0fd47cf8ccd00fe01e403d8f8280ff0fd4412807f13e6221435d407f9f3e053c6af8bb912d235cc46b8d8913262324698865d07ea33344228f81104a27a44f789e713e624f46ae8bab110a239c040807f24920bb4171881306460c9c1928375085221a40b0810b03ca04c408a8f6f0cfe2e7c3118f5d08621322473c82513e622144f38bab13de3574698865d07ea33340a78f810e5e357c7cf8f831e6619e451581b925163dbc4e6842906ea0c9c192859111ce2e847ae48e7807636245dc88e710d225a412d8d7304da131c21784c8829f3e7c41289e718b62eaca9f8ce3029e3ee41fa8d3b1bd23de46989503108a33347b789cd0cba3e0c2c882db05da00541ba84ad1dbd053ea9f8389104a27c450e89e71a4e27a449e8c631f3e00344e68839014a0b041eb88eb1ede197c2be8a4b0d66187c0a78c3691d7003441289e918c6273441c83d72a7e338c3ef89f3110a3e7c475865d0cc2199442e8f8307d63cd40f1842906121d546a24f359f3e00344e688eb0cca20944f48c6310720f5c3308f8300fe54fc67187df0776361c7ac832d0cba3e2c867885d07d621544f88a1d014a279c5d58f4b0eaa1d4c4038d451f0a09448a583752822053c79a48ebaa7e00344e68d871eb20cb441289e918c620e41eb83bb19c61f7c4f88a1d13ce2eac62d893d1f3e1ac4359855b03b6106c7d080151f3614bc25685591f0613843aa861d1a8a204c4754fa19f3e0b6c1e68f8302ae14c43104ce39f5a3dbc6718f4b0242025441289e718b6)) (q (ReplayFast.packedGroup 6 0x2a2c0fd8afd00c2304ca308d430cba0822137c15f0dca1d9c430804911d61a841378b070ed22bb41218daf090e12442b98eff161509be3b4815f0ece2184024883303f61d44475800d0d5e0e0415b826f0d1a07ac32a8c971a860fac0858ed712360dc215bc00d10c223ac3508345009220cc2b985770afa0adc3468655192e176c64e83eb027e34642de82ab1baa36c4597434596662bdc6d89060856f2cc4afe8db115e909be37286a117d2234c455896f11a2364c4948bdb19622f9c48d890d09222fb46918dcf11ca395c20c8c1b134e089411683ed2542346c0ad9015177211547fe843a83f7218447592bc82bf057c2e68c1f0fc626d20afd5110d4209bca6d8b11020e00345b08a49150e2afc02488610d5e360c3a88769025a2dd457d877f12362474631890f124e27944998087079e47ac68d81fb202a056c0ae815f10da21c441d88d711fa1e9c0f2828f06121082137c2b707d62184024883306f62bec1688ae3001a1d443b38b75166e095425b8b55001e09bc34686a11bae350c19181af16ed0ade430885924021a42024c7510bde012435a860915ba17ec5a0800d16a21814598834507d620fc4ee86af0ef21a845ab8a7b147a2acc6828c2f0eca2bd40238255256230e448d891f0de2319c658801304e20adc13940498d6a0d141f585ef0bf6181430480490a7a246c4c08765107e27743678af115a63ac457e46cf93d61a8229ec927009217bc35a86a1068a0fac41f85fb13ba181430483230a7a2ce45a48ae512de1b3c5be86f30dea1b5c3b28afc8daf04540068b63158629345458323008e2f644908cd5127204dc840924b01b60f0c1e046cf8bf617bc35a86a1064620fc4ee896f0dc601241a287b10d9d14f602486b50d420d1441f85ef0bf6277430286090dae0c8c4b786ed0a7a384c57346d78f621be4367d4bd0d22350a024c5ef0d6a1a8441f85fb13ba18143048049166e2dd457184911c263682024c6af0bde17ec30486050d6a1a8436b80490dca20fc4ee83230d9e212c76b4049907e277448d8951130226dc628865d1a8614f40248dc515b101268b48c510dca12442e789a710fa31040dc88a10ac6223424883230466368402446d78d4220fc4ee800d16722d24230832318961b5ca3089811097350c32e8c508daf275c5a446cf93021ad4350883f0bde17ec4ee82a88d6b0d14430840908161a445f98014868b17341a2453d96763ac4573436b88c21e8ca1289af1f610d161a28a850c0a182429e836b16fa2cec5738769096e2bfa1b5c6a10d6a0c8c29e85ef0bf618241a286a1107e27741e1892d07da246c631892712de0dac41d46b5868a17bc2fd86050c122184376883f13ba1ad436783230d411b3e39789031272314432e885b0f821da45f68af08d6b1a8441f89dd0dda36ba1a2ca85107e17bc2fd89dd0c0a1abc5988b4116b214f45ab86ed068a173435087651b5e2bd22e6c86119ae3b1229ec8611b463b121a2c34517f5123e1dd8c4888cf1f8c14bc6d710b109be2fd87670ea221940078c990d1a32749e384b114d210440e086550ff61b7a03fcb3715e235f45834017802e3d7403f876711c101fe00b8c3700fe51846af8f9f052e3ee400689cd11ce123c6a2882313d227bc631893d19622f9c72b86cf04de3d7c2bb8839196a3ae46bb896f0582362403188c91396251494284310b8a119c0fe914f0f4648d429e87d284df005c7ae826f0d6a3e042fc82971f72218c096807f091e208c4f38d2713de2f9c65889e918c63514473800d139a207c61b94611f3e3614699884b07763d6419693871ede30d40898f83246a08749da41138afa19d408985cc84df239c367807f28c230dc41189ef17ce395c4f482971f7200344e68d5f1e9600241378f5e8d9f3e7c03c807b00fa3e0a137c82313d2318c137922c867f1b3c215426f81fe0a5c7dc833f1f02218c00b8f5d0ade01fc247882313de2f9c65889e918c6351461b94610f42361442583bb065a0d8410e8e3304aa1f0413786cf860a203219fc07f104627a463182971f7200344e680171eba51846af8f9f0d5e06ac6998d8510963dbc2d58f5907760cb419f8fff28220f3429381970cad0cfe60e9007067e005235ac2971f7200344e688830cca0a5c7dc800d139a239c00b8d5f1f3e078c44188250cc227c44f98f83143a221403d86b905764592247c0170ed63d72219c3791bb50a5e40f80171eba30dc03f9461104a27a44f789e718c62f9c62d80210ed624bc4e68d451e0e400c6b94131945604c200bc0171f720a5c03f834511c220844f489e7199e319c62d848f07f2211469a884713823d6433c866f139a3e042198f4b20ca2f5c7af4433802e01fc7dc89e718b6123c1fc884513821eb461b8f2d2a0610ca247cc37002e3ee44f38c5b25ce01fca3089ef17ce3c244f48c631f3e400c7c14017852e01fc1a288e1186e518400b8f6f05cf208424889ef13ce2f9c69382811d5d005e1738f8110c601fc1a288e1186e51847cf868d105227bc5f38855002e38843e080152a061cdc39c81a7091e09647c142e7801a273414b84b900fe0d144708c3728c2357c7cf8b911042361c18c89e913de27c40d58f5918c62f9c50e8f6f1072395c05283d705ce3d2c0048f5f1ffe504454e855d8a4e4c1a173c34511c201fc41089f1143a33544f78be713d2) (ReplayFast.packedGroup 6 0x177c0e79373174d0d560618b0315d616242f48b3f008e0d145b9848706aa16f406b81e30276230c3a8905e86ab121c5b98b3f15d6114429384c51e1e256406b88c7197d030e06182d18b1217a49e385df039e0b42061c48706aa17a43a8918901850d565bd83450ea22e0473b89df136e4b7463180191b222e121a2cb030ece2cfc43288e50ea217ec5c084bd02562bac2da85890eba20cc4e38b7b0dca21f41808487068a39dc1218355136e1a8400c88fd802e37c243ec56d10f912f63b38b3f16061d445c08b190eba2dec11584bd16ba124473b89b7121e021a25ecb1911ca16243a88b810eba2dec3728b0304561d9c59f85fb07a6393463288f1136e399c25e8e7691cb1d444728b19011215c45c0876716061d745bd805304561b947188c4491cb2d3c0448571170221943b38b3f16062b3c52c8a9711ca39043ae8aeb16f6014c02386e51ad6281c475c9130f56447a472cb4f011215c43b38b3f17022d74248875d00a638e473b48878ea216d45c046f181e616ea2dacb5d0b6a2d7408a849104aa36848fb89891022248c378487d8c9e4722430c1c90035212e1968a6105422f042dc45518f321e742a885048d5b025c04986ac8fe320fc5898b0b161a16645768a4f1c5a2f5237acf6b0ef500b6016911c8d6b2d4c5af8b0f0d6a2b82379c08d06b91bc66ce8b5c8daf16242f48f0f0aba16f2032c65f00c91b3e7998c3f25d11b1e380870301191ad62be831b25f5181608a85f282ab0df430181551bb517362f785932646177c3478a688a7b03d406a44e387b245548e544c793b6315a21dcf07113a4a348ce441985ca090465c85bd06ba11d434942e586be0b941b14413843a3112172c8190d8e1a4a148c6fd110d053e19a881c825f215442b84091839043657680c7162e053c589825515aa2a8c5168a6b104e27a44f789e713e62f9c62d8bab110a4184582810d161a003458c8599083206dc97393432a060c2c1ba87c11a62044432e82b505262c42086c9e71a4e2eac58b8255154628b40868b0b022a15f470b8113132104364f38c5b162e043432e843b1a622c62086cb1713de2f9c4f38bab05220444086810b13e622144f48c6704aa2a8c5168a6b05ca540c1b78811064a1cec71984870a8204bc58485890bc504be185806d08ae04bc50b42e587d6166442e87c129463a6458a429184aa0dd41b983eb0b32204421d8f551c65053e0638b1715aa2bb45518a2d14d60a44209882513d2279c4f98c6718c624f462d888505ca2c2c0a78b190b324ebc65a8d3113763c1c66695030616197458784c702160dc41ba8813064e094444b8b97119e2ee4436816109c6188a263caa3145a29ac5cf8b0700263214584414f818e2c5c41289e918c64b0c56a80c7162e0a445768413104a0b94585843b13e622144f48c6318ce131c085814e898f1b2456a8aed154628b4535853d162a1f9c37f941f17be0fac00a89ed06160e8419a8261153a131a29ec6c915da2a8c5168a6b0fba21745ef83eb002a0c2c256853d0bc609842c484c783ee1d4c5848013160d053e58b82e5161610ec36489e918c6131c58a814f06ea092c29e8fb7002914f63f884ad0e8e1bdc6c88b10898f1b243f386ff283e2f7c1f5801506ea092c1d0443b8cba1a344418b0e829f0fac3ee8b1710ba1a345878749029e20d2172c9e71a4e04542be8e171d0a3a8c089924b1d3a121c32e8b0f16320b941f58a5a85cb371408a89f3110a27a444f8aa3145a29ac5ec83752a060c2c408824b04a22b140428b97162a24045dc8de705ca1e9c3c244218d220a5a209c0c719122c5a148c0c7162e2bb4586829119122b5408a8b17001a2c6420c8599154628b45358f61275e0dd4409832705da20944f38c5b1a4e330c7998b9710da46c44a98b0685232c2c0638b1715da2c340068b190832166456a84130dfe3d2484f83190f822a8c5168a6b008e20a44f789e713e632c46ae8bab110a49147bd928327ea092c3a384870956131c26283350a6e144c5828b9705221a92209cb17161a003458c872f15da2a8c5168a6b162a1f2c3e48753160e011c41489ef13ce27c44f98cb11aba316c66a8885108e4fd48ca928d10f6229c4a681e3209204ec212855f24c9031e3a8875d018e02246b48b0d16122bb4589825507022b545888767160e011c25b8461161624fc11084210bde2c3c60785a1163225f4007888508251086044883310ca217c4b140c78ece2bb41c08b1304aa2b5458384b7161617a4061877b1066042c3ff886510be031c5878b190b322c344ca89ba883320fc1e7c59918410dee77790671bdd0d162c485ef23150c062c485ef2646177c34782d1a6e629a423f85bc859f4b7400c42cb833e0ed215bc2cb076901263ae804882bf12dc573404982be012443082b710b20c043f187fb059e005215bc15f04131f94348415f90c238ac0af41fb94d212c20afc76703f62184024883306f60b44475815f001a08243a886a1064600345b18b5715ca15f46e2891b1c2a39ec76b42098d420c8c37283ed04122bdc5698af504df15f497d420987860fb4372872f064609549598daf1236247c0338cd9124e32c45a88b31156629ec56e8dcf072a160c2c2804702b632aa0fdc75110c209bc0fd8e2b16ad07ee3b4800d0ea209bc5b1857d10c223ac3508b13077a0fb40af8ac3149a))) (q (q (ReplayFast.packedGroup 6 0x19cc24b94b309de2a8430e87ad1276280c70849ed84aa36a24f5cb0b1c462bd211ccb071c462bc2083cb11020e08e457d49e39626342457e49df935a31124c1c98316f1275e9fc89ae937f2b2428e85b4935f20349ff831693072dfc37284db89b62dfa4bfc803060525f602b80370922054c413474fa6da45b22aec8570772072c63f44db965636bc58044c586462caa159d5e31701071e5c38b2b16fe2de43728d248353316c5d58acc816f1e7c2a7851e80fb071c2ef403d80ae00dc4938323174a3ebc1ff902524924a2c2a18ff9010a02ec05b890112de3cec1cd82b3214d00ee5908b1d03522c8a01cc7a109c21e6a01bc037135e2a4c4c184db14d61314541803b00720dcc03e8a6301fe0dd41fa8a97001a29fc18c897d151600f453d85ab1ffe02643698a9d0ea61572262c9af1526322401d803906ea21ac1fa8a6f01422a5a01ec57d135e25fa01bc03d006e2a5c01d803913ce2eac6d2403d935e435a01bca77135e2a4c4be8a8b007600dc01c800d14fe15dc01e8a67098a29ac3a78a73104e324c4f489e7043a319c6318bab0b42168c1b9845108c2035c18c8a870dee1cb41b087a11b591d3e4be8a8b0e9e29dc4d78a93007a299c0068a7f0aee00ec01b882313d2324c63385a10e2637ca4c1c9af19122a4a3a7c74d150d13164d78982807b25f4545875b14ee003453f8577006e00f4539874f0b4213144bc474f92fa2a2c230874f150d13166ae84c4935f25f43a88a8a92fb26bc4be86e50eba2a1a4dac85710aa52f460e497d9cae26fc491897d14f626bc01d803906e60dd419186a107ea003c54b407d806e00e40f1807c935f2a4c01d8039104627bc4f38be717564e2c72b49918bce44924c1ca931912136a4bfd169127227c486b497d92fe29fc2be803b0072285401e897d1526260c2e98981130a318c49e8be719f61cec3768057106a20e430e861f058214440c392ba930719cc32f80c300922a0a4bec97f14fe15f44be497f92fe2a4c4c18a83001a2a5c01e80390cd23cda4c1c97f152600e401e899114e6260c9ec8a76932300ec01c803d104227bc4f38be71a4e1cec4078eae930725fc549803b007a45847958a8692ff1cbc4c18089152a035c322858b12fe588c53584db1942476a4bfc089152a035c01d8037007200f45319291026e204c4bf88bc9307003454b8a831306003454b8a830cd200e401e85d092fb33bc8b4482d864a20b21b3c0571a4e41c408b8c5b08d6211c1778367230921ce252817101a9167e6578b0e88430a8414c817502d613e403b42c981263122139cba504fe282a09dc85910aa102c3f18d54809b04541b98375102606ec6ff402580ae009489f804c813f015c0128037177501661fa85f280af016456580570ed22a7a02cc825013e016455d409f97ea027a050c863183e3c6c3f18420813f028404f84291fae0fac1fa8aa7159e218c78d8ec4814b0a442df40a384fe315a04ec16f00ed01f6678813880b701e402d407b8a563a7c72340799ae208d407c405b81fe35c411e93e280af015c5658873027501664f88a1d0149015e0518aa300f201ec02c807d00ae016c04e8e8b04e63c9cabd83bb07860fac553832d07ea2b3c007804910be216442b8f0518fd09ce49988f3027701e403d805900fa015c02d809d2a423a2a051c3d324363c9a04ec749013a2a8c02c807d00b601ec02b80790146167c09d82c8813b09cc04e832d154e028404f83ed17ea10a24b1c46d0b6d02763a88acb013a08744b1433d8216035204ec05900fa016c03d805700f2028c2cf809d154604ec3a48abe827708aca3c8cf721110276139897d104627a44f889f318ce335444280d7013a027c09d8a9b2af603fc557806d067925f641289f3110a47e4793433d87ea0cf24b1c823185a4222051c0a304e71d4456540a38142027441389ef19623574139824b0dfe027405187d50ea61d1c87e8aaa92b3453c1278cfb0a82126a011c0230d65253614c83b688d31c14281833b2b3211a24a2c839106a0f5c3d58898927f0dfc07f91fd0d8209dc2de8c5515a1030e3b480c29243310c41349138196178a475c7d90f3123963728b54918f2a4c52a8b9a91871be45de48879d4211fa13fcc6304fd196603a80710cb112860bd83b6868b1a4c40e405181f2179ca0891370b7a2a24028808d00ee12841a2487d8cca3c423f0c879112a233c438843125091bd625281a3033e1f8428180d48ddf19140bc86891a811b4607985bc8b6b007c38385508ae31e9c6e344df8db62b8c7078b54897b53b43e783f71b4d0d2e11583d31a6635f41a189ff0f5a0c8418f891106964b22061c76701850d1629184de81872cfc581834515d6030c443434596060d140958b191a1242421aac47503350d1609680c3167e0d145b98751169e2d745678a59152e2e040448b6921e600244c040c38ea2030a113c6ff2b09030e02a80c3044e2d3c3688b031702095458c831b0d9a34cc06b89ff0132247437a42278eba0d5210fc6cd1a660f4c18d834301ce27fc10f822712ee244446991630dde46a21aacb0316f6167459f80c30ea22e0404486e516d215c47898f15163225dc1be89ff10720eec1f340c381862c0c5758b4f167e011c3a88b81011215c4503875d169e2cfc5678a59152e2dec02988910dca23aa061c75d0b1217a40618355278e) (ReplayFast.packedGroup 6 0x1a8236bc6d7184b2c343ae8b610ed2342457b46d78ece030c47c8b430ea22d8c5e08b650ed21b5c0958ade97831da457b875d26122d8236bc32d0eba030c3a888f916861abc7d38bc1029e1a9c0468ee30dae2d425e0c5730b12449c07c8b5117c630fc61048f991f22d443578fe101861d745b08a410ea22d8c5598d3091f3030c3ae8b610ed22bdc52083f51c462c343a88b630dca313425e838f29661f0c3e68bc116ca23e41dd83c307ae283450586a1112a25dc48e8033003222c45ea93af173e04b40748c248ee74b4c3b98f0e9a8b0f5c5374d258ea22d8a68dd3691089340e5378a9a8c5f0fd43174cd799be2d92233c6a119ae119c42a4cf790d23192678cb5104aa12dc6ef8adf0c06257a676c687066932fe75b86a6985f204c60b8d27185d1dee49e89808ee71dcc3bd4cb99f5e41348124cb3865a302496e92608c6b09545ea924507d618d40614caf865a0a8474d4cab8786286a650c76700aa0552426c84d09dd325e07c85be99271a7c80346f584aa1bd2648c5892265322644e9056952301d45484c8786f2504a531c08d0b75296e5318b0a8f4b2b845a981150f49054607f83790c02013c805939b02a1238640d8078909b257453947bb81fe0de411f82e48e572b940328b628deb26ec71692448ddf040414887bb00ed1af640b93bf01f118ae07e81a4870718042e042d78df61bf4078410394b229343e18a5081a34b741e640218b16024c0bc8021003e0b5c068832d0c1e0744321844d10390346049817905ae0e0c081800d0dde034406187690ea2296a081c58b1f2a040c9e3438385ae03440bc80930b160e0c7ca8103001a324408584fd162e261c76a42d78042162c12385030e0a441c9ce82992b320b5c91c4383801a1bbc068838309fb35d415b4383970e310c470898711ea117a0a2c145027e16f215bc0171069008619a82b70706162c40e86ff00410ade0bc82b7109a003419a91d707060a6416483dd07761bbc0e6858b0186104488780d501ae20e44fc8c5b128a1b3469d8b0e856f0e0c19a858b03a2073c31582b7220d0e0e2c58335012a13f40e8817907723f2c35e41779b7e2de2068c58b0eba03440bb82ac856f05e41d991d709f61b1437a807682ef05dc3d88bb506760a649ce417788ea1bec00f875d01a205e4049860f065a05dc15b884c82ef3c340bb42b7803e024c2c5939d054a16fc8209238855b11240cd86bc82ef28dc39682d7056d0346010858b03a205e442680d1055a3c342de8d41190e07340e186ef02ee1d34395874d0c2505de64886d309560cd2068c17903a235044268c870b6200843a681771e1a01541c180d082ef162c0bc8d410b6219348338eef033605da643c64b0e3e090496f8f0d1c9d3216252817b0c8131be39492dd053205ec6384c69898a2342632c7a90f4e29aa621cb7116b6579432f800d16cd086e00a816705f2086a61cd2790bb930de901900314d530be14085ce985b00244c04c2196c635ec599492d925a2d5a21cc43910ea233a60fc3d10e45306e585857d161930667b48b4891cb23945ab4a57982e2eac52b48a59a6a24744524c1390d229aa607c3f5022a2f442f98b0c97f700245054a0f936e2f9c6318a0f20063c1c5fac89d14d52fce5f98b0b161a0cc45844bf392be32ca5f6c9e316e926f65858b0d1cca2c1a033c6e504aa019c2488dbd136e26f466c89391a06368456f83f5097a2ef24a2c6cd161520b637292f8806f00dc4164367806e0d9a02bc0571289231e02b88c697d3015c95d47e1806e015c3f0457180ae15c25f2c03700ae3f3a552c03700ae2a9221dc03700ae10ea1a5c057006e0d2a10fc03700ae087a1e0c03700ae0f025ecc057006e3afa5cec057006e2e725ebc057006e3b425d7c03700ae2eba5e0c057006e39620a9c03700ae054a004c03700ae00225dec05718d12eee01b80571da50a3601b80570519116602b803708b12ee602b803721891d0601b80570e810ad601b80570569004e01b80570025171601b80570b892e7e01b805724191a9601b80570d490e7601b805707392e6e02b93f285bf00dc02b82de874f015c1d34b97806e372a568c037203923e601b805711f11c8601b87208693015c01b8348959f00dc02b8ea6959b00dc02b958c914f015c01b88a6959700dc02b8e10958f015c01b95248ac7015c01b85629587015c01b8d58957f015c01b9436957700dc9194ab7806e015c9464ab380ae4cca557c03720952aae02b803724412a9e01b9140954700dc02b8f20953f015c01b923e953700dc6fa4a9780ae00dc8ae4a9580ae00dc8e74a9380ae33b2547c0571de52a2e02b91bc950f00dc8494a85806e413a1e3c057006e0f1a541c03700ae420a22bc03700ae115a53fc03700ae3fe243ac03710e921b601b886c94f7015c01b8d5294ef00dc02b903290e300dc4384869806e21a2539c03700ae2e5a450c03700ae228244ec057006e227243dc03700ae21ea44bc03700ae225a042c03700ae021243cc05710f1226602b889880c7015c031489580ae2252537c057177129ae02b8d889127015c01b889294cf015c5f24a639dc62b5252dc017106a27ac4fc8c5b1a62519c3348cda942f0fac1dd8e46942b38a4816402d80ae00dc6968673108e3d441778f0710f6259450a8d29223a00b44c0845b156d285602b80370dca)) (q (ReplayFast.packedGroup 6 0xc6c5268031025a1d5c00680050ece1d9459c8afd1862172c1e9805d0012037c2448343134240e45dc4437915608041878757001a001421b84910b9510de018870b025a1d5c00680050aee1d9c51a831b1a6600244ff8981134225dc21b48ab840204b43a88757001a00140188499962628b424c8767160d126661690f284030c3c0188499040247445854201893208043ab44998ea21d5c00680050aee2b9456a831b093234dc57144998eca2b545128add0ea22b941878757001a00142bb803115a612643ae8ae289330c6c27986e524ee08ac4b788ab102a2344625849911e226044db8bdb122e25cc23183151d96463454f4437886e234a56cc3c30d41281e65a86a0886f447465e843724e127de472911d197a49c48618e89086d1d5e3ae875691f302c40c281608eaf00c43ab89f7140e23e24fbc9f71376030a4fbca0713ee0012503c59d095127de0618a0b18c60adc3b88839106a0b0449e85770cc6187430f8511030e281c87889f70d41281e5248be893ef16740618a0b18c6198c30b88390776284450e8a0d12ee3c541e98e37160e2b643b48192933b282c6318839141a0e241c69449222e55720c9c37d03251d5e01887570186167404480050cc626266988923941a282c5088977143a30cc393c6b303c600222fbcc73056d00c63b3859d00622c3c2fb89f715c118d661880048403003410045f780622c3c59a859d140e003400285770bee2d4c4ce87490eca2db43938af90922262418d8233124618d45b7499d80622c3c50385f707a62cd45b58c8916da1d645b58b0f15f22cd418d90ad215117de42f87510bee2db4917800f0d42267416e4a078186281c2fb803103d6497c5874a0780622c3c2ce8b530952001446cc3f511b127de25482019af20012018c75d067216743a8808916da001401880c316d62cd437294b30aee16741008a4513ee35ac5d98d0512e625dc3d681fd18b627fc8d38f07200630dc5cd84bd113900c659a8b6b191215dc2ce8201148a217c3b48af91c822b844fb80471ad625e450387ab0f5a3574031803099132d4c1878bc68e4f0c3c39346d595b62b8c37286d483eb06640fa4c8188c6382246dc8db03c931be6468c8891b7225c46d4c3b80c625b2612cd8d19a221aa213c2f7084d2e3642f8cac92ab1624a0095848b1f1bec2c98f76837b0cbc0de430f8b1e0c3c42f8fe091bb156c296459f81be039c609458f8ed2163c350800d018625543a8960728cd163e00680c30b1e1d44a33458f801a030c1fa84a90b1e23747968a0b17fa1d74a2c458f8b16008432e93d10fb2443c03a87b528ea163c637817b0b3e475c69983eb13fe24746cd86cd02163b824e6c89d18c9267613f891a8c3349a43fe89ff0c32234a4cbd46124d512865b684a116ad255657c84a115e923765b78b59094319a432f80c3001a0012187c8dd01860c3c3348fe10cba1d443b387690eba02a40448b550942593a46ec30f0cba0034002865f11ba1a843a887690eba350c5ab8af52b620ada46ec65d02750c3e32e830f0ea21d9c3b4875d02762db432e8fe10952336c250c0210b164f4488787d90f6a0a64a3a858f0f36128499891d8861f19741878fe10ea202a2187c6a10ea22db41878b6d0cba1bb46a18b6e861f2d4c3b38769166a0c3c57c482b9df22a3a36bc9e913ce27945d58ace894f2e1c59f8b8115d62e345814467a6b212c42aa87968867129c7a343018456320215dc8170b75013e0278379193610ca136c899121501ee03d8b69000a2d9c41289f3110a0fe41858a4113d2318c8018ccf1a6a279c62d8847037228ac15d8879116629ac41289f3110a10a44f88cd513ce2eac9d7837506e22a1413683271aee04e407442bb800a2d9c41289e7175627a46318c67106a145c746407b800a2d9c41289e918c6400c3578b6913e622144f38c5b13de3574520807b0cfe229c4ce899706124b9c1fb88dd18762d8c185842900c607943a988351666145488d407b800a2d9c4128deb16d1019e1ea82bb1f1900163b48af70eba2d840028b0d00ce27346be40678ed22bdc0028b0d0eba2d84115831b010e1d444868b63175618d2002c07b0d421d9c599875d16c21d445b186e5000a217c0248b5f0ed22bdc033824315be12447208b5080f71d9c599875d16c21d445b186e5000a217c3b48af707123c6c233865d183a2d4425b8cf11a962b7a033c9551501001603d86a10ed22bdc3ae8b61000a45145864005800a2d7c3b4876710ca01ec3508af70eba2d8443b875116c61b9436b8b4300ce090c3b984870c9e0c0236bc00516be1d4443288770ed21d9c03d875d0b3a20aa03dcc250dae1d743b48ca506fa01ec00c806680f7030c652875d0ed200145af86d707ea0df45b08af707760f741ef92dd10ca1d440338f870ada2d8c2f791c9071e01ec28e87c1062e0a7c3cd406796a2030c3b48af70eba2d843a8876716c6019c5994ca5800a2d7c65385fb1949329e3ae8769000a2d7c36b832d1a4a294c3538ca71d6d34963ae87690dae00145af819307be2bdc1ac8d2515be43fc4c6814f0dfe2d8c432876710662ccc2f784b716a134960028b5f1783219443b4193865a0d741ad94eb18e20b2408281930036007407846d796ca030c5e08d24800b1abc3b486d70d42001447c8b430d5e1da46a98ca115bd354e06186d721ee) (q (ReplayFast.packedGroup 6 0x1a3c40085770ece1a844e78323132e0c8c1b8908f0216164c23385e085ff031c00787510b3a0224002857710ca21dc3b48017059e1a8417f8a0b18c60e44aae42ff801e01244e780c3199a353435082ff05c60ba465542ff802e1dc40a487690ea221ec4ea87d1123a167404480050aee1a843bf86e5202d0526063800f10ca21dc3b489ff10720adc1dd801915b100b6063800f0ea201242ce8089000a219443b87690ece030c14a8149005a28341778d4d0f9e353a12ec1fb0382031c0078751009221942ce8089000a15dc43b87690ece030c022825d052a1e8411c41c1818e003c3a8804910ca1674044800510ee1da43b380c30f821fec0228d4d052a0524506404585fe025434786df03820114a2742ff802a1a2c0f741fb818e003c43287690ea21674044800510ee0124061809303f61f043ec82b713fe27e47138c5b10864a9432e947f0bde1fec0f741fb8126025c063800f0ea2219443b87670092030c04f85ef05fe16541b5865d264607ec2ee436b801e01240618d310b3a02240028577018e282c49e861f1eee267435042ff8126025c00f81250962177c2f08e190cba17da04fc767001e031c43288770b3a1d4404480490d5a0b6c04980050ed2030c14a802d05fa156c0f7402d801e012406387510ece21942ce8089000a21dc061814913fe283441c8d4d05820bfc3d5802d08c250944bc8d5d098613248018f070a82027a17ec00f0092031c3a8876710ca1674044800510ee030c418814913fe283441c83bb05fa0bfe36d8d3085fb15dc01683e71e6a2392016c577146a2ce40168b30829300142bb87670b3a003c02480c3135a25dc6958d230b46168426f81490e1a1eb406d80e311a60c945cf42958aee167441a8aa913fe26b44bb8d2b0b42137c0a4845b08c6118406d80e315e22a5c59c425d802e2694a568d6b06d62df211cc799265620320f5c4611f61031e2ce800f0092030c4328295001e2194063875d0ece167402480c30c121d44917808917da041c00286e50aee0f4c41c823913fe118412e40c7801e012406185990ece2c1c3ae8b11145a0bf42ce86af10ca0bfc3e080c70c121d44917808916260a8c57680051ad2313425e87cd17e636bc0f594b30d42283c6de910f090e4c8c2ef865d266e49e4996829f0e0a392a063c769018d0bfe00788650092030c2cc875d0b3a21145068e2705fe0a566c185ef05290bfe43286090ea248bc58982a32c7d0bf63ae800f0092030c17e860905fe2c444328751245e2c4c504838f15d90bfe00782fd0c121d7400b87670b3a012406188650ea248bc0449461134a041c002831b18190bf62ce800f0092030c17e8295852a12a400242fd9bee003a14ac617052a2c2c6078ad4852b4a5c46c8adc843308ac5f0420b84c6099417e82ff1fa9081e37c8c7d054247543cc82ff04c9080601580270b4d04ee2708ac8801f1d9c007403190be101c6a88d54801f1d741008751061e1d5c3b4800d000a082c21b94610062003c3504031802e15dc10383231dfa13cc4688903092226a44b9893912762cdc57894f31bfa43448868a96801f10dc100875710be003c006859d065a04ec78d80310aba215c63f81cb0c1e3adc7e5403184021d5c42f813b001e0cb43b4800d086e005c3a894610416167418780050aee214c62f8549006207dc75b881d04320a544eb87bf23f6142c43083b7077620ec4ff89f9135a25dc6958ab911a624dc2d08a5f1b920c9c87a8bae852b01c41ee8861052900c6100875710be04ec4298c5f0a92003c1968437061e1da43a8800d006201d424c80d727fa0cdc16a880c8933167455c89ff056d00c6100875710be04ec4298c5f0a920744007832d086e005c105830f0ed21d44006859d135e47ec01880d709322ae440e89ff0e1220ec00e83bb0ba900c6122800f065a005c187803124c20d7c1dd837d1076280c50e8e3724551266006859d01ae032455c801d13fe36b42ea443784020c3c3ab800f10be1d44006859d1a861f5c42b81d11aaa153c21b87a10f6a3e1c3d98499197e39bc65980d7157234fa24cc7070e0a03d465994a6886f350c2a4854f10be1f5c42b87690f3646d416289ae84171d443ab800f04020c3c42f800d000a15dc5ab8b7516723c541b5897316fa349c49b8d430fae314430e885706fa13840e88d55086e1e843cb879b236a1b8c40c8707058a4d6c1cf820a886f2dd459c8cff1e2908063ab800f10be1d440068031052e390435082011a861f5c7fa8c1d10ae0fac8f282f505f242fc3d0843702ca2b9221bc3230b3a059436a42018eae0a5c3508751001a00142bb875d28c2005c97040df9c762b9202ece3b15a5003e3ae800f00ba1d443ab800d000a15dc100831b01bd0a5e42f821f9e36388460e82968403217c00680050dc651846a187d70cba307409789b510ae0be436187a10f3e20ec270919281bf1d5c00680050aee3652007c05d0ea21d5c00680050aee2c4c588800f0ece4af46ee405d8402017409687510eae003400285770062037c24c80310ea20c3c3ab800d000a15dc69983d30c6a172c4ff89f9140639744bb8d2b126e28740ed8e090c3a187c9388f1d0d6e14e44fb85611e72259c46488f881bf2c2c47289aa80bb1d443ab800d000a15dc02e8b57147a2c2c3b387651662087c57a405d84020c3c45584370ea2) (ReplayFast.packedGroup 6 0x1dfc020829913a1123e19682410ec24ed20f2c0051b0a2d9a0c8c00516ce438459040418f6a01d414c85450f3620643828505012e123c6c2403f96861d4c5b1803f16d20fd430489e913ce27cc6678c6318b6221469a8d97108a2c345b287c10322193c9b68839196a1ed41dd8b21065a0a642a28c490f361c14020419183ca15bc2fc85510db2075421283c3164206447e3403f83ca15bc2fc8863258e338c36f87bf0fca1f8c903803e8f7f079443186df03aa216c1f581c300de07bc1e183d316422c3419680ff066e202440645b581f2258c2da477f800a13f45b345c7800a2d9c5a88a410b8e400c2e5455181f2258c29441e583ca2da432e80051bda2d9a104c243104907960028b670d2207941048825048614de0508b20848727cc44289e7175627a449383ed03170c8c1e18f251fae0e4c125818a83cb15441f5800516ce1dfc2048b2106460794599876b0ea62bdc6458b6283cb00145b385510efe1a345a8824316c21024590832307d6197452084b9104e27bc4f38d5d17ce2eac6938f251b8a44e40f28af70eaa2d8c610902d09222b3c12b8b970a6e22220f2c00516ce2c844f38bab10d6045c08c8dc51e4a1abc520824d10d223541e1950303ca29e2121c40916421d248f28b6316ca1bb43af8b330922090c3b08af68eff00145b38b690cba0fac6624765800a33145b3455183a21a4420a4209841200145b387c119d51086a8f8550841308245b441bb83760bac453409d853e0a64210801509ea3eec04e475781fe25ea3a5ceeb16c51c363d58a6e899f03e426785288e1308d41ac80f90b750546372892f17ad013e300804f02a11b561f98a728d5b0e243048b2104fe27a232cca41057e29ac0028b670e2618d641289e918ce2a142d04609800a40122fbc00516ce35d40028b670c6a00145b38cb516420cb441289e918ce17dc5b48609106a2d8428b85a10ec215cc4098af70da62d8c1fa8c8a8bef00145b3882513d2319c41f8659065a15cc41a87ab0f4e335c2fb4659aa2e1682304c7ab0c1118d66c38b0c8b4b00145b3882513d2318c943800516ce20944f38bab13d2318c1eb82bd0e1616745208a6b116a169440985750af6257c54281f906de0dcc92283eb07e62da49cb811b16be0adc441865d1d3116960028b6714820af41eb8895104a279c4f48c6707a62c341e18b21065a0eec10e860f0b4a3c04586460f88b61c4401b88d08c1300146f98b668bef2d840068b7a8b9720944f38cc31db62fd2271c31b104a279c5d58c5b249227a44878c6312de138c7be83711c3e2b7476d8e17151638722e4c33319b915964ff89f9123a316c42385648b6b03e42db85bb08ee03dc03b452981f2298a19dc02106760cd40bd83b9241e0a7c00a41d983b2273209ec9e9127a318c41a85290355033654e885d0f320ea42c487990f2e04f410b877d08ea03342f145938d2629822aec80f0dc60f06631893d0e95057652a8b17079220ec4ff89f911a624942c18585072a47ac0ae828b078100e640a890311a624ac49d89ff0726187441d82830071152e4698a7a89e73c5459e44df906a20e480182c10a2e2fa2264c98f13fe2662261c25907e20dba24cc9f3110a279c5d583f301ba10921a7c9f3110a279c62d89e918c62b2c5358a6f108a2e7446b834e88cf279c62d83f5199a34c44f78be725ce10dc64580d31142204419388b90502172408d443784aa3bb2203c7ef183909e65ba800f169238d413c837d13c507160e2920503e601cc0cc819d0c0643921f3c31b23650e463948bdc86d7139430e431793e228744f38c5b1d9d00f64f38bab18b627a4818824d00790c0e35d84350d010bfe0f08e5c85fb005435485dd26e62ab42dd85bd0a960f32166c2a11e9a0a5623785b484bb0ce43ae825d0ed22fb212ec1c10bf60124061825d0b12497a12ec1c104ba0ce42fd8bc9052a00143b4875d0092030c18d83f5020e20b44f542959de240d47c34263987e3dd212ec76904ba0124061875d002e2e8c4fc8c5b13fe389c4d681c10ece098c7248aff1716355a131cb771716524a12ec75d002e2e8c4ff8b750ed2474c57e42078d9a229406b85730b7507ee78391a7113907060078b490092030c69989ff123a003c3b48bcc829319cc3728c171a4e24dc55594ed28ba4ba430e84971099031e01b896a813f02bc1b8402d8f62081a007c75d001e031c43288770ea21d9c0a48817005a17bc0d4809f024a0254347870f264506a640b85df0bba1a2c387409f818e003c3a8804910ca00b42f781491032205c2ce88770ed21d9c0618aad0382027c04b80930e1e4dcc53485db06c21c2432e83bb107227e462d81a9108e0a7c9a4409f8bde21940228569013d070643285ef10ee2ab43a8876904c620cc40c808900920d4ca758245076e01c41668659081e47243fd85690606027e38780150b9a048a016c767001e031c43288770b3a1d4404480050ed2012406182950f4207ec016809f0ab60704406831700e219648e44149829207ee0078049018e1d442f7859d0112001443288770ed21d9c06182fd052905260fd8767018e003c43287690ea221dc02480c304ba156c2b68569002a069c0168149135a0bfc1b582cf28c252b46bf89a486d7003c02480c30b3a1d44044800504ba15b40fd8569002a069c2ad802d02920bfc41a8c63123a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1045a183a1000a2d9c41089e918c60f2c80185790aea15ec40989e7175604b40028b67148212643d68895117221c408d837304ae09340fc8b6315ee37e418043cb808200145b3803f16be2d0c41089f3110a27c450e89e9074229044b78033064a107c1f887ad0796078481e8eb90d72116c4368a9a883f109435d81e107972e7c75c43a18fde01040f2427598ce33642d085a9101e15ec07488b310f20af4160871a83cb04b40028b671686290441283d507ae27a46338c63106a1eac44a88b103ca168482985a883cb04b40028b67104a27a4631883503ca2bdc230876b166507961ea8a4107ae1eac031896d112a22340028b67007e2d7c41289f1143a27bc65889e918ce33640a182210cb1050e84380230096107c13a4041800a2d9c38587ef161a00fc0f781430796208c4f48cd918c6010407f81e507760f0c590832d07420d845b1821d048a31145488dc0808300145b38adf1b0a00145b3803f16be0f2c57b882313d2318c3f7859d14820f0c1eb8b2107422d8c41189f3110a078c03389f1143a335444181330d7222540318535116225b40208560879716740028b670fde2c3401f8b5f14820f2c5b186e50c1227a44f789f118c62f9c66a8a1d09062c841968d91106a20e490187ab07760f5c44a8a6b00c622c44e5896d09e22b7c0f188830fb61ae40118535097e269c3e98cfc89e303fca804483a17218221e5c00516ce208c4f48c630f7e0e860f787ef161a1c2c53a82b682871c2c0a1877e83df07bc07c43498df6342a197c7330b9d0c063ad8b3285731c1c38287950a9e15344898c7085631e9c6f942178f520f2c7c642138b2a0a8424141ef800a2d9c41289e918c6050c40b82b7106a20e469987a107762c340de823b0b5a1cb20a1c00516ce20940028b6704262d8c0a1857303de2d8437282b117220c8c59041ef842e07bc18082b916410c061508e7d2961050e0a18b610572112459042b993ce2eac4f4800516ce07bc1f5821316c61c1c13f8323161a322c1b8832f04762bdc54e8d7112f5050e4f38bab13d207bc1f5821316c61c1c37282b1164209fc586832f153a2d44191814306e22bdc4bd82351ae10ac64f48c63042e07bc38382a129621fb49db421783de0fac1098b630e0e00fc5af800516ce29045b48217054218244f489ef13ce318c5f38c5b108a2f8c66687c10cde3f1c3cc81810f421ec441b8b6117ae0af4340429d807e2d7c0028b671f322d4210bc40f03df07bc74c800516ce085c5b0821316c6208c4f38c5b13d2318c01f8b5f14822da484d8dbb053a2c3435385ab224e33e45f1834916410a760028b671046279c62d803f16be36ec4f78be713d2318c52091c104fe3df45908bd70cde2f8a10bc21316c600145b38217164220944f387611756418457b4217842e1f5c7ea42178e0e007c10b8b2105423d3436281950f7210844df80750e960fa210bcb69000a2d9c1098b631046279c5d5876105722bda0f7c1ef03973d3436281cb032a006a0f7c217164200fc3eb86a30b121a9c0f742178e0e3f5410b854f0f2e1e84590800515622d9a10bcfd516421c1c00f80b70646083410b87971e862c841098b630e0e00145b3882513d209fc58686a70e5a15cc7f68b60842f00147418b6684271c1c00f83a10fce084ca0f912d016e084414e8ac5183a0ac2109c3a10fce1c1c00f85c707d60e843838ef70426162410b82b19f520e8400f854d26b212bc7a1851d0e9a0c0426885c0842f0e840028b67158a092c41489e717563f7c29b8b2084271f9c3838bcf0426085c63a82b087431cbc3838771003e00fc0028b6716d20e841f5882513ce316c4239127029e13c459043a196d2001433f8b2116ce1f5441289e7000a2d9c01f8b5f0e0e316c5d58d6120622d442d5824b07420ac440e467f8faa3f52278c32307fe00145b3803f16be3f8c412866f13ce316c5d5924915850c0606b8707000a2d9c5b0801f0fce14dc590832309e2507c32e80b704220a747ab8747183a121c2578b510eb6208457b89e70602349c58687570ba1171e05b81d104223d5c9d944f18a6e2c843f380d7007e2d7c0028b67294e1ab41588b0d01fe2f3c56f84f10b5514de3f38707003e3f5415094b1016e1e643ff8cf2869f075c088813483df1ab4586413194ba2eea040c01724d101ee2b785ed03dd00fe29b83f5000a2d9c01f882513ce2eac62d89e918c61abc5209003108a34c4666883907aa01ec2e18f331db6171c1a782ed144d01ee0028b67007e20944f48c6313ce316c4f988850a6e0fd4801883907aa3334698883f0d5e290403d85f714d629bc4c989070cfe0204098453796d200145b3853710491fbe0028d8716cd00fe0028b67007e209229bd0b90a6d00fe4f48c63007e1efe65a8b20807f00fc0508b688e974b7423d872d04760d6464b448f8e821cea0c8c1750fb1010602387da807f2d0c01f8b3300824db40c8860913d2318c1fa950319b227bc4f38bab18b629046678d35161a21143e0832d03ca20d43d083d5077633345f3848f16c21dfc3d58a6b112a1d2c8b6836116a208747998f17113a00dc7bd474ba6da040403b8fc70ada023427c8b8f0a59123e0028a410e16123c08080770ec2142c3a48af70e962fa2247c36106ba06f411f80f92b5501060028b67107e2d0c0c881e507760f4c586832d091e) (ReplayFast.packedGroup 6 0x3e9c38283a9030617a420885c70f3e10fc22284ff25a62a242de93c70bbe0dec09786a90d7e04fc419418381e63e9c1d4870503061e7c3fb879c830703cc7d383a90e0a03e42d6820f000a0fac27c843f09fe04bc0618183151a138400285371616306c3398c95149d060e06183890bf6180c18788470aca28345088835123a28743d087a50f32296c3e08957143e060a097c40b08121602079c0f90b5a083c19a814f01e61e541db82fd08de14142a78d4281e70bf442f82fd0816102400a85f701f2053c19a85ad025e21542a48629076e0a643c5865901e603540948603245e26ba079c0f30b62360a32cc0f90a1a04a406a80f700ee14b42d98d828c530bf420585f7066a03e42d6839f0f3633a401780f70a1a04a406a42fda8da03e40a786e303360cd42d6820f07d6182431486590bd2104417e465981860c3c35a85651a66296a314c33501f203cc28680d5152207341f487f28c1303e42fd8bc90ece14348bf86d08bef03e40a7833507d61f043c885c7076e102c1dd8e470185173e07c85c90252180c62c850c8b9317a45d345ad841e00141f585ad102e15cc07c8589195e16e496e83df10961f049fc85c70386102c0618845141624f47c389bf1592138428c85c9061e18722e4c5fb0db116b61968fa7221e3ddc7618e0301aa07342d685c70b920a641cf92608b9331c43cd8fbd25b9171e70291288b5b1e5463892dd0a3a146c2df420f801a008420a820f05f231c496e84fb1fa5083e2c5910f004200341f5946d082a44a41078d410c82140c0a7850d0dfe16b42fd8bc88b5b008433387670ee5083e00680c30b1619149ce9475029e083c37f83bb005e20e47ee89f90c52316c423830f0bd2176c3b3877c87d3068c1f442cd99d20b32286c0f90c061bc20c1c6630afa4a94508893b0c3a187c50e8a0d1182246400086b30d62060c800850d119229aa2d5c7070b910d9696e83648b4b28345088d2b143a292c4ab458793fe280c6958a1d1d3a255a1cecd5d073914de3a8825c84c7098c52744838e0a1e2c0b783b6821f16dc08785be88cf1a84595441f81862e1a1a3c4eb09ca304a181c8a918910c067ea832d1e7e1ec43a58797013a332a05dca6f262d02be98c889480831f0401fc7b10df21e643af87972662509a003c7071ee1001602080af161a18244f38bab148e010430489e718b634c41808b63068e00fc5af8041015e2c3430489e718b63de49738dbb14e627a43348005000e002c8df8a330b0d001601f8b5f008219a40028b6706022d8c1a386e5015e2c3430489e718b63de49738dbb14e622744f98885175627bc5f389e9121e33645208303083e307c4228a6b0e6a04cc18d8d9b050202ec53f441f87ea0102181c6e527420c0c11683211082313c436842f19f90d1e020860913ce316c6a6803f16be010420f8669015e2c3430489e718b63de41808b6325ce36ec45088b9113a241446f89f3110a2eac4f4890f10820c6c5238d9b17aa127412b830d046210a41a381e32269107e30489e718b634c4020430180820fd40028041007e2d7c0578b0d0c12279c62d88470cba33e45a88ccd13e6221460f8f7913e228745d589e9121e319c520831b248e366c24e889d021629ac1808adf03c6107c5a180910ae6360220fc03f16be21fc599855f0d710c06020800516ce02bc586860913ce2eac523824b13e622144f4890f007e2d7c18d849d1b36316c9238cf916a221143e08ccd183e3de42418b21148204b453f800701762a0c4b78b430dc617ac4aa40af800a2d9c0578c2685af019c14ec29d0d6502be0208c5b07ea01040578adf108e211401f8b5f03c600145b38041148220946c28f2913e227cc1ea8a1d110a10a4171829d958e386c41a41e583ca22b404f80e9031a1c8a04fc0b3013d079645a889d226a0bb41ba40af800a2d9c02083f5067200fc5af8a41053a2d0c4128df31e5217dc18b89e72a0602bc41c8c5b07aa33340f2429d800a2d9c01f8b5f00820fd414e812d09062c841968a4103de03fc7ff94110a4e4b749fe84f1043a2bdc30487651b0a27a44f789e70cde0f546318cb118b6119c6dc8b63158e0fec53a8b6483cb2eec5f440af83ca20e2020c4830fde2c3402081ef16420b5c7bb404185ae00145b387ef161a01045b08a41168620944f489e718ce318c5d58d27200632d441c883516420eec1ea832d0602035c0de835d06c208fc1c3812d1cd6168428b8a6b112a22c407480b3015a02bc2c78a9524962d42180c00516ce39ac6bb42d7800a2d9c0208b610fde2c3452086e310321bdc37c86fd0df62d8c5b280ad0c1227a44f789e718ce318c6588be717560c045a19003196a20e441a8b2107760e9c632888d1162107c06b82d7020a43bc6bb8ccb150a0fac7ce441f800a2c341ae8361043a08fc57b838704aa04b439d827101d2300402543018dee2d8c30489ef17ce27a463186fb0dfa206440b86e3000a0a44180883907763a421e5c2910e4a290a180c00516ce29043dd8af704aa1cec243830116a225f4599860122490c0693c8c60808301045a1800516ce00fc5af830115be20944f9888513e228744f48c6318ce33640f18a412006019c41c88350f56018c4b680230b4a421a1d0c80f0e2231da180c301074200147c68b6686031eac0028b6700822d0c41089e90602203c40892408603)) (q (ReplayFast.packedGroup 6 0x3ce23880f300ed049e2ff8021006a3e9c02c85af0cae13e467685550faa12d208ec5bb0b7a11c432b4107a21e02dc02c81450042001403e8fa7065a0c64382842d006a035c7778603019e0c3c083811d05321e4c03b850b08e233b45e287d7090e1f04061857d103e210c5068a0b1cc618b469588d3127a0b04a6d85d30c3e1bac0018117030e304a08ec705076a1e74608843f0b6d00860108bb4820f00d47d3832d1289033e7d3832d006a01643e08469128a001402480c30ce6033c722890c819f0124061832d0632476c3a887690fe101f605b8059028a3e9c1968705221e00d403e819f034203f40cc83b50676033c14f8793023a16cc5e48106823b02dc02c81451f4e00d46768a890aaa17ec2ff84b5002a1f9c0d1407d816e01640a2807d087e1e4c95585be80fb01643eb8035016e01640a2870500fa180c06785fb221e1e740108fa70746579c19687c101861a8c7f0811d034a07544218a0d0252284208ec5af033a33b40e985550b0101f688780b700b20514382879d004201c401a85bb26da067403e81078fae1a8c0e987d880fb3e9c1968005006a016408581270fae1f0403e87f9106501f6061837f123227aa01ac059016e1624887803500fa041c0b78144820f16242f48a8900e201cc382846d08ea10fc21e82d12bce177c2ed82d301fa4f8c69781210aae1aa203ec0350b12443c02c80b700fa01dc2e4811d020e051619a8e43029d041e2c4910f006a01f403b85c900b21f047d3870508e213e41968ced08662f14af38eef090e12ac00a81211816197420380c310861da45068e27020e33f45f6411d818a3e9c38284f917ed01f601a8589221e17a405b829900fa16dc78782cb01e7206419a843f2b3101f605b85890bd200d403e829900ea03cc8eb8819066a56645da82f3088a195c2ef85db0b9a051435f883281e702dc2c485e9006a01f41ee829900ea443c1d28fa719be07240c1407d85320ec41da8819066a56645da844500f900d62c485e900b202dc3c49009076a3e1c03892ab0069016605b8fd501f203cc14c829f00b220641968335023a17a40ba87a103ce01dc5448475087a177c2ed8d2f039e030c2288769106a266c5f689ff020e1b94a6e41e78a560ff20bac797171e13e45448076823b03cc02c83af066a206405b8fd500420a7c14c80f9023a1e5c5c784f909fe01dc2c08a890bf6180c06791210d46074c0ce81990b7d047602c833502ea10f4079829f023a16041d78819016e3f5401080f9057616fc2db85fb0bfe180c25a80cf03ea079a15dc059066a05d421e80f3053e04742c083af103202dc7ea8021053203e49b6852b012a01dc2ff8603033a12d406781e783a62e34351417581e60a7c08e85810f1a1e8402c83af07460cd41968819016e3f54010829901f22b04343846d08e201dc0ba936d0b5e067418781e7019e360c0e9885f0d45079e3b480551976073c42e81c5a65a030a0bac17503ce18aa0bac0cf02ea360c5e485bb10be06640d1c6a303a505d62fd85b3061e06940ea81c510ba030c41a89ff140604a648e8a1d0d661e9208ec11d0f42016419a80f3053202dc7ea80f9025210f42a985bf10ba4db4061830f265904a608e80f30f1a016419680b71faa008414c80f902ea448409441758bf621949f18d8282531a8c4008558823b03cc3c68059066a0cb405b8fd50042035c3d08819000a3f1407e8129023a2512094c6870b66360c5e4885f100a1a8c2ac411d890e154c42e80c326163dd204ac5b7151a14ac28e879680b302dc7ea80f3053203e47d38e9b19be05d41d9809500b214a42db85b508de4c1a02cc0b71faa3e9c0ba80f900b20bf406a40598bf617a418780b71faa03cc01080051f4e0254286810b0252073c42e80c300b22d4c2d28d30812b02dc0ba83b307763f5407c8fa701e60084002829f0532068c9b68077012a160415d80d50b92042c08e869d061e2174061858710710aee05b8fd502ea03e47d382fc812b02dc7ea80f3053205d41d981a300ee03e47d3809505760bf6701889a857703e42e780d482eb03cc05b8fd51d361bfc3ca80f91f4e008414f829902de03140ba8077002a172415d936d0a4e148c2de85ff05f90aee05b8fd51d361bfc07c8fa7018a03cc14c816f00ee172414f8175002a1e5401082bb0b7e17ec2ff852105fb12cc2ac91210d45008614f829900424f449ce80150a9e483c64283af176d03ce05b8fd501e6072440c886f066907267d3817b077103ce05b8fd501e60724165cfa7018a0ee20e4c1c901e602dc7ea80f910320cb419a879f087e16dc3018eef22060b2a0e4c0f3016e4aac14a8f871faa341c3cc92dd10321c14062889a81e7072407982958a5614743cd40f3816e072495580f2839302dc7ea80f90b7616fc2ff8355029503ce03b8545016e01dc7ed8fd501f21c1437c80f30307182432b40f3857616fc2ff814a816f03cc1d683ab1f4e02dc07c817b018a05bc0e485c71f0e1e6c0c1820f8a0a3d0c28e85be830751b42a78bfe816f03cc1d6910f0b160eac7d387070392171c28f80b71a8651b2079c20f0b5a03cc15085b9052a03cc2dc87a10776443c2c482a10e0e007c10783eb03060bf4a5887ed016e350a17ec30f08be030a0c1c0f3041e0a84383801f009251b43fb851e827f0a8401789be81e716b410780f901e6) (ReplayFast.packedGroup 6 0x273c2eb807e80bb003c5a4876900b901f6022875116da1da457c807d0ece2cd402484b716a501f6022876921520114397801900fa246c16e407d808a2b840078b4500321a8413f8ca1161d01263ae804880bb003c00c86a12c0e2bca024c00f00321a840248af32c0e2d22024c055008a006435080491712017406f8b6c80bb00b402e4049808a00640248b13005a4cba024c04500321a840248f5b1951012600c86a104fe282c48d881f070232e420f802d10be09e2022c769001e0114024853716110126022800f15e62f0456d80190d420f0c02480c307de28e43a8875d01122d245a3800505560e3c12a8c4d123a1f341338933141a1eac78386a4808b00643508049018617ec3a8875d10ca1da4419876700fa0df44e7804500fe246c48e8cd918c624cc5068faf199a197405480050db6353c339867920fe1b9457a8a3d16622b746e783c30d4901fe00c86a106464acc812906f2bf901f63b3875104ba012406180190d421b0c58983ef00fa49a422f89ff0cba34ac02280a9137901f600c86a10092030c3a8825d07de2c4c3b38b070f423bc402280051616124413140458b1200643508049018617bc191804480bb030c00c86a1064616242f4804587fe423c6318019140d00b6018802d00321a84006800500920c8c2ce875d28c2005c3b48aff15f228a45788afb07da0f0c71d805d196a01bc30c96550ffa04ac2a589ff03c2115405f8aed12222b42016c02d0063012400c8d4310be1f5c0188ff5007e215c2c485e9183a0be417a814b217e2a247c3402d80321a84830891b008a37c200dc20d058d00663b4807f0032003c3b38b2e803301fc01687510032006c061800f2c8d006e03f8049003601f40078b4480fb01fc2548005005a1c2c00c807d21e6005c985401b8036003c5a0407f805a1c2c00d8019002e033c187807f0ed22bd46be8767161637c409589a112ad01fe3b4801b019e0c3c00c802d0e16005c05b81c500360c3c00c870b002e1d4400680050ece15f403f8df10256260462840b7819e006401680b70ea21244079800d000a041c4c089b721e64e2467d41078e1623f2079c0b7092200b425c80cf00321d446d5870b0036030c66d83f51a7644245068e2702f9033e05b802d0e16006c3a88019009217ec12e88650ed21d9c06189a507ea593c2489109162a2bfc6a5815e80f301e449f40b780361d445ab802d0e16006405b80490bf60974432876901862c4c3b38afd07ea352c4d28ae5022a17cc00286451bc2105a05bc0190ea22df401687a300362d5c2508b6d00fa030c1fa8d5b08be3b8c00283d315ca09dc589407d80361d445ab802d0e16003442f82790e5500b63a8802d0eba2dd2016c81f005a107c024800d000a006c00c87670eba2d5400b8b6b166e37c44c090f2805b00b400c80458eba005a01ac72b16ad00b61fa8d47107e1d4400c88450eba270200dc75100321d7414b80c3002e006c4e08ed880371da400c829701861d44016903b006a2df43e487cb07ea1d74081801b0bd2162400b94611be2246c4988a0b211e4ebc1858d31064e1974605810b06ea35b438b871504d610a492d8a2b00f900d63b48019052e030c3a8802d2076006c3ae801704aa0fd46f8891b141631ea016c0190eba005c14b8ed90185006e00c875d001e1d4414b80c30ed211f200cc75d0ed2003c00d80190ea22d2200cc02d001e006c5798b471472012406184a9000a1cbc8d2886503821d9c58483f5071e12f443b8bbd0f822d0400c85ef059e0f7c3d9856d2392203402282f1052900b60168297006901f622c8a72806b003c00d8a39095200141c4895f061e2d0401a8b09063634cc1e986cd13fe27e41a1891d11a624dc95081ff0c3e1874058843911f100d600d800f0952257c5a2830f1682394456d802d000a0cb465f837d006a0eec1ef883913fe27e469589370c3a138403e80f1016e294c3b687592bf502de3dc876302fe57ea03ec01b0952257c002830f006a0eec41c89f9126e187427083df005a1c147c38bca806b006c00784a912be2d141878b411ca22b6c1be8cbf065a00b40028c7906ba0d6c06b80f10e0a3ddc223844b00fa27fc4fc89370c3e055c1db83b3079a0a6401a80770f2e3ecc3db82d50eda2ae203ec02d106a1e845e5402d801e006c5a28a39095200143b883890186262c6ad8d31141a282c6958c63127a20e469983bb07aa0f5c584832d005a257c65f8b410c3e187417d81570a222b6c1d983cd14d60df420a88c912b60d740d380f102c210b408b84ef0a72174a016c00f003612a4061898b1a62282c6318d33161220e41dd8751005a1da400d84a903260062016c32d126a00b202cc4310a1e258201ac7ed025d008640c84828037006c01a830f0042162c0f780b701f21b147a6819502ae072c2b980590f8201f442c80c31086282c49e8f870276189203ec7f900b1006e05b802101f21b142c58f4d032a006c0df813f039617ec36c807d25ba149428c8ac880fb1b147a681950599008602c910f00fa064403e80b71f4e1c141d780f30f3a10fc01092ab2201008603e8fa7075e1c14079879d087e13e48878021065a033c32b810e819f01f47d383af0e0a03cc3ce843f0bf616f406b80ce81e73e1c02c807d02d61f6203ec0590fee02dc02c81451f4e443c03e810701e616f42df85fb024d))) (q (q (ReplayFast.packedGroup 6 0x2c5c684808715a2089411681e3155e397a02cc00f001a001400c87a1106a27e449b89ff12ee2de43d98f870fae49ac18c8059043e201418d8b1725ba02f442e8c2b01920a843c5878d14c215645a684a309e503261db81570c46138460480210f3d02f660e88511ec9016600780190f420044006926b000a20d44fc89371886187c05e80ef140628744ff89ad16f20e247c381810ee2003c5ad8b711886016438a409d81761ac2035c7ab0355015649e861f18c6157441c838d12dd00ee4d387d28023015400787d70032218c7158011014232b401d800d000a2d6c5958b790afa0fb437280c900d501563eb801910c638ac00880a1195a00ec3b888631e8a0b6c0068005107e208c4f489ef048633646318be714622c7c592857d0dca01543b58aef04aa38cc87a8f2b0a821f4c02b89d28077003c4318f4516fe082459340118142003c006800500761f5c4318e2b294e02745ab857d164e0c8c5bf801916ea29341e18011002a069c4128f8d13d2279ca8187ad0f562eac693896f00731ba437582de80231f5c43180110cba2152008c03b0fae218ca53809d164e0f0c00680051c562d5c2be832307d6004437180388023003c01d8b7f002252f204ec00d0dfe3bdc0e8869102ce0be45628633088a147a01dc00f07d61f5c4318e2b00320034002872f007630ac035809d16b62de42be86e501931dac26d409d8fae006443183eb007630ac0358e2b001a00148708a31163e2c942be86e5104e540c4f489ef13ce318c4b78be7064a0c9c41a92030f5629ac434876b092e2bbc140843680d738ac0068005013a438458f857d00d6015204ec00f14aa13145ad8b3d16562de42be849107861b944b788d111a600e44db89a913f224a43388675134e373c41d8395113a1eb40ad8a6a80d71cbc40888e50dca292441089e70dae349c61a405580aa0b9c58d82a918ad01563bc8b9080771f5c431806a8033006443186f90fae1ec43cb80cf001a509c2b48f430076479400a840b02b100ee00c886309ad006606680c9025a033c14f87d70f62001c00c803b0df21e5c270800d000a0154205801509fe053c2b980f9104a27a4633893d0c3a3f9c619800880ab003c06680c9019e1f5c3d880070df21e5c04e803b024e1cb43af876100aa28dc665835325ba0f7c1ac851d24520c043064127819a033c3eb87b1000e1be43cb809d00323a8419a83e10765032600787d70f62033400386f90a8a00ec064875f01f2184c0ba819a81931f5c37c87b10f2e03340678007013a0a7c0068653024e2174205839f075200540f98cdf09fe13d40648129834a1082093c00d107e00ec4ee80190df21f5c3d8879709c2001432e80df8c3a358c4c740cd8fae1be43d887970076006427080cd001a001441089e918c624f430e857d277903360068005104227a46318095a5c632d47f5403b80321be43eb87b10f2e033c00680cd01be049c04b809305f23d0c70c885d0cba00ec2f580948077003441089e918ce318c49e8cb50075049e3eb87b1019e1be43cb80df001a307442e81271e860562093c7d710ba1ec406786f90f2e529c06fcbdf000e0a7c00a8595183a037a066c7b10fae1be43cb80cf001a049c42e91e5019a102c00383ad073e0ea400a81f30b2a2a7427f854d09ea178c329842126e60692066c7d7024e21748f287b10df21e5c0678ab50e5a1d243af80cd2a51049e00c80cf0cba307414f882113d2318c0d980f391064b8a00cc00f019e2dc400c8ae901e6078c3a487611602049c32e8c1d0d660a7c4d1856b1655049e00787d701e600643d886f90f2e1d7c3a4877d10ba0334a94861502b2176c20582131c3104761e9810f80de497472e40f38df21f5c3d887970ebe03ca00cc75f0031041e26f942480331be43eb87b10f2e0064079c00f167a1384006800516b6310c2be874916fe35ec3bd80ef801e00340028b5b0afa310c30e4019801e2dc406782830032307414f8b2b098a1d241f683c307261d84494856b1601006637c87d70f621e5c42e801923ca119c2058007002a165406fc4ff0a9a49e42f14019801e1f5c42e8389294e0f0c19183eb001a001459e812d14aa20e44ff89f912ee24941c98283105e033c5bc814b1e2a2d342f594110bba2c5c08580191a122dfc3aa8b00819f1ec446140c3801e2e0c5bc88f52ca902fea30882313d2227c3c18aff16ee48ec58a40a9802e3e32044c799013a1e5a03fc0ef01a9017e382947500bd01f625281d1039a190c1a080d480f312947ca8b9904f61c140bd40618b42168c0718b9e80bb504429384f11ae24b749c240498062553c412800f16e201160b28ae880632c146c38466805b209420f40198dca0ef41f68d9b184a246c0f0890f12de27942c28ad0801f1d443b48045005a003c00c8f92805b0034002805d0ece003c00c86c30eba1da40248031002e20ec4ff891d00c215f4afe400f80fa006435087510ece00b4007808916922cbc65a800513fe34ac87980a9168100b6016837d008a055430180ff04ee015413e87eb00f20d8c07c869318aa0472016c769005900d60068004805b1d9c3a8807d009201fc00680350ea21d9c024807f005a02fa03fc7510ece012403f40bf808a003c00c86a1196a280c50e807d15b6078c18786b280ff0114187807e816f425c84740a98ed2012203fc0c30032) (ReplayFast.packedGroup 6 0x1f5c01080cf000e165410f808f02521c147508432811f0cb4615885d0cba023a094c00f0fae008406780070b2a004434f81290ace151c2ed85e324f21852094c7d70022008406780bd00920034329869f000e165400c812b0c6e1774251854d2bde1204296812882571a7c00680110ca6012406780bd028e1f5c01080070b2a00640a7812b00ee03d4094412b89ea14b42ac84cb088504a619692dd2b7d03ce2948d150b7902f63eb80cf043e032c0248269008a006462b8c63275a318c41a883918c633640068005107e1dc41dd83d329b60f5c1ea8a2d05461eac02b889513a603b418c8325006e02f45cd885d0e323c5c615845b160e324c58440ed9046279c5d589ef17ce25bc2618aaf04ae3d4c79585410fa5033e0658a3b003200440228049019609a4703882513d2279c4f98cd918c62eac44294491a1e20d406787ad16461a6c02b83c30646242c21184c30619033e00c8045019600340028e07104a27a466c8c631a1e27c450e883510721eb43d58cb507ae29bc4b480cf163a15dc75d800903c6008a067c01100320114065800d000a381c41289e919b2318ca248d0f106a1eac41c83d70f5a21e44598a6f12d232d437289f1143a33544f78be7067216740678ad701e6078c3ed81ad0cca008c35c84bf134e29ca067c0cb0092008400880191ffe013ca088527110d032e007804904d201140088019001a00145b88b790196021e47a8c231262003c47a883913fe244458b8b7f0dca295418d8e5511a608941168087155e078472f40cb801e0034008801916f22dc402480450fae00140658b2b196a0f0c4ff89f9140a25dc4928885019e2cf478a8b4d098a0fb4540839315d20a0c0a59410819f003c5b88b2b196a281444280cf009e0aba067c00f165632d44fc8b7f0dca2d342bb8c688197003c024802100221f5c006800717be051c2ca80ed0cba217461580cf167a128c80385670cd604ac2f186530ab207ccaf780cb09ea01dc96e81a4819f003c3eb80ed0cba011442e83eb067200340088b7f00322de45b88a55009209a400280cf07ae0f540948b4d0aee22443d5813a8253003c0068005003200440248b7116f21f5c01080070b2a03b432e885d07d6033c1dd832d1f4e380cadf40cf819e20e2076c00f0fae00640088021001a087c196808f008a001c42e8c2b07d6165419c8b7f16f22dc452a804904d200140978839106a480c1dd83d70f562254458813f0b3a29847d38e0309e204a415c80ad15d2268c3cd80ed03c623041d6833d026904fe0078a55112a14bc3728b71169a15dc09d80bb0d621c844d1413b8dca34147058325173504be007832d001a2dc400289ff140625dc50e80cf077604a45a68f151c6e2cf4574812b894617d42ed4129801e2dc42789084819f003c4ff8977065a01bc0f18ae906f21dac59e8f15169a35c402e92cf0bd61c22047c00d000a307405e829f20f60eec3cd81571072138429f8620809300843eb800d000a023c024885d0cba033c14f8d070f321e6c1dd881909c241ec0ab86211276280c41c40cf8fae012442e865d011e01140088019019d049e44190e115ad033e16d809721c2208c6f98a3116462c945938aef13e21eb412a8a1d1e5630a42a08aa4812f003c1e24049801e023c04b80210fae024c3c78e19008a004400c800d07d61024a5e8edd10321c14282947d0a324ffc428876f199249e4af7838706ba0122047c00f008a004400c87d7183a21741f5808f019e30ac00a81cd03861dbc26884d3199215cc2c4882f29d6049c0a680d70252003c4c14129a1c235dc58e4127801e0e1c4c68048819f003c022801909461dba047c00f0fae307442a80450042004400c88070ede033c00f8707000e1e643cb8ab5183a21741f5800d081a4944a53808f1ce614142fa807328fa3ad402440cf801e1dbc60e885d07d600342ca8cc90bb6023c2fa85e703e60054329855909fe032caf7840d024e13fc27a8d871b0a033c0864127801e13fc27a8b7116f22c0457481e31a1201bc58b80cf87760ae4094404580421f5c022800722fa049c5ef93ef019d049e01087d7008a001c8be817f0ea6460c067c75504c22b12022c0210fae1bfc3cc804505ee084495f40cd801e2cac077853f19690116007802102fe1bfc00c800d000a1d4c5628755088a153425780cd16f22cac59e8b01196a27fc4bb89111e2a29945a68045162d033641089e918c64b0c3498a9d196a557458e8b1b1cd63aea022c693153900860088021008a1ffc67a404580421e8400c800d000a01146f9800f16f22dfc5ad84c50dca03262be926a808b003c0108f8703021e8400880190fae003400280451be62dc45bc8b2b16fe20d41e186e513fe27e45028911123a249444284c5062631a41f68b010aee021c1c98b4d2822013c141814a808b00843d080110fae011202cc00f21090116007804507d61a6c42e865d0fea37c4441893115022caa022cdf3001e2dc40228b2a80433a0c00783891f0e06043d987a10022006400680050ee22dc45bc883513fe27e45018a05122234ac49b8a1d110a008402c86e50dd22dfc0648b5b188603bc30f8753167a430c81c896081931ffc10f40218302003400285730192021c19686a700422072043c00f0b0616142bb881314aa23d404340c9801e160c2c28577102629541dd92dd010f)) (q (ReplayFast.packedGroup 6 0x434a0acc00f188505560078176829b003c634414b801e57b209fc00f094d04ee00784c48123003c0484135801e231a097c00f038d04ae00781f08247003c8894113801e50f2084c00f0211010e0078042820f003c11440f5801e18c2078c00f062503b600787bc81bf003c4c340cd801e23d205ec00f276902e600783868163003c58040ad801e2dc2055c00f17050256007886680fb003c59e4079801e2d6a035c00f0c21017e0078b4c80ab003c58b4049801e2ba2022c00f16fd00ee0078b788033003c3b74011801e00445b8800d083e006432e8663000a164401d87c10fb250f414d817907d6190c31e8e4709f61e4c74a933911e900ee007800d16e22d340088019083e198c00285910cde19b432e8a55007627fc4fc8a0512ee244448e8925110a0114595943d07de0f0c024805f02ae190c31e805509f63a540fb8077030201ac53982e9098a0e4a035ccc7150e058c05885a280bf003c59584c507290156007841f16560fbc2c88b990c86165c31e84fb0d263a5403b80f510e6048c00a840f031501260078b2b0786003420f83ef16e2198c1e38b16808b164402a805f17ba01240228e9507d2165c19a83b280bf1c1c0038fc705420ccc2a28173076e00bc9e7404597ba012474a83e90b2e0cd402240558b220cb41c887291d2a012432184fb2a1a4b74022404982e6017c0bd404597320f342cb807d002900ee0078b71001a107c33180050cba004452a8d33196a20e458b846707aa0cb41c8872905263a545bc9287158e0b6c03c8015053605e4123807c8033003420f8d31001e2d340938a550ee2282c508892318c628740028d33106a20e471b86b107aa14545f482750e16254c0214011801e2dc45a6800d083e29543b88b5b188615d409390f108ce0044002927507aa0064039850b09f629ac3d78b7f1a5a00845068a0b156625dc63184df1c1100867bc82ef113900660078a5511ea0f54a8683eb108e27845068a1112ee287470486b70d6212ec29980ba802300344c4841e801b1dc43eb801900220084022804900aa00ec035883f13ba00340028095013b00ac51c8e871479025604a8fe7168a2d0460c80b9168d025604a8b6b16a62db441086e51b0a3a1c5c889e913de279c1e183d707aa116c231893d17ce349c5358c411192256c277808e812b02547fd86611d7620846c28eb913d227c41eb83d508c6002450e80bb1d91025644180878012315a035c00f16f22dfc5ad8c43169a2f1c3b58b3c8077003c41f89dd001a00143b8803b14aa2dc45bc8b7f16b6310c0438b4d160203cc3728127178e0d2c6268a6b112a0ca4464895b1162119c00380ad00d625cc6338c171a4e2684620809c80d7003c5a68c4316e21a5ca1280e908b638dc88c808280770034002883f104227a466c8d0f13e228746318c670ee201ac01d8b6d16ae2d2432f872680d7041c5a3403b9b0a0f541eb83bb104227a466c8d0f00d6318c65a88351b0e24f463389dd0f561b945358b9111920c6404784e10f2e1e6c383870529d60d8406b80f10bb200ea047c61d0c4606d49944055808a0124010801100321f5c02a842d0e0a1e5c2708087001a0014055808f16da2d5c32f8094815700340028ffb16aa02562be80de811f0034002883f0ee21b944108d8513d20f5c1ea8cd918c6343c41a80570f56274c44a803701d9021e00787050f2e13fc270801f001a00145bc8b7f16b603bc06686e50afa263c49d80891856234c501831924e501560078049008a004400c8055010e02ac0068005104a27a466c8d0f00d727a46318835107234cca6d8b0b161e0a8c0354087801e09a402a800d000a00640088045011e2dc40438b78811f20944f38d2700aa003400280190022011402480bd0ed6361c5858b0f21e62c1a02ac00d000a00640088045009202f401087d70d26015404a808f001a00143eb8011003200840248045017a015404a83390b3a20fc01d40cb892e2a3c53383f106e900ee3b880cb148a2dac5a98ae10dca20842be8d8513d227bc4f390e11be60f5c1ea893d17ce349c59187ab14d6310408980071192256c4e580ad02c200ec27786228197032c51e8b5511ca2b7441081e3110636144f789f10266199433083d707aa2f9c66a8a1d112a29ac35c88b1113a02ec3ed8129897e269a065c57d0cbe220c5128ae30dca02e641080f313d206ac6f84095801e1a4c5b88b5b012a01945744095801e2dc402784f1167a0eec7b690f280ab003c0068005017a167404a8b7116f22d6c6218b01001e15f43728a55019602b405c80071302015459540cb8afa03cc626812714d62324065849721be26046958c63127a268c65a861f1e320582065c895128615f45518871049e3a3c23280cb188a4c1461a412787ae0bfa079c7ab1be22a844d08fa481972a8c44a80bb12861ac423289df134502e67f2857d0172430c481893b0c3d00ee24b803b1d6502560078693001a00146c283bb01960254003808d2bd9025641089e918c64b8c04a8126819f03e404680f281971a4c07f8ecd29d61e643cd88170e0e083c12284f5152216fc805847e817b003c5b68b7f149a2dd45ab857d0cbe208c6f98d8513d2279c3d687ab07ae24f46938a6b0356187c8618aba811f0f84278404980421f5c02480cb019e001c2ca80bd065a023c7d38e031b0a0eecadf408f817a) (q (ReplayFast.packedGroup 6 0x7ca06ac01708ce029402f80ab0e92043c06a416f8786107c0078d1c821f0fb402280f10dda36bc48e8577141a00d4796841e814b005c3a4811d002e043c03e80130f4201140b7831902761d8405880a5048208ec9b680f92c46012425b80790bca430429440a58ec202f496e83dd07be193c23d8fcd0d7a02920b7c0ab0026005c0b7846707861d841f68045016203c412a891b17d6249c3bb416f808a1d84058825501420114055841f01be003c5f5411d8156004c00b8055019a047420f80a108ce09fc48d874901e2035208ec31b0f521c2c00183f50c161b344e18d3503f224743a480451bb22f540c4823111c60e9a087c75f002d004e05581ff008a1bb40b7841f006a004c135803b015a043c03c857d120624e48798050821f05bc20f826b035e004c0ff87a1021d01fea0884750d2616242f594110d82149c1079569032e08ec03f410f8076043c3af811d0ec2025a08ec5eb0b12112408e833524f250cc54e410f815a012471d8467021e04762c7834900aa033477d410f809238ec23385890892087c0f18335041a047402a808d04660eec087423386ba0d8411f80b8841b1f943f1884f055a00520d7c26b002605bc20f81ff015602b401a805f0aee0114376803b0ec21d7c0d780b100fa197411988d11896267c78e41af806a017c2bb804501561d840588255035e0fac510416f82de07fe13587490075063e635804882df09ac01d8761001e011400980b1107e037c4f6416984aa367208fc3f7113903563b080b080a31d7c03e401384d600ec3a480d5009201440588013083e02b40f180ab0006011408f8dd91e5a0b045058a111426318c50e88851c3610a41848ac71c6d047e00980de80a309ac3b0803a802709ac01d876104d60c6c02a8327064a0c8c06a811f006a012418c803b01561e8405880b90e92011412a8013153a0144148807d05ca0d74023821d077609c469e8838802702b43d387a90092078c40988110006017c14f832b00da004c4d080e31876008a028c5890bce11e489b86dd1512014403a820e823f0354056804900f2019401a40d581aa017c18c826b007602ac09d831b064a0c9c02a80ff0f521e9c3af807d023e107c6299411015a000c03c81591a76049c50688951a5644e4438411f80fa02b40018035013201e40ac8127112a0d1c438829501dd026607f8a9d0796026206ac0d5083e204c13580ad0156000c3d487a7023e0e240b7831f064234cc4ff89f9140625dc62d8a1d231a3de40b4907d07ee115a0b7c41f063200ec05580550e92011400780df02de391c05883bb137105be20f80df064a09540c78f2c823f107c01d811301d31d2400740d5827609ac056831b00aa00d40968003015600244db89a10b3a0834074881310220c6401d87a107120c94193829f00da168406b84511a261b742c792790b2a03540b7881d043e02c43a48045023e21442f184871b79047e36e85950b1e49e401a8fdb00ee047c32e869f0d6207fc46e411f90ba178c08f87e30e1d0a7e3d4897312ee24dc4ff900318ca0d1c464808e85370c6c02a429798b6330c01040e982b201e405680ab00061ea43d3812700c621e444a896d11660c6c093812d00060c9c01b80e91bfa34a463384890926268476042958ef644e213ec3490119063e4098a0d141625dc7138c630b4616846698839085e17120b4c339000621147bc8ccd108e09f414987cb03b6198c5358cc70502039c1e88169031e24c2149c8450f960a4a00dcc71079a006a149cf79199a29ca140c05500062114666827d0f96076ca648a6a84fb3de455b884483a7167405680490122042c6e841bf83a606fc00a427b9c1a015213cc0ab008a003c50a8ee884ef1c0cac241db83c2076c5fa426b8e16005a130c261001a015441289e918c61d2415b4243904627a4631824284c3098413542758dda1f14623426b94760152130cb13001a2c5402a8a2d006a0e2413087a70f520284587882513d2279c4f88c631756287441c83d718ca0e9c53788c904ce204c55784c304ae0dbc1f9841b14e619843594267927a1aac4ed8327068e023a130cdf300a909762bb83c0827b15f44f4813d0f4e37c2123c577242220e2121c00d056d08a60f681c90db100e6407803882eb1c140ba421b8df20c02047c813011d084e4088c2e82a712440a94089800e02220bec68b02f908460388ce4841f185c32b401d8c2e0072106c6170ca5082630b850483ff185c28440058c8200120fac63b000907ce31e800482f705ec002417182e200120f8c64b000907be326800482db05b4002417382e600120bcc1790009079e31c800483ab13dc00241d38d3200120e8c6890009073e342800483971a0c00241c98c9200120e3c6470009071632280048383140400241bf8d2a00120d9c503000906b627d80048357129400241a38b2200120d0c58b000900e64088038804f009c3f041758b1a05d2005c00b12b1067e60b8280823f17d408f419d8e3a2f62060c57b0181066e4b8805483331e8c53e407f8b2a01fa04ec09d000506562898940832715dc1b54191804e167a0c5c02b173d00a60148b9a830f01d438f41838e0a10ca0c0c6fd043505fe380940082fb162479141778b1226420b5c4d50005059e321800482cb49e45df407fa4f201fa0b1c2571509003e00790cc82bb003c0ae415f801e) (ReplayFast.packedGroup 6 0x8ac63683bd0dd61ba41da43bda2ee30520c8c35900be01e42ba805500760c6c1b48d351356270c4bb91c30dd208b47f88190876b06443d58e3d1fe10ebe11587ad07b23c0a1acc307280a361c1ac43ad904a279c6938c5b040a172a1accb19162228b427e8039025a20944f489e700122eac1ac85f10396068c1b18277021636621accd271756316c516812d1632002458582cf040a0d6432e83ad1d762c1a1d6cb190faa1bfc3b8872f0c0e15bc11485991f0e099c4228ac3257a3dea1d0c00913d10d8e0e581a30bb9039600b8a18807300e401a8261001a02841b1805f0092004c23380e5079223fa1b1c039060f361c13040398072017c02a9297009100e66c3803881d306cc074403980721abc5888b09104a27a44f78cd918ce35743a98b07070a1d54583846115aa170c3978aed060e248479e853312ce251c24f85791d7108660e58362807300e402a805f0092107c5e8807880730ed41d783b5007229241d68b7a80730ed401c8aeb0eaa08645814039876a34e441289e913ce318c4878bab1a4e3df48e0803901ca0c6c5f0894507424e9201ccadd1db6046401c894a876b1d5408643af9c022d3a1d6cae316aa15d408a84e281eb0f4c07a421997de08621d5c7c909d2339c8f9878087532ca42638b26874b160c2c2886d14ee0d1c1428620874723cc138439f88ba16a21cac475228d0e460d181bf02f10e362c486c710390b2e0d9816682f30b2c0f9817900290e1e6938c5b1f5e546a18ac1a303ea07cc3be9588860f2b545769013160d0b3e584857516150b0e2bb8f88822f045c5a540dd8cca037435941658e0a121c0b242858cc20b3a045cb6f16da022c5914117904a27cc44289f1143a279c69389e9127a333c51c89dd16821aac32f831521be292c1a08d110d62187408b853309d60d1c436887514e60b3435d8435050a233c18382c3077e05821c1c6ed070d046e45d811a870319b433783828527204c48a803683a726ec5a24107a9722db2048c05500be204c20f803b015a000c06f8091108e28345088a13135a25dc4888a1d110a0e0424e875300fa041c81c871b14d60894542409181be017c2ba80790af6204c2b9803b083e02b432e866d0cde02440968753020e074c112871b1352316c5d58a7f06fd074e2bd85750af2000c5438135116e0a4c08d8a0d123a0f9a048c05f03a6024445e810b1756366a005c57b0af227bc5f389e919b229ac5518947150a3054005438793d225bc4f78be713ce084c01986ab10550e0e04281db12160d9a1c0d06b2319060e0c1801486ff037c42241d183a223aa1bec75504710dee0bc81d103e50dbe33b85390c390dae0d181cb0bb50d9e2148db70849083648e813b11a6484c37586e904190d8e0d18ba086b315d41b341198cfa046470e4355806e22820c0c1ab03010d4e48d87c1124e4f02087c157021d0d2e1128aaf10ea24244598d8b03c23c7a1a0c1e11acd0cf63a98b128677021480742778bb61774255827724f10cce9f785e2865313047d842f585ea0bf44208dec864306b400282b9857205e43ec431f87ea3302189c5bf2296001216fc5890bca1a3416f4311a2964c1c3ce430f839606848a681f4860316646b2402983fa00a217fcaeb165a37145ae42fda54a210c3318b5285f70bdc35842f98816007217bc65f0cc62d7217acc9f149e2d4a169c0ff05a50bc6267807685cb3e9c701836085bf17747f985da85bb1624a0a42d388ee0e0a118c67b046103ae04f80ea85a32a94167c66514e50b361f886d4859707040fa42c7803e3f1c604807304110b1640c87070e0a1bca15dc1ad0f390ae60b982af1f8e05ea157c1b30e0a1e5a156c4050f9e096468d426b834609aa155d2871726373a154cf530e721cdc12c8740847f17c4003917d0b2a08fa14fc5f1047d0846af38ac9002a06ac0e881f483f307041088ac903f10a5672d8f7c84d73f1c13387051871099e3cb8545035a01da11fcf97090903260648078846312342e8420d8232045c09a41ff80ee05cc0f941f9814a06ac0e7c1c1039e07d207ec9d901fa1d3a0eac1ad03e906be0e281a10e7906060bd81f282c701e49528e291a410476339944c81d3007c38084ab0b2a113a06ac4b11a320d242de82411ddd02960e381c900ed004e08e80e9006a037c055841f01aa029402f801300060cb400b8181038e072496e807704821d241b08045001e035c72381af07ae204c63281631b51060606a80e9002e00d419680df0156107c052805f000606042b986d3008a003c7968a0d1416389c631900318ca3d4c54241818f42004c06a80e9002e0cb40fc818101ae0d840de824103aa006a0fcc0e9002e00d406f841f07761d240078e4683031e8400980d501d2005c1968035035e07e41d882c9076e51b40c081d582e605ec03b81d50ada11cc29641f9802e0a0c3a480e9006a037c055841f014a017c00181f8835f1e8406a80e9006a005c19680df0156107c052805f000606bc12082d90e920a0c0fcc045001e1bb47fb8f2d1c8e0c941938a0d14160f5c4bb889f18ca169c3c3895b10d2139c7c841af858a0c4462440e9835e107c052805f0156005c06a838901d207e20c4d00307ae27fc03789770312169a0fcc57703f21d2402241f9883e1ea400180df1c8e21141eb8a0b18ca232413341af81aa0284009410f8cba))))) (q (q (q (ReplayFast.packedGroup 6 0x55423380eb0155030e04880ad012a00842e1841f00aa00ec01280c308ce03ac00980ab02462e8c0f48a05110a34c432e887f00fa0aac06f828081d71d4c06c87a11afa0eba06cc7d50dfe45f43cb933106f9030e7bc831d04fe2e941f78faf123624c42a1911106d2027c53f40218122033420f8055007600942ce804501b20e2401080130156003c0618ba3157a07a46018e9313fe27e41128e2718b648941468f508043033402a80030b3a00845068a0b1426244448e8c63110a47049438f7d10f222cc06f827b1f4603aa010c589083e36ec7bc80211afa2e8c55e89ff140a08b47138885244a2274482830d01be166a010c41f00061eb43d580210cba198c072803d03e6059c0f781b31a6601dc19a89ff140a475c713888507d64894684838080431eac3d687a11ef236ec42488430042076c53987c114d6047c14a8a050ab6221419f411fa3824a1c7be8a6e81b3015423380d90f8609ca084cf791126210c422866d023d036637280550006119c18e827f079226dc505892f244a100c450808514e622c448080d9033a20dc0848abd13fe27e48cb88d3124a409c0c282a6833b0f2418e87ad04da3df44fc9295068624940c288ae81b3015423383c9000609ac136883702122af44ff80d9045a26b40ce426d8f5a1c32135c3c9063a038494a40bf834207140fa4091aae2090c04890a1017e024441189e919b2318c68783e51046279c62d89ef17ce27a46318cd90dca361c587810d1ef2094a127c7ab1be503960f887b3064102fe05f8261001a039205fc0bf0122093c41189e919b2318c68783e504d2096e41189e718b627bc5f3922513d2426c3728cd918c604344f9888504a628ac1fc950304da0d9a129c8e702a1093e62b80911cf22c4a086c7ad106e0af438b40bf9b0e02fc0488025145a2c641518b1315da208c4f489ef13ce336484d8be718b643d4912824f1616179408681df038a0c3a0efc82313ce316c0fd88e714d5043658c882313de2f9c4f38c5b125e489457689e919b243d45d58a2d021a34c4a8181df0cf20ad2127cb19104627bc5f389e718b624bc57689e919b243d45168f332a062f5a11cc327064a2a3a05fc091017e005ca308823247627a45fe8afe817f005c0488b1916262c545769343104630a471f80bf13d2279c129824f19b2318c44f8c5b273e27d441b8c05108a0e2c146409184860242114c68d10fd08565d58c5b17e1066eaf98d30831b0fdc82a417d8f42005c37f87d50f321e5c3a993311d2e08e2048c8251cfe02420bccd2718b615f433992a519860814177833a81eb3c1c55b87310875024658c80910b322c44516882313d2279ca818c6318b6480c6988845199a05e2048c0f504d22c440128599163228b43978823012227a44f38c6318b62eac90183011a62211402b85890bca197447685dd02160dd41b882ed0406096a07acb111046279c62d89e918c62c6451680f50b32480c6988845199a540c0bcc65d1be61f0401281a11756316c39787a1002e1e8c3d586ff14d6272c3e882db24924af413381ef02f103d6588882313ce316c4f48c6319b22c64516872f004a0c042cc810d24060244783858902fa3334a818753053e2c1c16d8ac3113a1b9c6e78a6a8123208c4f38c5b161e3de44f88a1d13d2318c3318f4f193e36446c282ef0676106c6704039824638ba012c0250072015402f80110026048c04887e90069024601c802500aa34cc4fc8c5b0022107c048800f06fd024601c802500aa017c69989ff12ee004409180ab00261d4c02180910b4100e6a029571004a00e46c38261145a2c3c58c8b07104a37cc2308ebb13d2279c4f883170f5a1eac6c2881318ce316c5d58a1d0b5241f40c68a6f249229ca01cc025104a27a46318d3304c228b45878b11163237cc41283170f5a27a44f789e713e2318c5f38c5b143a20e483e83d717ae0cf2012c0250072017c022803b0536015407a86e5296601540738003019a34dc2bd8579112a21c4112834281cf0f6c073929481eb1eb41ec822d157900960128b4700722d2460c8b0903362d3c00680f4833728e441089e913de279c6318be718b62eac8e0892f191e3c2c5eb4025860e00920c8c09d010d00f60b98f87057100a60d181cb0bda15bc36c94bb03e500966c380390d5e28b45888b1905462c4c0c885c3004a2c1c230882109fa08544f489ef13ce1e843d58cd918c62f9c62d8bab244a08a409685f10012072c01e82690b32400c5f28029251500f609689ef17ce170c576819b2c7e00f424387c1160a178400382af24f108a65898b07054620844f78be71e12279c5d58c5b13d2319c5888461042a37e415f8a2d15aa3aec409928317ae038c83b402596222c6401c8b13032228b441182ad13d2279c631909b18b62eac01284fd03be20e441a82c1200607ec53541df8bda15bc2e18b190d5e072c11485991f0e21145f287c1251609ac95e402580720a8c41189ef17ce2c4c4f38c5b125e27c466a8b1113d2426c63184b9145a2b5408682691a62480c8018025232a2f5a014cc4f273e0afc0144191945a2c2c16788211a5a27a44f789e718ce318c5f38c5b1a4e53ec1028bd70f5a077c340403986b2017c02a803903221d4c021831b04ee0ebe3aa80b084ef1d4c03e85f100aa00ec1d78573101e15dc71281cb079209dc23343af875e) (ReplayFast.packedGroup 6 0x374c796892f037507660ec9626835f008407381a103be06bc0e2962303b620944f38bab05fe00840ef81a1038a588c07381af03b61d8441289e918c6512441289e718b627bc6ae90e10d5e2bbc56b8b1b163e3ccc973804709223d9c2b141df8042039c0ec8b81165a2dcc4e783232bbe322c57587bb160507664e7809501ce208c4f38c5b108a1f0401f90e127b907566a48a3883a304140f941c38042068c03b865b0a0e07cc26684d92b1102fe01081a1038a02fc0d981ad1c064dba073d62701ce381a0c7c0210bf21542073d0e1139e2c9c51880e71046313421b89e913de279ca818be718b64a240a8415d964e0ffc1918c5b17560acc9248ccd2516229a0a2c1c91f0d04f6010823d046a4db417840e7964e28c4596825b1649038619c8020819b071c37c87b7035a07e410840318346072c052803103fd020e8c08f4080ab2e54041401586f6073c00a40399df209d401c403183460752010c0210e9205140668031001a004c0558261063600d402286ed00aa01e42be91e880ab00c4010803504c20514006831b002602ac02286ed01ce0384050815d00a9038602480cd000602b441a82471a02078c5018a0500be035c070834300de287444281770856367c03e82e11d921acc2af8d0281cf00c40a280cd001a004c0558261063600d409e80a101cd04f6018800d028a02ac02286ed019a004c130831b006a00841238d0100be035c2c485eb192216f423d8475041e01c462a8197027a039a03dc56f00f607440e1939682bb05540184145860e00c209ec3350892175207bcb7d14a22d6459d897d15fd039e41d89f9124a28044e284670006011437686cb029a05742c28583157e21b414583990c361e1205ac0470169028e32f813c8123181403c403183b200c202ac055031e119a018c021028a00c404881e91b0e028a048d30f006207a40488d87145a2c4c5838b09104a39b46c289e707aa316c0ef409181ce024401085890bca361c58985991046279c62d8f2d108a2c543e086f90f62001c2a2874f13b205d407b41dfa5ce077a0f4c75f0041074634785ed0dbd039e01880910d5e008451d8055083e0114233831d04fe0f244988a0b07c6039c1f78ba500be293c1b489c30846003c03c80d7043a0c143d8874f05b20a0c88a418f831e017a051cb1916262c1c5858cef1cc900c6010874903a2081c02a841f008a017c01880790aea2292018c207019a011420f80550062024435780210b86028c0558013001e1bb45d18df1140224c450589c50eea2114421878107ee07a2103d30f03a2361c5168b091626081c58582cf104a27a44f389f318ce318c62d8d27110a53ec10292e70b960f547c685990d75081e6c38031012200840519343079d028e3d8803d0df2072c0d181f302ce072405281b304ce0a6419a87c10606285c1dc40318062107c58c80a3165900c60e880910d5e00c402a804500be039c23341e98a76229a073c27f141624c41e4831d01ce44bc1f78ba50eea109466687cf11b500c60f481d10d8600c45168b0916262c1458582cf07de2094a818f8d13ce27cc62d888508021aec1d64031814600c20f4c6c31b0e2c4c0488b050b861abc95e882507de279c24c8c5b08022f920e8c091004207a420f80cd03a2053c009800f190620da0e8c0cd00421d7c03e804500aa07140d086af08ce0c741f7827f06d224c44a88a0b01ae166c3ba8ba50b760b8c5f2800f0bfa12443b081d083d34c3c0488021147620944f38c5b038a068469884490cba3af40f983950301053e0e281a106f61be43d887d9055e053a0edc1c50bca072c18a41d18f621be4058875f00fa07140d08049221611442df872d220627f40e881f2812302440ecc7490041057e6328834812302440af819d883e00440c2c013001e037c90a415fa61e0614048815f104a27c450e89e718b627a46318c6700421c2c6f98d1f062e20e483e82c11cfe2c4c80192e7177622745f488ad0a2e386c2d085a903c6414a0afc15f161102460108091028b015420f80450ec218bc0584091a61e008451d8091104a27a44f3837718b60c7c04a814501f2449c5f14091812206166c38b0e812328ec01088250b1202544f38c5b028a279c62d89e918c6333c6988d39291a06140488b12830b27a463183fb13ce316c4f78be70dda1f0c79687370b32528c7be8ba905d62a2a0a2c03f0f82210c422865d0cc60fac01e82cb028904260f78076816b076441a40919efa2df45d483fb021229aa01cc83501ba2732012c1ef03e201da010c091016a008401280a108cd009604880cd016a00340098055006a0084012827f1236370c0858c9900f215f401c89f91079055643182de816b024402a803b016a34241d740b58122107c02a803b0006011437280b500f2037c18d88a51a6a15fc48e8e2728ba2b3a08fc705041102d60488045007601540668021004a107c00180df1a120c6c156860b0d9a22944e18257016a08b408f8583155e21a4484830d0b3624c463188371efa1eac535411f8bca071410340eb9cca01f2010c091015a008401a80550076000c012859d001a004c091831b056e49ac50285850b0622140668d01068608ac116834a81871e84009875301b100860488055004239d403c841f015a037c67c4021812a024406680ad00aa00840758a0b018503ae01d8c6304fe)) (q (ReplayFast.packedGroup 6 0xbdc90182fb0afa0d0430e85310175050e5b9824f14b22d3c41a92031b0a400c1368a6b111625a40a18713044218d20b6c0a9036605b43a9812d104627a44f38cd918b6343c04381d2832f0f5c0a8416d804e208c4f489e718c6316c17a8071804203fc648941108ee0adc96e820f27fa01c40cb85b90489034601080ff0342180480585bd03de07c4236807727fa08dc0bd818681530084013832d01a2016c054812d02da064652c8087169d05b60108027065a016c3aa812d104227a44f789e719b2318c5f38c5b1a1e00245a38b491e0e480c12940d1804202a41bc812d004e0cb40688d85015e0eec8fe8b4e81a30344054816d012a04b40138df309fa02bc3d080d9035d05b60108379004e0cb41f091fc81a30084054812d009e034452c8b4f074200b2068c12d032202be2bb816c802b00841968147007a066c05280058356001400a81ad01a102a6096876b015206cc01689e91b0a1d541eb80ae836713f401381a50337008401e819a834b008441089e718b6009c01e832d03560f8463883cd19960fac4658415108a059c0e687c1034902a60108379004e0cb447091fd07764b7407280a8835f20844f48cd91a1e279c62d89ef17ce318c5a38b2f168a30645a49203250e3c247bc922517ae2b1c09341a58f2a06cc3c6815d04cd066e15085b90e0e4b743d982ba83230084027826914722d1c12d875b169105fe2308cd904aa1b946228f2b0066122c551417184fa00820b6ceb90056021a0b5c5890bca27620aec53d0041026e3cb8799035a070404d9426821b33140c88673168102be0708cd91a1e318c6338b8116f6014c5a786e5021a00cc2d494f3015d04ae0b381f5032e3f12074c047232a455c5f2406b90f24642013c0270e9201aa06ac5750759022e01081a10a0e1bbc08485be80d754fc0069627001a01ac045882313ce1dc44e780270e5e316c5d58a4f02ba2c7a045c06b01aa208c4f48c63011632d458d8b1d1f562c92045c027001a01ac3b8872f0b12273c3aa882313d2279c4f98c63124e316c5d58885011617940748a59165a2dec581926907861eb402b83231fbe24041c98223049a0a3a074cd4d1a623334783865d06761774176810b06e9022e006882313d2318c4e787711ce2208c4f38c5b193e208c4f38c5b1756009c397815d164501ae010803501aa009c0cd882313d2279c6318bab011606bc074816b0f423e1c41b81c9077604ac40d816d05fe02e4035817f09ba19749a7416d8042206c0e481ed01f606941b081e729d6301a095c021006a03540cd882313d2022c0138c63035e03a40b587a11f0e20dc20789cf077607243da89e71756249c09582ff017205fc54c865d03a104ae0108f870392073c65b86ff03da03ec0d2815702da007c0d982d5180e113c0fa83610506121c32e8319073604aa0b6cf8702da05c4401825e82d703a4013819b01aa1f5437f87970f32460c213874681d3008401380d501161f5437f81a302d632dc074834482d700840b58026835f00d4073c09502fa20d2045c0210336208c4f38bab18b6009c01a81a101ce022c0e280bf2c46197469882fe83371d54013417f904e0e1c4f3416b8dfe0abc1a2415d86460ffc924928b1585039e01081a30faa1bfc353859302fe06cc3aa8427180d03563a98026811720944f38c5b011627a46318095004e05f4934408b83362cb203dc82713d2279c4b78bab1a4e0cba017c02108f203fc30091250b8203e435e802f037900e61918fdf06e20444533402781ce003401a8039004e07a441389e7175624b48708b290dda05aa013c021007206bc073808b10c61a3403d80270b12179475289c7193a343406a89d8804f05740738039011601ec00690e1104e27a449e8c6318ce039c01a8ad716362bbc58e90030aee168c73688391be60ea42d080db0582009c10181fd27c905763b081ae811700e40d780e7001a208c4f88cd50ebe00040738035104627a4631944921c2208c4f88a1d13de2f9c4f48c6316522c8c58d88351df20ac43d4883904ea35141684039835e039c00681e900721d8407b953301ce00d4376882713ce2eacafe815d110100e601c81e9025a039c01a81bb21c2076201cc02103d204b40d780e7001a00d441189e913ce318c5d58d27289200e403f87bb011657f4879888083d31d7c0d741db810e2b6a045cb530afa022a05ac275208a02d201cc0e7001a00d40ec882713e228744f38bab13de2f9c4f48c6318ce00e46198086807328e45a58b45165e0c8c8ad803883b328c40ec407b8d1a218c03d41d9810e2c720ddc0210bfa218c34694111d4a327468c41af8486039a0b5cb1f163605762be82e681cf589ca9990e11462273c0ae80e70ec21d7c4138aef1636279c645843714ae316c4088813064a0c9c0cf87cf1e0e1d020aec0e702ba2e0459689cf0646322c3b08b0282bb06bc0b58b27169207a45be815d16ae3b944128edb02321f243e59503042e3a2a0aec16b03b21abc2e1815d184d05ae0f481d90d5e06bc0ed816b037507a60d780e71dce077e01087b10df20abc3cb8693103a06aca9386dc80cf225c9d8806683b7208c4f38c5b13de2f9c4f4889f18c6319c0ec86af035e06eca2a946f1ece1f0c3768dd31e5a19f49c98eb305d621ec1fd94fb12ca15c427687808377208c4f789e717ce316ca3794550dda) (q (ReplayFast.packedGroup 6 0x10600c8035004e003402980cd005a1d84412802f01ee1bb44f88a1d13de2f9c4f4893d18c620d415888390f520eec0ff801b02ae344457a8a3d1a8a0102029c02d0e92014a010c38d0041006e00d802084130b940104207858a0082102c2330041080e16e802080ff01fc01040cf819e00820ffcecd0041017602e802083fb29d401041f9843600820fac4cf004107c62a8802083db14a401041e99d8600820f3ca2f0041079664380208297052c01041d9ab7e0082027c04f0041016e02d802083a7238401041d1852200820e7c419004107267bb8020811b023401041c78d2600820e0c9c70041038607087da837b31c401041bb86ca00820dccd71004106be4048020830f061c01041ab865600820cbd1d500410646a668020828f051c010417f9fb600820b9d623004105b69fe8020817b02f40104153a85a00820a8d411004101a6034802082874b740104141a5be0082098cccb00410406080802081ff03fc010411986b60082086c0e1045d040e1ae802081f70d7c01040cd865a0082057c3dd004102761ab802081370904010409984760082043c2350041014e0108019006a009c016832d013200343b0812d1be6208c6c289ef13e20b045f38a1d015e28e45798b45293e2d2c1eb82b114de2d24020d0451c661f14168402d8486006601380190ec204b4029804114b22c0c59f8823013600b40438b4f00962d740a9809c805b010400c802d013b1d245c0402d8136009c00c876100a6010441189e7175627bc5f38b3f1606296412a815316ba17c40e5802d170a411413a8743090e122c2f0810b06ea0dcc1f98354805b0084066803d005a00c204dc0190e9200840298041167e00643b0882313d22c0c52c812d1702054c5ae809b001201fc5a7409b808229645c08053167e009c00c876110462c0c0a98b5d04aa2dcc4f88a1d13ce2eac4f78be713d2318c04e90031be636141dd82c100ce2e14158904504ea0e9c3a18a6f154a29cc2458a93037200dc1b640678042068c04a832d0df200f4462809b060606fc3c98166808300643a4806700a6009c00c87610082208c4f789e717ce316c07d804b01fa03dc69886730dc103f6010832d0df2082c8ea8a6081f7208c4f38bab18b627bc5f380fb14722bcc5978b4907ea3c1c9738255275e2f544088327091d03ee09680ae809700842f880ff2822162407e847b2931010601080670032025441189e718b6012c03f831f00820bf2025c12d0095019e00c874900cd027601087b11a1a0f7c0b980fb037a42ba033c053004e00643b0812d013a040c3578057104227a44f38c6718c6316c0ea80d501ee019c796956716ae046408640d581aa008208dcb57021a15d41024067904227a463381d518c6279c1fc8067021b316c5ab8b4916fa15d4661813080cf0fe41fb882113d2319c0ea89f3110a27bc5f38c6313ce043480180671662288c5ac8e3f04ea229a086cb2f16822334a4f8d208207008404e8019004e20844f3831f01ab066c0d58ec2813b009c02980190ec2170c41189e913ce27cc6318c5b1756221404e86af00ae0fd466688450f820354474903b02060504801830b021a2df49d783fb17762254535928b150a00dc2298eb8821b211c4228ccd0f9e229c0dc843681ab1be42a28030813b038400c8761104627cc44289e71756316c4f48c6318ce170c029870b025a025404e83f5199a21143e080a911d230f481d81030282400c6f98f7906162eec5f481e5073d02a63d886f901350276010802701fe314ca084071814a0012033c46b00ce0352029c75f0031012e05781d2803302a409680270032012c41189e919b2319c631809d00e229645bd8b03167e014c5a78fb52006021c1c2800502fe07245c08f870dfe1f5413340718042027441189e718b627bc5f389e918c60064096802700e236146f982b707761e84160810d0dfe1f540448ccb07d651b4527823f015e2d02086c12d02363364687810c823702bc5a3410d825a02bc06ccb491e0e065a038c07100410276010804b1046279c62d89e918c6336400c802701fe17f406c96230b82027407c8451229611049548ac91f690366010832d26da0adc1ee8809066e0a648a98c490606033c2268bb0813b008402b85fd01fe043202bc021038a0684b11404b815204b406c8057032212e43a9812d104602744f489ef13ce37cc2e18cd919622f9c62d8bab002e343c3b8804b15f62dd412a8f0725ce469c1fa924506ea225c193811a80973614160812d1e0e0f5c136815111160fd457e8ac30096455c4224057804202a406c80190c0e009c07f87531046050c4f489ef14b22dec5818b8119b2318c6588be70dca43d47198e7700ae15044e9816d0c9e36449fe87d3043a48d20b6c02101fe0b4c2e093fd08a2104a0a1c021004e0cb441189e913ce318c62d810d26da194432782b707ba0a641d88c4905920edca368bb1003a0822086cf3513910276096809d010e20846c2810d168e2d244f489ef13ce0f541fc83d717ce316c0a840d980420064038c027104a27a447e803d000a071c052802da5ba0a64638400580420cb401e819b000900660168095004e20844f48c63003220d415b87a101b100660548019005b02a40968027097205b452c8b7b160600b45b989e913de27c41278cd918ce318c49e8cb1143a050c068807116ba) (ReplayFast.packedGroup 6 0x316c4f48c6318ce00143858577107220d410082c1200644ec28b802317d101364f48c6318ce006401380cd0ec2082c0cb8595006200de41c83bb1cd20812018c7b10df2231401e802900ce0e440df81670a3a050a016c82313ce316c018807300c200c441189e71a4e2eac4f78be7000a00640138761017201d4034802d14b22e045758b03170a411412a81690e86013411c402d9046279c62d8005004e34c432e80370ce64db4016406996ae288ca3f402d834200b422486fb030100de41189e718b600dc0349466806f006417e80371e5e30f2034c82313ce316c034801913e23354000802713e6221450e89ef17ce27a444f8c6307124b9c0388b5316de30f47998f670dda374c7598df1010a21ec3d4890112ca23ea034c01915ca2b9c56e8ee915c10186018882313e2287466a89e718b627bc5f389e918c6001400c802700e61d8405c807500f61d7c034800100c101ee2c485e5038205aa03ac07501360502034c0050ec201a2039cb4f07ea559a034c019104627c466a800113e6221450e89e718b627a4631807300d22b941fa8afd16fa078c185818d053901a600c882313e2335400089f3110a28744f38c5b13de2f9c4f48c6300e201a2039c10716dd01c697381e305ad01a65738eeb15a501865c08aeb16062e145b98b3f11ce02d201bcae515ce37ec5704031904627a449e8005004e1d8401880fd0df21ec40138b4f168200dc0148095168a25d4054403798ba15f433987c1220a1872018c0050df21ec43b0882313e622144f88cd513ce2eac62d89ef17ce333c00c8027019a0e24000803116922d3c56d8af325ce02e48d283f500d24ebc6989245036e2114a81830b086e165432e80d310220c9c3e0810b0222067c0448897114229cc2438741119e00dc53785e1165e0584216850b0bda13240ae81c2806300143d887611046279c62d8019004e1d7c05c820b032e015403083e1006101562c485e5038201540e74061812a3bd401f405582e2026c0b54031827e08741a4817102a500a603880af019a00f44a68070800b090c002402381ea29aa00bcf910f01001627e800500321dc4018882113d227bc4f389f118c632c46ae8c5b19aa00a400080550046005c0ed86af169e2d1c57992030ea62cbc47388350f56011c136889512d222c479e80e10e260d4420e8aa680ab00a4002882113d2318c01386ff0faa151403880e68063009c00286ff0faa151400c80290172018400c80b9004e03343cb80070296091404684f9028100a63aa8004802b1624066802d0042079c380817b00490016121800509f9002e014830e800b1dc400a801900aa002c00282c30062208400b89e913ce28e456d8b4716922bcc5a0909b029100c600c8015169e2c0c5bd8a5917022bac5ae8e8717a6208c372846308b6038c06d89e913de279c5518cd919622f9c6938717246a420461a826d14e50016013803d0062001403980a48063005400c882313d2336468789f1143a279c69389ef17ce32c46318c6700aa002c0d98b4f16062dec5c08aeb16e62d748f68bd320061b944058f1902664e9422d80b3153d002e02a8771104627a44f789e719b22f9c62d8d0f001637cc6c282c1002e2d3c06c8b468047006400b802303b5002e013803d001600c4039c0af053206f2005c0150032208c4f48cd91a1e27c450e8c630b8601540d98b4f16062dec5c08aeb16e63134372888303c604cc801800b0d723aec29a80ba80c31ecc0dd4055802a006405c8027019a37cc6c287a10776081c4548c4929d602f2029c589019a039401e8143079a06f41c88299021100ae0fa81f100ee0a64188401589fa003400a40178aee009c1c488211b0a3ae44f483d707aa00ac6338c63127a01b441a851700c621e44b288cf250a10c402a401589fa1dc400b8269002a209c4f48cd918ce318c68780530aee20e441a82c1001201b489d900301b6145c5f48061064a490a029cb4f168e096c5a44023968a3cbc5a74015804e005c1348019019a00f400a819b104227a44f389f319b2319c6318bab110a343c0d28b4f16f62e045758b7324061b94a7990031b0a078c44a889907760a4c48583b309860fac1b340179be6005c00680f7002e1dc41348019104627a44f38cd918b62eac6938d0f004601cc0298b5d15d63a1408a857d0ce219d403d8e17064a0c9c065405384b6014a039cb5702f22e02011c82313d2336468789e718b6005c013814701ee1e840118b8107ea26ec4228b6d0f8217949b6800702ea07b2011c027002e162441189f1143a33544f78be7028e16741348019019a045c5bd8aeb0f5a1eac372811900e636141dd83d704da22544588023013a2dca011c96903c6220c07080230d7204a41424119804e03340a180770202076208bc58913e622144f38c5b002e1dc412d83f51376540c35d8b6b17d217940e08f30813b17943a7813d0232009c066809d041103de00b81a1004e00640668015028e039401e814300ee0ecc08081ef1bc5012e025807e8147183c45040539e6a2d52020c58903fa0ada012c187004a0684189402d819a068440e4019804e00640508019001a00d441f812d00a620944f48c67005a07540048117168900b60168749005a00bc00c800d0ec2014c412803501ee01045ab8a4d01462db2020c02d005e1d840298041148a2be45a9897d1669)))) (q (q (ReplayFast.packedGroup 6 0x5fa026c17301f23f54a3682c6804b000401d841f016212f403c80ad0ce6049c0124039800201e4066841f028e00e402d936d009200f49528a0d123a389c816807d031e021c2d580df0496289a01ec001009a01e42be87cd0f9e20d441c83d70079013600080790ce627fc4fc8d2b18b62f8c0c780ea807b0004001804900f209b43678a728073000400180790ce615f405680f31a5a049c01283f70f9e2124723888f14220f5405d8fc2804b15f4696867301e600946f889811342282c8798f1918de493a012c0030f5a2a945358297133d005e000800700f2006c022803b083e0094015800f007202c425e80050cfa19ec539800100be15d46968013015600ec372895d056e27fc5008977138a005c70440398002011400d80250056004c00380790076017c20f800f260600ce3b5807c805700040148010804b000400d841f00ba000420f801b000e01e401280491dc602b2012c0010076015c07f80d1015a009403e803d04f1001e0008003008a00ec372841f000e012402980330162313425e802b00be15dca59803707ea095401c8a6f14d629cc0fd8111132900de8d387cd141a282c713893d06de1cda015c0010076107c022803301620134003801b019a17942c481c1071e1f040078fc70056052c04687050a8900ce0008053009a001c00d8045083e00cc06f8037028e00aa019c0010006012401d86e5083e017c2bb80df006619e433b803900c21f3c90a88450f5a1eac50687211129018600180390aee2284539826d00e220d201cc3d7007100ce2bb8d31265a283450587ad12ee234c6318033064a400c0c5913a805717942c4936d038216dc7c380770a362b240154053800201ac026c001000e012405681e3083e27ec000801b01be01340298010809b000401b841e800f0004001801b008a00ec372841f009a17c403080b1189a12f4034805f296601b42bb80df04aa0e3c3e0800f0f9a001c02180730cf229cc0c48a6e80e7000420f8d31141a282c48e825d06ea042c0d44007800615dc37294b3000e19e44508a7314de400c038c72113fd001e698932d141a282c3d08e2704ba001c39d881702c901b6000804d00d7006c20f805d81be0172034c0010162033401d841f008a015c07f858904064f8c32780af035e05b41c794eb0f82003c683830300cf1e6ca36811e80c30004026801b019a011420f826900b6037c02e80610cf219dc3b5800100be00ec372807d00860ab44508a7311c635bc00187ad04da400c1eb89ff048e26b4192810d18290186001800100be04b45fd8d3080bb000402280290156004c6a38f2c809b000400d80cd0076107c056804d0cc6001400880ff0406054401685270286083c31f816c809b000400d803b083e011402680b100c2004402e4061800202c4022805300bb003c1c7404d8002006c066841f01be00b400880378026003c90a402d80ba080a013c67321e1006e00080970002000c013805f083e119c1f783c3008a00ec372801b00f215d409d814d025e03b44fc867d0cf624a4506926920060e4c6a6826d05d229ca00dc001004e017c00d86af08ce0f0c022803b0dca107c2e1813b048e0ab40168113196a1f344fc88a7124a06d479d402d800243c423340278002000c0168467003a006c0138049083e0fbc1e1804500761b9409d876b00fa0ab401b86190cf219dc539826d0073077403740378002000c022803b083e119c1f786e51a6204bc5e18a0d0b0a160c48e8038805b0004233801d0036107c878865d017d002e0e285e50015009e07f81d300b617f40b993e3038e16f417981e480370004233801d008a004400d8001012d008e506891d01e10076000816e8037000420f80ad0036000402490f708cd006e000800308ce107c0568a7107de0f0c01d86e5009e01f4155801b00f2056467c8491111e4c540938a0b069a204c3d6806b21b5006e000804f0342119c20f820302a201748a5811321e220643e0865d025500666518842800b000420f80ab001e3982001c003000300b400c8027004600dc00d8035000a033441389e913de27c44f98c6718c62f9c66a888500020f8410280d7020a01b40988b4915b62d2c6158ef911ce019c297889d02bd006e01b80050ec20f8401380050046006405c8075006a033410280bd0202026400e801b05f2031200ec035019a0ec41d982a5018a024c00e4037801a008a016c7490009008e0028749104627cc44289f119aa27a46338005003200b42ce80231a9200dc0268b8115d62e145ae89dd00ce0e0a026c82313d2319c6a4859d13ce349c62d8c6300c2046c41189e918ce35244f38bab18b601345ac83f51ec2045442282130e6a0dd2026c82313ce316c0c689e918c6400c4f78be70dda3cb449783f900d100de0168019104627a46318c67000a009c066803701a9008e016882313e622144f88cd513de2f9c4f4889f18c6001400c804d004629645c08aeb170a1bb48018ef90066019c03487c51d523d4c29c849519ee1e02034c89d18ca37ca033c019004e03340eb83f3069e019c21240238b86208c4f9888513e2287466a89e718b627a463180050032009c066802300c20004038818d07ea01a40c68df303c61ea414e4071803200040308027019a2df41fa92e700e201a65f28775069e019e1dd80d70409018600c8ae51b2e2b9a011c82313ce) (ReplayFast.packedGroup 6 0x33405080ad106a27e45028937110a005c0588019019203bc193832509d213ac43682cd06160d1c1eb81e100dd006600780cd000a1d4c1018151153a149c380847e802f00040568835140628744ff8d2b135a00ec02781b9005a01f410e807902b21c6c78e8f72801f0004004800d0246004c0558035007620d44ff89ad027603240a884511f610026000841f0012015c00b80791e6a282c63182b7001e002402b80050faa013200bc001001e00ec002858902a201040fe845113fe02ac0098248801f000400485fd00ae107c233813b001e009c03c400f87de162405b40098002107c00280ad012a0024007866301864cb2007c00100120254003841f000a034400a817d02b24cb2004c001015a107c2338a710002001c20f846707de0f0c04a8005034205f4934845f13f205642f58214800f1d54002c001000a00d400480790afa001c022800d01561bb400980a1029a119c4fc926880130004002800710c6011400680ab0dda004c01a821f08ce0f0c004805f106e15dc0a689f8801300140aa8007800200140068013015600d402280ad000e1c2c004807902b215f46f88981134243cc03e800f005e017c41a8aa124e2202c4ff84eb12ee0654704400f8002056402c80ac801300040028035015a011400680ab0dda004c004805f106a27fc5018e27143a189c1928327001e02c400b80030dda36f477c887d0e81005e0008051000d003e3b08006801300040028007006a02b40068013008a162403f8049147e119c0668761039202c405c81d104aa03ec0818177043a0eec03e883b008e0e8c4ff40078002000c0028035015a011400680ab0dda004c01d883513fe28045018977138a2874365800700be15dc448800900f2320493887211a2d00260008003000a00340098045007602b4003805f112200d42bb80ab106a28044e286cb13fe389c4d689f90b8600243328bad1df2028c6d9400980061bb43138327064a15dc41a8a01138a1b2c5018a1d13f224dc4ff8e271542064c275886d12922b3424d87c704b21cfa003c003000200140068013006a011405580ad106a28044e286cb140628744fc893713fe389c69586ed000e01e40ac80ef0192019487984e509d60c94193804900fa21b40278acd208a02c2003c001000a00d400680ab002602b400380cd008a20d450089c50d9627fc71389ad0076003c0588bad04aa3be46d9821d04421d0c22880bd085e05441dd80490012078c2c2806f07e604d2007c0010006001401a800d0156004c0568007019a011441a8a01138a1b2c5018a1d13fe389c48e89ad007600b40248009102616142c1876b00fa3b2406e8db314ce12ec3a14009800202b402481e3006a001c0228835140227143658a03143a27fc71389ad00761bb44698325064e002403e86b31df236cc33284550269002600080490b12033401a88351402271425c85e7192630ac004865d0bba217455687c1264e0ee2004c003106a280c50e8aa11b1e139427580c70ac1001e0008003008a20d450089c50d9627e449b89250dda119c09d814d07860fb43fe839302b60a1c1458289074900160008045083e001400b800f00be006400380790002000c35785770ec202c43af807d023a12441988d2d130226141fc83f7073a0022003c001083e061400080030032005c007805f0aee001c002841f008a1be43d88761118a02c413280df032e095400d807d003a1e5c3e087d91b5221140d38811064e283471382a8803b000402280b100fa095437c805f0efa54a4396821d003a012405c804704e223c447781ab1756029a00ec5951f2e17c42f08121030649e200dc75f00090066000819d001f000400b8005083e011400c80ab001e1bb43af807d02c60004002841f002e0064009800f17f202b40038761019a01ec057809b017900660008007000a005c20f80450ebe01f400c80790ce6124400d801d0f82020a00ec00100f21be42a2936d03f20fac131401b8002107c339875f00fa02b400d90f30f823b1a00cc001008a001c002876101621ec400b841f0096082c05c819700aa02b400d86630dea1f044088018802f000420f801d002e00ac0c240178002005c03c8005008a008c01280ab00261bb43af807d1d023482012c005003a06840f440238002001400e841f0f82003c0a7801a803b0004002841f08ce1d84058801d0f82008c5d2401d8002119c012801d03be0012012c001083e119ca8780010006068420f846707de0f0c00b8079000a01143e0800f0df21ec43b087990f2e1d7c0588283035a01f4045849108a2006c02b81c50092442c4a8894f124e2aac08783968037025401f40178002001420f81a3000e00c40c240078002119c00e8001083e119c1f783c3000a011437c87b10ec202c409d80f104aa0d4c6d440058002000c20f804500761b940038079002e15f4339801b00be00143b880250162313425e94b3006e00cc5068a0b1a56318c49e88352006466430e826d00c629cc4b281b109de125c2e9403380023cd403c40258002006c01d800700f2107c00b867300be01145e38032803700040038079083e005c339801b008a00ec0028001083e00ec01c80b1071e000401d8039004a01e420f86730afa1f04026803d26da02bc3da8299037a341c0ab83eb0c3e4b64527404d819a03fc026936d0c9e06bc2a2829900ce)) (q (ReplayFast.packedGroup 5 0x1e8c3d687ab0dfe1f543a9800f008619dc33c913b12e625dc62d8bab126e27fc4228cb520060cec53588c90f2e13840478f7a801f000402f8d3104ba282a005c0432275001e000803b001200d420f801100320124005807901be005c021801d000201f403c86af006a107c0148007002a02c2005c0010012001400c804900221abc01a841f0076017c2e1821900fa037c00380b1001602ac00981eb135226c44d98c5b19aa23dc1bf80e91a61002e00281a30dfe003c255800a803300040088035083e00ec004805f000a1cbc00c80790aea037c00f87710dfe1f54014800708ce02c401082830f321e843fe9315264a06d433d82e9067500860008467078604ec50d8393061224a4493820d1416333200fc00101be107c00ec0130002000c09180ab00be15d401d82b7242a4cb44ff87cb0f9219f439088a08037048c233813b2422020200cc001002200ec00480050ea6068c2f8804306d60d8c25684ab024249e414f8745003202ac0098fb117b6280415b4019800a1f7c01a80290f1e4ecc207897e802f1d4c00240118002002400880ab007600143a980430331005600080030012017c02380c10aea119c09d83ff2c5e4bec48d891f157633646338d5d12ce0e1479e400f800a1f5437f81a30396178c3a38aad084e07cc0a287988017071c40e4009800a1d2400080050012012400580350fba0034091800f003e1c0c0e380150142119c09d83ed04de01e464c8655039a049200ac001006a02b40328a9d00f1003e000800b001a048c00287dd006a0024024800f0142119c09d83ed04de01e411485e51932195453680ce801f000400480f90016003400980ab000a00d4024803b015a38ec0f1883500ca119c4ff8a0300f203344d688c1143a3edc010814b0eb601f476486b30652197409c86c902160cca005c0010012012420f800b01be0244000801703ee007c06f80090016005400780cd083e00ec00285890bca1d4c003822700fa02e4055801302460eac0c88a0b211e0dfc6988f0710260c9c3e5865d026a176c2758455090e3ec445189b0802f000406f800b083e0024024809101f2005400480050bca1d4c06784ab002e1a3c752400b8002005400780cd083e0024024803b000a00a400580ab01be01e408a875300fa001c05880b9008e064445f891b12a22604505813706ea4ebc6e682311e66027c1288134802f12ac53485de802b0004007841f0012012400280ad012a3b8c03c80c31ab61d4c00a400f8002107c004804908ce003c09d801700f244ac6e2401787de16242f280b6801f00040568467001238ec02440098002000c0048035001a02ac0098123001e) (q (ReplayFast.packedGroup 1 0x1c2bb801100060034050801a80070004004805f000e0014001883513fe1d4c4bb800a80070004001800501be107c004805f000e00ec39787a10026) (ReplayFast.packedGroup 0 0xa1d24000800900be))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458782 : (runProg 6 (evenMask 217) (s2458782,get4 s2458782 0) p2458782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h32 h44 h46 h58 h59 h61 h62 h64 h91 h116 h120 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458782 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 (R u116 Z2897 116) 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z804 1),Z3877,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1549,Z2264⟩,⟨⟨(R u7 Z295 7),Z3335,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z998,Z3962,Z998,Z998⟩,Z1743,Z2406⟩,⟨⟨Z466,Z3524,Z466,Z466⟩,⟨(R u71 Z1156 71),Z4045,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1892,(R u121 Z2528 121)⟩,⟨⟨Z633,Z3718,Z633,Z633⟩,⟨(R (R Z1422 u91 91) u96 96),Z4157,(R (R Z1422 u91 91) u96 96),(R (R Z1422 u91 91) u96 96)⟩,(R u57 Z2080 57),(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z849,Z3901,Z849,Z849⟩,(R u32 (R Z1608 u28 28) 32),(R (R Z2300 u46 46) u61 61)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3385,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1048,Z3982,Z1048,Z1048⟩,Z1774,Z2427⟩,⟨⟨Z507,Z3578,Z507,Z507⟩,⟨(R u57 Z1226 57),Z4081,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1944 70),(R u116 Z2571 116)⟩,⟨⟨(R u70 Z677 70),Z3759,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1457,(R (R (R Z2138 u44 44) u46 46) u58 58),Z2753⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3231,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z889,Z3921,Z889,Z889⟩,(R u65 Z1675 65),(R Z2327 u125 125)⟩,⟨⟨Z391,Z3434,Z391,Z391⟩,⟨(R u6 Z1077 6),Z4002,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1812,Z2465⟩,⟨⟨Z559,Z3633,Z559,Z559⟩,⟨Z1286,Z4113,Z1286,Z1286⟩,(R u7 Z1977 7),(R u116 Z2623 116)⟩,⟨⟨(R u71 Z717 71),Z3801,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1484 32),(R Z2169 u122 122),Z2806⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3296,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z945 u91 91),Z3942,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1707,Z2384⟩,⟨⟨Z433,Z3489,Z433,Z433⟩,⟨(R u7 Z1118 7),Z4024,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1852,Z2487⟩,⟨⟨(R Z601 u5 5),Z3666,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1320 u122 122),Z4133,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R Z2034 u56 56),(R u120 (R u116 Z2686 116) 120)⟩,⟨⟨(R u32 Z755 32),Z3840,(R u32 Z755 32),(R u32 Z755 32)⟩,(R Z1528 u96 96),(R Z2221 u123 123),(R u120 Z2839 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u120 (R u116 Z2903 116) 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z811 1),Z3881,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1575,Z2268⟩,⟨⟨(R u71 Z302 71),Z3351,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1019,Z3966,Z1019,Z1019⟩,Z1748,Z2412⟩,⟨⟨Z473,Z3547,Z473,Z473⟩,⟨(R u32 Z1168 32),Z4052,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R Z1904 u69 69),Z2537⟩,⟨⟨(R u6 Z644 6),Z3724,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1428,(R u121 Z2093 121),Z2730⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z858,Z3905,Z858,Z858⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2304⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3408,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1055 u69 69),Z3988,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1784,Z2432⟩,⟨⟨(R Z525 u91 91),Z3593,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R u57 Z1234 57),Z4085,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1950 70),(R u116 Z2580 116)⟩,⟨⟨(R u7 Z688 7),Z3775,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1465,(R (R (R Z2143 u44 44) u46 46) u58 58),(R u62 Z2762 62)⟩⟩,⟨⟨⟨Z162,(R (R Z3236 u59 59) u64 64),Z162,Z162⟩,⟨Z897,Z3925,Z897,Z897⟩,(R u65 Z1682 65),Z2359⟩,⟨⟨(R u65 Z403 65),Z3441,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1091 70),Z4006,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R (R Z1825 u44 44) u52 52),Z2470⟩,⟨⟨Z569,Z3644,Z569,Z569⟩,⟨(R Z1294 u58 58),Z4117,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z1993 71),(R u120 (R u116 Z2674 116) 120)⟩,⟨⟨(R u71 Z726 71),Z3817,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u62 Z1488 62),Z2188,Z2820⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3317,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z951,Z3946,Z951,Z951⟩,Z1718,Z2388⟩,⟨⟨Z442,Z3500,Z442,Z442⟩,⟨(R u7 Z1126 7),Z4029,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1866,(R u57 Z2496 57)⟩,⟨⟨(R Z606 u5 5),Z3690,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨(R u27 Z1336 27),Z4139,(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R u120 Z2045 120),(R u120 (R u116 Z2691 116) 120)⟩,⟨⟨Z769,Z3859,Z769,Z769⟩,(R (R Z1533 u96 96) u126 126),Z2252,Z2844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2927 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z830 65),Z3885,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1583 u91 91) u96 96),Z2273⟩,⟨⟨(R u71 Z310 71),Z3372,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1032,Z3970,Z1032,Z1032⟩,Z1754,Z2416⟩,⟨⟨(R u27 Z480 27),Z3566,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u120 Z1193 120),Z4056,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u6 Z1915 6),Z2551⟩,⟨⟨(R u70 Z661 70),Z3739,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1449,(R u121 Z2102 121),Z2739⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u116 Z3098 116),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z868,Z3911,Z868,Z868⟩,(R u1 Z1647 1),Z2311⟩,⟨⟨(R u1 Z373 1),Z3415,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1063 6),Z3994,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1795,(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨Z532,Z3615,Z532,Z532⟩,⟨(R u121 Z1252 121),Z4103,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u7 Z1962 7),Z2607⟩,⟨⟨(R u7 Z697 7),Z3782,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1476 u125 125),Z2156,(R u120 Z2780 120)⟩⟩,⟨⟨⟨Z188,Z3247,Z188,Z188⟩,⟨(R u27 Z903 27),Z3929,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1693,Z2368⟩,⟨⟨(R u65 Z411 65),Z3452,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1099 70),Z4014,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u116 Z1833 116),Z2477⟩,⟨⟨Z577,Z3653,Z577,Z577⟩,⟨Z1303,Z4123,Z1303,Z1303⟩,(R u71 Z2000 71),(R u120 (R u116 Z2678 116) 120)⟩,⟨⟨(R u71 Z732 71),Z3823,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1493 32),(R (R Z2195 u44 44) u59 59),(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3321,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R Z975 u28 28) u52 52),Z3952,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1724,Z2393⟩,⟨⟨Z450,Z3509,Z450,Z450⟩,⟨(R u71 Z1139 71),Z4036,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1876 u5 5),(R u57 Z2503 57)⟩,⟨⟨Z613,Z3701,Z613,Z613⟩,⟨(R (R (R u27 Z1345 27) u28 28) u59 59),Z4144,(R (R (R u27 Z1345 27) u28 28) u59 59),(R (R (R u27 Z1345 27) u28 28) u59 59)⟩,Z2059,Z2700⟩,⟨⟨(R Z789 u96 96),Z3863,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u32 (R u27 Z1539 27) 32),Z2256,Z2849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u121 Z2943 121),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z837 65),Z3897,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u32 Z1589 32),Z2289⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3378,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1039,Z3978,Z1039,Z1039⟩,Z1763,Z2421⟩,⟨⟨(R u27 Z493 27),Z3572,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1216,Z4062,Z1216,Z1216⟩,(R u70 Z1935 70),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u70 Z670 70),Z3754,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1453 u61 61),(R u121 Z2109 121),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z878,Z3917,Z878,Z878⟩,(R u1 Z1659 1),Z2320⟩,⟨⟨(R u1 Z382 1),Z3425,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1071 6),Z3998,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1799,(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3623,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨Z1269,Z4107,Z1269,Z1269⟩,(R u7 Z1971 7),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u7 Z704 7),Z3787,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1480 u125 125),Z2165,Z2786⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3260 u123 123) u125 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u27 Z916 27),Z3937,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1699,(R Z2380 u126 126)⟩,⟨⟨Z424,Z3471,Z424,Z424⟩,⟨Z1105,Z4020,Z1105,Z1105⟩,(R u116 Z1839 116),Z2483⟩,⟨⟨Z583,Z3660,Z583,Z583⟩,⟨Z1312,Z4127,Z1312,Z1312⟩,Z2005,(R u116 Z2682 116)⟩,⟨⟨Z746,Z3833,Z746,Z746⟩,(R u62 Z1499 62),Z2214,(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3327,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u116 Z990 116),Z3958,(R u116 Z990 116),(R u116 Z990 116)⟩,Z1733,Z2398⟩,⟨⟨Z457,Z3517,Z457,Z457⟩,⟨(R u71 Z1150 71),Z4040,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1884,(R u121 Z2519 121)⟩,⟨⟨Z622,Z3712,Z622,Z622⟩,⟨Z1415,Z4150,Z1415,Z1415⟩,(R u57 Z2072 57),Z2706⟩,⟨⟨(R u1 Z795 1),Z3873,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1544 32),Z2260,(R u120 (R u116 Z2890 116) 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u120 (R u116 Z2898 116) 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z806 1),Z3878,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1550,Z2265⟩,⟨⟨(R u7 Z296 7),Z3337,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1004,Z3963,Z1004,Z1004⟩,Z1744,Z2409⟩,⟨⟨Z468,Z3530,Z468,Z468⟩,⟨Z1158,Z4047,Z1158,Z1158⟩,Z1895,(R u121 Z2529 121)⟩,⟨⟨(R u6 Z635 6),Z3719,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1423 u91 91) u96 96),Z4159,(R (R Z1423 u91 91) u96 96),(R (R Z1423 u91 91) u96 96)⟩,(R u57 Z2081 57),(R Z2722 u61 61)⟩⟩,⟨⟨⟨Z35,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z35,Z35⟩,⟨Z850,Z3902,Z850,Z850⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R (R Z2301 u46 46) u61 61)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3386,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1051 u69 69),Z3983,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1777,Z2429⟩,⟨⟨Z513,Z3579,Z513,Z513⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4082,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u70 Z1946 70),Z2573⟩,⟨⟨(R u70 Z679 70),Z3760,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1459,(R (R (R Z2140 u44 44) u46 46) u58 58),(R u62 Z2758 62)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z892,Z3922,Z892,Z892⟩,(R u65 Z1676 65),(R Z2328 u125 125)⟩,⟨⟨(R u65 Z396 65),Z3436,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1079,Z4003,Z1079,Z1079⟩,(R (R Z1820 u44 44) u52 52),Z2466⟩,⟨⟨Z562,Z3635,Z562,Z562⟩,⟨(R (R Z1291 u28 28) u58 58),Z4114,(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,(R u7 Z1978 7),(R u116 Z2624 116)⟩,⟨⟨(R u71 Z720 71),Z3803,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u62 (R u32 Z1485 32) 62),Z2170,Z2817⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u120 Z3298 120),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z948 u91 91),Z3943,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1710,Z2385⟩,⟨⟨Z434,Z3491,Z434,Z434⟩,⟨(R u7 Z1120 7),Z4025,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1857,Z2488⟩,⟨⟨(R Z602 u5 5),Z3668,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1321 u122 122),Z4134,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z2035 u56 56),(R u116 Z2687 116)⟩,⟨⟨(R u32 Z758 32),Z3841,(R u32 Z758 32),(R u32 Z758 32)⟩,(R (R Z1529 u96 96) u126 126),(R Z2222 u123 123),(R u120 Z2840 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u120 (R u116 Z2904 116) 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z821 65),Z3882,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1576,Z2269⟩,⟨⟨(R u71 Z303 71),Z3352,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1022,Z3967,Z1022,Z1022⟩,Z1749,Z2413⟩,⟨⟨Z474,Z3550,Z474,Z474⟩,⟨(R u32 Z1174 32),Z4053,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1905,Z2541⟩,⟨⟨(R u6 Z647 6),Z3733,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1430,(R u121 Z2096 121),Z2733⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u116 Z3095 116),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z860,Z3906,Z860,Z860⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2306⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3410,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1056 u69 69),Z3991,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1786,Z2433⟩,⟨⟨(R Z526 u91 91),Z3596,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R u57 Z1235 57),Z4087,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1951 70),(R u116 Z2583 116)⟩,⟨⟨(R u7 Z691 7),Z3776,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1466,Z2145,(R u62 Z2770 62)⟩⟩,⟨⟨⟨Z163,(R (R Z3237 u59 59) u61 61),Z163,Z163⟩,⟨Z898,Z3926,Z898,Z898⟩,(R u65 Z1684 65),Z2360⟩,⟨⟨(R u65 Z405 65),Z3443,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1093 70),Z4009,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1827,Z2472⟩,⟨⟨Z574,Z3645,Z574,Z574⟩,⟨(R (R Z1295 u28 28) u58 58),Z4118,(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,(R u71 Z1994 71),(R u116 Z2675 116)⟩,⟨⟨(R u71 Z727 71),Z3818,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u62 Z1490 62),(R (R Z2191 u44 44) u59 59),Z2821⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3318,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z952,Z3947,Z952,Z952⟩,Z1720,Z2389⟩,⟨⟨Z443,Z3501,Z443,Z443⟩,⟨(R u7 Z1127 7),Z4031,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1869,(R u57 Z2497 57)⟩,⟨⟨Z609,Z3691,Z609,Z609⟩,⟨(R u27 Z1339 27),Z4140,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u120 Z2049 120),(R u120 (R u116 Z2692 116) 120)⟩,⟨⟨Z772,Z3860,Z772,Z772⟩,Z1534,Z2253,Z2845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z2928 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z832 65),Z3886,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1584 u96 96),Z2274⟩,⟨⟨(R u71 Z311 71),Z3373,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1034,Z3973,Z1034,Z1034⟩,Z1757,Z2418⟩,⟨⟨Z481,Z3568,Z481,Z481⟩,⟨(R u120 Z1196 120),Z4057,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u6 Z1918 6),Z2560⟩,⟨⟨(R u70 Z664 70),Z3750,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1450 u61 61),(R u121 Z2104 121),Z2742⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3101 u122 122) u123 123),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z872,Z3912,Z872,Z872⟩,(R u1 Z1649 1),Z2313⟩,⟨⟨(R u1 Z376 1),Z3417,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1065 6),Z3995,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1796,(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨Z538,Z3616,Z538,Z538⟩,⟨(R u121 Z1260 121),Z4104,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u7 Z1965 7),Z2610⟩,⟨⟨(R u7 Z700 7),Z3783,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1477 u125 125),Z2158,(R u120 Z2782 120)⟩⟩,⟨⟨⟨Z189,Z3257,Z189,Z189⟩,⟨Z905,Z3930,Z905,Z905⟩,Z1695,(R Z2376 u126 126)⟩,⟨⟨(R u65 Z412 65),Z3467,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1100 70),Z4015,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u116 Z1835 116),Z2479⟩,⟨⟨Z578,Z3654,Z578,Z578⟩,⟨Z1306,Z4124,Z1306,Z1306⟩,(R u71 Z2002 71),(R u120 (R u116 Z2679 116) 120)⟩,⟨⟨Z735,Z3824,Z735,Z735⟩,(R u62 (R u32 Z1494 32) 62),(R Z2196 u59 59),(R Z2830 u56 56)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3322,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R (R Z976 u28 28) u52 52),Z3955,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1725,Z2394⟩,⟨⟨Z451,Z3510,Z451,Z451⟩,⟨(R u71 Z1142 71),Z4037,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1880,(R u57 Z2505 57)⟩,⟨⟨Z616,Z3707,Z616,Z616⟩,⟨(R (R (R u27 Z1346 27) u28 28) u59 59),Z4146,(R (R (R u27 Z1346 27) u28 28) u59 59),(R (R (R u27 Z1346 27) u28 28) u59 59)⟩,Z2064,Z2701⟩,⟨⟨(R Z790 u96 96),Z3864,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u32 (R u27 Z1540 27) 32),Z2257,Z2850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u121 Z2944 121),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z840,Z3898,Z840,Z840⟩,(R u32 Z1590 32),Z2294⟩,⟨⟨Z315,Z3380,Z315,Z315⟩,⟨Z1041,Z3979,Z1041,Z1041⟩,Z1768,Z2422⟩,⟨⟨Z496,Z3574,Z496,Z496⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4078,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u70 Z1938 70),(R Z2566 u58 58)⟩,⟨⟨(R u70 Z673 70),Z3756,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1454 u61 61),Z2112,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z880,Z3918,Z880,Z880⟩,Z1661,(R Z2323 u125 125)⟩,⟨⟨(R u1 Z383 1),Z3427,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1073 6),Z3999,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1800,Z2462⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3627,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨Z1274,Z4108,Z1274,Z1274⟩,(R u7 Z1973 7),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u7 Z706 7),Z3789,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1481,(R Z2166 u122 122),(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3261 u125 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z921,Z3938,Z921,Z921⟩,Z1701,(R Z2381 u126 126)⟩,⟨⟨Z425,Z3472,Z425,Z425⟩,⟨Z1110,Z4021,Z1110,Z1110⟩,(R u116 Z1841 116),Z2484⟩,⟨⟨Z590,Z3661,Z590,Z590⟩,⟨(R Z1317 u122 122),Z4129,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z2011,(R u116 Z2683 116)⟩,⟨⟨(R u32 Z749 32),Z3835,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u62 Z1500 62),(R Z2217 u123 123),(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3328,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u116 Z992 116),Z3959,(R u116 Z992 116),(R u116 Z992 116)⟩,Z1736,Z2399⟩,⟨⟨Z459,Z3519,Z459,Z459⟩,⟨(R u71 Z1152 71),Z4041,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1886,(R u121 Z2522 121)⟩,⟨⟨Z625,Z3713,Z625,Z625⟩,⟨Z1416,Z4152,Z1416,Z1416⟩,(R u57 Z2074 57),Z2707⟩,⟨⟨(R u1 Z798 1),Z3874,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u27 Z1545 27),Z2261,(R u120 (R u116 Z2891 116) 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u120 Z2899 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z808 1),Z3879,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u27 Z1552 27),Z2266⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3339,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1008,Z3964,Z1008,Z1008⟩,Z1745,Z2410⟩,⟨⟨Z469,Z3545,Z469,Z469⟩,⟨Z1163,Z4049,Z1163,Z1163⟩,(R Z1900 u69 69),(R u121 Z2531 121)⟩,⟨⟨(R u6 Z638 6),Z3721,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1424 u91 91) u96 96),Z4161,(R (R Z1424 u91 91) u96 96),(R (R Z1424 u91 91) u96 96)⟩,(R u57 Z2083 57),(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z854,Z3903,Z854,Z854⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R Z2302 u61 61)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3388,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1053 u69 69),Z3984,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1780,Z2430⟩,⟨⟨(R Z521 u91 91),Z3589,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4083,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u70 Z1947 70),Z2577⟩,⟨⟨Z682,Z3762,Z682,Z682⟩,Z1460,(R (R Z2141 u44 44) u58 58),Z2760⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z894,Z3923,Z894,Z894⟩,(R u65 Z1679 65),Z2356⟩,⟨⟨(R u65 Z399 65),Z3437,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1086 70),Z4004,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R Z1823 u44 44) u52 52),Z2467⟩,⟨⟨Z563,Z3641,Z563,Z563⟩,⟨(R (R Z1292 u28 28) u58 58),Z4115,(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,(R u71 Z1988 71),(R u116 Z2630 116)⟩,⟨⟨(R u71 Z721 71),Z3806,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1486,Z2183,Z2818⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u120 Z3307 120),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z949 u91 91),Z3944,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1715,Z2386⟩,⟨⟨Z437,Z3495,Z437,Z437⟩,⟨(R u7 Z1122 7),Z4026,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1860,(R u57 Z2490 57)⟩,⟨⟨(R Z604 u5 5),Z3670,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R u27 Z1333 27),Z4135,(R u27 Z1333 27),(R u27 Z1333 27)⟩,(R u120 Z2040 120),(R u116 Z2688 116)⟩,⟨⟨Z761,Z3854,Z761,Z761⟩,(R (R Z1530 u96 96) u126 126),Z2250,(R u120 Z2841 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z2909 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z824 65),Z3883,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1581 u91 91) u96 96),Z2270⟩,⟨⟨(R u71 Z308 71),Z3353,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1025 u5 5),Z3968,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1751,Z2414⟩,⟨⟨(R u27 Z477 27),Z3563,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R Z1186 u56 56),Z4054,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u6 Z1909 6),Z2547⟩,⟨⟨(R u6 Z650 6),Z3735,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1434,(R u121 Z2098 121),Z2736⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u116 Z3096 116),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z863,Z3907,Z863,Z863⟩,Z1640,Z2307⟩,⟨⟨Z368,Z3412,Z368,Z368⟩,⟨Z1057,Z3992,Z1057,Z1057⟩,Z1789,Z2434⟩,⟨⟨Z527,Z3613,Z527,Z527⟩,⟨(R u121 Z1249 121),Z4089,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1952,(R Z2592 u122 122)⟩,⟨⟨(R u7 Z694 7),Z3778,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1468,Z2152,(R u62 Z2771 62)⟩⟩,⟨⟨⟨Z164,Z3245,Z164,Z164⟩,⟨(R u27 Z900 27),Z3927,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u65 Z1685 65),Z2362⟩,⟨⟨(R u65 Z408 65),Z3445,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1095 70),Z4010,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u116 Z1828 116),Z2473⟩,⟨⟨Z575,Z3651,Z575,Z575⟩,⟨Z1297,Z4120,Z1297,Z1297⟩,(R u71 Z1997 71),(R u116 Z2676 116)⟩,⟨⟨(R u71 Z729 71),Z3820,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u62 Z1491 62),(R (R Z2193 u44 44) u59 59),Z2823⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3319,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z957,Z3948,Z957,Z957⟩,Z1721,Z2390⟩,⟨⟨Z446,Z3505,Z446,Z446⟩,⟨(R u7 Z1129 7),Z4032,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1874 u5 5),(R u57 Z2499 57)⟩,⟨⟨Z610,Z3696,Z610,Z610⟩,⟨(R (R u27 Z1343 27) u28 28),Z4141,(R (R u27 Z1343 27) u28 28),(R (R u27 Z1343 27) u28 28)⟩,(R u120 Z2051 120),(R u116 Z2693 116)⟩,⟨⟨Z778,Z3861,Z778,Z778⟩,(R u32 (R u27 Z1535 27) 32),Z2254,Z2846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z834 65),Z3895,(R u65 Z834 65),(R u65 Z834 65)⟩,(R (R Z1585 u91 91) u96 96),Z2275⟩,⟨⟨(R u71 Z312 71),Z3375,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1035,Z3974,Z1035,Z1035⟩,Z1758,Z2419⟩,⟨⟨(R u27 Z484 27),Z3569,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u120 Z1202 120),Z4058,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u6 Z1921 6),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u70 Z667 70),Z3752,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1451 u61 61),(R u121 Z2106 121),Z2745⟩⟩,⟨⟨⟨Z88,(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),Z88,Z88⟩,⟨Z873,Z3915,Z873,Z873⟩,(R u1 Z1650 1),Z2315⟩,⟨⟨(R u1 Z377 1),Z3422,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1067 6),Z3996,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1797,(R (R Z2459 u46 46) u64 64)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3619,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨(R u121 Z1261 121),Z4105,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1967 7),Z2613⟩,⟨⟨(R u7 Z701 7),Z3784,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1478 u125 125),Z2161,(R u120 Z2783 120)⟩⟩,⟨⟨⟨Z190,(R (R Z3258 u123 123) u125 125),Z190,Z190⟩,⟨(R u27 Z907 27),Z3933,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1696,(R Z2378 u126 126)⟩,⟨⟨Z417,Z3469,Z417,Z417⟩,⟨(R u70 Z1102 70),Z4016,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1836,Z2480⟩,⟨⟨Z579,Z3656,Z579,Z579⟩,⟨Z1307,Z4125,Z1307,Z1307⟩,(R u71 Z2003 71),(R u120 (R u116 Z2680 116) 120)⟩,⟨⟨Z739,Z3825,Z739,Z739⟩,(R u62 (R u32 Z1496 32) 62),Z2197,(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3323,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R (R Z977 u28 28) u52 52),Z3956,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1727,Z2395⟩,⟨⟨Z453,Z3512,Z453,Z453⟩,⟨(R u71 Z1144 71),Z4038,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1881,(R u57 Z2506 57)⟩,⟨⟨Z618,Z3708,Z618,Z618⟩,⟨(R (R (R u27 Z1347 27) u28 28) u59 59),Z4147,(R (R (R u27 Z1347 27) u28 28) u59 59),(R (R (R u27 Z1347 27) u28 28) u59 59)⟩,(R u57 Z2067 57),Z2703⟩,⟨⟨(R Z791 u96 96),Z3866,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u32 (R u27 Z1541 27) 32),Z2258,Z2858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z845,Z3899,Z845,Z845⟩,(R u32 Z1595 32),(R (R Z2297 u46 46) u61 61)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3382,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1043,Z3980,Z1043,Z1043⟩,Z1769,Z2424⟩,⟨⟨Z501,Z3575,Z501,Z501⟩,⟨(R u57 Z1223 57),Z4079,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1940 70),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u70 Z674 70),Z3757,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1455,Z2117,(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z882,Z3919,Z882,Z882⟩,(R u65 Z1670 65),(R Z2325 u125 125)⟩,⟨⟨(R u1 Z385 1),Z3432,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1074 6),Z4000,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1803,Z2463⟩,⟨⟨Z554,Z3629,Z554,Z554⟩,⟨Z1275,Z4110,Z1275,Z1275⟩,(R u7 Z1974 7),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z709,Z3791,Z709,Z709⟩,(R u32 Z1482 32),(R Z2167 u122 122),(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R Z3263 u123 123) u125 125),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z925,Z3940,Z925,Z925⟩,Z1704,Z2382⟩,⟨⟨Z428,Z3475,Z428,Z428⟩,⟨(R u7 Z1113 7),Z4022,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u116 Z1842 116),Z2485⟩,⟨⟨Z596,Z3663,Z596,Z596⟩,⟨(R Z1318 u122 122),Z4131,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z2016,(R u120 (R u116 Z2684 116) 120)⟩,⟨⟨(R u32 Z751 32),Z3837,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1512,(R Z2219 u123 123),(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3331,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u116 Z993 116),Z3960,(R u116 Z993 116),(R u116 Z993 116)⟩,Z1741,Z2401⟩,⟨⟨Z460,Z3521,Z460,Z460⟩,⟨(R u71 Z1153 71),Z4042,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1889,(R u121 Z2523 121)⟩,⟨⟨(R Z627 u69 69),Z3715,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1417,Z4153,Z1417,Z1417⟩,(R u57 Z2076 57),Z2712⟩,⟨⟨(R u1 Z800 1),Z3875,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u27 Z1546 27),Z2262,(R u120 (R u116 Z2892 116) 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u120 (R u116 Z2902 116) 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z809 1),Z3880,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u27 Z1553 27),Z2267⟩,⟨⟨(R u71 Z301 71),Z3341,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1013,Z3965,Z1013,Z1013⟩,Z1746,Z2411⟩,⟨⟨Z472,Z3546,Z472,Z472⟩,⟨(R u32 Z1165 32),Z4051,(R u32 Z1165 32),(R u32 Z1165 32)⟩,(R Z1901 u69 69),(R u121 Z2532 121)⟩,⟨⟨(R u6 Z641 6),Z3722,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R Z1426 u91 91) u96 96),Z4166,(R (R Z1426 u91 91) u96 96),(R (R Z1426 u91 91) u96 96)⟩,Z2086,(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z856,Z3904,Z856,Z856⟩,(R (R u32 Z1611 32) u64 64),Z2303⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3390,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1054 u69 69),Z3987,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1783,Z2431⟩,⟨⟨(R Z524 u91 91),Z3591,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4084,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u70 Z1949 70),(R u116 Z2579 116)⟩,⟨⟨Z686,Z3763,Z686,Z686⟩,Z1462,(R (R Z2142 u46 46) u58 58),(R u62 Z2761 62)⟩⟩,⟨⟨⟨Z161,(R (R (R Z3234 u59 59) u61 61) u64 64),Z161,Z161⟩,⟨Z895,Z3924,Z895,Z895⟩,(R u65 Z1681 65),Z2357⟩,⟨⟨(R u65 Z402 65),Z3439,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1089 70),Z4005,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R (R Z1824 u44 44) u52 52),Z2468⟩,⟨⟨Z564,Z3642,Z564,Z564⟩,⟨(R (R Z1293 u28 28) u58 58),Z4116,(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,(R u71 Z1991 71),(R Z2646 u123 123)⟩,⟨⟨(R u71 Z723 71),Z3816,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1487,Z2185,Z2819⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3313 u96 96) u126 126),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z950 u91 91),Z3945,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1716,Z2387⟩,⟨⟨Z440,Z3498,Z440,Z440⟩,⟨(R u7 Z1124 7),Z4027,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1864,(R u57 Z2493 57)⟩,⟨⟨(R Z605 u5 5),Z3689,(R Z605 u5 5),(R Z605 u5 5)⟩,⟨(R u27 Z1334 27),Z4137,(R u27 Z1334 27),(R u27 Z1334 27)⟩,(R u120 Z2043 120),(R u120 (R u116 Z2690 116) 120)⟩,⟨⟨Z766,Z3858,Z766,Z766⟩,(R (R Z1531 u96 96) u126 126),Z2251,Z2843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z2926 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z828 65),Z3884,(R u65 Z828 65),(R u65 Z828 65)⟩,(R (R Z1582 u91 91) u96 96),Z2272⟩,⟨⟨(R u71 Z309 71),Z3355,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1027 u5 5),Z3969,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1752,Z2415⟩,⟨⟨Z478,Z3564,Z478,Z478⟩,⟨Z1190,Z4055,Z1190,Z1190⟩,(R u6 Z1912 6),Z2548⟩,⟨⟨(R Z656 u46 46),Z3737,(R Z656 u46 46),(R Z656 u46 46)⟩,Z1440,(R u121 Z2100 121),Z2738⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3097,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z866,Z3908,Z866,Z866⟩,(R u1 Z1644 1),Z2309⟩,⟨⟨(R u1 Z370 1),Z3413,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1060 6),Z3993,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1794,Z2435⟩,⟨⟨Z528,Z3614,Z528,Z528⟩,⟨(R u121 Z1251 121),Z4102,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1958,Z2594⟩,⟨⟨(R u7 Z695 7),Z3780,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1471,Z2154,(R Z2776 u56 56)⟩⟩,⟨⟨⟨Z187,Z3246,Z187,Z187⟩,⟨Z902,Z3928,Z902,Z902⟩,Z1687,Z2366⟩,⟨⟨(R u65 Z409 65),Z3446,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1097 70),Z4013,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u116 Z1831 116),Z2474⟩,⟨⟨Z576,Z3652,Z576,Z576⟩,⟨Z1298,Z4122,Z1298,Z1298⟩,(R u71 Z1999 71),(R u116 Z2677 116)⟩,⟨⟨(R u71 Z730 71),Z3821,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1492 32),(R (R Z2194 u44 44) u59 59),Z2824⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3320,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R (R Z973 u28 28) u52 52),Z3951,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1722,Z2392⟩,⟨⟨Z448,Z3508,Z448,Z448⟩,⟨(R u7 Z1130 7),Z4034,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1875 u5 5),(R u57 Z2502 57)⟩,⟨⟨Z612,Z3699,Z612,Z612⟩,⟨(R (R (R u27 Z1344 27) u28 28) u59 59),Z4142,(R (R (R u27 Z1344 27) u28 28) u59 59),(R (R (R u27 Z1344 27) u28 28) u59 59)⟩,(R u120 Z2054 120),(R u116 Z2697 116)⟩,⟨⟨(R Z786 u96 96),Z3862,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 Z1538 32),Z2255,Z2847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u121 Z2942 121),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z835 65),Z3896,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1586 u91 91),Z2276⟩,⟨⟨(R u71 Z313 71),Z3376,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1037,Z3977,Z1037,Z1037⟩,Z1760,Z2420⟩,⟨⟨(R u27 Z490 27),Z3570,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R Z1210 u96 96),Z4060,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u6 Z1924 6),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u70 Z668 70),Z3753,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1452 u61 61),(R u121 Z2107 121),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z876,Z3916,Z876,Z876⟩,(R u1 Z1656 1),Z2317⟩,⟨⟨(R u1 Z379 1),Z3424,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1069 6),Z3997,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1798,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3620,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨(R Z1263 u91 91),Z4106,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u7 Z1968 7),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u7 Z703 7),Z3786,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1479 u125 125),(R Z2164 u122 122),Z2785⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3259 u123 123) u125 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u27 Z913 27),Z3934,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1698,(R Z2379 u126 126)⟩,⟨⟨Z421,Z3470,Z421,Z421⟩,⟨(R u70 Z1103 70),Z4018,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u116 Z1837 116),Z2482⟩,⟨⟨Z580,Z3658,Z580,Z580⟩,⟨Z1309,Z4126,Z1309,Z1309⟩,(R u71 Z2004 71),(R u116 Z2681 116)⟩,⟨⟨(R u32 Z745 32),Z3830,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u62 (R u32 Z1497 32) 62),Z2209,(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3325,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u116 Z981 116),Z3957,(R u116 Z981 116),(R u116 Z981 116)⟩,Z1730,Z2396⟩,⟨⟨Z454,Z3515,Z454,Z454⟩,⟨(R u71 Z1148 71),Z4039,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1883,(R u121 Z2516 121)⟩,⟨⟨Z619,Z3710,Z619,Z619⟩,⟨(R (R u27 Z1348 27) u59 59),Z4148,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u57 Z2070 57),Z2704⟩,⟨⟨Z792,Z3868,Z792,Z792⟩,(R u32 Z1543 32),Z2259,(R u120 (R u116 Z2886 116) 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3052,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z847,Z3900,Z847,Z847⟩,(R u32 Z1601 32),(R (R Z2299 u46 46) u61 61)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3384,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1045,Z3981,Z1045,Z1045⟩,Z1772,Z2425⟩,⟨⟨Z504,Z3577,Z504,Z504⟩,⟨(R u57 Z1225 57),Z4080,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1941 70),(R u116 Z2570 116)⟩,⟨⟨(R u70 Z676 70),Z3758,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1456,Z2126,(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3211,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z886,Z3920,Z886,Z886⟩,(R u65 Z1673 65),(R Z2326 u125 125)⟩,⟨⟨(R u1 Z386 1),Z3433,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1076 6),Z4001,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1806,Z2464⟩,⟨⟨Z556,Z3632,Z556,Z556⟩,⟨Z1277,Z4112,Z1277,Z1277⟩,(R u7 Z1976 7),(R Z2620 u59 59)⟩,⟨⟨(R u71 Z714 71),Z3792,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1483 32),(R Z2168 u122 122),(R Z2804 u126 126)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u120 Z3295 120),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z937,Z3941,Z937,Z937⟩,Z1705,Z2383⟩,⟨⟨Z431,Z3488,Z431,Z431⟩,⟨(R u7 Z1116 7),Z4023,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1847,Z2486⟩,⟨⟨Z599,Z3665,Z599,Z599⟩,⟨(R Z1319 u122 122),Z4132,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z2022,(R u120 (R u116 Z2685 116) 120)⟩,⟨⟨Z752,Z3839,Z752,Z752⟩,Z1513,(R Z2220 u123 123),(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3333,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u116 Z995 116),Z3961,(R u116 Z995 116),(R u116 Z995 116)⟩,Z1742,Z2404⟩,⟨⟨Z463,Z3522,Z463,Z463⟩,⟨(R u71 Z1155 71),Z4043,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1890,(R u121 Z2525 121)⟩,⟨⟨(R Z628 u69 69),Z3716,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1421,Z4155,Z1421,Z1421⟩,(R u57 Z2078 57),Z2713⟩,⟨⟨(R u1 Z802 1),Z3876,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u27 Z1547 27),Z2263,(R u120 (R u116 Z2896 116) 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458782 ok2458782)
